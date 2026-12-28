/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.PACLearning.VCDimension
import CslibFrontier.Privacy.DifferentialPrivacy.DiscrepancyLowerBound
import CslibFrontier.Privacy.DifferentialPrivacy.FingerprintingLowerBound
import CslibFrontier.Privacy.DifferentialPrivacy.Packing
import CslibFrontier.Privacy.DifferentialPrivacy.RandomReconstruction
import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
import CslibFrontier.Privacy.DifferentialPrivacy.Reconstruction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lower bounds for differential privacy: instances and edge cases

* Packing: randomized response on one respondent separates its two inputs with probability
  `3 / 4`, and the packing bound `2 · 3 / 4 ≤ exp (ln 3)` holds with room to spare.
* One-way marginals: exact answers are accurate when there is at least one row, and no answer is
  accurate on a dataset with no rows, so the accuracy hypothesis is not vacuous. A mechanism
  ignoring its input is `(0, 0)`-private, and the theorem shows it is inaccurate on some dataset
  once there are two marginals.
* Reconstruction: exact answers determine the database (`E = 0` gives distance `0`).
* Exact answers to all subset-count queries are not `(ε, δ)`-private for any `δ < 1`.
* The bit-guessing bound is attained: for randomized response (`ε = ln 3`, `δ = 0`), each bit is
  guessed correctly with probability `3 / 4 = (exp ε + δ) / (1 + exp ε)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Privacy.LowerBounds

open Cslib Cslib.Privacy
open scoped ENNReal

/-! ### Packing -/

/-- Randomized response on one respondent reports the true bit with probability `3 / 4`. -/
theorem rr_toOuterMeasure_eq (b : Bool) :
    (ProbComp.eval (randomizedResponse b)).toOuterMeasure {b} = 3 / 4 := by
  rw [PMF.toOuterMeasure_apply_singleton, eval_randomizedResponse_apply, ite_eq_left rfl]

/-- The packing bound for randomized response on one respondent: the two datasets are within
Hamming distance one of `fun _ => false`, and the events `{false}` and `{true}` are disjoint. -/
example :
    (Finset.univ : Finset Bool).card * (3 / 4 : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp ((1 : ℕ) * Real.log 3)) :=
  (differentiallyPrivate_randomizedResponseSurvey 1).card_mul_le_of_hammingDist_le_of_pure
    Finset.univ (fun _ => false) (fun b _ => b) (m := 1)
    (fun _ _ => (hammingDist_le_card_fintype).trans (by simp))
    (B := fun b => {fun _ => b})
    (fun b _ b' _ hbb' => Set.disjoint_singleton.mpr fun h => hbb' (congrFun h 0))
    (fun b _ => by
      rw [eval_randomizedResponseSurvey, PMF.toOuterMeasure_apply_singleton,
        Probability.PMF.pi_apply, Fin.prod_univ_one, eval_randomizedResponse_apply,
        ite_eq_left rfl])

/-! ### One-way marginals -/

/-- Exact answers are accurate for every dataset with at least one row. -/
example {ι κ : Type} [Fintype ι] [Nonempty ι] (x : ι → κ → Bool) :
    oneWayMarginals x ∈ accurateMarginals x := mem_accurateMarginals.mpr fun j => by
  rw [sub_self, abs_zero]
  have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  linarith

/-- With no rows, no answers are accurate, so the accuracy hypothesis fails. -/
example {κ : Type} [Nonempty κ] (x : Fin 0 → κ → Bool) (a : κ → ℝ) :
    a ∉ accurateMarginals x := fun ha => by
  obtain ⟨j⟩ := ‹Nonempty κ›
  have := mem_accurateMarginals.mp ha j
  simp only [Fintype.card_fin, Nat.cast_zero, zero_div] at this
  exact absurd this (not_lt.mpr (abs_nonneg _))

/-- A mechanism ignoring its input is `(0, 0)`-private, so by the one-way marginals bound it
cannot be accurate with probability `3 / 4` on every dataset of one row with two marginals
(`2 ^ 2 · 3 / 4 = 3 > 1 = exp (1 · 0)`). -/
example (p : PMF (Fin 2 → ℝ)) :
    ¬ ∀ x : Fin 1 → Fin 2 → Bool, (3 / 4 : ℝ≥0∞) ≤ p.toOuterMeasure (accurateMarginals x) := by
  intro hp
  have hdp : DifferentiallyPrivate HammingAdjacent (fun _ : Fin 1 → Fin 2 → Bool => p) 0 0 :=
    DifferentiallyPrivate.of_apply_le fun _ _ _ r => by simp
  have := hdp.two_pow_mul_le_of_oneWayMarginals hp
  rw [mul_zero, Real.exp_zero, ENNReal.ofReal_one, Fintype.card_fin] at this
  have h3 : (2 : ℝ≥0∞) ^ 2 * (3 / 4) = 3 := by
    rw [ENNReal.div_eq_inv_mul, ← mul_assoc]
    norm_num
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [h3] at this
  exact absurd this (by norm_num)

/-! ### Reconstruction -/

/-- Exact answers let the adversary recover the database exactly. -/
example {n : ℕ} (d : Fin n → Bool) : reconstruct 0 (fun S => (subsetCount d S : ℝ)) = d := by
  have := hammingDist_reconstruct_le (subsetCountsWithin_subsetCount d)
  rw [mul_zero, Nat.cast_nonpos, hammingDist_eq_zero] at this
  exact this

/-- Exact answers to all subset-count queries are not `(ε, δ)`-private for any `δ < 1`, once
there is a row. -/
example {n : ℕ} (hn : n ≠ 0) (ε : ℝ) {δ : ℝ≥0∞} (hδ : δ < 1) :
    ¬ DifferentiallyPrivate HammingAdjacent
      (fun d : Fin n → Bool => PMF.pure fun S => (subsetCount d S : ℝ)) ε δ := by
  intro h
  have := h.card_mul_one_sub_le_of_subsetCountsWithin hδ.ne_top id (E := 0) fun d => by
    rw [PMF.toOuterMeasure_apply_eq_one_iff, PMF.support_pure, Set.singleton_subset_iff]
    exact subsetCountsWithin_subsetCount d
  have hδ' : δ.toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hδ
  rw [Fintype.card_fin, mul_zero, zero_mul] at this
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  nlinarith

/-! ### The bit-guessing bound is attained -/

/-- For randomized response with one respondent, summing over both databases, the bit is guessed
correctly with total probability `3 / 2`, the bound `2 ^ 1 · (exp (ln 3) + 0) / (1 + exp (ln 3))`
of `DifferentiallyPrivate.mul_sum_toOuterMeasure_apply_eq_le`. -/
example :
    ∑ d : Fin 1 → Bool, (ProbComp.eval (randomizedResponseSurvey d)).toOuterMeasure
      {c | c 0 = d 0} = 3 / 2 := by
  have hev (d : Fin 1 → Bool) :
      (ProbComp.eval (randomizedResponseSurvey d)).toOuterMeasure {c | c 0 = d 0} = 3 / 4 := by
    have hset : {c : Fin 1 → Bool | c 0 = d 0} = {fun _ => d 0} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h => funext fun i => by rw [Subsingleton.elim i 0, h], fun h => by rw [h]⟩
    rw [hset, eval_randomizedResponseSurvey, PMF.toOuterMeasure_apply_singleton,
      Probability.PMF.pi_apply, Fin.prod_univ_one, eval_randomizedResponse_apply, ite_eq_left rfl]
  simp only [hev, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, pow_one, Nat.cast_ofNat]
  have h4 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, h4, ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

end CslibFrontierTests.Privacy.LowerBounds

/-!
# Reconstruction from random `±1` queries: instances and edge cases

* `signDot` on concrete sign vectors.
* `AnswersWithin` holds for exact answers and fails for answers that are off by one on the only
  query.
* Theorem 8.2's failure probability is below `1` for `20` queries per row at `η = 1 / 2`, both
  with the corrected constant and in Dwork and Roth's form at `α = 1 / 2`.
* The source's constant fails for small `α`: for every choice of `10` queries on `2` rows, two
  databases at Hamming distance `2` both answer `7 / 10` of the queries exactly, and at
  `α = 1 / 20`, `η = 1 / 5` every attack errs in at least one position, more than
  `(2 α / η) ^ 2 = 1 / 4`.
* The privacy consequence is not vacuous. There are `1500` queries on `60` rows that no
  `(1, 0)`-private mechanism answers exactly on `3 / 4` of them with probability one.
-/

namespace CslibFrontierTests.Privacy.RandomReconstruction

open Cslib Cslib.Privacy
open scoped ENNReal

/-! ### Answers -/

/-- Both rows of the database are `true` (sign `-1`); the query reads row `0` as `true` (sign
`-1`) and row `1` as `false` (sign `1`). The answer is `(-1)(-1) + (1)(-1) = 0`. -/
example : signDot (![true, false] : Fin 2 → Bool) ![true, true] = 0 := by
  rw [signDot_apply, Fin.sum_univ_two]
  norm_num

/-- A query equal to the database answers `n`. -/
example : signDot (![true, false, true] : Fin 3 → Bool) ![true, false, true] = 3 := by
  rw [signDot_apply, Fin.sum_univ_three]
  norm_num

/-- Exact answers fit at every `η ≤ 1 / 2`, even with `α = 0`. -/
example (A : Fin 4 → Fin 3 → Bool) (d : Fin 3 → Bool) :
    AnswersWithin A (fun j => signDot (A j) d) d 0 (1 / 2) :=
  answersWithin_signDot A d le_rfl le_rfl

/-- An answer off by one on the only query does not fit at `α = 1 / 2`. -/
example : ¬ AnswersWithin (fun _ : Fin 1 => (![false] : Fin 1 → Bool)) (fun _ => 2) ![false]
    (1 / 2) 0 := by
  rw [answersWithin_iff]
  have h : signDot (![false] : Fin 1 → Bool) ![false] = 1 := by
    rw [signDot_apply, Fin.sum_univ_one]
    norm_num
  simp only [h]
  norm_num

/-! ### The failure probability -/

/-- `η b / 4 = 5 / 2 > ln 3` for `b = 20` and `η = 1 / 2`, so the bound is below `1`. -/
private theorem exp_lt_one_of_card_pos (n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal (Real.exp (-((Fintype.card (Fin n) : ℝ) * (1 / 2 * 20 / 4 - Real.log 3)))) <
      1 := by
  rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]
  have hlog : Real.log 3 < 5 / 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hn' : (0 : ℝ) < (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast hn
  nlinarith

/-- With `20` queries per row and `η = 1 / 2`, the attack fails with probability below `1` for
every `α`. At `α = 0` the error bound is `((0 + 1) / (1 / 2)) ^ 2 = 4`. -/
example (n : ℕ) (hn : 0 < n) (α : ℝ) :
    (Probability.PMF.uniformOfFintype (Fin (20 * n) → Fin n → Bool)).toOuterMeasure
        {A | ∃ (d : Fin n → Bool) (y : Fin (20 * n) → ℝ), AnswersWithin A y d α (1 / 2) ∧
          ((⌊α⌋₊ + 1 : ℝ) / (1 / 2)) ^ 2 ≤ hammingDist (reconstructSigned A α (1 / 2) y) d} <
      1 :=
  (toOuterMeasure_exists_le_hammingDist_reconstructSigned_le (b := 20) (by norm_num)
    (by simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, le_refl])).trans_lt
    (exp_lt_one_of_card_pos n hn)

/-- Dwork and Roth's form at `α = 1 / 2`, `η = 1 / 2`: except with probability below `1`, the
adversary errs in at most `(2 α / η) ^ 2 = 4` positions. -/
example (n : ℕ) (hn : 0 < n) :
    (Probability.PMF.uniformOfFintype (Fin (20 * n) → Fin n → Bool)).toOuterMeasure
        {A | ∃ (d : Fin n → Bool) (y : Fin (20 * n) → ℝ), AnswersWithin A y d (1 / 2) (1 / 2) ∧
          ((2 : ℝ) * (1 / 2) / (1 / 2)) ^ 2 <
            hammingDist (reconstructSigned A (1 / 2) (1 / 2) y) d} <
      1 :=
  (toOuterMeasure_exists_lt_hammingDist_reconstructSigned_le_of_half_le (ι := Fin n)
    (κ := Fin (20 * n)) (α := 1 / 2) (η := 1 / 2) (b := 20) le_rfl (by norm_num)
    (by simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, le_refl])).trans_lt
    (exp_lt_one_of_card_pos n hn)

/-! ### The constant for small `α` -/

/-- Whatever the `10` queries on `2` rows, two databases at Hamming distance `2` both answer
`7 / 10` of them exactly. Dwork and Roth's `(2 α / η) ^ 2` would be `0` here. -/
example (A : Fin 10 → Fin 2 → Bool) :
    ∃ (y : Fin 10 → ℝ) (c d : Fin 2 → Bool), AnswersWithin A y c 0 (1 / 5) ∧
      AnswersWithin A y d 0 (1 / 5) ∧ (2 * 0 / (1 / 5) : ℝ) ^ 2 < hammingDist c d := by
  obtain ⟨y, c, d, hc, hd, h2⟩ := exists_answersWithin_answersWithin_hammingDist_eq_two
    (show (0 : Fin 2) ≠ 1 by decide) A (by simp)
  exact ⟨y, c, d, hc, hd, by rw [h2]; norm_num⟩

/-- At `α = 1 / 20`, `η = 1 / 5`, every attack on these `10` queries errs in at least one
position on some database with fitting answers, more than Dwork and Roth's
`(2 α / η) ^ 2 = 1 / 4`. -/
example (A : Fin 10 → Fin 2 → Bool) (attack : (Fin 10 → ℝ) → Fin 2 → Bool) :
    ∃ (d : Fin 2 → Bool) (y : Fin 10 → ℝ), AnswersWithin A y d (1 / 20) (1 / 5) ∧
      (1 / 4 : ℝ) < hammingDist (attack y) d := by
  obtain ⟨d, y, hd, h⟩ := exists_answersWithin_lt_hammingDist
    (show (0 : Fin 2) ≠ 1 by decide) A (by simp) (α := 1 / 20) (η := 1 / 5) (by norm_num)
    (by norm_num) le_rfl (by norm_num) attack
  exact ⟨d, y, hd, by norm_num at h ⊢; linarith⟩

/-- The corrected constant `((⌊α⌋₊ + 1) / η) ^ 2 = 25` at `α = 0`, `η = 1 / 5` exceeds the
distance `2` of the first example. -/
example : ((⌊(0 : ℝ)⌋₊ + 1 : ℝ) / (1 / 5)) ^ 2 = 25 := by
  norm_num

/-! ### Differential privacy -/

/-- No `(1, 0)`-private mechanism answers `3 / 4` of these `1500` queries on `60` rows exactly
with probability one on every database: that would force `60 ≤ 16 (1 + e)`. -/
example : ∃ A : Fin 1500 → Fin 60 → Bool, ∀ (M : (Fin 60 → Bool) → PMF (Fin 1500 → ℝ)),
    DifferentiallyPrivate HammingAdjacent M 1 0 →
      ¬ ∀ d, (M d).toOuterMeasure {y | AnswersWithin A y d 0 (1 / 4)} = 1 := by
  have hlog : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  obtain ⟨A, hA⟩ := DifferentiallyPrivate.exists_forall_card_mul_one_sub_le_of_answersWithin
    (ι := Fin 60) (κ := Fin 1500) (α := 0) (η := 1 / 4) (by norm_num)
    (by simp only [Fintype.card_fin]; nlinarith)
  refine ⟨A, fun M hM hall => ?_⟩
  have h := hA M 1 0 id hM ENNReal.zero_ne_top hall
  simp only [Fintype.card_fin, ENNReal.toReal_zero] at h
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  norm_num at h
  linarith

/-! ### Domain-guard boundary checks -/

/-- Division-free `ReconstructionFails` at `η = 0`: no database pair satisfies
`(⌊α⌋₊ + 1) ^ 2 ≤ 0 ^ 2 * hammingDist c d`, without invoking division by `0`. -/
example (A : Unit → Bool → Bool) (α : ℝ) : ¬ ReconstructionFails A α 0 := by
  rw [reconstructionFails_iff]
  rintro ⟨_, _, _, _, _, h⟩
  have h1 : (1 : ℝ) ≤ (⌊α⌋₊ + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) ⌊α⌋₊]
  nlinarith

/-- Concrete `η = 1 / 2 > 0` witness exercising `hammingDist_reconstructSigned_lt` and
`DifferentiallyPrivate.mul_card_sub_mul_le_of_answersWithin` on `2` rows (`((0 + 1) / (1/2))^2 = 4`
exceeds the maximum Hamming distance `2`). -/
example (A : Fin 1 → Fin 2 → Bool) (d : Fin 2 → Bool) :
    (hammingDist (reconstructSigned A 0 (1 / 2) (fun j => signDot (A j) d)) d : ℝ) <
        ((⌊(0 : ℝ)⌋₊ + 1 : ℝ) / (1 / 2)) ^ 2 ∧
      (1 + Real.exp 0) * ((Fintype.card (Fin 2) : ℝ) - ((⌊(0 : ℝ)⌋₊ + 1 : ℝ) / (1 / 2)) ^ 2) * 0 ≤
        Fintype.card (Fin 2) * (Real.exp 0 + (0 : ℝ≥0∞).toReal) := by
  have hA : ¬ ReconstructionFails A 0 (1 / 2) := by
    rw [reconstructionFails_iff]
    rintro ⟨_, c, c', _, _, h⟩
    have hle : (hammingDist c c' : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
    norm_num at h
    linarith
  have hdp : DifferentiallyPrivate HammingAdjacent (fun _ : Fin 2 → Bool => PMF.pure ()) 0 0 :=
    DifferentiallyPrivate.of_apply_le fun _ _ _ _ => by simp
  refine ⟨hammingDist_reconstructSigned_lt (by norm_num) hA
      (answersWithin_signDot A d le_rfl le_rfl),
    hdp.mul_card_sub_mul_le_of_answersWithin ENNReal.zero_ne_top (by norm_num) hA
      (fun _ _ => 0) le_rfl (fun _ => by simp)⟩

/-- Five rows make the distance bound four informative. A uniform guess of the entire
database is private and answers every query exactly with probability at least `1 / 32`. -/
example : ∃ A : Fin 80 → Fin 5 → Bool,
    (∀ d, reconstructSigned A 0 (1 / 2) (fun j => signDot (A j) d) ≠ fun i => !(d i)) ∧
    (1 + Real.exp 0) * ((Fintype.card (Fin 5) : ℝ) - ((⌊(0 : ℝ)⌋₊ + 1 : ℝ) / (1 / 2)) ^ 2) *
      (1 / 32) ≤ Fintype.card (Fin 5) * (Real.exp 0 + (0 : ℝ≥0∞).toReal) := by
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  obtain ⟨A, hA⟩ := exists_not_reconstructionFails (ι := Fin 5) (κ := Fin 80) (α := 0)
    (η := 1 / 2) (by norm_num) (by simp only [Fintype.card_fin]; linarith)
  refine ⟨A, ?_, ?_⟩
  · intro d h
    have hd := hammingDist_reconstructSigned_lt (by norm_num) hA
      (answersWithin_signDot A d le_rfl le_rfl)
    rw [h] at hd
    norm_num [hammingDist] at hd
  · let p := Probability.PMF.uniformOfFintype (Fin 5 → Bool)
    have hdp : DifferentiallyPrivate HammingAdjacent (fun _ : Fin 5 → Bool => p) 0 0 :=
      DifferentiallyPrivate.of_apply_le fun _ _ _ _ => by simp
    refine hdp.mul_card_sub_mul_le_of_answersWithin ENNReal.zero_ne_top (by norm_num) hA
      (fun d j => signDot (A j) d) (by norm_num) (fun d => ?_)
    refine le_trans (b := p.toOuterMeasure {d}) ?_
      (p.toOuterMeasure.mono (Set.singleton_subset_iff.mpr
        (answersWithin_signDot A d le_rfl le_rfl)))
    rw [PMF.toOuterMeasure_apply_singleton]
    norm_num [p, Probability.PMF.uniformOfFintype_apply, Fintype.card_fun,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 32)]

end CslibFrontierTests.Privacy.RandomReconstruction

/-!
# Tests for fingerprinting-code lower bounds in approximate differential privacy

Client-side `module` tests verifying concrete Beta-binomial fingerprinting identities and
non-vacuous approximate `(ε, δ)`-DP lower bound instantiations across the public API.
-/

namespace CslibFrontierTests.Privacy.DifferentialPrivacy.FingerprintingLowerBound

open Cslib Cslib.Privacy
open scoped ENNReal

/-! ### Concrete Beta-binomial fingerprinting code checks -/

/-- For a single bit, `fingerprintingColPMF 1` assigns mass `1 / 2` to both outcomes. -/
example (v : BitString 1) : (fingerprintingColPMF 1 v).toReal = 1 / 2 := by
  rw [fingerprintingColPMF_apply_toReal]
  have hw : BitString.weight v ≤ 1 := BitString.weight_le_length v
  interval_cases BitString.weight v <;> norm_num

/-- Direct evaluation of the `n = 1` fingerprinting benchmark from
`fingerprintingColPMF_apply_toReal` yields `1 / 6`. -/
example :
    ∑ x : BitString 1, (fingerprintingColPMF 1 x).toReal *
        (((2 * (BitString.weight x : ℝ) - (1 : ℝ)) / ((1 : ℝ) + 2)) *
          ((BitString.weight x : ℝ) / (1 : ℝ))) = 1 / 6 := by
  rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm _ _ fun _ => rfl,
    Fintype.sum_bool]
  have hwt : ∀ b : Bool, BitString.weight ((Equiv.funUnique (Fin 1) Bool).symm b) = b.toNat :=
    fun b => by cases b <;> decide
  simp only [fingerprintingColPMF_apply_toReal, hwt]
  norm_num

/-! ### Concrete approximate `(ε, δ)`-DP lower bound instantiations -/

/-- A `(0, 0)`-private mechanism (ignoring its input) cannot answer even a single one-way marginal
on a one-row dataset within additive error `1 / 12` with probability at least `11 / 12`. -/
example (p : PMF (Fin 1 → ℝ)) :
    ¬ ∀ (x : Fin 1 → Fin 1 → Bool) (j : Fin 1),
        ENNReal.ofReal (1 - 1 / 12) ≤
          p.toOuterMeasure {a | |a j - oneWayMarginals x j| ≤ (1 / 12 : ℝ) * (1 : ℕ)} := by
  intro hp
  have hdp : DifferentiallyPrivate HammingAdjacent (fun _ : Fin 1 → Fin 1 → Bool => p) 0 0 :=
    DifferentiallyPrivate.of_apply_le fun _ _ _ r => by simp
  have hbound := hdp.sqrt_card_le_of_oneWayMarginals le_rfl (by norm_num) (by simp)
    (α := 1 / 12) (β := 1 / 12) (by norm_num) (by norm_num) (by norm_num) (by simpa using hp)
  simp only [Fintype.card_fin, Nat.cast_one, Real.sqrt_one, mul_zero] at hbound
  linarith

/-- Concrete approximate `(1 / 2, 1 / 48)`-DP witness: on `n = 1` row and `k = 1369 = 37 ^ 2`
one-way marginals, every `(1 / 2, 1 / 48)`-DP mechanism incurs error `> 1 / 12` with probability
`> 1 / 12` on some dataset. -/
example (M : (Fin 1 → Fin 1369 → Bool) → PMF (Fin 1369 → ℝ))
    (hM : DifferentiallyPrivate HammingAdjacent M (1 / 2) (ENNReal.ofReal (1 / 48))) :
    ∃ x : Fin 1 → Fin 1369 → Bool, ENNReal.ofReal (1 / 12) <
      (M x).toOuterMeasure
        {a | ∃ j, (1 / 12 : ℝ) * (Fintype.card (Fin 1) : ℝ) < |a j - oneWayMarginals x j|} := by
  refine hM.exists_error_gt_of_oneWayMarginals (by norm_num) (by norm_num)
    ENNReal.ofReal_ne_top (by norm_num) le_rfl ?_ ?_
  · rw [Fintype.card_fin, Nat.cast_one, one_mul, ENNReal.toReal_ofReal (by norm_num)]
  · rw [Fintype.card_fin, Fintype.card_fin]
    have hsq : Real.sqrt (1369 : ℝ) = 37 := by
      rw [show (1369 : ℝ) = 37 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Nat.cast_one, Nat.cast_ofNat, hsq]
    norm_num

/-- Concrete `Ω(√k / (α ε))` simultaneous `ℓ∞` small-error witness: for `ε = 1 / 2`, `α = 1 / 24`,
`β = 1 / 12`, `k = 1296 = 36 ^ 2`, and `δ = 1 / (48 n)`, any `(ε, δ)`-DP mechanism simultaneously
accurate on all `k` one-way marginals requires at least `4` rows. -/
example {n : ℕ} [NeZero n] (M : (Fin n → Fin 1296 → Bool) → PMF (Fin 1296 → ℝ))
    (hM : DifferentiallyPrivate HammingAdjacent M (1 / 2) (ENNReal.ofReal (1 / (48 * (n : ℝ)))))
    (hp : ∀ x, ENNReal.ofReal (1 - 1 / 12) ≤
      (M x).toOuterMeasure
        {a | ∀ j, |a j - oneWayMarginals x j| ≤ (1 / 24 : ℝ) * (Fintype.card (Fin n) : ℝ)}) :
    4 ≤ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsq : Real.sqrt (1296 : ℝ) = 36 := by
    rw [show (1296 : ℝ) = 36 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbound := hM.sqrt_card_le_of_oneWayMarginals_small_error
    (by norm_num) (by norm_num) ENNReal.ofReal_ne_top
    (by norm_num) (by norm_num) le_rfl
    (by
      rw [Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]
      have : (n : ℝ) * (1 / (48 * (n : ℝ))) = 1 / 48 := by field_simp [hn_pos.ne']
      linarith)
    (fun x j => (hp x).trans ((M x).toOuterMeasure.mono fun _ ha => ha j))
  rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_ofNat, hsq] at hbound
  have hn_real : (3 : ℝ) < (n : ℝ) := by linarith
  have hn_gt : 3 < n := by exact_mod_cast hn_real
  omega

/-- Arithmetic specialization only. The one-coordinate Laplace witness at a feasible row count
and error appears in `DifferentialPrivacy.lean`. Here, for `n = 12` rows,
 `ε = 1 / 2`, `E = 1`, `β = 1 / 12`,
and `δ = 1 / 576`, every `(ε, δ)`-DP mechanism answering `k` one-way marginals within additive
error `1` satisfies `√k ≤ 234`. -/
example {κ : Type*} [Fintype κ] (M : (Fin 12 → κ → Bool) → PMF (κ → ℝ))
    (hM : DifferentiallyPrivate HammingAdjacent M (1 / 2) (ENNReal.ofReal (1 / 576)))
    (hp : ∀ x j, ENNReal.ofReal (1 - 1 / 12) ≤
      (M x).toOuterMeasure {a | |a j - oneWayMarginals x j| ≤ 1}) :
    Real.sqrt (Fintype.card κ : ℝ) ≤ 234 := by
  have hbound := hM.sqrt_card_le_of_oneWayMarginals_unnormalized
    (by norm_num) (by norm_num) ENNReal.ofReal_ne_top (by norm_num)
    (by simp) le_rfl
    (by rw [Fintype.card_fin, ENNReal.toReal_ofReal (by norm_num)]; norm_num) hp
  linarith

end CslibFrontierTests.Privacy.DifferentialPrivacy.FingerprintingLowerBound

namespace CslibFrontierTests.Privacy.DiscrepancyLowerBound

open Cslib Cslib.Privacy Cslib.Combinatorics.Discrepancy Cslib.MachineLearning.PACLearning
open scoped ENNReal

private lemma one_le_partialDiscrepancy_one_fin2 :
    (1 : ℝ) ≤ partialDiscrepancy (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [le_partialDiscrepancy_iff]
  intro z hz
  rw [mem_partialColorings] at hz
  obtain ⟨j, hj⟩ := Finset.card_pos.mp
    (show 0 < (Finset.univ.filter fun j : Fin 2 => z j ≠ 0).card by omega)
  have hle :=
    abs_sum_mul_le_colorDiscrepancy (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun k => (z k : ℝ)) j
  have hsum : ∑ k : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) j k * (z k : ℝ) = (z j : ℝ) := by
    fin_cases j <;> simp [Matrix.one_apply]
  rw [hsum] at hle
  cases hz' : z j
  · exact absurd hz' (Finset.mem_filter.mp hj).2
  · simpa [hz'] using hle
  · simpa [hz'] using hle

private lemma two_le_vcDim_all_fin2 :
    2 ≤ vcDim (Set.range (id : (Fin 2 → Bool) → Fin 2 → Bool)) := by
  have hshat : SetShatters (Set.range (id : (Fin 2 → Bool) → Fin 2 → Bool))
      ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := fun T _ => by
    classical
    refine ⟨fun x => decide (x ∈ T), ⟨fun x => decide (x ∈ T), rfl⟩, ?_⟩
    ext x
    simp
  simpa using hshat.card_le_vcDim (hasFiniteVCDim_of_finite _)

/-- Concrete `PDisc` calculation: the `2 × 2` identity matrix has partial discrepancy `1`,
strictly exceeding the Proposition 5.11(1) spectral lower bound `(1 / 10) √(2 / 2) · 1 = 1 / 10`. -/
example : partialDiscrepancy (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  apply le_antisymm
  · rw [partialDiscrepancy_le_iff]
    refine ⟨fun _ => SignType.pos, mem_partialColorings.mpr (by decide), zero_le_one, fun i => ?_⟩
    fin_cases i <;> simp [Matrix.one_apply]
  · exact one_le_partialDiscrepancy_one_fin2

/-- Concrete spectral bound witness (Proposition 5.11(1)): for `I₂`, the smallest singular value
is `1`, so `singularValues_mul_sqrt_lt_partialDiscrepancy` gives `1 / 10 < PDisc(I₂)`. -/
example :
    (1 / 10 : ℝ) * Real.sqrt ((Fintype.card (Fin 2) : ℝ) / Fintype.card (Fin 2)) *
        Cslib.ForMathlib.Matrix.singularValues (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ⟨Fintype.card (Fin 2) - 1, by decide⟩ <
      partialDiscrepancy (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine singularValues_mul_sqrt_lt_partialDiscrepancy _ ?_
  rw [Cslib.ForMathlib.Matrix.singularValues_eq]
  refine Real.sqrt_pos.mpr ?_
  have h1 := Cslib.ForMathlib.Matrix.eigenvalues_conjTranspose_mul_self_pos
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun v hv => by simpa using hv)
  simpa [Matrix.IsHermitian.eigenvalues] using
    h1 (Fintype.equivOfCardEq (Fintype.card_fin _) ⟨Fintype.card (Fin 2) - 1, by decide⟩)

/-- Concrete VC-dimension bound witness (Proposition 5.11(2)): all `4` Boolean queries on `Fin 2`
have `vcDim = 2`, so `1 / 20 < max_{S ⊆ Fin 2, |S| ≤ 2, |S| even} PDisc(Q_S)`. -/
example :
    (1 / 20 : ℝ) <
      (evenSubsetsLe (X := Fin 2) (2 * 1)).sup' (evenSubsetsLe_nonempty _) fun S =>
        partialDiscrepancy
          ((queryMatrix (id : (Fin 2 → Bool) → Fin 2 → Bool)).submatrix id
            (Subtype.val : S → Fin 2)) := by
  have hlt := min_vcDim_sub_one_div_twenty_lt_sup'_partialDiscrepancy
    (id : (Fin 2 → Bool) → Fin 2 → Bool) two_le_vcDim_all_fin2 le_rfl
  have hmin : 1 ≤ min (vcDim (Set.range (id : (Fin 2 → Bool) → Fin 2 → Bool)) - 1) (2 * 1) := by
    have := two_le_vcDim_all_fin2
    omega
  have hminR : (1 : ℝ) ≤
      ((min (vcDim (Set.range (id : (Fin 2 → Bool) → Fin 2 → Bool)) - 1) (2 * 1) : ℕ) : ℝ) := by
    exact_mod_cast hmin
  linarith

/-- Non-vacuity witness: the constant `1 / 2` mechanism on `Fin 1 → Fin 2` is `(1, 1 / 10)`-DP and
answers all `4` counting queries within additive error `1 / 2 < 1` with probability `1 ≥ 9 / 10`. -/
example :
    let M : (Fin 1 → Fin 2) → PMF ((Fin 2 → Bool) → ℝ) := fun _ => PMF.pure (fun _ => (1 / 2 : ℝ))
    DifferentiallyPrivate HammingAdjacent M 1 (ENNReal.ofReal (1 / 10)) ∧
      ∀ x, ENNReal.ofReal (9 / 10) ≤
        (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec id x j| ≤ (1 / 2 : ℝ)} := by
  intro M
  refine ⟨(DifferentiallyPrivate.of_apply_le fun _ _ _ _ =>
      le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp zero_le_one))).mono
        le_rfl zero_le,
    fun x => ?_⟩
  have hmem : (fun _ : Fin 2 → Bool => (1 / 2 : ℝ)) ∈
      {a | ∀ j, |a j - countingQueryVec id x j| ≤ (1 / 2 : ℝ)} := fun j => by
    unfold countingQueryVec
    simp only [Fintype.card_fin, Nat.cast_one, div_one, id_eq]
    have hcard : (Finset.univ.filter fun i : Fin 1 => j (x i) = true).card ≤ 1 := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin 1)) (fun i => j (x i) = true)
    have hle1 : ((Finset.univ.filter fun i : Fin 1 => j (x i) = true).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard
    have hge0 : (0 : ℝ) ≤ ((Finset.univ.filter fun i : Fin 1 => j (x i) = true).card : ℝ) :=
      Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  rw [show M x = PMF.pure (fun _ => (1 / 2 : ℝ)) from rfl, PMF.toOuterMeasure_pure_apply,
    ite_eq_left hmem]
  exact ENNReal.ofReal_le_one.mpr (by norm_num)

/-- Concrete DP lower-bound witness (Theorems 5.8, 5.9, and Prop. 5.11(2)): any `(1, 1 / 10)`-DP
mechanism answering all `4` counting queries on `Fin 2` from `1` row with probability `≥ 9 / 10`
incurs additive error at least `1 / 40`. -/
example (M : (Fin 1 → Fin 2) → PMF ((Fin 2 → Bool) → ℝ))
    (hM : DifferentiallyPrivate HammingAdjacent M 1 (ENNReal.ofReal (1 / 10)))
    {α : ℝ} (hα0 : 0 ≤ α)
    (hacc : ∀ x, ENNReal.ofReal (9 / 10) ≤
      (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec id x j| ≤ α}) :
    (1 / 40 : ℝ) ≤ α := by
  have hbound := hM.vcDim_lower_bound_of_countingQueryVec ENNReal.ofReal_ne_top hα0
    (by
      rw [ENNReal.toReal_ofReal (by norm_num)]
      linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9])
    hacc
  have hmin : 1 ≤ min (vcDim (Set.range (id : (Fin 2 → Bool) → Fin 2 → Bool)) - 1)
      (2 * Fintype.card (Fin 1)) := by
    have := two_le_vcDim_all_fin2
    simp only [Fintype.card_fin]
    omega
  have hminR : (1 : ℝ) ≤
      ((min (vcDim (Set.range (id : (Fin 2 → Bool) → Fin 2 → Bool)) - 1)
        (2 * Fintype.card (Fin 1)) : ℕ) : ℝ) := by
    exact_mod_cast hmin
  simp only [Fintype.card_fin, Nat.cast_one, mul_one] at hbound hminR
  linarith

/-- Concrete Corollary 5.3 + Definition 5.1 witness: no `(1, 1 / 10)`-DP mechanism on `Fin 1 → Bool`
answers all normalized inner-product queries within error `1 / 40` with probability `≥ 9 / 10`. -/
example (M : (Fin 1 → Bool) → PMF ((Fin 1 → Bool) → ℝ))
    (hM : DifferentiallyPrivate HammingAdjacent M 1 (ENNReal.ofReal (1 / 10))) :
    ¬ ∀ x, ENNReal.ofReal (9 / 10) ≤
      (M x).toOuterMeasure {y | ∀ q, |y q - normInnerProd id x q| ≤ (1 / 40 : ℝ)} :=
  fun hacc =>
    hM.not_blatantlyNonPrivate_one_tenth (by simp)
      (blatantlyNonPrivate_of_all_normInnerProd_accuracy le_rfl hacc)

/-- Concrete `hereditaryPartialDiscrepancy` client check: `HerPDisc(I₂) ≥ 1`. -/
example : (1 : ℝ) ≤ hereditaryPartialDiscrepancy (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  one_le_partialDiscrepancy_one_fin2.trans (partialDiscrepancy_le_hereditaryPartialDiscrepancy _)

/-- Concrete spectral DP lower-bound witness on an infinite query index type `Q = ℕ`:
`singularValues_lower_bound_of_countingQueryVec` requires no `[Finite Q]`. -/
example (M : (Fin 1 → Fin 2) → PMF (ℕ → ℝ))
    (hM : DifferentiallyPrivate HammingAdjacent M 1 (ENNReal.ofReal (1 / 10)))
    {α : ℝ} (hα0 : 0 ≤ α)
    (hacc : ∀ x, ENNReal.ofReal (9 / 10) ≤
      (M x).toOuterMeasure {a | ∀ j : ℕ,
        |a j - countingQueryVec (fun (k : ℕ) (x : Fin 2) => decide (k = x.val)) x j| ≤ α}) :
    (1 / 20 : ℝ) * Real.sqrt ((2 : ℝ) / 2) *
        Cslib.ForMathlib.Matrix.singularValues
          ((queryMatrix (fun (k : ℕ) (x : Fin 2) => decide (k = x.val))).submatrix
            (Subtype.val : ↥({0, 1} : Finset ℕ) → ℕ)
            (Subtype.val : ↥(Finset.univ : Finset (Fin 2)) → Fin 2))
          ⟨Fintype.card ↥(Finset.univ : Finset (Fin 2)) - 1, by decide⟩ ≤ α := by
  have hbound := hM.singularValues_lower_bound_of_countingQueryVec ENNReal.ofReal_ne_top hα0
    (by
      rw [ENNReal.toReal_ofReal (by norm_num)]
      linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9])
    hacc (S := Finset.univ) Finset.univ_nonempty (by decide) (by decide)
      (T := ({0, 1} : Finset ℕ)) (Finset.insert_nonempty 0 {1})
  simpa using hbound

/-- Empty-input contract for `normInnerProd` and Corollary 5.3 on `Fin 0`: every normalized
inner-product query evaluates to `0`, and the zero-answer mechanism is trivially blatantly
non-private. -/
example :
    (∀ x q : Fin 0 → Bool, normInnerProd id x q = 0) ∧
      BlatantlyNonPrivate (fun _ : Fin 0 → Bool => PMF.pure (fun _ : Fin 0 → Bool => (0 : ℝ)))
        1 := by
  refine ⟨fun x q => normInnerProd_of_isEmpty id x q,
    blatantlyNonPrivate_of_all_normInnerProd_accuracy (α := 0) (by norm_num) fun x => ?_⟩
  rw [PMF.toOuterMeasure_pure_apply, ite_eq_left]
  intro q
  simp [normInnerProd_of_isEmpty]

/-- Degenerate Proposition 5.11(1) boundary witness: on the nonempty zero matrix
`0 : Matrix (Fin 2) (Fin 2) ℝ`, both `σ_min(0)` and `PDisc(0)` equal `0`, so the non-strict bound
holds while strict inequality fails (`0 < σ_min` is sharp). -/
example :
    Cslib.ForMathlib.Matrix.singularValues (0 : Matrix (Fin 2) (Fin 2) ℝ)
        ⟨Fintype.card (Fin 2) - 1, by decide⟩ = 0 ∧
      partialDiscrepancy (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      ¬ ((1 / 10 : ℝ) * Real.sqrt ((Fintype.card (Fin 2) : ℝ) / Fintype.card (Fin 2)) *
          Cslib.ForMathlib.Matrix.singularValues (0 : Matrix (Fin 2) (Fin 2) ℝ)
            ⟨Fintype.card (Fin 2) - 1, by decide⟩ <
        partialDiscrepancy (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hpd0 : partialDiscrepancy (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    apply le_antisymm
    · rw [partialDiscrepancy_le_iff]
      exact ⟨fun _ => SignType.pos, mem_partialColorings.mpr (by decide), le_rfl, fun _ => by simp⟩
    · exact partialDiscrepancy_nonneg _
  have hle := singularValues_mul_sqrt_le_partialDiscrepancy (0 : Matrix (Fin 2) (Fin 2) ℝ)
  have hσ0 : 0 ≤ Cslib.ForMathlib.Matrix.singularValues (0 : Matrix (Fin 2) (Fin 2) ℝ)
      ⟨Fintype.card (Fin 2) - 1, by decide⟩ :=
    Cslib.ForMathlib.Matrix.singularValues_nonneg _ _
  have hsqrt : Real.sqrt ((Fintype.card (Fin 2) : ℝ) / Fintype.card (Fin 2)) = 1 := by simp
  rw [hpd0, hsqrt] at hle
  have hσ_eq : Cslib.ForMathlib.Matrix.singularValues (0 : Matrix (Fin 2) (Fin 2) ℝ)
      ⟨Fintype.card (Fin 2) - 1, by decide⟩ = 0 := by linarith
  refine ⟨hσ_eq, hpd0, ?_⟩
  rw [hσ_eq, hpd0]
  norm_num

/-- Degenerate Proposition 5.11(2) boundary witness: constant queries on `Fin 2` have `vcDim = 1`
and `PDisc(Q_S) = 0` for every even `S ⊆ Fin 2`, so the non-strict bound holds (`0 ≤ 0`) while
strict inequality fails (`2 ≤ vcDim` is sharp). -/
example :
    let q : Bool → Fin 2 → Bool := fun b _ => b
    vcDim (Set.range q) = 1 ∧
      (evenSubsetsLe (X := Fin 2) (2 * 1)).sup' (evenSubsetsLe_nonempty _) (fun S =>
        partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → Fin 2))) = 0 ∧
      ¬ (((min (vcDim (Set.range q) - 1) (2 * 1) : ℕ) : ℝ) / 20 <
        (evenSubsetsLe (X := Fin 2) (2 * 1)).sup' (evenSubsetsLe_nonempty _) fun S =>
          partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → Fin 2))) := by
  intro q
  have hvc_le : vcDim (Set.range q) ≤ 1 := by
    refine csSup_le ⟨0, ∅, rfl, fun T hT => ⟨q false, ⟨false, rfl⟩, by
      simp [Set.subset_empty_iff.mp (by simpa using hT)]⟩⟩ ?_
    rintro k ⟨W, rfl, hW⟩
    refine Finset.card_le_one.mpr fun a ha b hb => by_contra fun hne => ?_
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hW {a} (Set.singleton_subset_iff.mpr ha)
    exact hne ((eval_eq_bool_of_inter_eq hc hb).mp ((eval_eq_bool_of_inter_eq hc ha).mpr rfl)).symm
  have hvc_ge : 1 ≤ vcDim (Set.range q) := by
    have hshat : SetShatters (Set.range q) (({(0 : Fin 2)} : Finset (Fin 2)) : Set (Fin 2)) :=
      fun T hT => by
        by_cases h0 : (0 : Fin 2) ∈ T
        · refine ⟨q true, ⟨true, rfl⟩, Set.ext fun x => ?_⟩
          simpa [q] using ⟨fun hx => hx ▸ h0, fun hx => by simpa using hT hx⟩
        · refine ⟨q false, ⟨false, rfl⟩, Set.ext fun x => ?_⟩
          simpa [q] using fun hx => h0 ((by simpa using hT hx : x = 0) ▸ hx)
    simpa using hshat.card_le_vcDim (hasFiniteVCDim_of_finite _)
  have hvc1 : vcDim (Set.range q) = 1 := le_antisymm hvc_le hvc_ge
  have hsup0 : (evenSubsetsLe (X := Fin 2) (2 * 1)).sup' (evenSubsetsLe_nonempty _) (fun S =>
      partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → Fin 2))) = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun S hS => ?_) ((partialDiscrepancy_nonneg _).trans
      (Finset.le_sup' (f := fun S : Finset (Fin 2) =>
        partialDiscrepancy ((queryMatrix q).submatrix id (Subtype.val : S → Fin 2)))
        (evenSubsetsLe_nonempty _).choose_spec))
    obtain ⟨hSle, k, hk⟩ := mem_evenSubsetsLe.mp hS
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have : IsEmpty S := Finset.isEmpty_coe_sort.mpr (Finset.card_eq_zero.mp hk)
      rw [partialDiscrepancy_of_isEmpty_right]
    · have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by
        simp only [Fintype.card_fin]
        omega)
      subst hSu
      have : Nonempty ↥(Finset.univ : Finset (Fin 2)) := ⟨⟨0, Finset.mem_univ _⟩⟩
      rw [partialDiscrepancy_le_iff]
      refine ⟨fun s => if s.val = 0 then SignType.pos else SignType.neg,
        mem_partialColorings.mpr ?_, le_rfl, fun b => ?_⟩
      · have hflt : (Finset.univ.filter fun s : ↥(Finset.univ : Finset (Fin 2)) =>
            (if s.val = 0 then SignType.pos else SignType.neg) ≠ 0) = Finset.univ :=
          Finset.filter_true_of_mem fun s _ => by split_ifs <;> decide
        rw [hflt]
        simp
      · simp only [Matrix.submatrix_apply, id_eq]
        rw [Finset.sum_coe_sort (s := (Finset.univ : Finset (Fin 2)))
          (f := fun x : Fin 2 => queryMatrix q b x *
            ((if x = 0 then SignType.pos else SignType.neg : SignType) : ℝ))]
        cases b <;> simp [q, queryMatrix, Fin.sum_univ_two]
  refine ⟨hvc1, hsup0, ?_⟩
  rw [hvc1, hsup0]
  norm_num

end CslibFrontierTests.Privacy.DiscrepancyLowerBound
