/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.PianoFailure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests: probabilistic failure-rate bounds for ideal-random-set Piano PIR

Concrete positive and boundary instances exercising
`CslibFrontier.Crypto.Protocols.PIR.Preprocessing.PianoFailure`:

* Marginal primary-table uniformity (`eval_primarySets_runOnlineSteps_uniform`) and deterministic
  chunk-capped union bounds (`toOuterMeasure_not_canAnswerSeq_le`,
  `toOuterMeasure_runQueries_ne_le`) on `Fin 2 × Fin 2` with `M₁ = 4`, `M₂ = 2`, giving failure
  probability at most `3 / 16 < 1`.
* Exact single-step miss probability (`toOuterMeasure_noHint_uniform_toReal`, `1 / 16`) and
  exponential bound (`toOuterMeasure_noHint_uniform_toReal_le_exp`).
* Joint `(M₁, M₂)` i.i.d. uniform query bounds (`toOuterMeasure_runQueries_replicate_ne_le`,
  `toOuterMeasure_runQueries_replicate_ne_le_exp`) on `Fin 2 × Fin 2` with `Q = 2`, `M₁ = 8`,
  `M₂ = 4` (direct Chernoff union bound) and `M₂ = 7`, `κ = 2` (exponential instantiation),
  discharging all hypotheses and showing explicit failure probability `< 1`.
* Boundary / negative witnesses:
  - `M₁ = 0` yields single-step miss probability `1`;
  - `M₂ = 0` on the nonempty query sequence `[(0, 0)]` fails `HintTable.CanAnswerSeq` with
    probability `1`;
  - `Q = 0` succeeds with failure probability `< 1` at `M₂ = 0` (direct bound) and
    `≤ Real.exp (-1)` at `M₂ = 1`, `κ = 1` (exponential instantiation).
-/

namespace CslibFrontierTests.Crypto.PIRPianoFailure

open Cslib Cslib.Crypto.Protocols.PIR.Preprocessing Cslib.Crypto.Protocols.PIR.Preprocessing.Piano
open Probability

/-- Concrete 4-bit database on `Fin 2 × Fin 2`. -/
def exampleDB : Fin 2 × Fin 2 → Bool := fun p => decide (p.1 = p.2)

/-- Chunk-capped 3-query sequence hitting chunk `0` twice and chunk `1` once. -/
def cappedQueries : List (Fin 2 × Fin 2) := [(0, 0), (1, 1), (0, 1)]

/-- Marginal primary-table uniformity holds after executing `cappedQueries` with `M₂ = 2`. -/
example :
    ProbComp.eval (do
      let t ← (pianoIdealScheme 4 2 (Fin 2) (Fin 2)).preprocess exampleDB
      pure (t.runOnlineSteps exampleDB cappedQueries).1.primarySets) =
      PMF.uniformOfFintype (Fin 4 → Fin 2 → Fin 2) :=
  eval_primarySets_runOnlineSteps_uniform (M₁ := 4) (M₂ := 2) exampleDB cappedQueries (by
    intro j
    fin_cases j <;> decide)

/-- Deterministic chunk-capped `CanAnswerSeq` failure probability is at most `3 / 16 < 1`. -/
example :
    ((ProbComp.eval ((pianoIdealScheme 4 2 (Fin 2) (Fin 2)).preprocess exampleDB)).toOuterMeasure
      {t | ¬ t.CanAnswerSeq exampleDB cappedQueries}).toReal < 1 := by
  have h := toOuterMeasure_not_canAnswerSeq_le (M₁ := 4) (M₂ := 2) exampleDB cappedQueries (by
    intro j
    fin_cases j <;> decide)
  rw [Fintype.card_fin] at h
  simp only [cappedQueries, List.length_cons, List.length_nil] at h ⊢
  norm_num at h
  linarith

/-- Deterministic chunk-capped `runQueries` failure probability is at most `3 / 16 < 1`. -/
example :
    ((ProbComp.eval ((pianoIdealScheme 4 2 (Fin 2) (Fin 2)).runQueries exampleDB
      cappedQueries)).toOuterMeasure {βs | βs ≠ cappedQueries.map exampleDB}).toReal ≤ 3 / 16 := by
  have h := toOuterMeasure_runQueries_ne_le (M₁ := 4) (M₂ := 2) exampleDB cappedQueries (by
    intro j
    fin_cases j <;> decide)
  rw [Fintype.card_fin] at h
  simp only [cappedQueries, List.length_cons, List.length_nil] at h ⊢
  norm_num at h
  exact h

/-- Single-step miss probability on `Fin 2 × Fin 2` with `M₁ = 4` is `1 / 16 ≤ Real.exp (-2)`. -/
example :
    ((PMF.uniformOfFintype (Fin 4 → Fin 2 → Fin 2)).toOuterMeasure
      {T | ¬ ∃ i : Fin 4, T i 0 = 0}).toReal = 1 / 16 :=
  (toOuterMeasure_noHint_uniform_toReal (Chunk := Fin 2) (Offset := Fin 2) 4 (0, 0)).trans
    (by simp only [Fintype.card_fin]; norm_num)

example :
    ((PMF.uniformOfFintype (Fin 4 → Fin 2 → Fin 2)).toOuterMeasure
      {T | ¬ ∃ i : Fin 4, T i 0 = 0}).toReal ≤ Real.exp (-2) :=
  (toOuterMeasure_noHint_uniform_toReal_le_exp (Chunk := Fin 2) (Offset := Fin 2) 4
    (0, 0)).trans (by simp only [Fintype.card_fin]; norm_num)

/-- Positive non-vacuity instance on `Fin 2 × Fin 2` for
`toOuterMeasure_runQueries_replicate_ne_le`: for `Q = 2`, `M₁ = 8`, `M₂ = 4`, all hypotheses hold
and the joint failure bound is strictly `< 1`. -/
example :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate 2 (ProbComp.uniform (Fin 2 × Fin 2))
      let βs ← (pianoIdealScheme 8 4 (Fin 2) (Fin 2)).runQueries exampleDB xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map exampleDB}).toReal < 1 := by
  have h := toOuterMeasure_runQueries_replicate_ne_le (Chunk := Fin 2) (Offset := Fin 2)
    exampleDB 2 8 4 (by simp only [Fintype.card_fin]; norm_num)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  have hpow : (2 : ℝ) * (((2 : ℝ) - 1) / 2) ^ 8 = 1 / 128 := by norm_num
  have hexp :
      Real.exp (-(((4 : ℝ) + 1 - 2 / 2) ^ 2 / ((4 : ℝ) + 1 + 2 / 2))) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by norm_num)
  have he_gt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_lt : Real.exp (-2 : ℝ) < 1 / 4 := by
    have hsq : (4 : ℝ) < Real.exp 2 := by
      calc (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [show (-2 : ℝ) = -(2 : ℝ) from rfl, Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
    linarith
  linarith

/-- Positive non-vacuity instance for `toOuterMeasure_runQueries_replicate_ne_le_exp`:
for `Q = 2`, `M₁ = 8`, `M₂ = 7`, `κ = 2`, all threshold hypotheses hold and the failure probability
is at most `Real.exp (-2) < 1`. -/
example :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate 2 (ProbComp.uniform (Fin 2 × Fin 2))
      let βs ← (pianoIdealScheme 8 7 (Fin 2) (Fin 2)).runQueries exampleDB xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map exampleDB}).toReal < 1 := by
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog : Real.log (2 + 2 : ℝ) ≤ 2 := by
    have hlt : (2 + 2 : ℝ) ≤ Real.exp 2 := by
      calc (2 + 2 : ℝ) ≤ 2.7 * 2.7 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    calc Real.log (2 + 2 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) hlt
      _ = 2 := Real.log_exp 2
  have hsqrt : Real.sqrt (2 * (2 + Real.log (2 + 2))) ≤ 3 := by
    have harg : 2 * (2 + Real.log (2 + 2)) ≤ 9 := by linarith
    calc Real.sqrt (2 * (2 + Real.log (2 + 2))) ≤ Real.sqrt 9 := Real.sqrt_le_sqrt harg
      _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := toOuterMeasure_runQueries_replicate_ne_le_exp (Chunk := Fin 2) (Offset := Fin 2)
    exampleDB (Q := 2) (M₁ := 8) (M₂ := 7) (κ := 2) (by norm_num)
    (by simp only [Fintype.card_fin]; push_cast; linarith)
    (by
      simp only [Fintype.card_fin]
      push_cast
      simp only [div_self (by norm_num : (2 : ℝ) ≠ 0), mul_one]
      linarith)
  have hexp1 : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-! ### Boundary and negative witnesses -/

/-- Boundary witness: `M₁ = 0` yields single-step primary-hint miss probability `1`. -/
example :
    ((PMF.uniformOfFintype (Fin 0 → Fin 2 → Fin 2)).toOuterMeasure
      {T | ¬ ∃ i : Fin 0, T i 0 = 0}).toReal = 1 :=
  (toOuterMeasure_noHint_uniform_toReal (Chunk := Fin 2) (Offset := Fin 2) 0 (0, 0)).trans
    (by simp)

/-- Negative boundary witness: when `M₂ = 0`, any nonempty query sequence fails `CanAnswerSeq`
with probability `1`. -/
example :
    ((ProbComp.eval ((pianoIdealScheme 2 0 (Fin 2) (Fin 2)).preprocess exampleDB)).toOuterMeasure
      {t | ¬ t.CanAnswerSeq exampleDB [(0, 0)]}).toReal = 1 := by
  have huniv : {t : HintTable 2 0 (Fin 2) (Fin 2) | ¬ t.CanAnswerSeq exampleDB [(0, 0)]} =
      Set.univ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, HintTable.CanAnswerSeq,
      HintTable.CanAnswer, not_and]
    intro _
    omega
  rw [huniv]
  have hcompl := Probability.PMF.toOuterMeasure_add_compl_ennreal
    (ProbComp.eval ((pianoIdealScheme 2 0 (Fin 2) (Fin 2)).preprocess exampleDB)) Set.univ
  have h1 : (ProbComp.eval ((pianoIdealScheme 2 0 (Fin 2) (Fin 2)).preprocess
      exampleDB)).toOuterMeasure Set.univ = 1 := by
    simpa only [Set.compl_univ, MeasureTheory.measure_empty, add_zero] using hcompl
  rw [h1, ENNReal.toReal_one]

/-- Boundary witness: `Q = 0` queries satisfies the direct bound `< 1` even at `M₂ = 0`. -/
example :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate 0 (ProbComp.uniform (Fin 2 × Fin 2))
      let βs ← (pianoIdealScheme 4 0 (Fin 2) (Fin 2)).runQueries exampleDB xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map exampleDB}).toReal < 1 := by
  have h := toOuterMeasure_runQueries_replicate_ne_le (Chunk := Fin 2) (Offset := Fin 2)
    exampleDB 0 4 0 (by simp only [Fintype.card_fin]; norm_num)
  simp only [Fintype.card_fin, Nat.cast_zero, zero_mul, zero_add, zero_div, sub_zero, add_zero,
    one_pow, div_one, Nat.cast_ofNat] at h
  have hexp1 : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [show (-1 : ℝ) = -(1 : ℝ) from rfl, Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  linarith

/-- Boundary witness: `Q = 0` queries satisfies the exponential bound `≤ Real.exp (-1)` at
`M₂ = 1`, `κ = 1`. -/
example :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate 0 (ProbComp.uniform (Fin 2 × Fin 2))
      let βs ← (pianoIdealScheme 4 1 (Fin 2) (Fin 2)).runQueries exampleDB xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map exampleDB}).toReal ≤ Real.exp (-1) :=
  toOuterMeasure_runQueries_replicate_ne_le_exp (Chunk := Fin 2) (Offset := Fin 2)
    exampleDB (Q := 0) (M₁ := 4) (M₂ := 1) (κ := 1) (by norm_num)
    (by
      have hlog : Real.log (0 + 2 : ℝ) ≤ 1 := by
        have hlt : (0 + 2 : ℝ) ≤ Real.exp 1 := by
          linarith [Real.exp_one_gt_d9]
        calc Real.log (0 + 2 : ℝ) ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) hlt
          _ = 1 := Real.log_exp 1
      simp only [Fintype.card_fin]
      push_cast
      linarith)
    (by
      have hlog : Real.log (0 + 2 : ℝ) ≤ 1 := by
        have hlt : (0 + 2 : ℝ) ≤ Real.exp 1 := by
          linarith [Real.exp_one_gt_d9]
        calc Real.log (0 + 2 : ℝ) ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) hlt
          _ = 1 := Real.log_exp 1
      simp only [Fintype.card_fin]
      push_cast
      rw [zero_div, mul_zero, zero_mul, Real.sqrt_zero]
      linarith)

end CslibFrontierTests.Crypto.PIRPianoFailure
