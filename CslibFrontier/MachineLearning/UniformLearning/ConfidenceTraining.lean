/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.ValidationCircuit
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Training one block of the confidence amplifier

The block size depends on accuracy alone. Validation reduces the expected
uniform error below the target, leaving slack for concentration across blocks.

## Main results

* `computableInPolyTime_trainBlock` includes scoring and selection.
* `selected_mean_le` controls the expected error of its output.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.6, pp. 89–90.
-/

public section

namespace Cslib.MachineLearning.UniformLearning.Validation

open Turing.MultiTapeTM BitString Cslib.Probability QueryLearner Circuits PACLearning

/-- One training run. -/
structure Trial where
  /-- Private random bits. -/
  tape : List Bool
  /-- Labeled training examples. -/
  samples : List (List Bool × Bool)

/-- Framed random tape followed by the labeled training batch. -/
enc_structure encTrial : Trial where
  tape : encBits, samples : encRows

/-- A framed parameter word followed by one trial. -/
abbrev encTrialInput := encProd encBits encTrial

/-- A base machine operating on parameters, coins, and pre-supplied examples. -/
abbrev Trainer := List Bool × Trial → List Bool

/-- One group of training runs and their independent holdout. -/
structure Block where
  /-- Labeled examples for local validation. -/
  validation : List (List Bool × Bool)
  /-- Random tapes and training batches. -/
  trials : List Trial

/-- Framed validation table and training runs. -/
enc_structure encBlock : Block where
  validation : encRows, trials : (encList encTrial)

/-- Run every trial and return the code with best holdout score. -/
@[expose] def trainBlock (train : Trainer) (p : List Bool × Block) : List Bool :=
  winner runCode ⟨p.2.validation, p.2.trials.map fun a => train (p.1, a)⟩

open ComputableInPolyTime in
/-- Selection is inside the timed machine. -/
theorem computableInPolyTime_trainBlock {train : Trainer}
    (ht : ComputableInPolyTime train encTrialInput encBits) :
    ComputableInPolyTime (trainBlock train) (encProd encBits encBlock) encBits := by
  have hm := mapWith ht (fst encBits encBlock) (encBlock_trials_polyTime
    (snd encBits encBlock))
  exact (computableInPolyTime_winner computableInPolyTime_runCode).comp
    (encDescription_mk_polyTime (encBlock_validation_polyTime (snd encBits encBlock)) hm)

variable {n r m k t : ℕ}

/-- Independent random bits and independent uniform points in one trial. -/
abbrev Seed (n r m : ℕ) := BitString r × (Fin m → BitString n)

/-- Supply the example labels at the sampled points. -/
@[expose] def trial (f : BooleanFunction n) (s : Seed n r m) : Trial :=
  ⟨List.ofFn s.1, rows f s.2⟩

/-- Independent coins and examples for a block. -/
abbrev Draw (n r m k t : ℕ) := (Fin k → Seed n r m) × (Fin t → BitString n)

/-- Supply the labels for training and validation. -/
@[expose] def block (f : BooleanFunction n) (s : Draw n r m k t) : Block :=
  ⟨rows f s.2, List.ofFn fun j => trial f (s.1 j)⟩

/-- The block counts suffice for error `3ε/4` with failure at most `ε/8`. -/
theorem plan_sufficient {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) (δ : ℝ) :
    let p := plan (precision ε δ)
    0 < p.runs ∧ Real.log (2 / (ε / 8)) ≤ 9 / 10 * p.runs ∧
      Real.log (4 * p.runs / (ε / 8)) ≤ 2 * p.tests * (ε / 8) ^ 2 := by
  let a := (precision ε δ).1
  have ha : 8 ≤ (a : ℝ) * ε := by
    rw [← div_le_iff₀ hε, show 8 / ε = 1 / (ε / 8) by ring]
    exact Nat.le_ceil _
  have h8 : 8 ≤ (a : ℝ) := by nlinarith
  have hp : 0 < (a : ℝ) := by linarith
  have h1 := Real.log_le_log (by positivity : 0 < 2 / (ε / 8))
    (show 2 / (ε / 8) ≤ 2 * (a : ℝ) from (div_le_iff₀ (by positivity)).2 (by nlinarith))
  have h2 := Real.log_le_log (by positivity : 0 < 4 * (2 * (a : ℝ)) / (ε / 8))
    (show 4 * (2 * (a : ℝ)) / (ε / 8) ≤ 8 * a ^ 2 from
      (div_le_iff₀ (by positivity)).2 (by nlinarith [mul_le_mul_of_nonneg_left ha hp.le]))
  rw [Real.log_mul (by norm_num) hp.ne'] at h1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
  have hl := Real.log_le_sub_one_of_pos hp
  have hs : (8 : ℝ) ^ 2 ≤ (a * ε) ^ 2 := by gcongr
  change 0 < 2 * a ∧ Real.log (2 / (ε / 8)) ≤ 9 / 10 * ((2 * a : ℕ) : ℝ) ∧
    Real.log (4 * ((2 * a : ℕ) : ℝ) / (ε / 8)) ≤
      2 * ((8 * a * a * a : ℕ) : ℝ) * (ε / 8) ^ 2
  push_cast at h2 ⊢
  exact ⟨Nat.mul_pos (by decide) (Nat.cast_pos.mp hp),
    by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)],
    by nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8),
      mul_le_mul_of_nonneg_left hs hp.le]⟩

variable (train : Trainer) (w : List Bool)

private def base : QueryLearner (Fin n) (Seed n r m) := fun s =>
  DecisionTree.queryAll (fun f y => runCode (train (w, trial f s), List.ofFn y))
    (List.ofFn s.2) fun _ => false

private theorem eval_base (s : Seed n r m) (f : BooleanFunction n) :
    (base train w s).eval f =
      fun y => runCode (train (w, trial f s), List.ofFn y) := by
  apply DecisionTree.eval_queryAll_of_congr
  intro g g' h
  have : trial g s = trial g' s := by
    simp only [trial, rows, h _ (List.mem_ofFn.mpr ⟨_, rfl⟩)]
  rw [this]

variable {f : BooleanFunction n} {C : Seed n r m → Circuit Boolean.signature n 1}

/-- The subcircuit selected within one block. -/
@[expose] def selected [NeZero k] (f : BooleanFunction n)
    (C : Seed n r m → Circuit Boolean.signature n 1) (s : Draw n r m k t) :=
  C (s.1 (selectBest f (fun j y => (C (s.1 j)).eval Boolean.interpretation y 0) s.2))

/-- On every draw the machine writes precisely the selected gate list and output wire. -/
theorem trainBlock_eq [NeZero k] (hc : ∀ s, train (w, trial f s) = Boolean.evalPrefix (C s))
    (s : Draw n r m k t) :
    trainBlock train (w, block f s) = Boolean.evalPrefix (selected f C s) := by
  simp only [trainBlock, block, List.map_ofFn, Function.comp_def, hc, winner_eq_selectBest,
    runCode_evalPrefix, selected]

private theorem mean_le {Ω : Type} [Fintype Ω] (μ : PMF Ω) (e : Ω → ℝ)
    (he : ∀ a, e a ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hb : (μ.toOuterMeasure {a | 3 * ε / 4 < e a}).toReal ≤ ε / 8) :
    ∑ a, (μ a).toReal * e a ≤ 7 * ε / 8 := by
  classical
  have h : ∑ a, (μ a).toReal = 1 := by
    have hs := μ.tsum_coe
    rw [tsum_fintype] at hs
    rw [← ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a), hs, ENNReal.toReal_one]
  rw [PMF.toOuterMeasure_apply_toReal] at hb
  have hsum : ∑ a, (μ a).toReal * e a ≤
      ∑ a, ((μ a).toReal * (3 * ε / 4) +
        if a ∈ {a | 3 * ε / 4 < e a} then (μ a).toReal else 0) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hp := ENNReal.toReal_nonneg (a := μ a)
    simp only [Set.mem_ofPred_eq]
    split
    · nlinarith [he a]
    · next hh => exact (mul_le_mul_of_nonneg_left (le_of_not_gt hh) hp).trans (by simp)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, h] at hsum
  linarith

/-- Independent local validation gives a uniform error strictly below ε in expectation. -/
theorem selected_mean_le {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) (δ : ℝ)
    (hc : ∀ s, train (w, trial f s) = Boolean.evalPrefix (C s))
    (ha : ((PMF.uniformOfFintype (Seed n r m)).toOuterMeasure
      {s | ε / 2 < uniformError f fun y =>
        (C s).eval Boolean.interpretation y 0}).toReal ≤ 1 / 10) :
    let p := plan (precision ε δ)
    letI : NeZero p.runs := ⟨(plan_sufficient hε he δ).1.ne'⟩
    let μ := PMF.uniformOfFintype (Draw n r m p.runs p.tests)
    ∑ s, (μ s).toReal * uniformError f
      (fun y => (selected f C s).eval Boolean.interpretation y 0) ≤ 7 * ε / 8 := by
  intro p μ
  let : NeZero p.runs := ⟨(plan_sufficient hε he δ).1.ne'⟩
  obtain ⟨_, hk, ht⟩ := plan_sufficient hε he δ
  have hb : (base train w).Learns (PMF.uniformOfFintype (Seed n r m))
      {f} (ε / 2) (1 - 9 / 10) := by
    rw [QueryLearner.learns_iff]
    rintro g (rfl : g = f)
    simp_rw [eval_base, hc, runCode_evalPrefix]
    exact ha.trans (by norm_num)
  have hh := learns_bestOf_of_success (k := p.runs) (t := p.tests) hb
    (by positivity) (by positivity : 0 < ε / 8) hk ht
  rw [show ε / 2 + 2 * (ε / 8) = 3 * ε / 4 by ring, QueryLearner.learns_iff] at hh
  refine mean_le μ _ (fun _ => uniformError_le_one _ _) hε ?_
  have h := hh f rfl
  rw [bestOfSeed_uniform] at h
  have hval (s : Draw n r m p.runs p.tests) :
      (bestOf (base train w) p.runs p.tests s).eval f =
        fun y => (selected f C s).eval Boolean.interpretation y 0 := by
    obtain ⟨ω, x⟩ := s
    simp only [eval_bestOf, eval_base, hc, runCode_evalPrefix, selected]
  simpa only [hval] using h

end Cslib.MachineLearning.UniformLearning.Validation
