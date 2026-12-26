/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.ConfidenceTraining
public import CslibFrontier.MachineLearning.UniformLearning.ConfidencePartition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Confidence amplification for a learner from examples

Stream independent blocks through the trainer and validation selector.
The result is a circuit with one selected subcircuit per prefix and a
minterm instruction per extra example. Its layout depends only on dimensions.
Only the number of blocks and minterms grows with logarithmic confidence.

## Main results

* `computableInO_boost` and `boostTime_le` certify the cost including selection.
* `boost_eq` identifies the emitted circuit instructions on every draw.
* `boost_failure_le` bounds the failure probability of the resulting circuit.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.6, pp. 89–90.
-/

public section

namespace Cslib.MachineLearning.UniformLearning.Validation

open Turing.MultiTapeTM BitString Cslib.Probability QueryLearner Circuits PACLearning

/-- Input to the amplifier. -/
structure Input where
  /-- Examples for the small-domain minterms. -/
  points : List (List Bool × Bool)
  /-- Parameters of the base learner. -/
  params : List Bool
  /-- Independent training and validation blocks. -/
  blocks : List Block

/-- Framed examples and parameter word followed by the training blocks. -/
enc_structure encInput : Input where
  points : encRows, params : encBits, blocks : (encList encBlock)

/-- Instructions for the fixed layout `amplifier`. -/
structure Program where
  /-- Labeled minterms, one bit per literal and one enabling bit. -/
  terms : List (List Bool × Bool)
  /-- Selected subcircuit codes in prefix order. -/
  circuits : List (List Bool)

/-- Minterms followed by framed subcircuit codes. -/
enc_structure encProgram : Program where
  terms : encRows, circuits : (encList encBits)

/-- Write the minterm instructions and a selected circuit per block. -/
@[expose] def boost (train : Trainer) (p : Input) : Program :=
  ⟨p.points, p.blocks.map fun a => trainBlock train (p.params, a)⟩

/-- The streaming clock with degree depending only on the base machine. -/
@[expose] def boostTime (d : ℕ) (p : Input) : ℕ :=
  let w := p.params
  let ts := p.blocks
  3 * (encInput p).length + (ts.length + 1) *
    (w.length + listMax (fun a => (encBlock a).length) ts + 1) ^ d

open ComputableInOWithOutput in
/-- The time for generating the description includes writing its entire encoding. -/
theorem computableInO_boost {train : Trainer}
    (ht : ComputableInPolyTime train encTrialInput encBits) :
    ∃ d, ComputableInOWithOutput (boost train) encInput encProgram
      (boostTime d) (boostTime d) := by
  obtain ⟨d, h⟩ := computableInO_streamMapWith (trainBlock train)
    (computableInPolyTime_trainBlock ht)
  let e := encProd encBits (encList encBlock)
  have hc := (fst encRows e).prod (h.comp (snd encRows e))
  have hi := hc.of_encIn_eq (encD := encInput)
    (fun p => (p.points, p.params, p.blocks)) (fun _ => rfl)
  refine ⟨d, (hi.of_enc_eq (g := boost train) (encC := encProgram)
    (fun _ => rfl)).mono 1 ?_ ?_⟩ <;> rintro ⟨xs, w, ts⟩ <;>
    have hl := length_le_encProd_right encRows e (xs, w, ts) <;>
    simp only [Function.comp_apply, boostTime, encInput_apply, encInputFields,
      encBits_apply, e, one_mul] at * <;>
    rw [← add_assoc, ← add_assoc] <;> apply Nat.le_succ_of_le <;>
    apply Nat.add_le_add_right <;> omega

variable {n r m k t d u b : ℕ}

/-- All the independent draws supplied to the amplifier. -/
abbrev Samples (n r m k t b u : ℕ) := (Fin b → Draw n r m k t) × (Fin u → BitString n)

/-- Label each example with the target function. -/
@[expose] def input (f : BooleanFunction n) (w : List Bool)
    (s : Samples n r m k t b u) : Input :=
  ⟨rows f s.2, w, List.ofFn fun j => block f (s.1 j)⟩

private theorem rows_length (f : BooleanFunction n) (x : Fin m → BitString n) :
    (encRows (rows f x)).length = m * (2 * (2 * n + 2) + 1) := by
  have he := row_length f x
  rw [encRows, length_encList_of_forall _ _ he, rows, List.length_ofFn]

/-- Encoded size of one training trial. -/
@[expose] def trialSize (n r m : ℕ) := 2 * r + 1 + m * (2 * (2 * n + 2) + 1)

private theorem trial_length (f : BooleanFunction n) (s : Seed n r m) :
    (encTrial (trial f s)).length = trialSize n r m := by
  change (encProd encBits encRows (List.ofFn s.1, rows f s.2)).length = _
  enc_len [rows_length, List.length_ofFn, trialSize]

/-- Encoded size of one complete block. -/
@[expose] def blockSize (n r m k t : ℕ) :=
  2 * (t * (2 * (2 * n + 2) + 1)) + 1 + k * (2 * trialSize n r m + 1)

private theorem block_length (f : BooleanFunction n) (s : Draw n r m k t) :
    (encBlock (block f s)).length = blockSize n r m k t := by
  let ts := List.ofFn fun j => trial f (s.1 j)
  have he (a) (ha : a ∈ ts) : (encTrial a).length = trialSize n r m := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact trial_length _ _
  have ht : ts.length = k := List.length_ofFn
  change (encBlock ⟨rows f s.2, ts⟩).length = _
  enc_len [encBlock_apply, encBlockFields, rows_length, length_encList_of_forall _ _ he, ht,
    blockSize]

/-- The clock grows linearly in blocks and extra points. For a T-step trainer
the parameters, tape and training sample count can be padded to T. -/
theorem boostTime_le (d : ℕ) (f : BooleanFunction n) (w : List Bool)
    (s : Samples n r m k t b u) :
    boostTime d (input f w s) ≤ 3 * (2 * (u * (2 * (2 * n + 2) + 1)) + 1 +
      (2 * w.length + 1 + b * (2 * blockSize n r m k t + 1))) +
        (b + 1) * (w.length + blockSize n r m k t + 1) ^ d := by
  let ts := List.ofFn fun j => block f (s.1 j)
  have he (a) (ha : a ∈ ts) : (encBlock a).length = blockSize n r m k t := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact block_length _ _
  have hl := length_encList_of_forall _ _ he
  have ht : ts.length = b := List.length_ofFn
  have hp : (encInput (input f w s)).length = 2 * (u * (2 * (2 * n + 2) + 1)) + 1 +
      (2 * w.length + 1 + b * (2 * blockSize n r m k t + 1)) := by
    change (encInput ⟨rows f s.2, w, ts⟩).length = _
    enc_len [encInput_apply, encInputFields, rows_length, hl, ht]
  change 3 * (encInput (input f w s)).length + (ts.length + 1) *
      (w.length + listMax (fun a => (encBlock a).length) ts + 1) ^ d ≤ _
  rw [hp, ht]
  gcongr
  exact listMax_le fun a ha => (he a ha).le

/-- Concrete instructions for `amplifier C xs`, with fixed widths and arities. -/
@[expose] def program (C : Fin (2 ^ d) → Circuit Boolean.signature n 1)
    (xs : Fin u → BitString n × Bool) : Program :=
  ⟨List.ofFn fun i => (List.ofFn (xs i).1, (xs i).2),
    List.ofFn fun i => Boolean.evalPrefix (C i)⟩

private theorem prefix_size (C : Circuit Boolean.signature n 1) :
    C.size ≤ (Boolean.evalPrefix C).length := by
  have h := length_le_length_encList Boolean.encGate C.code.1
  rw [Circuit.length_code_fst] at h
  rw [Boolean.evalPrefix, length_delimit, Boolean.gatesOutputWord, length_encProd]
  dsimp only
  omega

/-- The gate count is linear in the number of bits actually emitted by the machine. -/
theorem size_program_le (C : Fin (2 ^ d) → Circuit Boolean.signature n 1)
    (xs : Fin u → BitString n × Bool) :
    (amplifier C xs).size ≤ 482 * ((encProgram (program C xs)).length + 1) := by
  let cs := List.ofFn fun i => Boolean.evalPrefix (C i)
  let ts := (program C xs).terms
  have ht := length_le_length_encList (encProd encBits encBool) ts
  have hc := length_le_length_encList encBits cs
  rw [show ts.length = u from List.length_ofFn] at ht
  rw [show cs.length = 2 ^ d from List.length_ofFn] at hc
  have hs : ∑ i, (C i).size ≤ (encList encBits cs).length := by
    apply le_trans _ (sum_length_le_length_encList encBits cs)
    unfold cs
    rw [List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_le_sum fun i _ => prefix_size _
  change _ ≤ 482 * ((encProd (encList (encProd encBits encBool)) (encList encBits)
    (ts, cs)).length + 1)
  rw [length_encProd]
  dsimp only
  have := size_amplifier_le C xs
  omega

private theorem plan_tail {ε δ : ℝ} (hε : 0 < ε) :
    let p := plan (precision ε δ)
    Real.log (2 / δ) ≤ 2 * (p.blocks : ℝ) * (ε / 8) ^ 2 ∧
    Real.log (2 / δ) + p.blocks ≤ 2 * p.points * ε ^ 2 := by
  intro p
  have hm : p.holdout ≤ p.blocks := (Nat.lt_size_self p.holdout).le
  have hl := (le_holdout hε δ).trans (Nat.cast_le.mpr hm)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hl
  have hk : 0 ≤ (p.blocks : ℝ) := by positivity
  let a := (precision ε δ).1
  have ha : 8 ≤ (a : ℝ) * ε := by
    rw [← div_le_iff₀ hε, show 8 / ε = 1 / (ε / 8) by ring]
    exact Nat.le_ceil _
  have hs : 1 ≤ ((a : ℝ) * ε) ^ 2 := by nlinarith
  have h1 : Real.log (2 / δ) ≤ p.blocks := by
    have hpos := Nat.cast_pos.mp (pos_of_mul_pos_left (by linarith : 0 < (a : ℝ) * ε) hε.le)
    have hb : Real.log (2 / δ) ≤ ((precision ε δ).2 : ℝ) := by
      simp only [precision, estimationPrecision, List.length_replicate]
      exact Nat.le_ceil _
    exact hb.trans (Nat.cast_le.mpr ((Nat.le_mul_of_pos_right _
      (by positivity : 0 < 2 * a * a)).trans hm))
  rw [show p.points = p.blocks * a * a from rfl]
  push_cast
  constructor
  · nlinarith [mul_nonneg hk (sq_nonneg ε)]
  · nlinarith [mul_le_mul_of_nonneg_left hs hk]

variable (train : Trainer) (w : List Bool) (f : BooleanFunction n)
  (C : Seed n r m → Circuit Boolean.signature n 1)

/-- On every draw, the clocked learner emits exactly the instructions of the
stated circuit. No validation or selection remains to be performed. -/
theorem boost_eq [NeZero k] (hc : ∀ s, train (w, trial f s) = Boolean.evalPrefix (C s))
    (s : Samples n r m k t (2 ^ d) u) :
    boost train (input f w s) =
      program (selected f C ∘ s.1) (fun i => (s.2 i, f (s.2 i))) := by
  simp only [boost, input, program, List.map_ofFn, Function.comp_def, trainBlock_eq train w hc,
    rows]

/-- **Exercise 3.40(b)** [O'Donnell, pp. 89–90][ODonnell2014]. From success
at error ε/2 with probability 9/10, the generated circuit has error at most ε
except with probability at most δ. -/
theorem boost_failure_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hc : ∀ s, train (w, trial f s) = Boolean.evalPrefix (C s))
    (ha : ((PMF.uniformOfFintype (Seed n r m)).toOuterMeasure
      {s | ε / 2 < uniformError f fun y =>
        (C s).eval Boolean.interpretation y 0}).toReal ≤ 1 / 10) :
    let p := plan (precision ε δ)
    let S := Samples n r m p.runs p.tests (2 ^ p.holdout.size) p.points
    ((PMF.uniformOfFintype S).toOuterMeasure
      {s | ¬ ∃ (D : Fin (2 ^ p.holdout.size) → Circuit Boolean.signature n 1)
          (xs : Fin p.points → BitString n × Bool),
        boost train (input f w s) = program D xs ∧
        uniformError f (fun y => (amplifier D xs).eval Boolean.interpretation y 0) ≤ ε}).toReal
      ≤ δ := by
  intro p S
  let : NeZero p.runs := ⟨(plan_sufficient hε δ).1.ne'⟩
  obtain ⟨hlog, hu⟩ := plan_tail (δ := δ) hε
  rw [show p.blocks = 2 ^ p.holdout.size from rfl, Nat.cast_pow, Nat.cast_ofNat] at hlog hu
  have hp := amplifier_failure_le hε hδ hlog hu f (selected f C)
    (selected_mean_le hε δ ha)
  refine le_trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono ?_)) hp
  intro s hs
  exact lt_of_not_ge fun h => hs ⟨_, _, boost_eq train w f C hc s, h⟩

end Cslib.MachineLearning.UniformLearning.Validation
