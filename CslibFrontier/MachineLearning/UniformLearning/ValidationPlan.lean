/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.EmpiricalTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Foundations.Data.Nat.SizePow
import Mathlib.Tactic.Linarith

/-!
# Choosing the validation batch and agreement cutoff

The validation batch size also sets the number of independent blocks. The input
precisions are rounded separately, so the machine only needs integer arithmetic.

## Main results

* `computableInO_plan` computes the number of trials, validation size and cutoff.
* `plan_bounds` bounds the counts and the preparation clock.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.6, pp. 89–90.
-/

public section

namespace Cslib.MachineLearning.UniformLearning.Validation

open Turing.MultiTapeTM

/-- Parameters for validation and independent training. -/
structure Plan where
  /-- Number of independent runs of the trainer in one block. -/
  runs : ℕ
  /-- Number of examples in the test in part (a). -/
  holdout : ℕ
  /-- Minimum number of agreements for the test in part (a). -/
  cutoff : ℕ
  /-- Validation examples per block. -/
  tests : ℕ
  /-- Number of independent blocks, a power of two. -/
  blocks : ℕ
  /-- Number of minterm instructions. -/
  points : ℕ

/-- All output counts in binary. -/
enc_structure encPlan : Plan where
  runs : encNat, holdout : encNat, cutoff : encNat,
  tests : encNat, blocks : encNat, points : encNat

/-- Unary inverse accuracy and binary logarithmic confidence. -/
abbrev encPrecision := encProd encUnary encNat

/-- Use the precisions of the coefficient estimator at tolerance `ε/8`. -/
@[expose] noncomputable def precision (ε δ : ℝ) : ℕ × ℕ :=
  let p := estimationPrecision (ε / 8) δ
  (p.1, p.2.length)

/-- With precisions `a,b`, request `2a²b` examples and allow `12ab` mismatches. -/
@[expose] def plan (p : ℕ × ℕ) : Plan :=
  let m := p.2 * (2 * p.1 * p.1)
  let k := 2 ^ m.size
  ⟨2 * p.1, m, m - 12 * p.2 * p.1, 8 * p.1 * p.1 * p.1, k, k * p.1 * p.1⟩

/-- The time for preparing the counts is linear in logarithmic confidence. -/
@[expose] def planTime (d : ℕ) (p : ℕ × ℕ) := (p.2 + 1) * (2 * p.1 + 2) ^ d

open ComputableInPolyTime in
/-- One deterministic machine generates all the counts from the two precisions. -/
theorem computableInO_plan :
    ∃ d, ComputableInOWithOutput plan encPrecision encPlan (planTime d) (planTime d) := by
  have ha := unary_to_binary.comp (fst encUnary encNat)
  have hb := snd encUnary encNat
  have hm := binary_mul.comp (hb.prod (binary_mul.comp ((binary_mul.comp
    ((const 2).prod ha)).prod ha)))
  have hk := binary_two_pow.comp (binary_size.comp hm)
  have ht := binary_mul.comp ((binary_mul.comp ((binary_mul.comp
    ((const 8).prod ha)).prod ha)).prod ha)
  have hp : ComputableInPolyTime plan encPrecision encPlan :=
    encPlan_mk_polyTime (binary_mul.comp ((const 2).prod ha)) hm
      (binary_sub' hm (binary_mul.comp ((binary_mul.comp ((const 12).prod hb)).prod ha)))
      ht hk (binary_mul.comp ((binary_mul.comp (hk.prod ha)).prod ha))
  obtain ⟨d, h⟩ := hp.exists_computableInO_pow
  obtain ⟨c, hc⟩ := ForMathlib.Nat.size_pow_le_const_mul d
  have ht (p : ℕ × ℕ) : ((encPrecision p).length + 1) ^ d ≤ c * planTime d p := by
    have hl : (encPrecision p).length + 1 ≤ (2 * p.1 + 2) * (p.2.size + 1) := by
      simp only [encPrecision, length_encProd, encUnary_apply, List.length_replicate,
        length_encNat_eq_size]
      nlinarith
    refine (Nat.pow_le_pow_left hl d).trans ?_
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ (hc p.2)).trans (by unfold planTime; exact le_of_eq (by ring))
  refine ⟨d, h.mono c ?_ ?_⟩ <;> intro p <;> exact (ht p).trans (by gcongr; omega)

variable {ε δ : ℝ}

/-- The number of trials and the number of validation examples grow linearly
with logarithmic confidence, as does the time to compute them. -/
theorem plan_bounds (d : ℕ) (hε : 0 < ε) (hδ : 0 < δ) (hu : δ ≤ 1 / 2) :
    let p := precision ε δ
    let a := 1 / (ε / 8) + 1
    (plan p).cutoff ≤ (plan p).holdout ∧
    ((plan p).runs : ℝ) ≤ 2 * a ∧
    ((plan p).tests : ℝ) ≤ 8 * a * a * a ∧
    (plan p).blocks ≤ 2 * (plan p).holdout + 1 ∧
    ((plan p).points : ℝ) ≤ (plan p).blocks * a * a ∧
    ((plan p).holdout : ℝ) ≤ 6 * Real.log (1 / δ) * (2 * a * a) ∧
    (planTime d p : ℝ) ≤ 6 * Real.log (1 / δ) * (2 * a + 2) ^ d := by
  obtain ⟨ha, hb⟩ := estimationPrecision_le (by positivity : 0 < ε / 8) hδ hu
  change ((precision ε δ).1 : ℝ) ≤ _ at ha
  change ((precision ε δ).2 : ℝ) + 1 ≤ _ at hb
  have hb' : ((precision ε δ).2 : ℝ) ≤ 6 * Real.log (1 / δ) :=
    (le_add_of_nonneg_right zero_le_one).trans hb
  have hl : 0 ≤ 6 * Real.log (1 / δ) := le_trans (by positivity) hb'
  refine ⟨Nat.sub_le _ _, ?_, ?_, Nat.two_pow_size_le _, ?_, ?_, ?_⟩
  iterate 4
    · simp only [plan, Nat.cast_mul, Nat.cast_ofNat]
      gcongr
  · simp only [planTime, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow]
    gcongr

/-- The planned validation size provides the required Hoeffding exponent. -/
theorem le_holdout (hε : 0 < ε) (δ : ℝ) :
    128 / ε ^ 2 * Real.log (2 / δ) ≤ (plan (precision ε δ)).holdout := by
  rw [show 128 / ε ^ 2 = 2 / (ε / 8) ^ 2 by ring]
  exact le_coefficientRequest (by positivity) δ

/-- The rejection and acceptance regions each leave room for sampling error.
The upper accuracy bound here includes Definition 3.27's entire positive range. -/
theorem cutoff_bounds (hε : 0 < ε) (he : ε ≤ 1) (δ : ℝ) :
    let p := plan (precision ε δ)
    (p.holdout : ℝ) * (1 - 15 * ε / 16) ≤ p.cutoff ∧
    (p.cutoff : ℝ) ≤ p.holdout * (1 - 9 * ε / 16) := by
  let a := (precision ε δ).1
  let b := (precision ε δ).2
  have hlo : 8 ≤ (a : ℝ) * ε := by
    rw [← div_le_iff₀ hε, show 8 / ε = 1 / (ε / 8) by ring]
    exact Nat.le_ceil _
  have hhi : (a : ℝ) * ε ≤ 9 := by
    have hh : (a : ℝ) ≤ 8 / ε + 1 := by
      rw [show 8 / ε = 1 / (ε / 8) by ring]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have := mul_le_mul_of_nonneg_right hh hε.le
    rw [add_mul, div_mul_cancel₀ _ hε.ne'] at this
    linarith
  have ha : 8 ≤ a := by
    have : (8 : ℝ) ≤ a := hlo.trans (by nlinarith)
    exact_mod_cast this
  have hs : 12 * b * a ≤ b * (2 * a * a) := by
    nlinarith [Nat.mul_le_mul_right (b * a) ha]
  dsimp only [a, b] at hs
  simp only [plan, Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hlo
    (show 0 ≤ (b : ℝ) * a by positivity), mul_le_mul_of_nonneg_right hhi
      (show 0 ≤ (b : ℝ) * a by positivity)]

end Cslib.MachineLearning.UniformLearning.Validation
