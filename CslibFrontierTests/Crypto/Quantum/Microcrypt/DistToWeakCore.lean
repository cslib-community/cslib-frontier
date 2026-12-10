/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Crypto.Quantum.Microcrypt.DistToWeakCore
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.EventBind

/-!
# Test Suite for Fixed-`k` `DistOWPuzz ⇒ Weak OWPuzz` Reduction Step

Concrete zero-hypothesis non-vacuity witness exercising the public theorems of Layer 1 of
`CslibFrontier.Crypto.Quantum.Microcrypt.DistToWeakCore` on a non-uniform correlated 1-bit puzzle
(`Pr[a = p | p] = 3 / 4`, `Pr[a ≠ p | p] = 1 / 4`, `m = 1, kMax = 7, γ = 1 / 4, Δ = 2`):
`distInverterTVError_eq_sum_dist`, `hashWeakOWPuzz_completeness_le`,
`hashPuzzleFailAt_le_mul_puzzleFailProb`, and `distOWPuzz_to_weakOWPuzz_fixedK`.
-/

-- This test module intentionally exports no declarations.
set_option linter.privateModule false
set_option autoImplicit false

namespace CslibFrontierTests.Crypto.Quantum.Microcrypt.DistToWeakCore

open Finset Cslib Cslib.Probability Cslib.Crypto.Quantum.Microcrypt
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-- Correlated biased coin: matches `p` with probability `3 / 4` and flips `p` with probability
`1 / 4`. -/
private noncomputable def corrCoin34 (p : Bool) : PMF Bool :=
  PMF.coin ⟨if p then 3 / 4 else 1 / 4, by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩

/-- Non-uniform correlated 1-bit puzzle sampler `(p, a)` with `p ~ Uniform(Bool)` and
`a ~ corrCoin34 p`. -/
private noncomputable def biasedPuzzleS : PMF (Bool × Bool) :=
  (PMF.uniformOfFintype Bool).bind fun p => (corrCoin34 p).map (p, ·)

private theorem biasedPuzzleS_cond_apply_toReal (p b : Bool) :
    (PMF.conditionalSnd biasedPuzzleS p b).toReal = if b = p then 3 / 4 else 1 / 4 := by
  have hp : p ∈ (PMF.uniformOfFintype Bool).support := by
    simp only [PMF.mem_support_iff, PMF.uniformOfFintype_apply, ne_eq, ENNReal.inv_eq_zero,
      ENNReal.natCast_ne_top, not_false_eq_true]
  rw [biasedPuzzleS, PMF.conditionalSnd_bind_pair _ _ p hp, corrCoin34, PMF.coin_apply_toReal]
  cases p <;> cases b <;> norm_num

private theorem biasedPuzzleS_every_typical (ps : Fin 1 → Bool) (as : BitString 1) :
    IsTypicalAnswer biasedPuzzleS 1 (1 / 4) 2 ps as := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [biasedPuzzleS_cond_apply_toReal]
    split_ifs <;> norm_num
  · have hH0 : 0 ≤ PMF.conditionalEntropy biasedPuzzleS := PMF.conditionalEntropy_nonneg _
    have hH1 : PMF.conditionalEntropy biasedPuzzleS ≤ 1 :=
      PMF.conditionalEntropy_bool_le_one biasedPuzzleS
    have hsurp0 : 0 ≤ PMF.surprisal (PMF.conditionalSnd biasedPuzzleS (ps 0)) (as 0) :=
      PMF.surprisal_nonneg _ _
    have hsurp2 : PMF.surprisal (PMF.conditionalSnd biasedPuzzleS (ps 0)) (as 0) ≤ 2 := by
      refine PMF.surprisal_le_of_mass_ge _ _ ?_
      rw [biasedPuzzleS_cond_apply_toReal,
        show (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by
          rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
            Real.rpow_natCast]
          norm_num]
      split_ifs <;> norm_num
    rw [Fin.sum_univ_one, Nat.cast_one, one_mul, abs_le]
    constructor <;> linarith

open Classical in
/-- Exact accepting breaker for `hashWeakOWPuzz`: given any satisfiable puzzle `q`, outputs a
valid preimage via `Classical.choose`, achieving `puzzleFailProb = 0` when every honest draw is
typical. -/
private noncomputable def exactHashBreaker {P : Type*} [Fintype P] (S : PMF (P × Bool))
    (m kMax : ℕ) (γ Δ : ℝ) (q : HashPuzzle P m kMax) : PMF (BitString m) :=
  if h : ∃ a', hashPuzzleVer S m kMax γ Δ q a' then PMF.pure h.choose else PMF.pure (fun _ => false)

private theorem exactHashBreaker_failProb_zero (kMax : ℕ) :
    puzzleFailProb (hashWeakOWPuzz biasedPuzzleS 1 kMax (1 / 4) 2)
      (exactHashBreaker biasedPuzzleS 1 kMax (1 / 4) 2) = 0 := by
  rw [puzzleFailProb, hashWeakOWPuzz, hashPuzzleSampler]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_bind, PMF.bind_map,
    PMF.toOuterMeasure_bind_toReal]
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [Finset.sum_eq_zero, mul_zero]
  intro k _
  rw [Finset.sum_eq_zero, mul_zero]
  intro rows _
  have hex : ∃ a', hashPuzzleVer biasedPuzzleS 1 kMax (1 / 4) 2
      ⟨fun j => (ω j).1, k, rows, prefixLinearHash k rows (fun j => (ω j).2)⟩ a' :=
    ⟨fun j => (ω j).2, rfl, biasedPuzzleS_every_typical _ _⟩
  have hzero :
      (((exactHashBreaker biasedPuzzleS 1 kMax (1 / 4) 2
          ⟨fun j => (ω j).1, k, rows, prefixLinearHash k rows (fun j => (ω j).2)⟩).map
        fun a' => (⟨fun j => (ω j).1, k, rows,
          prefixLinearHash k rows (fun j => (ω j).2)⟩, a')).toOuterMeasure
        {pa | ¬ hashPuzzleVer biasedPuzzleS 1 kMax (1 / 4) 2 pa.1 pa.2}).toReal = 0 := by
    rw [exactHashBreaker, dite_eq_left hex, PMF.pure_map, PMF.toOuterMeasure_pure_apply]
    split_ifs with h
    · exact absurd hex.choose_spec h
    · exact ENNReal.toReal_zero
  rw [hzero, mul_zero]

/-- Concrete witness exercising `distInverterTVError_eq_sum_dist`,
`hashWeakOWPuzz_completeness_le`, `hashPuzzleFailAt_le_mul_puzzleFailProb`, and
`distOWPuzz_to_weakOWPuzz_fixedK` on a correlated non-uniform 1-bit puzzle. -/
private theorem witness_concrete_fixedK :
    let S := biasedPuzzleS
    let B := exactHashBreaker S 1 7 (1 / 4) 2
    let k1 : Fin 8 := ⟨1, by omega⟩
    let δtyp := puzzleCompletenessError (hashWeakOWPuzz S 1 7 (1 / 4) 2)
    let δlhl1 := 2 * δtyp +
      Real.sqrt ((2 : ℝ) ^ (1 : ℕ) *
        (2 * (2 : ℝ) ^ (-((1 : ℝ) * PMF.conditionalEntropy S - 2)))) / 2
    distInverterTVError S corrCoin34 = 0 ∧
      puzzleCompletenessError (hashWeakOWPuzz S 1 7 (1 / 4) 2) ≤
        1 * (1 / 4 : ℝ) +
          2 * Real.exp
            (-2 * (2 - 1 * (1 / 4 : ℝ)) ^ 2 / (1 * (Real.logb 2 (1 / 4 : ℝ)⁻¹) ^ 2)) ∧
      hashPuzzleFailAt S 1 7 (1 / 4) 2 B k1 = 0 ∧
      distInverterTVError S (fixedKInverter (by omega : 0 < 1) S k1 B) ≤
        2 * (hashPuzzleFailAt S 1 7 (1 / 4) 2 B k1 + δlhl1) +
          Real.sqrt ((hashPuzzleFailAt S 1 7 (1 / 4) 2 B k1 + δlhl1) / (1 : ℝ)) +
          Real.sqrt
            (max 0 ((1 : ℝ) * PMF.conditionalEntropy S + 2 - 1) * Real.log 2 / (2 * 1)) := by
  intro S B k1 δtyp δlhl1
  have htv0 : distInverterTVError S corrCoin34 = 0 := by
    rw [distInverterTVError_eq_sum_dist]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp : p ∈ (PMF.uniformOfFintype Bool).support := by
      simp only [PMF.mem_support_iff, PMF.uniformOfFintype_apply, ne_eq, ENNReal.inv_eq_zero,
        ENNReal.natCast_ne_top, not_false_eq_true]
    rw [show S = biasedPuzzleS from rfl, biasedPuzzleS, PMF.conditionalSnd_bind_pair _ _ p hp,
      dist_self, mul_zero]
  have hfailAt0 : hashPuzzleFailAt S 1 7 (1 / 4) 2 B k1 = 0 := by
    have hle := hashPuzzleFailAt_le_mul_puzzleFailProb S 1 7 (1 / 4) 2 B k1
    rw [exactHashBreaker_failProb_zero 7, mul_zero] at hle
    exact le_antisymm hle ENNReal.toReal_nonneg
  have hfix := distOWPuzz_to_weakOWPuzz_fixedK (by omega : 0 < 1) S (γ := 1 / 4) (Δ := 2)
    (by norm_num) k1 B
  exact ⟨htv0,
    by simpa only [Nat.cast_one] using
      hashWeakOWPuzz_completeness_le S (by omega : 0 < 1) 7 (by norm_num) (by norm_num)
        (by norm_num),
    hfailAt0,
    by simpa only [k1, one_ne_zero, ↓reduceIte, Nat.cast_one] using hfix⟩

end CslibFrontierTests.Crypto.Quantum.Microcrypt.DistToWeakCore
