/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.ExactSecurity
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.PMF.Option.Bind
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Computational.Encryption.PolyTime
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A flattened finite-attempt leveled reduction

The selector samples the two link segments and the single zero-link step in one interval of
size `2 * depth * capacity + 1`. Finite-attempt exhaustion retains the rejecting tag. The
successful indices have equal unconditional mass; the signed hybrid telescope therefore
survives without an additive sampling error.

This is an original refinement of the existing reduction, not a formalization of the literal
loss or relative runtime in [Gentry2009, Section 2, Theorem 4]. The source's decryption-input
width and depth conventions remain separate from this library's secret capacity and chain depth.

## Main definitions

* `Cslib.Crypto.Homomorphic.Scheme.flatLinkAdversary`: bounded finite-attempt sampling of a single
  key-chain link and bit index over `depth * capacity`.
* `flatLeveledChoice`: dispatch to the original tagged choice callbacks.
* `flatLeveledAdversary`: bounded sampling of the actual elementary hybrid steps.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.isPPT_flatLinkAdversary`: native strict PPT for
  `flatLinkAdversary`.
* `Cslib.Crypto.Homomorphic.Scheme.eval_flatLinkAdversary_eq_exactLinkAdversary`,
  `succProbability_flatLinkAdversary_eq_exactLinkAdversary`,
  `advantage_flatLinkAdversary_eq_exactLinkAdversary`,
  `closeTo_flatLinkAdversary_exactLinkAdversary`: unconditional law, scaling, and `CloseTo`
  bridge to `exactLinkAdversary`.
* `Cslib.Crypto.Homomorphic.Scheme.publicKeyChainHybrid_advantage_le_flatLinkAdversary`,
  `Cslib.Crypto.Homomorphic.Scheme.negligible_publicKeyChainHybrid_flat`: concrete `8/7`
  key-chain loss bound and asymptotic headline via `flatLinkAdversary`.
* `isPPT_flatLeveledAdversary`: native strict PPT, including every attempted selector draw.
* `gap_flatLeveledAdversary`, `advantage_flatLeveledAdversary`: exact signed and unsigned
  security identities, retaining finite-attempt failure.
* `succProbability_flatLeveledAdversary_eq_exactLeveledAdversary`,
  `advantage_flatLeveledAdversary_eq_exactLeveledAdversary`,
  `advantage_exactLeveledAdversary_le_flatLeveledAdversary`: unconditional scaling bridge between
  `flatLeveledAdversary` and `exactLeveledAdversary`.
* `advantage_scheme_le_flatLeveledAdversary`: concrete loss at most
  `8/7 * (2 * depth * capacity + 1)`.
* `indCPA_scheme_flat`: asymptotic IND-CPA security of `scheme D budget` via
  `flatLeveledAdversary`.
* `flatLeveled_loss_lt`: strict improvement over the old ideal loss when `depth * capacity ≥ 2`
  and at least three attempts are made.
-/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.Scheme

open Probability ProbComp Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Exact flattened key-chain link adversary: sample a flattened coordinate from
`depth n * capacity n` using `attempts n` capped fair-bit attempts (`sampleUniformInterval`), and
dispatch an accepted index via `(index / capacity n, index % capacity n)`. Exhaustion (including
when `depth n = 0` or `capacity n = 0`) rejects with `rejectLinkChoice`. -/
noncomputable def flatLinkAdversary (E : Scheme) (attempts depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    Encryption.Adversary where
  choose n pk := do
    let index ← sampleUniformInterval (depth n * capacity n) (attempts n)
    if index.isSome then
      let idx := index.getD 0
      E.chooseLinkAt n (depth n - idx / capacity n - 1) (idx / capacity n) (idx % capacity n) pk
    else pure rejectLinkChoice
  guess := E.guessLink test

/-- `flatLinkAdversary` is uniform strict PPT whenever `E.keyGen`, `E.encrypt`, `test`,
`attempts`, `depth`, and `capacity` are. -/
theorem isPPT_flatLinkAdversary {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool}
    (htest : IsPPTOn
      (encProd encUnary (encProd (encList encBits) (encList (encList encBits)))) encBool
      (fun (n, artifact) => test n artifact))
    {attempts depth capacity : ℕ → ℕ}
    (hattempts : ComputableInPolyTime attempts encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    (E.flatLinkAdversary attempts depth capacity test).IsPPT := by
  constructor
  · change IsPPTOn (encProd encUnary encBits) (encProd (encProd encBool encBool) encBits) _
    dsimp only [flatLinkAdversary]
    apply (isPPTOn_sampleUniformInterval (by fun_prop)
      (hattempts.comp (by fun_prop))).bind_with
    apply IsPPTOn.ite (by fun_prop)
    · apply isPPTOn_chooseLinkAt hkeyGen <;> fun_prop
    · exact (ComputableInPolyTime.const rejectLinkChoice).isPPTOn
  · exact isPPTOn_guessLink hencrypt htest (by fun_prop) (by fun_prop) (by fun_prop)

private theorem sum_link_games (E : Scheme) (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (bit : Bool) (n : ℕ) :
    (∑ index : Fin (depth n * capacity n),
      (Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversaryAt (fun _ => depth n - index.val / capacity n - 1)
          (fun _ => index.val / capacity n) (fun _ => index.val % capacity n) test) bit n)) : ℝ)) =
    (depth n : ℝ) * capacity n * Game.succProbability (ProbComp.eval
      (Encryption.game E.keyGen E.encrypt (E.exactLinkAdversary depth capacity test) bit n)) := by
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · have ⟨hdepth, hcapacity⟩ := hpos
    have : NeZero (depth n) := ⟨hdepth.ne'⟩
    have : NeZero (capacity n) := ⟨hcapacity.ne'⟩
    have hlaw : ProbComp.eval
        (Encryption.game E.keyGen E.encrypt (E.exactLinkAdversary depth capacity test) bit n) =
        (PMF.uniformOfFintype (Fin (depth n))).bind fun i =>
          (PMF.uniformOfFintype (Fin (capacity n))).bind fun j =>
            ProbComp.eval (Encryption.game E.keyGen E.encrypt
              (E.linkAdversaryAt (fun _ => depth n - i.val - 1) (fun _ => i.val)
                (fun _ => j.val) test) bit n) := by
      dsimp only [Encryption.game, Encryption.gameOn, Scheme.exactLinkAdversary]
      simp only [dite_eq_left_of_eq_true (eq_true hpos), bind_assoc, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      pmf_swap
    rw [hlaw, Game.succProbability_uniform]
    simp_rw [Game.succProbability_uniform]
    simp only [NNReal.coe_div, NNReal.coe_sum, Fintype.card_fin, NNReal.coe_natCast]
    rw [← (finProdFinEquiv (m := depth n) (n := capacity n)).sum_comp]
    simp only [Fintype.sum_prod_type]
    have hval (p : Fin (depth n) × Fin (capacity n)) :
        (finProdFinEquiv p).val = p.2.val + capacity n * p.1.val := rfl
    simp_rw [hval]
    have hdiv (i : Fin (depth n)) (j : Fin (capacity n)) :
        (j.val + capacity n * i.val) / capacity n = i.val := by
      rw [Nat.add_mul_div_left _ _ hcapacity, Nat.div_eq_of_lt j.isLt, zero_add]
    simp_rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)]
    rw [← Finset.sum_div]
    field_simp [Nat.cast_ne_zero.mpr hdepth.ne', Nat.cast_ne_zero.mpr hcapacity.ne']
  · rcases not_and_or.mp hpos with hz | hz <;> simp [Nat.eq_zero_of_not_pos hz]

private theorem eval_flatLinkAdversary_bind (E : Scheme) (attempts depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.flatLinkAdversary attempts depth capacity test) bit n) =
      (ProbComp.eval (sampleUniformInterval (depth n * capacity n) (attempts n))).bind fun o =>
        if o.isSome then
          let idx := o.getD 0
          ProbComp.eval (Encryption.game E.keyGen E.encrypt
            (E.linkAdversaryAt (fun _ => depth n - idx / capacity n - 1)
              (fun _ => idx / capacity n) (fun _ => idx % capacity n) test) bit n)
        else PMF.pure false := by
  dsimp only [Encryption.game, Encryption.gameOn, flatLinkAdversary]
  simp only [bind_assoc, ProbComp.eval_bind]
  pmf_swap with index
  cases index with
  | none =>
    simp [rejectLinkChoice, ProbComp.eval_bind]
  | some index =>
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, linkAdversaryAt]

/-- Unconditional per-world `succProbability` equality between the exact uniform
`exactLinkAdversary` and the strict-PPT `flatLinkAdversary`: every attempt batch scales acceptance
probability by `intervalSuccess (depth n * capacity n) (attempts n)`, with no fixed-width,
capacity, positivity, or scheme premise. -/
theorem succProbability_flatLinkAdversary_eq_exactLinkAdversary (E : Scheme)
    (attempts depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (bit : Bool) (n : ℕ) :
    intervalSuccess (depth n * capacity n) (attempts n) *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity test) bit n)) =
    Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.flatLinkAdversary attempts depth capacity test) bit n)) := by
  rw [eval_flatLinkAdversary_bind]
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · let M := depth n * capacity n
    have hM_pos : 0 < M := Nat.mul_pos hpos.1 hpos.2
    have : NeZero M := ⟨hM_pos.ne'⟩
    let k : Option ℕ → Game := fun o => if o.isSome then
      let idx := o.getD 0
      ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversaryAt (fun _ => depth n - idx / capacity n - 1)
          (fun _ => idx / capacity n) (fun _ => idx % capacity n) test) bit n)
      else PMF.pure false
    have h := Probability.PMF.bind_option_apply_of_some
      (ProbComp.eval (sampleUniformInterval M (attempts n)))
      ((PMF.uniformOfFintype (Fin M)).map Fin.val) (intervalSuccess M (attempts n))
      (fun value => eval_sampleUniformInterval_some_eq M (attempts n) value) k true
    apply NNReal.eq
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, NNReal.coe_mul]
    rw [h]
    simp only [k, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      show (PMF.pure false) true = 0 by simp, mul_zero, zero_add, PMF.bind_map,
      Function.comp_def, Option.isSome_some, Option.getD_some, ENNReal.toReal_mul,
      ENNReal.coe_toReal]
    change _ = (intervalSuccess M (attempts n) : ℝ) *
      Game.succProbability ((PMF.uniformOfFintype (Fin M)).bind fun idx : Fin M =>
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (E.linkAdversaryAt (fun _ => depth n - idx.val / capacity n - 1)
            (fun _ => idx.val / capacity n) (fun _ => idx.val % capacity n) test) bit n))
    rw [Game.succProbability_uniform]
    simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin, M]
    rw [sum_link_games E depth capacity test bit n, Nat.cast_mul, mul_div_cancel_left₀ _
      (mul_ne_zero (Nat.cast_ne_zero.mpr hpos.1.ne') (Nat.cast_ne_zero.mpr hpos.2.ne'))]
    rfl
  · have hzero : depth n * capacity n = 0 := by
      rcases not_and_or.mp hpos with hz | hz <;> simp [Nat.eq_zero_of_not_pos hz]
    simp only [hzero, eval_sampleUniformInterval_zero_bound, PMF.pure_bind,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, intervalSuccess, intervalFailure_zero,
      one_pow, tsub_self, zero_mul]
    simp [Game.succProbability]

/-- Unconditional `PMF Bool` equality relating the certified strict-PPT `flatLinkAdversary` to
`exactLinkAdversary` in both challenge worlds `bit : Bool`, holding for every scheme `E`,
`attempts`, `depth`, `capacity`, `test`, and `n` without fixed-width or positivity premises. -/
theorem eval_flatLinkAdversary_eq_exactLinkAdversary (E : Scheme)
    (attempts depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.flatLinkAdversary attempts depth capacity test) bit n) =
    (ProbComp.eval (sampleUniformInterval (depth n * capacity n) (attempts n))).bind fun o =>
      if o.isSome then
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (E.exactLinkAdversary depth capacity test) bit n)
      else PMF.pure false := by
  apply Probability.PMF.ext_bool
  rw [← Game.coe_succProbability_ennreal,
    ← succProbability_flatLinkAdversary_eq_exactLinkAdversary]
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · let M := depth n * capacity n
    have : NeZero M := ⟨(Nat.mul_pos hpos.1 hpos.2).ne'⟩
    have h := Probability.PMF.bind_option_apply_of_some
      (ProbComp.eval (sampleUniformInterval M (attempts n)))
      ((PMF.uniformOfFintype (Fin M)).map Fin.val) (intervalSuccess M (attempts n))
      (fun value => eval_sampleUniformInterval_some_eq M (attempts n) value)
      (fun o => if o.isSome then
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (E.exactLinkAdversary depth capacity test) bit n)
        else PMF.pure false) true
    rw [h]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      show (PMF.pure false) true = 0 by simp, mul_zero, zero_add, Option.isSome_some,
      PMF.bind_const, Game.coe_succProbability_ennreal, ENNReal.coe_mul]
    rfl
  · have hzero : depth n * capacity n = 0 := by
      rcases not_and_or.mp hpos with hz | hz <;> simp [Nat.eq_zero_of_not_pos hz]
    simp [hzero, intervalSuccess]

/-- Unconditional advantage scaling identity between `exactLinkAdversary` and the certified
strict-PPT `flatLinkAdversary`. -/
theorem advantage_flatLinkAdversary_eq_exactLinkAdversary (E : Scheme)
    (attempts depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) (n : ℕ) :
    intervalSuccess (depth n * capacity n) (attempts n) *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity test)) n =
    Encryption.advantage (Encryption.game E.keyGen E.encrypt
      (E.flatLinkAdversary attempts depth capacity test)) n := by
  apply NNReal.eq
  have hf := congrArg ((↑) : ℝ≥0 → ℝ)
    (E.succProbability_flatLinkAdversary_eq_exactLinkAdversary attempts depth capacity test false n)
  have ht := congrArg ((↑) : ℝ≥0 → ℝ)
    (E.succProbability_flatLinkAdversary_eq_exactLinkAdversary attempts depth capacity test true n)
  set s := intervalSuccess (depth n * capacity n) (attempts n)
  simp only [NNReal.coe_mul] at hf ht ⊢
  rw [Game.coe_advantage, Game.coe_advantage,
    ← abs_of_nonneg (NNReal.coe_nonneg s), ← abs_mul]
  exact congrArg abs (by linarith)

/-- Unconditional all-event statistical closeness (`CloseTo`) between `exactLinkAdversary` and
the certified strict-PPT `flatLinkAdversary` in each challenge world `bit`. -/
theorem closeTo_flatLinkAdversary_exactLinkAdversary (E : Scheme)
    (attempts depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (bit : Bool) (n : ℕ) :
    CloseTo
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.flatLinkAdversary attempts depth capacity test) bit n))
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity test) bit n))
      (((1 / 2 : ℝ≥0) ^ attempts n : ℝ≥0) : ℝ≥0∞) := by
  refine Game.closeTo_iff_advantage_le.mpr (NNReal.coe_le_coe.mp ?_)
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · have hfail := intervalFailure_le_half (Nat.mul_pos hpos.1 hpos.2)
    have hpow : intervalFailure (depth n * capacity n) ^ attempts n ≤ (1 / 2 : ℝ≥0) ^ attempts n :=
      pow_le_pow_left' hfail _
    have hle1 : intervalFailure (depth n * capacity n) ^ attempts n ≤ 1 :=
      hpow.trans (pow_le_one₀ zero_le (by norm_num))
    set p : ℝ := (Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.exactLinkAdversary depth capacity test) bit n)) : ℝ)
    have hp0 : 0 ≤ p := NNReal.coe_nonneg _
    have hp1 : p ≤ 1 := by
      simpa [p, Game.succProbability] using PMF.toReal_apply_le_one _ true
    have hsc := congrArg ((↑) : ℝ≥0 → ℝ)
      (E.succProbability_flatLinkAdversary_eq_exactLinkAdversary attempts depth capacity test bit n)
    rw [Game.coe_advantage, ← hsc]
    simp only [NNReal.coe_mul, intervalSuccess, NNReal.coe_sub hle1, NNReal.coe_one,
      NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat]
    have hdiff : (1 - (intervalFailure (depth n * capacity n) : ℝ) ^ attempts n) * p - p =
        -((intervalFailure (depth n * capacity n) : ℝ) ^ attempts n * p) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hp0)]
    refine (mul_le_of_le_one_right (by positivity) hp1).trans ?_
    exact_mod_cast hpow
  · have hzero : depth n * capacity n = 0 := by
      rcases not_and_or.mp hpos with hz | hz <;> simp [Nat.eq_zero_of_not_pos hz]
    have hfl : ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.flatLinkAdversary attempts depth capacity test) bit n) = PMF.pure false := by
      rw [eval_flatLinkAdversary_bind, hzero, eval_sampleUniformInterval_zero_bound]
      simp
    have hex : ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity test) bit n) = PMF.pure false := by
      simp only [Encryption.game, Encryption.gameOn, exactLinkAdversary,
        dite_eq_right_of_eq_false (eq_false hpos), ↓reduceIte, rejectLinkChoice,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, guessLink_reject, PMF.bind_const]
    rw [hfl, hex, Game.advantage_self]
    positivity

private theorem intervalSuccess_three_lower {bound attempts : ℕ}
    (hbound : 0 < bound) (hattempts : 3 ≤ attempts) :
    (7 / 8 : ℝ≥0) ≤ intervalSuccess bound attempts := by
  have hp := intervalFailure_le_half hbound
  have hpow : intervalFailure bound ^ attempts ≤ (1 / 8 : ℝ≥0) := by
    calc _ ≤ (1 / 2 : ℝ≥0) ^ attempts := by gcongr
      _ ≤ (1 / 2 : ℝ≥0) ^ 3 := pow_le_pow_right_of_le_one' (by norm_num) hattempts
      _ = 1 / 8 := by norm_num
  have hle : intervalFailure bound ^ attempts ≤ 1 :=
    hpow.trans (by exact_mod_cast (show (1 / 8 : ℝ) ≤ 1 by norm_num))
  have hreal : (intervalFailure bound : ℝ) ^ attempts ≤ 1 / 8 := by exact_mod_cast hpow
  apply NNReal.coe_le_coe.mp
  simp only [intervalSuccess, NNReal.coe_sub hle, NNReal.coe_one, NNReal.coe_pow,
    NNReal.coe_div, NNReal.coe_ofNat]
  linarith

/-- Concrete key-chain hybrid advantage bound via the strict-PPT `flatLinkAdversary` with zero
additive statistical error and loss at most `(8 / 7) * depth n * capacity n` once `3 ≤ attempts n`.
-/
theorem publicKeyChainHybrid_advantage_le_flatLinkAdversary (E : Scheme)
    (attempts depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) (hattempts : 3 ≤ attempts n) :
    Game.advantage
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n)) ≤
    (8 / 7 : ℝ≥0) * ((depth n : ℝ≥0) * capacity n) *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (E.flatLinkAdversary attempts depth capacity test)) n := by
  rw [E.publicKeyChainHybrid_advantage_exactLinkAdversary depth capacity test n width
      hwidth hcapacity,
    ← E.advantage_flatLinkAdversary_eq_exactLinkAdversary attempts depth capacity test n]
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · have hs := intervalSuccess_three_lower (Nat.mul_pos hpos.1 hpos.2) hattempts
    have h1 : (1 : ℝ≥0) ≤ 8 / 7 * intervalSuccess (depth n * capacity n) (attempts n) :=
      (by norm_num : (1 : ℝ≥0) ≤ 8 / 7 * (7 / 8)).trans (by gcongr)
    calc (depth n : ℝ≥0) * capacity n * Encryption.advantage _ n
        = 1 * ((depth n : ℝ≥0) * capacity n * Encryption.advantage _ n) := (one_mul _).symm
      _ ≤ 8 / 7 * intervalSuccess (depth n * capacity n) (attempts n) *
          ((depth n : ℝ≥0) * capacity n * Encryption.advantage _ n) := by gcongr
      _ = _ := by ring
  · rcases not_and_or.mp hpos with hz | hz <;> simp [Nat.eq_zero_of_not_pos hz]

/-- Asymptotic key-chain hybrid security via the strict-PPT `flatLinkAdversary` with three
attempts per draw (no additive statistical tail). -/
theorem negligible_publicKeyChainHybrid_flat {E : Scheme}
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {width depth : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support →
      keys.2.length = width n)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    {test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool}
    (htest : IsPPTOn
      (encProd encUnary (encProd (encList encBits) (encList (encList encBits)))) encBool
      (fun p => test p.1 p.2)) :
    Negligible (fun n => Game.advantage
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n))) := by
  obtain ⟨c, d, hcap_cpt, hbound⟩ := Encryption.exists_keyLength_bound hkeyGen
  let cap := fun n => c * (n + 1) ^ d
  have hwidth_le (n : ℕ) : width n ≤ cap n := by
    obtain ⟨keys, hkeys⟩ := (ProbComp.eval (E.keyGen n)).support_nonempty
    exact (Nat.le_add_left _ _).trans (hwidth n keys hkeys ▸ hbound n keys hkeys)
  have hneg := hsecure _ (isPPT_flatLinkAdversary hkeyGen hencrypt (htest := htest)
    (attempts := fun _ => 3) (by fun_prop) hdepth hcap_cpt)
  have hpoly : PolynomiallyBounded (fun n => 2 * (depth n * cap n)) :=
    ((PolynomiallyBounded.const 2).mul (hdepth.polynomiallyBounded.mul
      hcap_cpt.polynomiallyBounded))
  refine negligible_of_le (hneg.polynomiallyBounded_mul hpoly) fun n => ?_
  refine (E.publicKeyChainHybrid_advantage_le_flatLinkAdversary (fun _ => 3) depth cap test n
    (width n) (hwidth n) (hwidth_le n) le_rfl).trans ?_
  have h87 : (8 / 7 : ℝ≥0) ≤ 2 := by rw [div_le_iff₀ (by norm_num)]; norm_num
  have hmul : (8 / 7 : ℝ≥0) * ((depth n : ℝ≥0) * cap n) ≤
      ((2 * (depth n * cap n) : ℕ) : ℝ≥0) := by
    push_cast; gcongr
  exact mul_le_mul_of_nonneg_right hmul zero_le

end Cslib.Crypto.Homomorphic.Scheme

namespace Cslib.Crypto.Homomorphic.Leveled

open Probability ProbComp Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Dispatch one flattened index to the original tagged choice callbacks. Only interval indices
are sampled by `flatLeveledAdversary`; later indices use the zero-link branch. -/
def flatLeveledChoice (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (n : ℕ) (pk : List Bool) (index : ℕ) :
    ProbComp ((Bool × Bool) × List Bool) :=
  if index < depth n * capacity n then
    tagLeveledChoice false false <$>
      E.chooseLinkAt n (depth n - index / capacity n - 1) (index / capacity n)
        (index % capacity n) pk
  else if index < 2 * (depth n * capacity n) then
    (tagLeveledChoice false true ∘ swapLeveledChoice) <$>
      E.chooseLinkAt n (depth n - (index - depth n * capacity n) / capacity n - 1)
        ((index - depth n * capacity n) / capacity n)
        ((index - depth n * capacity n) % capacity n) pk
  else
    tagLeveledChoice true false <$> (zeroLinkAdversary E depth adversary).choose n pk

/-- One finite-attempt interval selects the two link segments and the zero-link step. Exhaustion
rejects in both challenge worlds. Even at zero depth or capacity the singleton interval is
sampled: a successful draw executes the original zero-link branch, while exhaustion rejects. -/
noncomputable def flatLeveledAdversary (E : Scheme) (attempts depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) : Encryption.Adversary where
  choose n pk := do
    let index ← sampleUniformInterval (2 * (depth n * capacity n) + 1) (attempts n)
    if index.isSome then flatLeveledChoice E depth capacity adversary n pk (index.getD 0)
    else pure rejectLeveledChoice
  guess := (leveledAdversary E depth capacity adversary).guess

/-- Uniform strict PPT for the changed selector and original callbacks. Unary attempts, depth
and capacity are charged inputs; the conclusion does not assert a relative runtime bound. -/
theorem isPPT_flatLeveledAdversary {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT)
    {attempts depth capacity : ℕ → ℕ}
    (hattempts : ComputableInPolyTime attempts encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    (flatLeveledAdversary E attempts depth capacity adversary).IsPPT := by
  have htag := computableInPolyTime_tagLeveledChoice
  have hswap := computableInPolyTime_swapLeveledChoice
  have hzero := isPPT_zeroLinkAdversary hencrypt hadversary hkeyGen hdepth
  have hlev := isPPT_leveledAdversary hencrypt hadversary hkeyGen hdepth hcapacity
  constructor
  · change IsPPTOn (encProd encUnary encBits) (encProd (encProd encBool encBool) encBits) _
    dsimp only [flatLeveledAdversary]
    apply (isPPTOn_sampleUniformInterval (by fun_prop)
      (hattempts.comp (by fun_prop))).bind_with
    apply IsPPTOn.ite (by fun_prop)
    · dsimp only [flatLeveledChoice]
      apply IsPPTOn.ite (by polytime)
      · apply IsPPTOn.map _ (htag false false)
        apply Scheme.isPPTOn_chooseLinkAt hkeyGen <;> fun_prop
      · apply IsPPTOn.ite (by polytime)
        · apply IsPPTOn.map _ ((htag false true).comp hswap)
          apply Scheme.isPPTOn_chooseLinkAt hkeyGen <;> fun_prop
        · exact (hzero.choose.on.preprocess (by fun_prop)).map (htag true false)
    · exact (ComputableInPolyTime.const rejectLeveledChoice).isPPTOn
  · exact hlev.guess

private noncomputable def flatGame (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n index : ℕ) : Game :=
  ProbComp.eval (do
    let keys ← E.keyGen n
    let choice ← flatLeveledChoice E depth capacity adversary n keys.1 index
    let ciphertext ← E.encrypt n keys.1 (if bit then choice.1.2 else choice.1.1)
    (leveledAdversary E depth capacity adversary).guess n choice.2 ciphertext)

private theorem flatGame_left (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n index : ℕ)
    (hindex : index < depth n * capacity n) :
    flatGame E depth capacity adversary bit n index =
      ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversaryAt (fun _ => depth n - index / capacity n - 1)
          (fun _ => index / capacity n) (fun _ => index % capacity n)
          (publicKeyGame E adversary false)) bit n) := by
  simp [flatGame, flatLeveledChoice, hindex, Encryption.game, Encryption.gameOn,
    leveledAdversary, Scheme.linkAdversaryAt, Scheme.linkAdversary,
    tagLeveledChoice, ProbComp.eval_bind, Function.comp_def]

private theorem flatGame_right (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n index : ℕ)
    (hindex : index < depth n * capacity n) :
    flatGame E depth capacity adversary bit n (depth n * capacity n + index) =
      ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversaryAt (fun _ => depth n - index / capacity n - 1)
          (fun _ => index / capacity n) (fun _ => index % capacity n)
          (publicKeyGame E adversary true)) (!bit) n) := by
  have hfirst : ¬depth n * capacity n + index < depth n * capacity n := by omega
  have hsecond : depth n * capacity n + index < 2 * (depth n * capacity n) := by omega
  cases bit <;> simp [flatGame, flatLeveledChoice, hfirst, hsecond, Encryption.game,
    Encryption.gameOn, leveledAdversary, Scheme.linkAdversaryAt, Scheme.linkAdversary,
    tagLeveledChoice, swapLeveledChoice, ProbComp.eval_bind, Function.comp_def]

private theorem flatGame_last (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    flatGame E depth capacity adversary bit n (2 * (depth n * capacity n)) =
      ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (zeroLinkAdversary E depth adversary) bit n) := by
  have hfirst : ¬2 * (depth n * capacity n) < depth n * capacity n := by omega
  simp [flatGame, flatLeveledChoice, hfirst, Encryption.game, Encryption.gameOn,
    leveledAdversary, tagLeveledChoice, ProbComp.eval_bind, Function.comp_def]

private theorem sum_flatGame (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    (∑ index : Fin (2 * (depth n * capacity n) + 1),
      (Game.succProbability (flatGame E depth capacity adversary bit n index.val) : ℝ)) =
    (depth n : ℝ) * capacity n * Game.succProbability (ProbComp.eval
      (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity (publicKeyGame E adversary false)) bit n)) +
    (depth n : ℝ) * capacity n * Game.succProbability (ProbComp.eval
      (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity (publicKeyGame E adversary true)) (!bit) n)) +
    Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (zeroLinkAdversary E depth adversary) bit n)) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [flatGame_last, two_mul, Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd]
  simp_rw [flatGame_left E depth capacity adversary bit n _ (Fin.isLt _),
    flatGame_right E depth capacity adversary bit n _ (Fin.isLt _)]
  rw [Scheme.sum_link_games E depth capacity _ bit n,
    Scheme.sum_link_games E depth capacity _ (!bit) n]

private theorem eval_flatLeveledAdversary (E : Scheme) (attempts depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (flatLeveledAdversary E attempts depth capacity adversary) bit n) =
      (ProbComp.eval (sampleUniformInterval (2 * (depth n * capacity n) + 1)
        (attempts n))).bind fun index =>
        if index.isSome then flatGame E depth capacity adversary bit n (index.getD 0)
        else PMF.pure false := by
  dsimp only [Encryption.game, Encryption.gameOn, flatLeveledAdversary]
  simp only [bind_assoc, ProbComp.eval_bind]
  pmf_swap with index
  cases index with
  | none =>
    simp [leveledAdversary, rejectLeveledChoice, ProbComp.eval_bind]
  | some index =>
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, flatGame, ProbComp.eval_bind]

private theorem succProbability_flatLeveledAdversary_sum (E : Scheme)
    (attempts depth capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (flatLeveledAdversary E attempts depth capacity adversary) bit n)) =
    intervalSuccess (2 * (depth n * capacity n) + 1) (attempts n) /
      (2 * (depth n * capacity n) + 1 : ℕ) *
        ∑ index : Fin (2 * (depth n * capacity n) + 1),
          Game.succProbability (flatGame E depth capacity adversary bit n index.val) := by
  let N := 2 * (depth n * capacity n) + 1
  have : NeZero N := ⟨by dsimp [N]; omega⟩
  have h := Probability.PMF.bind_option_apply_of_some
    (ProbComp.eval (sampleUniformInterval N (attempts n)))
    ((PMF.uniformOfFintype (Fin N)).map Fin.val) (intervalSuccess N (attempts n))
    (fun value => eval_sampleUniformInterval_some_eq N (attempts n) value)
    (fun index => if index.isSome then flatGame E depth capacity adversary bit n (index.getD 0)
      else PMF.pure false) true
  apply NNReal.eq
  rw [eval_flatLeveledAdversary]
  simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]
  rw [h]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    show (PMF.pure false) true = 0 by simp, mul_zero, zero_add, PMF.bind_map,
    Function.comp_def,
    Option.isSome_some, Option.getD_some, ENNReal.toReal_mul, ENNReal.coe_toReal]
  change (intervalSuccess N (attempts n) : ℝ) *
    Game.succProbability ((PMF.uniformOfFintype (Fin N)).bind
      (fun index => flatGame E depth capacity adversary bit n index.val)) = _
  rw [Game.succProbability_uniform]
  simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_natCast,
    Fintype.card_fin, N]
  ring

/-- Acceptance probability of the actual flattened game, retaining the finite-attempt success
mass and the two signed-telescope segments. No positive depth or capacity premise is needed. -/
theorem succProbability_flatLeveledAdversary (E : Scheme)
    (attempts depth capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    (Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (flatLeveledAdversary E attempts depth capacity adversary) bit n)) : ℝ) =
    (intervalSuccess (2 * (depth n * capacity n) + 1) (attempts n) : ℝ) /
      (2 * (depth n * capacity n) + 1 : ℕ) *
        ((depth n : ℝ) * capacity n * Game.succProbability (ProbComp.eval
          (Encryption.game E.keyGen E.encrypt
            (E.exactLinkAdversary depth capacity (publicKeyGame E adversary false)) bit n)) +
        (depth n : ℝ) * capacity n * Game.succProbability (ProbComp.eval
          (Encryption.game E.keyGen E.encrypt
            (E.exactLinkAdversary depth capacity (publicKeyGame E adversary true)) (!bit) n)) +
        Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (zeroLinkAdversary E depth adversary) bit n))) := by
  rw [succProbability_flatLeveledAdversary_sum]
  simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum]
  rw [sum_flatGame]

/-- The complete signed chosen-message gap is scaled by the unconditional successful-index
mass. This holds also at zero attempts, depth or capacity; no failure event is conditioned away.
Supported secrets must have the stated fixed width, bounded by capacity. -/
theorem gap_flatLeveledAdversary (E : Scheme) (attempts budget capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    (Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (flatLeveledAdversary E attempts (fun n => 2 * budget n) capacity adversary) false n)) : ℝ) -
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (flatLeveledAdversary E attempts (fun n => 2 * budget n) capacity adversary) true n)) =
    (intervalSuccess (2 * (2 * budget n * capacity n) + 1) (attempts n) : ℝ) /
      (2 * (2 * budget n * capacity n) + 1 : ℕ) *
        ((Game.succProbability (ProbComp.eval
          (Encryption.game (fun n => keyGen E n (budget n)) (encrypt E) adversary false n)) : ℝ) -
        Game.succProbability (ProbComp.eval
          (Encryption.game (fun n => keyGen E n (budget n)) (encrypt E) adversary true n))) := by
  rw [succProbability_flatLeveledAdversary, succProbability_flatLeveledAdversary,
    eval_game_keyGen E budget adversary false n, eval_game_keyGen E budget adversary true n]
  have hlinkFalse := E.publicKeyChainHybrid_gap_exactLinkAdversary (fun n => 2 * budget n) capacity
    (publicKeyGame E adversary false) n width hwidth hcapacity
  have hlinkTrue := E.publicKeyChainHybrid_gap_exactLinkAdversary (fun n => 2 * budget n) capacity
    (publicKeyGame E adversary true) n width hwidth hcapacity
  have hzeroFalse := eval_zeroLinkAdversary E (fun n => 2 * budget n) adversary false n width hwidth
  have hzeroTrue := eval_zeroLinkAdversary E (fun n => 2 * budget n) adversary true n width hwidth
  simp only [Bool.not_false, Bool.not_true, hzeroFalse, hzeroTrue, Nat.cast_mul,
    Nat.cast_ofNat] at *
  linear_combination
    ((intervalSuccess (2 * (2 * budget n * capacity n) + 1) (attempts n) : ℝ) /
      (2 * (2 * budget n * capacity n) + 1 : ℕ)) * (hlinkTrue - hlinkFalse)

/-- Exact unconditional advantage of the flattened reduction. The success coefficient retains
all finite-attempt failures, including the zero-attempt case. -/
theorem advantage_flatLeveledAdversary {E : Scheme}
    {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (attempts budget capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Encryption.advantage (Encryption.game E.keyGen E.encrypt
      (flatLeveledAdversary E attempts (fun n => 2 * budget n) capacity adversary)) n =
    intervalSuccess (2 * (2 * budget n * capacity n) + 1) (attempts n) /
      (2 * (2 * budget n * capacity n) + 1 : ℕ) *
      Encryption.advantage (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt
        adversary) n := by
  dsimp only [scheme]
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, Game.coe_advantage,
    Game.coe_advantage, gap_flatLeveledAdversary E attempts budget capacity adversary n width
      hwidth hcapacity, abs_mul, abs_of_nonneg (by positivity)]

/-- The exact loss of the finite-attempt selector is at most `8/7` times the number of actual
hybrid steps once at least three attempts are made. -/
theorem flatLeveled_loss_le (depth capacity attempts : ℕ) (hattempts : 3 ≤ attempts) :
    (2 * (depth * capacity) + 1 : ℕ) /
      intervalSuccess (2 * (depth * capacity) + 1) attempts ≤
        (8 / 7 : ℝ≥0) * (2 * (depth * capacity) + 1 : ℕ) := by
  have hs := Scheme.intervalSuccess_three_lower (bound := 2 * (depth * capacity) + 1)
    (by omega) hattempts
  have h17 : (1 : ℝ≥0) ≤ 8 / 7 * (7 / 8) := by norm_num
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hs), mul_right_comm]
  exact le_mul_of_one_le_left zero_le (h17.trans (by gcongr))

/-- For at least two link-bit positions, the finite-attempt flattened loss is strictly less
than the old ideal three-way selector's `3 * depth * capacity` loss. -/
theorem flatLeveled_loss_lt (depth capacity attempts : ℕ)
    (hpositions : 2 ≤ depth * capacity) (hattempts : 3 ≤ attempts) :
    (2 * (depth * capacity) + 1 : ℕ) /
      intervalSuccess (2 * (depth * capacity) + 1) attempts <
        (3 : ℝ≥0) * depth * capacity := by
  apply (flatLeveled_loss_le depth capacity attempts hattempts).trans_lt
  apply NNReal.coe_lt_coe.mp
  have hp : (2 : ℝ) ≤ (depth : ℝ) * capacity := by exact_mod_cast hpositions
  push_cast
  nlinarith

/-- A concrete bound for the actual strict-PPT flattened reduction, with no additive selector
error. Native strict PPT is supplied separately by `isPPT_flatLeveledAdversary`. -/
theorem advantage_scheme_le_flatLeveledAdversary {E : Scheme}
    {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (attempts budget capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) (hattempts : 3 ≤ attempts n) :
    Encryption.advantage (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt
      adversary) n ≤
    (8 / 7 : ℝ≥0) * (2 * (2 * budget n * capacity n) + 1 : ℕ) *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (flatLeveledAdversary E attempts (fun n => 2 * budget n) capacity adversary)) n := by
  have hs := Scheme.intervalSuccess_three_lower (bound := 2 * (2 * budget n * capacity n) + 1)
    (by omega) hattempts
  have h17 : (1 : ℝ≥0) ≤ 8 / 7 * (7 / 8) := by norm_num
  have h1 : (1 : ℝ≥0) ≤ 8 / 7 *
      intervalSuccess (2 * (2 * budget n * capacity n) + 1) (attempts n) :=
    h17.trans (by gcongr)
  have hN : ((2 * (2 * budget n * capacity n) + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
  rw [advantage_flatLeveledAdversary D attempts budget capacity adversary n width hwidth hcapacity,
    ← mul_assoc, mul_assoc (8 / 7 : ℝ≥0),
    mul_comm ((2 * (2 * budget n * capacity n) + 1 : ℕ) : ℝ≥0), div_mul_cancel₀ _ hN]
  exact le_mul_of_one_le_left zero_le h1

/-- Unconditional per-world `succProbability` scaling between `exactLeveledAdversary` and the
certified strict-PPT `flatLeveledAdversary`, covering both challenge worlds `bit : Bool` and both
branches (`0 < depth n ∧ 0 < capacity n` and its `zeroLinkAdversary` fallback) with no fixed-width,
capacity, or positivity premise. -/
theorem succProbability_flatLeveledAdversary_eq_exactLeveledAdversary (E : Scheme)
    (attempts depth capacity : ℕ → ℕ) (adversary : Encryption.Adversary)
    (bit : Bool) (n : ℕ) :
    intervalSuccess (2 * (depth n * capacity n) + 1) (attempts n) *
      (if 0 < depth n ∧ 0 < capacity n then 3 * (depth n : ℝ≥0) * capacity n else 1) *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (exactLeveledAdversary E depth capacity adversary) bit n)) =
    (2 * (depth n * capacity n) + 1 : ℕ) *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (flatLeveledAdversary E attempts depth capacity adversary) bit n)) := by
  apply NNReal.eq
  have hflat := succProbability_flatLeveledAdversary E attempts depth capacity adversary bit n
  have hN : ((2 * (depth n * capacity n) + 1 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  simp only [NNReal.coe_mul, NNReal.coe_natCast]
  rw [hflat]
  have hcancel : ((2 * (depth n * capacity n) + 1 : ℕ) : ℝ) *
      ((intervalSuccess (2 * (depth n * capacity n) + 1) (attempts n) : ℝ) /
        (2 * (depth n * capacity n) + 1 : ℕ)) =
      intervalSuccess (2 * (depth n * capacity n) + 1) (attempts n) :=
    mul_div_cancel₀ _ hN
  rw [← mul_assoc ((2 * (depth n * capacity n) + 1 : ℕ) : ℝ), hcancel]
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · have hex := succProbability_exactLeveledAdversary E depth capacity adversary bit n hpos.1 hpos.2
    simp only [hpos, and_self, ↓reduceIte, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
    rw [mul_assoc (intervalSuccess _ _ : ℝ), ← hex]
  · have hzero : depth n * capacity n = 0 := by
      rcases not_and_or.mp hpos with hz | hz <;> simp [Nat.eq_zero_of_not_pos hz]
    have hzeroR : (depth n : ℝ) * capacity n = 0 := by exact_mod_cast hzero
    simp only [hpos, ↓reduceIte, NNReal.coe_one, mul_one,
      eval_exactLeveledAdversary_fallback E depth capacity adversary bit n hpos,
      hzeroR, zero_mul, zero_add]

/-- Unconditional advantage scaling identity between `exactLeveledAdversary` and the certified
strict-PPT `flatLeveledAdversary`, covering both branches (`0 < depth n ∧ 0 < capacity n` and its
`zeroLinkAdversary` fallback). -/
theorem advantage_flatLeveledAdversary_eq_exactLeveledAdversary (E : Scheme)
    (attempts depth capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (n : ℕ) :
    intervalSuccess (2 * (depth n * capacity n) + 1) (attempts n) *
      (if 0 < depth n ∧ 0 < capacity n then 3 * (depth n : ℝ≥0) * capacity n else 1) *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (exactLeveledAdversary E depth capacity adversary)) n =
    (2 * (depth n * capacity n) + 1 : ℕ) *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (flatLeveledAdversary E attempts depth capacity adversary)) n := by
  apply NNReal.eq
  have hf := congrArg ((↑) : ℝ≥0 → ℝ)
    (succProbability_flatLeveledAdversary_eq_exactLeveledAdversary
      E attempts depth capacity adversary false n)
  have ht := congrArg ((↑) : ℝ≥0 → ℝ)
    (succProbability_flatLeveledAdversary_eq_exactLeveledAdversary
      E attempts depth capacity adversary true n)
  set c : ℝ≥0 := intervalSuccess (2 * (depth n * capacity n) + 1) (attempts n) *
    (if 0 < depth n ∧ 0 < capacity n then 3 * (depth n : ℝ≥0) * capacity n else 1)
  set m : ℝ≥0 := ((2 * (depth n * capacity n) + 1 : ℕ) : ℝ≥0)
  simp only [NNReal.coe_mul] at hf ht ⊢
  rw [Game.coe_advantage, Game.coe_advantage,
    ← abs_of_nonneg (NNReal.coe_nonneg c), ← abs_of_nonneg (NNReal.coe_nonneg m),
    ← abs_mul, ← abs_mul]
  exact congrArg abs (by linarith)

/-- Once at least three attempts are made, `exactLeveledAdversary` has advantage at most `8/7`
times that of the certified strict-PPT `flatLeveledAdversary`, unconditionally at every depth and
capacity. -/
theorem advantage_exactLeveledAdversary_le_flatLeveledAdversary (E : Scheme)
    (attempts depth capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (n : ℕ)
    (hattempts : 3 ≤ attempts n) :
    Encryption.advantage (Encryption.game E.keyGen E.encrypt
      (exactLeveledAdversary E depth capacity adversary)) n ≤
    (8 / 7 : ℝ≥0) * Encryption.advantage (Encryption.game E.keyGen E.encrypt
      (flatLeveledAdversary E attempts depth capacity adversary)) n := by
  have hs := Scheme.intervalSuccess_three_lower (bound := 2 * (depth n * capacity n) + 1)
    (by omega) hattempts
  have hs_pos : (0 : ℝ≥0) < intervalSuccess (2 * (depth n * capacity n) + 1) (attempts n) :=
    lt_of_lt_of_le (by norm_num) hs
  have h87 : (1 : ℝ≥0) ≤ 8 / 7 * intervalSuccess (2 * (depth n * capacity n) + 1) (attempts n) :=
    (by norm_num : (1 : ℝ≥0) ≤ 8 / 7 * (7 / 8)).trans (by gcongr)
  set w : ℝ≥0 := if 0 < depth n ∧ 0 < capacity n then 3 * (depth n : ℝ≥0) * capacity n else 1
  have hNw : ((2 * (depth n * capacity n) + 1 : ℕ) : ℝ≥0) ≤ w := by
    by_cases hpos : 0 < depth n ∧ 0 < capacity n
    · have h1 : 1 ≤ depth n * capacity n := Nat.mul_pos hpos.1 hpos.2
      simp only [w, hpos, and_self, ↓reduceIte]
      have : 2 * (depth n * capacity n) + 1 ≤ 3 * (depth n * capacity n) := by omega
      calc ((2 * (depth n * capacity n) + 1 : ℕ) : ℝ≥0)
          ≤ ((3 * (depth n * capacity n) : ℕ) : ℝ≥0) := by exact_mod_cast this
        _ = 3 * (depth n : ℝ≥0) * capacity n := by push_cast; ring
    · have hzero : depth n * capacity n = 0 := by
        rcases not_and_or.mp hpos with hz | hz <;> simp [Nat.eq_zero_of_not_pos hz]
      simp [w, hpos, hzero]
  have hw_pos : (0 : ℝ≥0) < w := lt_of_lt_of_le (by positivity) hNw
  refine le_of_mul_le_mul_left ?_ (mul_pos hs_pos hw_pos)
  rw [advantage_flatLeveledAdversary_eq_exactLeveledAdversary E attempts depth capacity adversary n]
  calc ((2 * (depth n * capacity n) + 1 : ℕ) : ℝ≥0) * _
      = 1 * (((2 * (depth n * capacity n) + 1 : ℕ) : ℝ≥0) * _) := (one_mul _).symm
    _ ≤ (8 / 7 * intervalSuccess (2 * (depth n * capacity n) + 1) (attempts n)) * (w * _) := by
        gcongr
    _ = _ := by ring

/-- Asymptotic IND-CPA security of the depth-budgeted scheme `scheme D budget` proved directly via
the strict-PPT flattened reduction `flatLeveledAdversary` with three attempts per draw
(`isPPT_flatLeveledAdversary`). -/
theorem indCPA_scheme_flat {E : Scheme}
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {width budget secretWidth ciphertextWidth : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hbudget : ComputableInPolyTime budget encUnary encUnary)
    (D : DecryptionCircuits E secretWidth ciphertextWidth) :
    Encryption.INDCPA (scheme D budget).keyGen (scheme D budget).encrypt := by
  intro adversary hadversary
  obtain ⟨c, d, hcap_cpt, hbound⟩ := Encryption.exists_keyLength_bound hkeyGen
  let cap := fun n => c * (n + 1) ^ d
  have hwidth_le (n : ℕ) : width n ≤ cap n := by
    obtain ⟨keys, hkeys⟩ := (ProbComp.eval (E.keyGen n)).support_nonempty
    exact (Nat.le_add_left _ _).trans (hwidth n keys hkeys ▸ hbound n keys hkeys)
  have hdepth : ComputableInPolyTime (fun n => 2 * budget n) encUnary encUnary := by fun_prop
  have hflat := hsecure _ (isPPT_flatLeveledAdversary hkeyGen hencrypt hadversary
    (attempts := fun _ => 3) (by fun_prop) hdepth hcap_cpt)
  have hpoly : PolynomiallyBounded (fun n => 2 * (2 * (2 * budget n * cap n) + 1)) := by
    have := hbudget.polynomiallyBounded
    have := hcap_cpt.polynomiallyBounded
    fun_prop
  refine negligible_of_le (hflat.polynomiallyBounded_mul hpoly) fun n => ?_
  refine (advantage_scheme_le_flatLeveledAdversary D (fun _ => 3) budget cap adversary n
    (width n) (hwidth n) (hwidth_le n) le_rfl).trans ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  have h87 : (8 / 7 : ℝ≥0) ≤ 2 := by rw [div_le_iff₀ (by norm_num)]; norm_num
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h87 zero_le) zero_le

end Cslib.Crypto.Homomorphic.Leveled
