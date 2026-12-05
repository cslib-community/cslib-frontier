/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Hybrid.Sequence
public import CslibFrontier.Crypto.Computational.Hybrid.SavedPrediction
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Tactic.PPT
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Concrete hybrid-argument bounds, saved-prediction replay, and `m`-fold scaling sharpness

Builds resource-indexed `Game.IndistinguishableWithin` bounds, strict-PPT certificates, and
sharpness witnesses over `CslibFrontier/Crypto/Computational/Hybrid/Sequence.lean` and
`CslibFrontier/Crypto/Computational/Hybrid/SavedPrediction.lean`:

1. **Concrete `dyadicSize (count n)`-factor hybrid transfer
   (`sequenceReplicate_indistinguishableWithin_of_reduction_le`, `isPPT_sequenceSingleDist`):**
   Lifts `sequenceTest_advantage` to arbitrary-resource `Game.IndistinguishableWithin` and pairs
   it with `isPPTOn_sequenceTest` (`#5285`, `#11120`).
2. **Concrete saved-prediction replay & bounded-description extraction**
   (`savedPrediction_replay_indistinguishableWithin`, `savedPrediction_sample_evaluator_concrete`):
   Combines `SavedPrediction.exists_evaluator`, `SavedPrediction.length_sample_le`, and
   `SavedPrediction.isPPTOn_sample` into a `0`-error concrete replay bound with uniform
   `SavedPrediction.codeBound` size bounds.
3. **Sharp `m`-fold Bernoulli-detection scaling (`advantage_replicate_any_eq`,
   `not_sequenceRepl_indistinguishableWithin_of_lt`):**
   Exhibits an explicit `(k n)⁻¹`-bias bit sampler `bernoulliFlag k` detected on `count n`
   repetitions by `xs.any id` with exact advantage `1 - (1 - (k n : ℝ≥0)⁻¹) ^ count n`,
   proving `(count n : ℝ≥0) / (2 * k n)` linear lower scaling up to `count n ≤ k n` and
   refuting single-sample bounds over any `Within` predicate admitting `xs.any id`.

## Scope

Fixed-parameter concrete hybrid transfers (`#5285`, `#11120`); resource admissibility on
`sequenceSingleDist` is supplied explicitly by the caller via `hwithin`.

## Main definitions

* `Cslib.Crypto.sequenceOrigGame`, `Cslib.Crypto.sequenceReplGame`,
  `Cslib.Crypto.sequenceSingleDist`: `count n`-repetition games and single-sample distinguisher.
* `Cslib.Crypto.SavedPredictionConcrete.savedSampleGame`,
  `Cslib.Crypto.SavedPredictionConcrete.savedReplayGame`: saved-description and live games.
* `Cslib.Crypto.bernoulliFlag`, `Cslib.Crypto.bernoulliAnyDist`: `(k n)⁻¹`-bias bit sampler and
  disjunction distinguisher.

## Main results

* `Cslib.Crypto.sequenceReplicate_indistinguishableWithin_of_reduction_le`,
  `Cslib.Crypto.isPPT_sequenceSingleDist`: concrete `dyadicSize (count n)` hybrid reduction step
  and strict-PPT distinguisher certificate.
* `Cslib.Crypto.SavedPredictionConcrete.savedPrediction_replay_indistinguishableWithin`,
  `Cslib.Crypto.SavedPredictionConcrete.savedPrediction_sample_evaluator_concrete`: `0`-error replay
  and bounded saved-description extraction.
* `Cslib.Crypto.advantage_replicate_any_eq`, `Cslib.Crypto.one_sub_one_sub_inv_pow_ge`,
  `Cslib.Crypto.not_sequenceRepl_indistinguishableWithin_of_lt`: exact `m`-fold amplification
  and linear scaling refutation.
-/

@[expose] public section

namespace Cslib.Crypto

open ProbComp Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section SequenceHybridConcrete

/-- Real/original `count n`-repetition sequence game driven by distinguisher `D`. -/
noncomputable def sequenceOrigGame {α : Type} (orig : ℕ → ProbComp α) (count : ℕ → ℕ)
    (D : ℕ → List α → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (OracleComp.replicate (count n) (orig n) >>= D n)

/-- Replacement `count n`-repetition sequence game driven by distinguisher `D`. -/
noncomputable def sequenceReplGame {α : Type} (repl : ℕ → ProbComp α) (count : ℕ → ℕ)
    (D : ℕ → List α → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (OracleComp.replicate (count n) (repl n) >>= D n)

/-- Single-sample `sequenceTest` distinguisher induced by sequence distinguisher `D`. -/
noncomputable def sequenceSingleDist {α : Type} (repl orig : ℕ → ProbComp α) (count : ℕ → ℕ)
    (D : ℕ → List α → ProbComp Bool) (n : ℕ) (a : α) : ProbComp Bool :=
  sequenceTest (repl n) (orig n) (count n) (D n) a

/-- Conditional concrete reduction step helper (`#5285`, `#11120`): `(SourceWithin, ε)`
single-sample indistinguishability between `orig` and `repl` on `sequenceSingleDist` implies
`dyadicSize (count n) * ε`-indistinguishability of `count n` independent samples. -/
theorem sequenceReplicate_indistinguishableWithin_of_reduction_le
    {α : Type} {SourceResource TargetResource : Type*}
    (repl orig : ℕ → ProbComp α) (count : ℕ → ℕ)
    (SourceWithin : ℕ → SourceResource → (ℕ → α → ProbComp Bool) → Prop)
    (TargetWithin : ℕ → TargetResource → (ℕ → List α → ProbComp Bool) → Prop)
    (mapRes : ℕ → TargetResource → SourceResource)
    (ε : ℕ → SourceResource → ℝ≥0)
    (hsource : Game.IndistinguishableWithin
      (fun S n => ProbComp.eval (orig n >>= S n))
      (fun S n => ProbComp.eval (repl n >>= S n)) SourceWithin ε)
    (hwithin : ∀ n r D, TargetWithin n r D →
      SourceWithin n (mapRes n r) (sequenceSingleDist repl orig count D)) :
    Game.IndistinguishableWithin (sequenceOrigGame orig count) (sequenceReplGame repl count)
      TargetWithin (fun n r => (dyadicSize (count n) : ℝ≥0) * ε n (mapRes n r)) := by
  intro n r D hw
  have heq :
      Game.advantage (sequenceOrigGame orig count D n) (sequenceReplGame repl count D n) =
        (dyadicSize (count n) : ℝ≥0) *
          Game.advantage (ProbComp.eval (orig n >>= sequenceSingleDist repl orig count D n))
            (ProbComp.eval (repl n >>= sequenceSingleDist repl orig count D n)) := by
    simpa only [sequenceOrigGame, sequenceReplGame, sequenceSingleDist, Experiment.advantage,
      distinguishingGame, ProbComp.eval_bind, PMF.monad_bind_eq_bind] using
      sequenceTest_advantage (repl n) (orig n) (count n) (D n)
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (hsource n (mapRes n r) (sequenceSingleDist repl orig count D) (hwithin n r D hw)) zero_le

/-- Uniform strict-PPT certificate for `sequenceSingleDist` over word-encoded sequences. -/
theorem isPPT_sequenceSingleDist
    {repl orig : ℕ → ProbComp (List Bool)} {count : ℕ → ℕ}
    {D : ℕ → List (List Bool) → ProbComp Bool}
    (hrepl : IsPPTOn encUnary encBits repl)
    (horig : IsPPTOn encUnary encBits orig)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hD : IsPPTOn (encProd encUnary (encList encBits)) encBool (fun p => D p.1 p.2)) :
    IsPPT encBool (sequenceSingleDist repl orig count D) := by
  change IsPPTOn (encProd encUnary encBits) encBool
    (fun p => sequenceTest (repl p.1) (orig p.1) (count p.1) (D p.1) p.2)
  have ha := ComputableInPolyTime.fst encUnary encBits
  have htest' : IsPPTOn (encProd (encProd encUnary encBits) (encList encBits)) encBool
      (fun p => D p.1.1 p.2) :=
    hD.preprocess ((ComputableInPolyTime.fst (encProd encUnary encBits) (encList encBits)).fst'.prod
      (ComputableInPolyTime.snd (encProd encUnary encBits) (encList encBits)))
  exact isPPTOn_sequenceTest (hrepl.preprocess ha) (horig.preprocess ha) (hcount.comp ha)
    htest' (ComputableInPolyTime.snd encUnary encBits)

end SequenceHybridConcrete

namespace SavedPredictionConcrete

open SavedPrediction

/-- Game evaluating a fixed predictor `predict` on saved random context from
`SavedPrediction.sample`. -/
noncomputable def savedSampleGame {α : Type} (encoding : α ↪ List Bool) (base : ℕ → List Bool)
    (replacement original : ℕ → ProbComp (α × Bool)) (count : ℕ → ℕ) (c d : ℕ) (width : ℕ → ℕ)
    (predict : List Bool → List Bool → Bool) (obs : ℕ → α) (n : ℕ) : Game :=
  ProbComp.eval
    ((fun code => predict code (encoding (obs n))) <$>
      SavedPrediction.sample encoding (base n) (replacement n) (original n) (count n) c d
        (width n))

/-- Live `bitPredictor ∘ sequenceTest` game matching `SavedPrediction.sample`. -/
noncomputable def savedReplayGame {α : Type} (replacement original : ℕ → ProbComp (α × Bool))
    (count : ℕ → ℕ) (test : ℕ → List (α × Bool) → ProbComp Bool) (obs : ℕ → α) (n : ℕ) : Game :=
  ProbComp.eval (bitPredictor
    (fun trial => sequenceTest (replacement n) (original n) (count n) (test n) (obs n, trial)))

/-- Exact `0`-error `Game.IndistinguishableWithin` equivalence between evaluating a saved
predictor description and replaying the live `sequenceTest` coordinate predictor on any
observation bounded by `width`. -/
theorem savedPrediction_replay_indistinguishableWithin {α : Type} {Resource : Type*}
    (encoding : α ↪ List Bool) (base : ℕ → List Bool)
    (replacement original : ℕ → ProbComp (α × Bool)) (count : ℕ → ℕ) (c d : ℕ)
    (width : ℕ → ℕ) (test : ℕ → List (α × Bool) → ProbComp Bool)
    (raw : ℕ → List Bool → List Bool → List Bool)
    (hrealize : ∀ n values budget,
      c * ((encProd encBits (encLabeledExamples encoding) (base n, values)).length + 1) ^ d ≤
        budget →
      ProbComp.eval (test n values) = (BitString.uniformList budget).map (fun coins =>
        (raw n coins (encProd encBits (encLabeledExamples encoding)
          (base n, values))).headD false))
    (Within : ℕ → Resource → (ℕ → α) → Prop)
    (hwidth : ∀ n r obs, Within n r obs → (encoding (obs n)).length ≤ width n) :
    Game.IndistinguishableWithin
      (fun obs n => savedSampleGame encoding base replacement original count c d width
        (SavedPrediction.evaluate (raw n)) obs n)
      (savedReplayGame replacement original count test) Within (fun _ _ => 0) := by
  intro n r obs hw
  have heq := SavedPrediction.eval_sample encoding (base n) (replacement n) (original n)
    (count n) c d (width n) (test n) (raw n) (hrealize n) (obs n) (hwidth n r obs hw)
  dsimp only
  rw [savedSampleGame, savedReplayGame, heq, Game.advantage_self]

/-- Combined saved-predictor extraction theorem: from a strict-PPT coordinate test and bounded
labeled-example sources, extracts a deterministic polytime `predict`, `0`-error concrete replay
`Game.IndistinguishableWithin`, uniform `SavedPrediction.codeBound` lengths on every sample, and
uniform strict-PPT sampling `IsPPTOn`. -/
theorem savedPrediction_sample_evaluator_concrete {Param α : Type} {input : Param ↪ List Bool}
    {output : α ↪ List Bool} {test : Param → List (α × Bool) → ProbComp Bool}
    (htest : IsPPTOn (encProd input (encLabeledExamples output)) encBool
      (fun pair => test pair.1 pair.2)) :
    ∃ (c d : ℕ) (predict : List Bool → List Bool → Bool),
      ComputableInPolyTime (fun pair => predict pair.1 pair.2) (encProd encBits encBits) encBool ∧
      (∀ (a : Param) (replacement original : ℕ → ProbComp (α × Bool))
        (count width : ℕ → ℕ) {Resource : Type*} (Within : ℕ → Resource → (ℕ → α) → Prop),
        (∀ n r obs, Within n r obs → (output (obs n)).length ≤ width n) →
        Game.IndistinguishableWithin
          (fun obs n => savedSampleGame output (fun _ => input a) replacement original count c d
            width predict obs n)
          (savedReplayGame replacement original count (fun _ => test a)) Within (fun _ _ => 0)) ∧
      (∀ (base : List Bool) (replacement original : ProbComp (α × Bool)) (count width : ℕ),
        (∀ value ∈ (ProbComp.eval replacement).support, (output value.1).length ≤ width) →
        (∀ value ∈ (ProbComp.eval original).support, (output value.1).length ≤ width) →
        ∀ code ∈ (ProbComp.eval (SavedPrediction.sample output base replacement original count c d
          width)).support,
          code.length ≤ SavedPrediction.codeBound base.length count c d width) := by
  obtain ⟨c, d, predict, hpred, hreplay⟩ := SavedPrediction.exists_evaluator htest
  refine ⟨c, d, predict, hpred, ?_, ?_⟩
  · intro a replacement original count width Resource Within hwidth n r obs hw
    dsimp only [savedSampleGame, savedReplayGame]
    rw [hreplay a (replacement n) (original n) (count n) (width n) (obs n) (hwidth n r obs hw),
      Game.advantage_self]
  · intro base replacement original count width hrep horig code hcode
    exact SavedPrediction.length_sample_le output base replacement original count c d width hrep
      horig hcode

end SavedPredictionConcrete

section HybridScalingSharpness

/-- Bit sampler returning `true` with probability `(k n)⁻¹` (`0 < k n`). -/
noncomputable def bernoulliFlag (k : ℕ → ℕ) (n : ℕ) : ProbComp Bool :=
  (fun i => decide (i.val = 0)) <$> ProbComp.unifFin (k n - 1)

/-- Sequence distinguisher returning `true` iff at least one sample is `true`. -/
def bernoulliAnyDist : ℕ → List Bool → ProbComp Bool :=
  fun _ xs => pure (xs.any id)

private theorem eval_bernoulliFlag_false {k : ℕ} (hk : 0 < k) :
    ProbComp.eval ((fun i => decide (i.val = 0)) <$> ProbComp.unifFin (k - 1)) false =
      1 - (k : ℝ≥0∞)⁻¹ := by
  have hsum := PMF.tsum_coe (ProbComp.eval
    ((fun i => decide (i.val = 0)) <$> ProbComp.unifFin (k - 1)))
  rw [tsum_bool] at hsum
  have htrue : ProbComp.eval ((fun i => decide (i.val = 0)) <$> ProbComp.unifFin (k - 1)) true =
      (k : ℝ≥0∞)⁻¹ := by
    simp only [ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply]
    rw [tsum_eq_single (0 : Fin (k - 1 + 1))]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.sub_add_cancel hk]
    · intro i hi
      have hv : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
      simp [hv]
  rw [htrue] at hsum
  exact ENNReal.eq_sub_of_add_eq (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hk.ne')) hsum

private theorem eval_replicate_pure_false_any (m : ℕ) :
    ProbComp.eval (OracleComp.replicate m (pure false : ProbComp Bool) >>=
        fun xs => pure (xs.any id)) =
      PMF.pure false := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def, List.any_cons]
        at ih ⊢
      exact ih

private theorem eval_replicate_bernoulliFlag_any_false {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ProbComp.eval
        (OracleComp.replicate m ((fun i => decide (i.val = 0)) <$> ProbComp.unifFin (k - 1)) >>=
          fun xs => pure (xs.any id)) false =
      (1 - (k : ℝ≥0∞)⁻¹) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have heq :
          (OracleComp.replicate (m + 1)
            ((fun i => decide (i.val = 0)) <$> ProbComp.unifFin (k - 1)) >>=
              fun xs => pure (xs.any id)) =
          (do
            let x ← (fun i => decide (i.val = 0)) <$> ProbComp.unifFin (k - 1)
            let xs ← OracleComp.replicate m
              ((fun i => decide (i.val = 0)) <$> ProbComp.unifFin (k - 1))
            pure (x || xs.any id)) := by
        simp [OracleComp.replicate_succ, List.any_cons]
      rw [heq, ProbComp.eval_bind, PMF.bind_apply, tsum_bool]
      have hfalse :
          ProbComp.eval ((fun i => decide (i.val = 0)) <$> ProbComp.unifFin (k - 1)) false *
            (ProbComp.eval (do
              let xs ← OracleComp.replicate m
                ((fun i => decide (i.val = 0)) <$> ProbComp.unifFin (k - 1))
              pure (false || xs.any id))) false =
          (1 - (k : ℝ≥0∞)⁻¹) * (1 - (k : ℝ≥0∞)⁻¹) ^ m := by
        rw [eval_bernoulliFlag_false hk]
        simp only [Bool.false_or]
        rw [ih]
      have htrue :
          ProbComp.eval ((fun i => decide (i.val = 0)) <$> ProbComp.unifFin (k - 1)) true *
            (ProbComp.eval (do
              let xs ← OracleComp.replicate m
                ((fun i => decide (i.val = 0)) <$> ProbComp.unifFin (k - 1))
              pure (true || xs.any id))) false = 0 := by
        simp
      rw [htrue, add_zero, hfalse, pow_succ']

/-- Exact advantage `(1 - (1 - (k n)⁻¹) ^ count n)` attained by `bernoulliAnyDist` against
`count n` independent samples of `bernoulliFlag k`. -/
theorem advantage_replicate_any_eq (k count : ℕ → ℕ) (hk : ∀ n, 0 < k n) (n : ℕ) :
    Game.advantage (sequenceOrigGame (fun _ => pure false) count bernoulliAnyDist n)
      (sequenceReplGame (bernoulliFlag k) count bernoulliAnyDist n) =
      1 - (1 - (k n : ℝ≥0)⁻¹) ^ count n := by
  have h0 : sequenceOrigGame (fun _ => pure false) count bernoulliAnyDist n = PMF.pure false := by
    dsimp only [sequenceOrigGame, bernoulliAnyDist]
    exact eval_replicate_pure_false_any (count n)
  have hfalse :
      (sequenceReplGame (bernoulliFlag k) count bernoulliAnyDist n) false =
        (1 - (k n : ℝ≥0∞)⁻¹) ^ count n := by
    simpa [sequenceReplGame, bernoulliAnyDist, bernoulliFlag] using
      eval_replicate_bernoulliFlag_any_false (hk n) (count n)
  have hsum := PMF.tsum_coe (sequenceReplGame (bernoulliFlag k) count bernoulliAnyDist n)
  rw [tsum_bool, hfalse] at hsum
  have htrue :
      (sequenceReplGame (bernoulliFlag k) count bernoulliAnyDist n) true =
        1 - (1 - (k n : ℝ≥0∞)⁻¹) ^ count n :=
    ENNReal.eq_sub_of_add_eq (by simp) (by rw [add_comm]; exact hsum)
  have hreal_true :
      Game.succProbability (sequenceReplGame (bernoulliFlag k) count bernoulliAnyDist n) =
        1 - (1 - (k n : ℝ≥0)⁻¹) ^ count n := by
    rw [Game.succProbability, htrue]
    have hpow : (1 - (k n : ℝ≥0∞)⁻¹) ^ count n =
        (((1 - (k n : ℝ≥0)⁻¹) ^ count n : ℝ≥0) : ℝ≥0∞) := by
      simp only [ENNReal.coe_pow, ENNReal.coe_sub, ENNReal.coe_one,
        ENNReal.coe_inv (Nat.cast_ne_zero.mpr (hk n).ne'), ENNReal.coe_natCast]
    rw [hpow, ← ENNReal.coe_one, ← ENNReal.coe_sub, ENNReal.toNNReal_coe]
  rw [Game.advantage, Game.succProbability, h0]
  simp [hreal_true]

private theorem pow_one_sub_le_quad {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    (1 - p) ^ m ≤ 1 - (m : ℝ) * p + ((m : ℝ) * ((m : ℝ) - 1) / 2) * p ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hnonneg : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      calc (1 - p) ^ (m + 1)
          = (1 - p) ^ m * (1 - p) := pow_succ _ m
        _ ≤ (1 - (m : ℝ) * p + ((m : ℝ) * ((m : ℝ) - 1) / 2) * p ^ 2) * (1 - p) :=
            mul_le_mul_of_nonneg_right ih hnonneg
        _ = 1 - ((m + 1 : ℕ) : ℝ) * p +
              (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) * p ^ 2 -
              ((m : ℝ) * ((m : ℝ) - 1) / 2) * p ^ 3 := by
            push_cast
            ring
        _ ≤ 1 - ((m + 1 : ℕ) : ℝ) * p +
              (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) * p ^ 2 := by
            have hcube : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2) * p ^ 3 := by
              cases m with
              | zero => simp
              | succ m' =>
                  have hm1 : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
                  positivity
            linarith

/-- Linear lower bound `m / (2 * k) ≤ 1 - (1 - k⁻¹) ^ m` whenever `m ≤ k` and `0 < k`. -/
theorem one_sub_one_sub_inv_pow_ge {m k : ℕ} (hk : 0 < k) (hm : m ≤ k) :
    (m : ℝ≥0) / (2 * (k : ℝ≥0)) ≤ 1 - (1 - (k : ℝ≥0)⁻¹) ^ m := by
  rw [← NNReal.coe_le_coe]
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hp0 : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr hk0.le
  have hp1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  have hk_cast : (1 - (k : ℝ≥0)⁻¹) ^ m ≤ (1 : ℝ≥0) := pow_le_one' tsub_le_self m
  have hcoe : ((1 - (1 - (k : ℝ≥0)⁻¹) ^ m : ℝ≥0) : ℝ) = 1 - (1 - (k : ℝ)⁻¹) ^ m := by
    have hk1 : (k : ℝ≥0)⁻¹ ≤ 1 := by exact_mod_cast hp1
    push_cast [hk_cast, hk1]
    rfl
  rw [hcoe]
  push_cast
  have hq := pow_one_sub_le_quad hp0 hp1 m
  have hm1 : (m : ℝ) - 1 ≤ k := by
    have : (m : ℝ) ≤ k := Nat.cast_le.mpr hm
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hquad_le : ((m : ℝ) * ((m : ℝ) - 1) / 2) * (k : ℝ)⁻¹ ^ 2 ≤ (m : ℝ) * (k : ℝ)⁻¹ / 2 := by
    calc ((m : ℝ) * ((m : ℝ) - 1) / 2) * (k : ℝ)⁻¹ ^ 2
        = ((m : ℝ) * (k : ℝ)⁻¹ / 2) * (((m : ℝ) - 1) * (k : ℝ)⁻¹) := by ring
      _ ≤ ((m : ℝ) * (k : ℝ)⁻¹ / 2) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← div_eq_mul_inv, div_le_one hk0]
          exact hm1
      _ = (m : ℝ) * (k : ℝ)⁻¹ / 2 := mul_one _
  have hmid : (m : ℝ) / (2 * (k : ℝ)) = (m : ℝ) * (k : ℝ)⁻¹ / 2 := by ring
  rw [hmid]
  linarith

/-- Sharpness refutation for `count n`-fold repetition: any `Within` predicate admitting
`bernoulliAnyDist` cannot satisfy `Game.IndistinguishableWithin` below `(count n) / (2 * k n)`
when `count n ≤ k n` and `0 < k n`. -/
theorem not_sequenceRepl_indistinguishableWithin_of_lt {Resource : Type*}
    (k count : ℕ → ℕ) (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hk : ∀ j, 0 < k j) (hm : count n ≤ k n) (hw : Within n r bernoulliAnyDist)
    (hε : ε n r < (count n : ℝ≥0) / (2 * (k n : ℝ≥0))) :
    ¬ Game.IndistinguishableWithin (sequenceOrigGame (fun _ => pure false) count)
      (sequenceReplGame (bernoulliFlag k) count) Within ε := by
  intro h
  have hadv := h n r bernoulliAnyDist hw
  rw [advantage_replicate_any_eq k count hk n] at hadv
  exact (one_sub_one_sub_inv_pow_ge (hk n) hm |>.trans hadv).not_gt hε

end HybridScalingSharpness

end Cslib.Crypto
