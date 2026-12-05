/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Computational.Commitment
public import CslibFrontier.Crypto.Computational.Commitment.Scheme
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete security bounds for commitment schemes and Naor bit commitments

This module lifts the generic commitment-scheme hiding bound
(`CslibFrontier/Crypto/Computational/Commitment/Scheme.lean`) and Naor's PRG-based bit commitment
binding and hiding bounds (`CslibFrontier/Crypto/Computational/Commitment.lean`) into the concrete
`Game.IndistinguishableWithin` and `Game.SuccWithin` framework
(`CslibFrontier/Crypto/Game/Concrete.lean`):

* **Generic scheme hiding (`Commitment.Scheme`)**: `schemeHiding_indistinguishableWithin` lifts
  `Scheme.advantage_hidingExperiment_le` into `Game.IndistinguishableWithin` over any resource
  budget when key generation fails `PerfectlyHidingAt` with bounded probability.
* **Naor statistical binding (`naorBinding_succWithin`, `naorBindingParallel_succWithin`)**:
  concrete one-shot binding bound `(2 ^ (2 * n) : ℝ≥0) / 2 ^ length n` and `rep`-parallel
  independent binding amplification bound `((2 ^ (2 * n) : ℝ≥0) / 2 ^ length n) ^ rep n` (and
  `(1 / 2 : ℝ≥0) ^ (n * rep n)` when `3 * n ≤ length n`).
* **Naor computational hiding (`naorHiding_indistinguishableWithin_of_reduction_le`)**: conditional
  concrete reduction step helper lifting `advantage_commitmentHidingGame_naorCommit_le` into
  `Game.IndistinguishableWithin`, explicitly scoped per `#5285` / `#11120` (uniform asymptotic
  hiding is `PseudorandomGenerator.naorGenerableStatefulHiding`).
-/

@[expose] public section

namespace Cslib.Crypto.Commitment

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Generic commitment scheme concrete hiding -/

section SchemeHiding

/-- Two-world hiding game for a family of commitment schemes `S` and two-stage adversaries `A`. -/
noncomputable def schemeHidingGame {K M C O σ : ℕ → Type}
    (S : ∀ n, Scheme (K n) (M n) (C n) (O n))
    (A : ∀ n, TwoStage (K n) (MessagePair (M n)) (C n) Bool (σ n))
    (b : Bool) (n : ℕ) : Game :=
  ProbComp.eval ((S n).hidingExperiment (A n) b)

/-- Concrete `(Within, badKeyProb)`-indistinguishability of `schemeHidingGame S` whenever keys
where `bad n k = false` are perfectly hiding at `S n`. Holds for every resource predicate
`Within`. -/
theorem schemeHiding_indistinguishableWithin {K M C O σ : ℕ → Type} {Resource : Type*}
    (S : ∀ n, Scheme (K n) (M n) (C n) (O n))
    (bad : ∀ n, K n → Bool)
    (hperfect : ∀ n k, bad n k = false → (S n).PerfectlyHidingAt k)
    (Within : ℕ → Resource → (∀ n, TwoStage (K n) (MessagePair (M n)) (C n) Bool (σ n)) → Prop) :
    Game.IndistinguishableWithin
      (fun A n => schemeHidingGame S A false n)
      (fun A n => schemeHidingGame S A true n)
      Within
      (fun n _ => Game.succProbability (ProbComp.eval (bad n <$> (S n).keyGen))) := by
  intro n _ A _
  exact (S n).advantage_hidingExperiment_le (bad n) (hperfect n) (A n)

end SchemeHiding

/-! ### Concrete and parallel statistical binding of Naor bit commitments -/

section NaorBindingConcrete

/-- Single-instance statistical binding experiment for `naorCommit generator`: sample a uniform
`length`-bit receiver string `r`, run adversary `A r`, and accept iff `A r` returns two `n`-bit
seeds `(s₀, s₁)` opening the same commitment to `false` and `true`. -/
noncomputable def naorBindingExperiment (generator : List Bool → List Bool) (length n : ℕ)
    (A : List Bool → ProbComp (List Bool × List Bool)) : Experiment := do
  let r ← BitString.sampleList length
  let (s₀, s₁) ← A r
  return decide (s₀.length = n ∧ s₁.length = n ∧
    naorCommit generator r false s₀ = naorCommit generator r true s₁)

/-- `rep`-fold parallel statistical binding experiment: draw `rep` independent `length`-bit
receiver strings and accept iff `A i` finds a valid opening collision on every copy `i`. -/
noncomputable def naorBindingParallelExperiment (generator : List Bool → List Bool) (length n : ℕ)
    (A : ℕ → List Bool → ProbComp (List Bool × List Bool)) : ℕ → Experiment
  | 0 => pure true
  | k + 1 => do
      let r ← BitString.sampleList length
      let (s₀, s₁) ← A k r
      let hit := decide (s₀.length = n ∧ s₁.length = n ∧
        naorCommit generator r false s₀ = naorCommit generator r true s₁)
      if hit then naorBindingParallelExperiment generator length n A k else pure false

private lemma eval_ite_pure_false (c : Bool) (p : Experiment) :
    ProbComp.eval (if c then p else pure false) =
      if c then ProbComp.eval p else PMF.pure false := by
  cases c <;> simp

private lemma binding_hit_eq_false {generator : List Bool → List Bool} {n : ℕ} {r : List Bool}
    (hbind : NaorBinding generator n r) (s₀ s₁ : List Bool) :
    decide (s₀.length = n ∧ s₁.length = n ∧
      naorCommit generator r false s₀ = naorCommit generator r true s₁) = false := by
  simp only [decide_eq_false_iff_not, not_and]
  exact fun hs₀ hs₁ => hbind s₀ s₁ hs₀ hs₁

private lemma naorBindingProb_eq_tsum (generator : List Bool → List Bool) (length : ℕ → ℕ)
    (n : ℕ) :
    naorBindingProb generator length n =
      ∑' r : List Bool, if ¬ NaorBinding generator n r then
        BitString.uniformList (length n) r else 0 := by
  classical
  rw [naorBindingProb, PMF.toOuterMeasure_apply]
  refine tsum_congr fun r => ?_
  by_cases hr : NaorBinding generator n r <;> simp [Set.indicator, hr]

private lemma naorBindingProb_le_one (generator : List Bool → List Bool) (length : ℕ → ℕ)
    (n : ℕ) : naorBindingProb generator length n ≤ 1 := by
  rw [naorBindingProb_eq_tsum, ← PMF.tsum_coe (BitString.uniformList (length n))]
  exact tsum_le_tsum fun r => by by_cases hr : NaorBinding generator n r <;> simp [hr]

private theorem naorBindingParallelExperiment_true_le
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (n : ℕ)
    (A : ℕ → List Bool → ProbComp (List Bool × List Bool)) :
    ∀ k, ProbComp.eval (naorBindingParallelExperiment generator (length n) n A k) true ≤
      naorBindingProb generator length n ^ k
  | 0 => by simp [naorBindingParallelExperiment]
  | k + 1 => by
      classical
      have ih := naorBindingParallelExperiment_true_le generator length n A k
      simp only [naorBindingParallelExperiment, ProbComp.eval_bind, eval_ite_pure_false,
        BitString.eval_sampleList]
      rw [PMF.bind_apply, pow_succ']
      nth_rw 1 [naorBindingProb_eq_tsum]
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun r => ?_
      by_cases hr : NaorBinding generator n r
      · have hhit : ∀ s₀ s₁, decide (s₀.length = n ∧ s₁.length = n ∧
            naorCommit generator r false s₀ = naorCommit generator r true s₁) = false :=
          binding_hit_eq_false hr
        simp only [hr, not_true_eq_false, ↓reduceIte, zero_mul, hhit, Bool.false_eq_true,
          PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, mul_zero, le_refl]
      · simp only [hr, not_false_eq_true, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [PMF.bind_apply, ← one_mul (naorBindingProb generator length n ^ k),
          ← PMF.tsum_coe (ProbComp.eval (A k r)), ← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun ⟨s₀, s₁⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
        split_ifs
        · exact ih
        · simp

/-- Single-instance Naor binding failure probability is bounded by
`naorBindingError generator length n`. -/
theorem succProbability_naorBindingExperiment_le
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (n : ℕ)
    (A : List Bool → ProbComp (List Bool × List Bool)) :
    Experiment.succProbability (naorBindingExperiment generator (length n) n A) ≤
      naorBindingError generator length n := by
  have h1 : ProbComp.eval (naorBindingExperiment generator (length n) n A) true =
      ProbComp.eval (naorBindingParallelExperiment generator (length n) n (fun _ => A) 1) true := by
    simp only [naorBindingExperiment, naorBindingParallelExperiment, ProbComp.eval_bind,
      ProbComp.eval_pure, eval_ite_pure_false, BitString.eval_sampleList]
    refine congrArg (fun f => (BitString.uniformList (length n)).bind f true) (funext fun r => ?_)
    refine congrArg (fun g => (ProbComp.eval (A r)).bind g) (funext fun ⟨s₀, s₁⟩ => ?_)
    cases decide (s₀.length = n ∧ s₁.length = n ∧
      naorCommit generator r false s₀ = naorCommit generator r true s₁) <;> rfl
  have hle : ProbComp.eval (naorBindingExperiment generator (length n) n A) true ≤
      naorBindingProb generator length n :=
    h1 ▸ (naorBindingParallelExperiment_true_le generator length n (fun _ => A) 1).trans_eq
      (pow_one _)
  have hfin : naorBindingProb generator length n ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (naorBindingProb_le_one generator length n)
  rw [← ENNReal.coe_le_coe]
  simpa only [Experiment.succProbability, Game.succProbability, naorBindingError,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_toNNReal hfin] using hle

/-- Parallel `rep`-fold Naor binding failure probability is bounded by
`(naorBindingError generator length n) ^ rep`. -/
theorem succProbability_naorBindingParallelExperiment_le
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (n rep : ℕ)
    (A : ℕ → List Bool → ProbComp (List Bool × List Bool)) :
    Experiment.succProbability
        (naorBindingParallelExperiment generator (length n) n A rep) ≤
      (naorBindingError generator length n) ^ rep := by
  have hfin : naorBindingProb generator length n ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (naorBindingProb_le_one generator length n)
  rw [← ENNReal.coe_le_coe]
  simpa only [Experiment.succProbability, Game.succProbability, naorBindingError,
    ENNReal.coe_pow, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ENNReal.coe_toNNReal hfin] using
    naorBindingParallelExperiment_true_le generator length n A rep

private lemma naorBindingError_le_div {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ s, (generator s).length = length s.length) (n : ℕ) :
    naorBindingError generator length n ≤ (2 ^ (2 * n) : ℝ≥0) / 2 ^ length n := by
  have hfin : naorBindingProb generator length n ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (naorBindingProb_le_one generator length n)
  rw [← ENNReal.coe_le_coe, naorBindingError, ENNReal.coe_toNNReal hfin]
  have hdiv : (((2 ^ (2 * n) : ℝ≥0) / 2 ^ length n : ℝ≥0) : ℝ≥0∞) =
      (2 ^ (2 * n) : ℝ≥0∞) / 2 ^ length n := by
    simp [ENNReal.coe_div]
  exact (naorBindingProb_le hlen n).trans_eq hdiv.symm

/-- Concrete single-instance `SuccWithin` binding bound `(2 ^ (2 * n) : ℝ≥0) / 2 ^ length n` for
`naorCommit generator`. -/
theorem naorBinding_succWithin {Resource : Type*}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ s, (generator s).length = length s.length)
    (Within : ℕ → Resource → (∀ _ : ℕ, List Bool → ProbComp (List Bool × List Bool)) → Prop) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (naorBindingExperiment generator (length n) n (A n)))
      Within (fun n _ => (2 ^ (2 * n) : ℝ≥0) / 2 ^ length n) :=
  fun n _ A _ => (succProbability_naorBindingExperiment_le generator length n (A n)).trans
    (naorBindingError_le_div hlen n)

/-- Concrete `rep n`-parallel `SuccWithin` binding amplification bound
`((2 ^ (2 * n) : ℝ≥0) / 2 ^ length n) ^ rep n` for `naorCommit generator`. -/
theorem naorBindingParallel_succWithin {Resource : Type*}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ s, (generator s).length = length s.length) (rep : ℕ → ℕ)
    (Within : ℕ → Resource → (∀ _ : ℕ, ℕ → List Bool → ProbComp (List Bool × List Bool)) → Prop) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (naorBindingParallelExperiment generator (length n) n (A n) (rep n)))
      Within (fun n _ => ((2 ^ (2 * n) : ℝ≥0) / 2 ^ length n) ^ rep n) :=
  fun n _ A _ =>
    (succProbability_naorBindingParallelExperiment_le generator length n (rep n) (A n)).trans
      (pow_le_pow_left' (naorBindingError_le_div hlen n) _)

/-- When `3 * n ≤ length n`, `rep n`-parallel Naor binding succeeds with probability at most
`(1 / 2 : ℝ≥0) ^ (n * rep n)`. -/
theorem naorBindingParallel_threeMul_succWithin {Resource : Type*}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ s, (generator s).length = length s.length)
    (hstretch : ∀ n, 3 * n ≤ length n) (rep : ℕ → ℕ)
    (Within : ℕ → Resource → (∀ _ : ℕ, ℕ → List Bool → ProbComp (List Bool × List Bool)) → Prop) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (naorBindingParallelExperiment generator (length n) n (A n) (rep n)))
      Within (fun n _ => (1 / 2 : ℝ≥0) ^ (n * rep n)) := by
  intro n _ A _
  calc Experiment.succProbability
        (naorBindingParallelExperiment generator (length n) n (A n) (rep n))
      ≤ (naorBindingError generator length n) ^ rep n :=
        succProbability_naorBindingParallelExperiment_le generator length n (rep n) (A n)
    _ ≤ ((1 / 2 : ℝ≥0) ^ n) ^ rep n :=
        pow_le_pow_left' (naorBindingError_le_of_three_mul hlen n (hstretch n)) _
    _ = (1 / 2 : ℝ≥0) ^ (n * rep n) := by rw [← pow_mul]

end NaorBindingConcrete

/-! ### Conditional concrete reduction step for Naor hiding -/

section NaorHidingConcrete

/-- Two-world hiding game for `naorCommit generator` against stateful `CommitmentReceiver`
families parameterized by `n` (with auxiliary input family `aux`). -/
noncomputable def naorHidingGame (generator : List Bool → List Bool)
    (aux : ℕ → List Bool)
    (receiver : ℕ → CommitmentReceiver) (b : Bool) (n : ℕ) : Game :=
  ProbComp.eval (commitmentHidingGame (naorCommit generator) (receiver n) (aux n) b n)

/-- Conditional concrete reduction step helper (explicitly documenting `#5285` / `#11120`
finite-transfer scope): lifts `advantage_commitmentHidingGame_naorCommit_le` into
`Game.IndistinguishableWithin` for `naorCommit generator` relative to a caller-supplied concrete
PRG distinguishing bound `εPRG` on `naorReceiverDistinguisher`. Uniform asymptotic hiding is
`PseudorandomGenerator.naorGenerableStatefulHiding` (`Commitment.lean`). -/
theorem naorHiding_indistinguishableWithin_of_reduction_le {Resource : Type*}
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (aux : ℕ → List Bool)
    (Within : ℕ → Resource → (∀ _ : ℕ, CommitmentReceiver) → Prop)
    (εPRG : ℕ → Resource → ℝ≥0)
    (hPRG : ∀ n r (receiver : ∀ _ : ℕ, CommitmentReceiver) (bit : Bool), Within n r receiver →
      Game.advantage
        (distinguishingGame (generatorEnsemble generator n)
          (fun pad => naorReceiverDistinguisher (receiver n) bit ((n, aux n), pad)))
        (distinguishingGame (BitString.uniformList (length n))
          (fun pad => naorReceiverDistinguisher (receiver n) bit ((n, aux n), pad))) ≤
        εPRG n r) :
    Game.IndistinguishableWithin
      (fun receiver n => naorHidingGame generator aux receiver false n)
      (fun receiver n => naorHidingGame generator aux receiver true n)
      Within (fun n r => 2 * εPRG n r) := by
  intro n r receiver hW
  have hle := advantage_commitmentHidingGame_naorCommit_le generator (length n)
    (receiver n) (aux n) n
  have h1 := hPRG n r receiver false hW
  have h2 := hPRG n r receiver true hW
  simpa [two_mul, naorHidingGame] using hle.trans (add_le_add h1 h2)

end NaorHidingConcrete

end Cslib.Crypto.Commitment
