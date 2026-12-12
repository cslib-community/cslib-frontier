/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Protocols.Signcryption
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete completeness-failure and two-fork discrete-log bounds for Zheng signcryption

Builds pointwise concrete completeness-failure bounds and two-fork discrete-log extraction bounds
over `Cslib.Crypto.Protocols.Signcryption` (`SDSS1` and `SDSS2`):

1. **Concrete randomized completeness-failure bounds (`≤ 2 * q⁻¹`):**
   Over independent uniform sender secret key `xA` and ephemeral `k` in `ZMod q` (`[Fact q.Prime]`),
   `SDSS1` unsigncryption fails with probability at most `2 * q⁻¹`
   (`succProbability_sdss1CompleteFailExperiment_le`), and `SDSS2` unsigncryption fails with
   probability at most `2 * q⁻¹` whenever `H (k • (xB • g)) m ≠ 0` for nonzero `k`
   (`succProbability_sdss2CompleteFailExperiment_le`).
2. **Pointwise Discrete-Log -> two-fork extraction inequalities:**
   Using `ForkTranscript` and `extractSK1` / `extractSK2` (`sdss1ExtractDLAdversary`,
   `sdss2ExtractDLAdversary`), whenever `xB ≠ 0`, `Fact q.Prime`, and the winning event explicitly
   requires `g ≠ 0` (preventing degeneracy at `g = 0`), the two-fork success probability in
   `sdss1ForkExperiment` / `sdss2ForkExperiment` is bounded pointwise by `Cslib.Crypto.dlAdvantage`
   (`succProbability_sdss1ForkExperiment_le`, `succProbability_sdss2ForkExperiment_le`).

## Scope

Fixed-group concrete experiments (`ProbComp`); random-oracle rewinding and full adaptive EUF-CMA /
IND-CCA2 games are out of scope (`#5293`). The certified word-level two-fork discrete-log
extractors (`sdss1ExtractDLAdversaryWord`, `sdss2ExtractDLAdversaryWord`) and asymptotic
`PrimeOrderGroupFamily.DiscreteLog` extraction steps are in
`CslibFrontier/Crypto/Protocols/Signcryption/Security.lean`. Note `sdss1ForkExperiment` and
`sdss2ForkExperiment` check `g ≠ 0` in the winning condition (matching
`ProxySignature.dlogRecoveryGame`) so `g = 0` cannot vacuously match DL challenges.

## Main definitions

* `Cslib.Crypto.Protocols.Signcryption.ForkTranscript`: named `(r₁, s₁, r₂, s₂)` transcript
  structure for two-fork signcryption adversaries.
* `Cslib.Crypto.Protocols.Signcryption.sdss1CompleteFailExperiment`,
  `Cslib.Crypto.Protocols.Signcryption.sdss2CompleteFailExperiment`: randomized completeness-failure
  experiments over uniform `(k, xA)`.
* `Cslib.Crypto.Protocols.Signcryption.sdss1ForkExperiment`,
  `Cslib.Crypto.Protocols.Signcryption.sdss2ForkExperiment`,
  `Cslib.Crypto.Protocols.Signcryption.sdss1ExtractDLAdversary`,
  `Cslib.Crypto.Protocols.Signcryption.sdss2ExtractDLAdversary`: two-fork experiments and
  discrete-log extractors.

## Main results

* `Cslib.Crypto.Protocols.Signcryption.succProbability_sdss1CompleteFailExperiment_le`,
  `Cslib.Crypto.Protocols.Signcryption.succProbability_sdss2CompleteFailExperiment_le`:
  `≤ 2 * q⁻¹` completeness-failure bounds over uniform `(k, xA)`.
* `Cslib.Crypto.Protocols.Signcryption.succProbability_sdss1ForkExperiment_le`,
  `Cslib.Crypto.Protocols.Signcryption.succProbability_sdss2ForkExperiment_le`: pointwise
  `dlAdvantage` upper bounds on two-fork key recovery when `xB ≠ 0`.
-/

public section

namespace Cslib.Crypto.Protocols.Signcryption

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-- Adversarial transcript pair `(r₁, s₁, r₂, s₂)` for two-fork signcryption extraction. -/
@[ext] structure ForkTranscript (q : ℕ) where
  /-- First commitment hash scalar `r₁`. -/
  r₁ : ZMod q
  /-- First signature scalar `s₁`. -/
  s₁ : ZMod q
  /-- Second commitment hash scalar `r₂`. -/
  r₂ : ZMod q
  /-- Second signature scalar `s₂`. -/
  s₂ : ZMod q

section CompletenessFailure

/-- Randomized `SDSS1` completeness-failure experiment over independent uniform `(k, xA)`. -/
noncomputable def sdss1CompleteFailExperiment {q : ℕ} [NeZero q] {G M : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup M] [DecidableEq M]
    (H : G → M → ZMod q) (kdf : G → M) (g : G) (xB : ZMod q) (m : M) : Experiment := do
  let k ← $ᵗ ZMod q
  let xA ← $ᵗ ZMod q
  return decide (unsigncrypt1 H kdf g (xA • g) xB (signcrypt1 H kdf (xB • g) xA k m) ≠ some m)

/-- Unfolding equation for `sdss1CompleteFailExperiment`. -/
theorem sdss1CompleteFailExperiment_eq {q : ℕ} [NeZero q] {G M : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup M] [DecidableEq M]
    (H : G → M → ZMod q) (kdf : G → M) (g : G) (xB : ZMod q) (m : M) :
    sdss1CompleteFailExperiment H kdf g xB m = (do
      let k ← $ᵗ ZMod q
      let xA ← $ᵗ ZMod q
      return decide
        (unsigncrypt1 H kdf g (xA • g) xB (signcrypt1 H kdf (xB • g) xA k m) ≠ some m)) := by
  simp only [sdss1CompleteFailExperiment]

/-- Randomized `SDSS2` completeness-failure experiment over independent uniform `(k, xA)`. -/
noncomputable def sdss2CompleteFailExperiment {q : ℕ} [NeZero q] {G M : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup M] [DecidableEq M]
    (H : G → M → ZMod q) (kdf : G → M) (g : G) (xB : ZMod q) (m : M) : Experiment := do
  let k ← $ᵗ ZMod q
  let xA ← $ᵗ ZMod q
  return decide (unsigncrypt2 H kdf g (xA • g) xB (signcrypt2 H kdf (xB • g) xA k m) ≠ some m)

/-- Unfolding equation for `sdss2CompleteFailExperiment`. -/
theorem sdss2CompleteFailExperiment_eq {q : ℕ} [NeZero q] {G M : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup M] [DecidableEq M]
    (H : G → M → ZMod q) (kdf : G → M) (g : G) (xB : ZMod q) (m : M) :
    sdss2CompleteFailExperiment H kdf g xB m = (do
      let k ← $ᵗ ZMod q
      let xA ← $ᵗ ZMod q
      return decide
        (unsigncrypt2 H kdf g (xA • g) xB (signcrypt2 H kdf (xB • g) xA k m) ≠ some m)) := by
  simp only [sdss2CompleteFailExperiment]

private theorem uniform_pred_le_two_inv (q : ℕ) [NeZero q] (bad : ZMod q → ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun k =>
      (PMF.uniformOfFintype (ZMod q)).map fun xA =>
        decide (k = 0 ∨ xA = bad k)) true ≤ (q : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ := by
  have hsplit :
      ((PMF.uniformOfFintype (ZMod q)).bind fun k =>
          (PMF.uniformOfFintype (ZMod q)).map fun xA => decide (k = 0 ∨ xA = bad k)) true ≤
        ((PMF.uniformOfFintype (ZMod q)).bind fun k => PMF.pure (decide (k = 0))) true +
          ((PMF.uniformOfFintype (ZMod q)).bind fun k =>
            (PMF.uniformOfFintype (ZMod q)).map fun xA => decide (xA = bad k)) true := by
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun k _ => ?_
    by_cases hk : k = 0
    · simp only [hk, decide_true, PMF.pure_apply, ↓reduceIte]
      exact (PMF.coe_le_one _ true).trans le_self_add
    · simp only [hk, false_or]
      exact le_add_of_nonneg_left bot_le
  have h1 :
      ((PMF.uniformOfFintype (ZMod q)).bind fun k => PMF.pure (decide (k = 0))) true =
        (q : ℝ≥0∞)⁻¹ := by
    rw [Probability.PMF.bind_pure_decide_eq_apply_true' (PMF.uniformOfFintype (ZMod q)) 0,
      PMF.uniformOfFintype_apply, ZMod.card]
  have h2 :
      ((PMF.uniformOfFintype (ZMod q)).bind fun k =>
          (PMF.uniformOfFintype (ZMod q)).map fun xA => decide (xA = bad k)) true ≤
        (q : ℝ≥0∞)⁻¹ := by
    refine Probability.PMF.bind_apply_le_on_support _ fun k _ => ?_
    rw [Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ZMod.card]
  exact hsplit.trans (add_le_add h1.le h2)

private theorem succProbability_completeFail_le (q : ℕ) [NeZero q]
    (fail : ZMod q → ZMod q → Bool) (bad : ZMod q → ZMod q)
    (hok : ∀ k xA, k ≠ 0 → xA ≠ bad k → fail k xA = false) :
    Experiment.succProbability (do
        let k ← $ᵗ ZMod q
        let xA ← $ᵗ ZMod q
        return fail k xA) ≤
      (2 : ℝ≥0) * (q : ℝ≥0)⁻¹ := by
  have hle :
      (ProbComp.eval (do
          let k ← $ᵗ ZMod q
          let xA ← $ᵗ ZMod q
          return fail k xA)) true ≤
        ((PMF.uniformOfFintype (ZMod q)).bind fun k =>
          (PMF.uniformOfFintype (ZMod q)).map fun xA => decide (k = 0 ∨ xA = bad k)) true := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun k _ => ?_
    change ((PMF.uniformOfFintype (ZMod q)).map (fail k)) true ≤
      ((PMF.uniformOfFintype (ZMod q)).map fun xA => decide (k = 0 ∨ xA = bad k)) true
    refine Probability.PMF.map_true_mono _ fun xA _ hxA => ?_
    rw [decide_eq_true_eq]
    by_contra hnot
    rw [not_or] at hnot
    exact Bool.false_ne_true ((hok k xA hnot.1 hnot.2).symm.trans hxA)
  ennreal_to_nnreal [Experiment.succProbability, Game.succProbability, two_mul] using
    hle.trans (uniform_pred_le_two_inv q bad)

/-- Unconditional `2 * q⁻¹` completeness-failure bound for `SDSS1` over uniform `(k, xA)`. -/
theorem succProbability_sdss1CompleteFailExperiment_le {q : ℕ} [Fact q.Prime] {G M : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup M] [DecidableEq M]
    (H : G → M → ZMod q) (kdf : G → M) (g : G) (xB : ZMod q) (m : M) :
    Experiment.succProbability (sdss1CompleteFailExperiment H kdf g xB m) ≤
      (2 : ℝ≥0) * (q : ℝ≥0)⁻¹ := by
  refine succProbability_completeFail_le q _ (fun k => -(H (k • (xB • g)) m)) fun k xA hk hx => ?_
  have hden : H (k • (xB • g)) m + xA ≠ 0 := fun h => hx (eq_neg_of_add_eq_zero_right h)
  simp [unsigncrypt1_signcrypt1 H kdf g xA xB k m hk hden]

/-- Concrete `2 * q⁻¹` completeness-failure bound for `SDSS2` over uniform `(k, xA)` whenever
`H (k • (xB • g)) m ≠ 0` for every nonzero `k`. -/
theorem succProbability_sdss2CompleteFailExperiment_le {q : ℕ} [Fact q.Prime] {G M : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup M] [DecidableEq M]
    (H : G → M → ZMod q) (kdf : G → M) (g : G) (xB : ZMod q) (m : M)
    (hH : ∀ k : ZMod q, k ≠ 0 → H (k • (xB • g)) m ≠ 0) :
    Experiment.succProbability (sdss2CompleteFailExperiment H kdf g xB m) ≤
      (2 : ℝ≥0) * (q : ℝ≥0)⁻¹ := by
  refine succProbability_completeFail_le q _ (fun k => -((H (k • (xB • g)) m)⁻¹))
    fun k xA hk hx => ?_
  have hden : 1 + xA * H (k • (xB • g)) m ≠ 0 := by
    intro h
    apply hx
    have h1 := congrArg (· * (H (k • (xB • g)) m)⁻¹) (eq_neg_of_add_eq_zero_right h)
    rwa [mul_assoc, mul_inv_cancel₀ (hH k hk), mul_one, neg_mul, one_mul] at h1
  simp [unsigncrypt2_signcrypt2 H kdf g xA xB k m hk (hH k hk) hden]

end CompletenessFailure

section TwoForkDL

/-- `SDSS1` two-fork experiment: draw `x ← ZMod q` and check `(g ≠ 0)`, distinct `s₁ ≠ s₂`, and
equal `recoverKey1` values. -/
noncomputable def sdss1ForkExperiment {q : ℕ} [NeZero q] {G : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (g : G) (xB : ZMod q) (A : G → ProbComp (ForkTranscript q)) : Experiment := do
  let x ← $ᵗ ZMod q
  let tr ← A (x • g)
  return decide
    (g ≠ 0 ∧ recoverKey1 g (x • g) xB tr.r₁ tr.s₁ = recoverKey1 g (x • g) xB tr.r₂ tr.s₂ ∧
      tr.s₁ ≠ tr.s₂)

/-- Unfolding equation for `sdss1ForkExperiment`. -/
theorem sdss1ForkExperiment_eq {q : ℕ} [NeZero q] {G : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (g : G) (xB : ZMod q) (A : G → ProbComp (ForkTranscript q)) :
    sdss1ForkExperiment g xB A = (do
      let x ← $ᵗ ZMod q
      let tr ← A (x • g)
      return decide
        (g ≠ 0 ∧ recoverKey1 g (x • g) xB tr.r₁ tr.s₁ = recoverKey1 g (x • g) xB tr.r₂ tr.s₂ ∧
          tr.s₁ ≠ tr.s₂)) := by
  simp only [sdss1ForkExperiment]

/-- `SDSS2` two-fork experiment: draw `x ← ZMod q` and check `(g ≠ 0)`, `s₁ * r₁ ≠ s₂ * r₂`, and
equal `recoverKey2` values. -/
noncomputable def sdss2ForkExperiment {q : ℕ} [NeZero q] {G : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (g : G) (xB : ZMod q) (A : G → ProbComp (ForkTranscript q)) : Experiment := do
  let x ← $ᵗ ZMod q
  let tr ← A (x • g)
  return decide
    (g ≠ 0 ∧ recoverKey2 g (x • g) xB tr.r₁ tr.s₁ = recoverKey2 g (x • g) xB tr.r₂ tr.s₂ ∧
      tr.s₁ * tr.r₁ ≠ tr.s₂ * tr.r₂)

/-- Unfolding equation for `sdss2ForkExperiment`. -/
theorem sdss2ForkExperiment_eq {q : ℕ} [NeZero q] {G : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (g : G) (xB : ZMod q) (A : G → ProbComp (ForkTranscript q)) :
    sdss2ForkExperiment g xB A = (do
      let x ← $ᵗ ZMod q
      let tr ← A (x • g)
      return decide
        (g ≠ 0 ∧ recoverKey2 g (x • g) xB tr.r₁ tr.s₁ = recoverKey2 g (x • g) xB tr.r₂ tr.s₂ ∧
          tr.s₁ * tr.r₁ ≠ tr.s₂ * tr.r₂)) := by
  simp only [sdss2ForkExperiment]

/-- Fixed-group discrete-log extractor induced by an `SDSS1` two-fork adversary via `extractSK1`
(certified at the word level via `Cslib.Crypto.Protocols.Signcryption.sdss1ExtractDLAdversaryWord`
in `CslibFrontier/Crypto/Protocols/Signcryption/Security.lean`). -/
@[expose] def sdss1ExtractDLAdversary {q : ℕ} {G : Type}
    (A : G → ProbComp (ForkTranscript q)) (yA : G) : ProbComp (ZMod q) := do
  let tr ← A yA
  return extractSK1 tr.r₁ tr.s₁ tr.r₂ tr.s₂

/-- Fixed-group discrete-log extractor induced by an `SDSS2` two-fork adversary via `extractSK2`
(certified at the word level via `Cslib.Crypto.Protocols.Signcryption.sdss2ExtractDLAdversaryWord`
in `CslibFrontier/Crypto/Protocols/Signcryption/Security.lean`). -/
@[expose] def sdss2ExtractDLAdversary {q : ℕ} {G : Type}
    (A : G → ProbComp (ForkTranscript q)) (yA : G) : ProbComp (ZMod q) := do
  let tr ← A yA
  return extractSK2 tr.r₁ tr.s₁ tr.r₂ tr.s₂

private theorem succProbability_forkExperiment_le_dl {q : ℕ} [Fact q.Prime] {G : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (g : G) (cond : G → ForkTranscript q → Prop) [∀ y tr, Decidable (cond y tr)]
    (extract : ForkTranscript q → ZMod q)
    (hextract : ∀ y tr, cond y tr → extract tr • g = y)
    (A : G → ProbComp (ForkTranscript q)) :
    Experiment.succProbability (do
        let x ← $ᵗ ZMod q
        let tr ← A (x • g)
        return decide (g ≠ 0 ∧ cond (x • g) tr)) ≤
      dlAdvantage q g (fun y => do let tr ← A y; return extract tr) := by
  unfold dlAdvantage Experiment.succProbability
  refine Game.succProbability_mono ?_
  simp only [dlExperiment, dlChallenge, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun x _ => ?_
  change ((ProbComp.eval (A (x • g))).map fun tr => decide (g ≠ 0 ∧ cond (x • g) tr)) true ≤
    ((ProbComp.eval (A (x • g))).map fun tr => decide (extract tr = x)) true
  refine Probability.PMF.map_true_mono _ fun tr _ hwin => ?_
  rw [decide_eq_true_eq] at hwin ⊢
  exact smul_left_injective (ZMod q) hwin.1 (hextract (x • g) tr hwin.2)

/-- Pointwise `SDSS1` two-fork discrete-log bound (fixed-group step; see
`Cslib.Crypto.Protocols.Signcryption.DiscreteLog.negligible_sdss1ForkGame` in
`CslibFrontier/Crypto/Protocols/Signcryption/Security.lean` for the word-level asymptotic step):
when `xB ≠ 0`, `sdss1ForkExperiment` succeeds with probability at most
`dlAdvantage q g (sdss1ExtractDLAdversary A)`. -/
theorem succProbability_sdss1ForkExperiment_le {q : ℕ} [Fact q.Prime] {G : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (g : G) (xB : ZMod q) (hxB : xB ≠ 0) (A : G → ProbComp (ForkTranscript q)) :
    Experiment.succProbability (sdss1ForkExperiment g xB A) ≤
      dlAdvantage q g (sdss1ExtractDLAdversary A) :=
  succProbability_forkExperiment_le_dl g
    (fun yA tr => recoverKey1 g yA xB tr.r₁ tr.s₁ = recoverKey1 g yA xB tr.r₂ tr.s₂ ∧
      tr.s₁ ≠ tr.s₂)
    (fun tr => extractSK1 tr.r₁ tr.s₁ tr.r₂ tr.s₂)
    (fun _ _ ⟨heq, hs⟩ => extractSK1_smul_eq hxB hs heq) A

/-- Pointwise `SDSS2` two-fork discrete-log bound (fixed-group step; see
`Cslib.Crypto.Protocols.Signcryption.DiscreteLog.negligible_sdss2ForkGame` in
`CslibFrontier/Crypto/Protocols/Signcryption/Security.lean` for the word-level asymptotic step):
when `xB ≠ 0`, `sdss2ForkExperiment` succeeds with probability at most
`dlAdvantage q g (sdss2ExtractDLAdversary A)`. -/
theorem succProbability_sdss2ForkExperiment_le {q : ℕ} [Fact q.Prime] {G : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (g : G) (xB : ZMod q) (hxB : xB ≠ 0) (A : G → ProbComp (ForkTranscript q)) :
    Experiment.succProbability (sdss2ForkExperiment g xB A) ≤
      dlAdvantage q g (sdss2ExtractDLAdversary A) :=
  succProbability_forkExperiment_le_dl g
    (fun yA tr => recoverKey2 g yA xB tr.r₁ tr.s₁ = recoverKey2 g yA xB tr.r₂ tr.s₂ ∧
      tr.s₁ * tr.r₁ ≠ tr.s₂ * tr.r₂)
    (fun tr => extractSK2 tr.r₁ tr.s₁ tr.r₂ tr.s₂)
    (fun _ _ ⟨heq, hsr⟩ => extractSK2_smul_eq hxB hsr heq) A

end TwoForkDL

end Cslib.Crypto.Protocols.Signcryption
