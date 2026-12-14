/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.Hybrid.Sequence
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator.LFSR
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator.ModReduction
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator.NextBit
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator.Parallel
public import CslibFrontier.Crypto.Game.StageControl
public import CslibFrontier.Crypto.Game.TwoStageControl
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# Concrete Finite-Control Security Bounds and Refutations for PRGs

Quantitative finite-control `(t, ε)` security bounds, concrete reductions, asymptotic recovery, and
unconditional advantage lower-bound refutations for `PseudorandomGenerator` and its constructions
in `PseudorandomGenerator/`:

* **Finite-control wrappers & asymptotic recovery (Section 1):** explicit `ControlProfile` bounds
  for preprocessing (`prepareControlProfile`), postprocessing (`postprocessControlProfile`), and
  one-call randomized reductions (`oneCallControlProfile`), plus `WithinTwoStageNextBitControl` and
  `WithinControlTimeUpTo` recovery (`prg_indistinguishable_of_controlWithin`,
  `prg_indistinguishable_of_withinControlTimeUpTo`,
  `nextBitExperiment_indistinguishable_of_controlWithin`).
* **Modular reduction (Section 2, [BonehShoup2023], Ex. 3.2–3.3, pp. 86–87):** finite-control
  lift of `modDistinguisher` (`exists_withinControlProfile_modDistinguisher`), explicit error
  surface `modWordControlError` with `< 1` regime helper, concrete bound
  `modWord_indistinguishableWithin_of_control`, and asymptotic recovery.
* **Next-bit unpredictability (Section 3, [BonehShoup2023], Thm. 3.3, pp. 64–67):** concrete
  finite-control equivalence between PRG indistinguishability and both random-index prediction
  (`NextBitUnpredictableRandomIndex`, factor `2` / `length n`) and two-stage next-bit prediction
  (`NextBitUnpredictable`, factor `1` / `dyadicSize (length n - 1)`).
* **Parallel composition (Section 4, [BonehShoup2023], Thm. 3.2, pp. 54–59):** explicit
  `parallelDistinguisher` wrapping `sequenceTest`, uniform strict-PPT and finite-control
  `ControlProfile` certificates (`isPPT_parallelDistinguisher`,
  `exists_withinControlProfile_parallelDistinguisher`), and concrete error surface
  `parallelControlError`.
* **Concrete breaks & stretch separations (Section 5):** unconditional finite-control refutations
  for LFSRs (`not_prg_controlWithin_lfsr`, `not_prg_withinControlTimeUpTo_lfsr` at `1 / 2`),
  trailing zero-bit appending (`padZeroBit` at `1 / 2`, both single-stage and two-stage),
  modular reduction overflow (`2 ^ L n ≤ m n` via `modOverflowDistinguisher` with exact advantage
  `1 - 2 ^ L n / m n`), and the non-stretching identity `id` vs stretching `constZeroGenerator`
  separation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 3.4, 3.6, and 3.11.
* [O. Goldreich, *Foundations of Cryptography: Volume 1, Basic Tools*][Goldreich1998Fragments],
  Definitions 3.2.2 and 3.3.2.
-/

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

section PublicDefs

public section

/-! ### Section 1: Finite-Control Profiles and Two-Stage Next-Bit Schedules -/

/-- Step schedule achieved by preprocessing an input via a `gluePoly c d` routine ahead of a
subroutine with step profile `t`. -/
@[expose] def prepareSteps (c d : ℕ) (t : ℕ → ℕ) (m : ℕ) : ℕ :=
  2 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4

/-- Finite-control profile lifted across polynomial-time input preprocessing. -/
@[expose] def prepareControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := prepareSteps c d B.profile

/-- Step schedule achieved by keeping the input around a subroutine with step profile `t` and
applying a `gluePoly c d` pure postprocessor. -/
@[expose] def postprocessSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (fun m => gluePoly c d m + stepEnvelope t m) (gluePoly c d)

/-- Finite-control profile lifted across pure polynomial-time postprocessing. -/
@[expose] def postprocessControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := postprocessSteps c d B.profile

/-- Step schedule achieved by sampling auxiliary randomness, preprocessing one subroutine call,
and pure postprocessing. -/
@[expose] def oneCallControlSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  samplePrepareSteps c d (postprocessSteps c d (prepareSteps c d t))

/-- Finite-control profile lifted across a one-call randomized reduction wrapper. -/
@[expose] def oneCallControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := oneCallControlSteps c d B.profile

/-- Two-stage finite-control profiles for a `TwoStage Unit ℕ (List Bool) Bool σ` next-bit
adversary. -/
structure TwoStageNextBitControlProfile where
  /-- Stage-1 (`choose`) finite-control profile. -/
  choose : ControlProfile
  /-- Stage-2 (`guess`) finite-control profile. -/
  guess : ControlProfile

/-- Predicate asserting that both stage step schedules of `B` are polynomially bounded. -/
@[expose] def TwoStageNextBitControlProfile.IsPolynomial
    (B : TwoStageNextBitControlProfile) : Prop :=
  PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile

/-- Finite-control admissibility for a uniform two-stage next-bit adversary under
`TwoStageNextBitControlProfile`. -/
@[expose] def WithinTwoStageNextBitControl {σ : Type} (encσ : σ ↪ List Bool) (_n : ℕ)
    (B : TwoStageNextBitControlProfile) (A : ℕ → TwoStage Unit ℕ (List Bool) Bool σ) : Prop :=
  WithinControlProfile (encProd encUnary encUnit) (encProd encNat encσ) _n B.choose
      (fun x => (A x.1).choose x.2) ∧
    WithinControlProfile (encProd encUnary (encProd encσ encBits)) encBool _n B.guess
      (fun ⟨m, s, w⟩ => (A m).guess s w)

/-- Step schedule of preprocessing an input, running one subroutine call with schedule `t`, and
retaining the original input. -/
@[expose] def nextBitKeepPrepStep (c d : ℕ) (t : ℕ → ℕ) (m : ℕ) : ℕ :=
  3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4

/-- Step schedule achieved by wrapping a two-stage next-bit adversary (`choose`, `guess`) into a
single-stage PRG distinguisher with an initial fair-coin sample. -/
@[expose] def twoStageNextBitSteps (c d : ℕ) (tChoose tGuess : ℕ → ℕ) : ℕ → ℕ :=
  seqTime
    (seqTime
      (seqTime (fun m => 2 * gluePoly c d m) (nextBitKeepPrepStep c d tChoose))
      (nextBitKeepPrepStep c d tGuess))
    (gluePoly c d)

/-- Finite-control profile achieved by `twoStageNextBitDistinguisher` on a
`TwoStageNextBitControlProfile` adversary. -/
@[expose] def twoStageNextBitDistControlProfile (kGlue sGlue c d : ℕ)
    (B : TwoStageNextBitControlProfile) : ControlProfile where
  tapes := B.choose.tapes + B.guess.tapes + kGlue
  states := B.choose.states + B.guess.states + sGlue
  profile := twoStageNextBitSteps c d B.choose.profile B.guess.profile

/-- Two-stage next-bit finite-control profile produced from a single-stage distinguisher profile `B`
and a fixed stage-1 profile `chooseProfile`. -/
@[expose] def wordNextBitTwoStageControlProfile (chooseProfile : ControlProfile)
    (kGlue sGlue c d : ℕ) (B : ControlProfile) : TwoStageNextBitControlProfile where
  choose := chooseProfile
  guess := prepareControlProfile kGlue sGlue c d (oneCallControlProfile kGlue sGlue c d B)

/-- Uniform single-sample parallel PRG distinguisher built from `Hybrid.sequenceTest`. -/
@[expose] noncomputable def parallelDistinguisher (generator : List Bool → List Bool)
    (length count : ℕ → ℕ) (adversary : Distinguisher) : Distinguisher :=
  fun n challenge =>
    sequenceTest (BitString.sampleList (length n))
      (BitString.sampleList n >>= fun s => pure (generator s)) (count n)
      (fun xs => adversary n xs.flatten) challenge

/-- Concrete error surface for modular reduction of a uniform/PRG output word modulo `m n`. -/
@[expose] noncomputable def modWordControlError (ε : ℕ → ControlProfile → ℝ≥0)
    (m length : ℕ → ℕ) (kGlue sGlue c d : ℕ) (n : ℕ) (B : ControlProfile) : ℝ≥0 :=
  ε n (prepareControlProfile kGlue sGlue c d B) + (m n : ℝ≥0) / 2 ^ length n

/-- Concrete error surface for `count`-wise parallel PRG composition. -/
@[expose] noncomputable def parallelControlError (ε : ℕ → ControlProfile → ℝ≥0)
    (count : ℕ → ℕ) (kGlue sGlue c d : ℕ) (n : ℕ) (B : ControlProfile) : ℝ≥0 :=
  (dyadicSize (count n) : ℝ≥0) * ε n (oneCallControlProfile kGlue sGlue c d B)

/-- Simple generator appending a single constant zero bit (`false`) to the seed. -/
@[expose] def padZeroBit (seed : List Bool) : List Bool := seed ++ [false]

/-- Distinguisher reading bit `n` (falling back to `true` when out of bounds) and flipping it to
accept words ending in `false`. -/
@[expose] noncomputable def lastZeroDistinguisher : Distinguisher :=
  fun n word => pure (!word.getD n true)

/-- Two-stage next-bit predictor targeting position `n` and always predicting `false`. -/
@[expose] noncomputable def lastZeroTwoStage (n : ℕ) : TwoStage Unit ℕ (List Bool) Bool Unit where
  choose _ := pure (n, ())
  guess _ _ := pure false

/-- Modular-reduction overflow distinguisher accepting words whose length is at most `L n`
(equivalently, residues strictly below `2 ^ L n`). -/
@[expose] noncomputable def modOverflowDistinguisher (L : ℕ → ℕ) : Distinguisher :=
  fun n word => pure (decide (word.length ≤ L n))

/-- Constant all-zero generator of length `seed.length + 1`. -/
@[expose] def constZeroGenerator (seed : List Bool) : List Bool :=
  List.replicate (seed.length + 1) false

/-- Distinguisher checking whether bit `0` is `false`. -/
@[expose] noncomputable def constZeroDistinguisher : Distinguisher :=
  fun _ word => pure (!word.getD 0 true)

end

end PublicDefs

public section

/-! ### Polynomial Closure and Internal Control Composition Helpers -/

private theorem stepEnvelope_le_stepEnvelope {t₁ t₂ : ℕ → ℕ} {m₁ m₂ : ℕ}
    (ht : ∀ k, t₁ k ≤ t₂ k) (hm : m₁ ≤ m₂) :
    stepEnvelope t₁ m₁ ≤ stepEnvelope t₂ m₂ :=
  stepEnvelope_le fun k hk => (ht k).trans (le_stepEnvelope t₂ (hk.trans hm))

theorem prepareSteps_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) : prepareSteps c d t m ≤ prepareSteps c' d' t' m := by
  have h₁ : gluePoly c d m ≤ gluePoly c' d' m := gluePoly_mono hc hd le_rfl
  have h₂ := stepEnvelope_le_stepEnvelope ht h₁
  simp only [prepareSteps]
  omega

theorem prepareSteps_mono (c d : ℕ) (t : ℕ → ℕ) : Monotone (prepareSteps c d t) :=
  fun _ _ h => by
    have h₁ := gluePoly_mono_right c d h
    have h₂ := stepEnvelope_mono t h₁
    simp only [prepareSteps]
    omega

theorem polynomiallyBounded_prepareSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (prepareSteps c d t) :=
  (((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c d)).add
    ((polynomiallyBounded_stepEnvelope ht).comp (polynomiallyBounded_gluePoly c d))).add (.const 4)

theorem polynomiallyBounded_prepareControlProfile {kGlue sGlue c d : ℕ} {B : ControlProfile}
    (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded (prepareControlProfile kGlue sGlue c d B).profile :=
  polynomiallyBounded_prepareSteps hB

theorem postprocessSteps_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) :
    postprocessSteps c d t m ≤ postprocessSteps c' d' t' m := by
  refine seqTime_le (fun k => ?_) (fun k => gluePoly_mono hc hd le_rfl)
    (gluePoly_mono_right c' d') m
  have hg := gluePoly_mono hc hd (le_refl k)
  have hs := stepEnvelope_le_stepEnvelope ht (le_refl k)
  omega

theorem postprocessSteps_mono (c d : ℕ) (t : ℕ → ℕ) : Monotone (postprocessSteps c d t) :=
  seqTime_mono (fun _ _ h => Nat.add_le_add (gluePoly_mono_right c d h) (stepEnvelope_mono t h))
    (gluePoly_mono_right c d)

theorem polynomiallyBounded_postprocessSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (postprocessSteps c d t) :=
  polynomiallyBounded_seqTime
    ((polynomiallyBounded_gluePoly c d).add (polynomiallyBounded_stepEnvelope ht))
    (polynomiallyBounded_gluePoly c d)

theorem polynomiallyBounded_postprocessControlProfile {kGlue sGlue c d : ℕ} {B : ControlProfile}
    (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded (postprocessControlProfile kGlue sGlue c d B).profile :=
  polynomiallyBounded_postprocessSteps hB

theorem samplePrepareSteps_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) :
    samplePrepareSteps c d t m ≤ samplePrepareSteps c' d' t' m := by
  refine seqTime_le (fun k => Nat.mul_le_mul_left 2 (gluePoly_mono hc hd le_rfl))
    (fun k => ?_) (fun _ _ h => ?_) m
  · have hg := gluePoly_mono hc hd (le_refl k)
    have hs := stepEnvelope_le_stepEnvelope ht hg
    omega
  · have h₁ := gluePoly_mono_right c' d' h
    have h₂ := stepEnvelope_mono t' h₁
    omega

theorem oneCallControlSteps_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) :
    oneCallControlSteps c d t m ≤ oneCallControlSteps c' d' t' m :=
  samplePrepareSteps_le hc hd (fun k => postprocessSteps_le hc hd (prepareSteps_le hc hd ht) k) m

theorem polynomiallyBounded_oneCallControlSteps {c d : ℕ} {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) : PolynomiallyBounded (oneCallControlSteps c d t) :=
  polynomiallyBounded_samplePrepareSteps
    (polynomiallyBounded_postprocessSteps (polynomiallyBounded_prepareSteps ht))

theorem polynomiallyBounded_oneCallControlProfile {kGlue sGlue c d : ℕ} {B : ControlProfile}
    (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded (oneCallControlProfile kGlue sGlue c d B).profile :=
  polynomiallyBounded_oneCallControlSteps hB

theorem nextBitKeepPrepStep_mono (c d : ℕ) (t : ℕ → ℕ) : Monotone (nextBitKeepPrepStep c d t) :=
  fun _ _ h => by
    have h₁ := gluePoly_mono_right c d h
    have h₂ := stepEnvelope_mono t h₁
    simp only [nextBitKeepPrepStep]
    omega

theorem nextBitKeepPrepStep_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) :
    nextBitKeepPrepStep c d t m ≤ nextBitKeepPrepStep c' d' t' m := by
  have h₁ := gluePoly_mono hc hd (le_refl m)
  have h₂ := stepEnvelope_le_stepEnvelope ht h₁
  simp only [nextBitKeepPrepStep]
  omega

theorem polynomiallyBounded_twoStageNextBitSteps {c d : ℕ} {t₁ t₂ : ℕ → ℕ}
    (h₁ : PolynomiallyBounded t₁) (h₂ : PolynomiallyBounded t₂) :
    PolynomiallyBounded (twoStageNextBitSteps c d t₁ t₂) := by
  have hg := polynomiallyBounded_gluePoly c d
  have hs1 (t : ℕ → ℕ) (ht : PolynomiallyBounded t) :
      PolynomiallyBounded (nextBitKeepPrepStep c d t) :=
    (((PolynomiallyBounded.const 3).mul hg).add
      ((polynomiallyBounded_stepEnvelope ht).comp hg)).add (.const 4)
  exact polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime
      (polynomiallyBounded_seqTime ((PolynomiallyBounded.const 2).mul hg) (hs1 t₁ h₁))
      (hs1 t₂ h₂)) hg

theorem polynomiallyBounded_twoStageNextBitDistControlProfile {kGlue sGlue c d : ℕ}
    {B : TwoStageNextBitControlProfile} (hB : B.IsPolynomial) :
    PolynomiallyBounded (twoStageNextBitDistControlProfile kGlue sGlue c d B).profile :=
  polynomiallyBounded_twoStageNextBitSteps hB.1 hB.2

theorem TwoStageNextBitControlProfile.IsPolynomial.wordNextBitTwoStage
    {chooseProfile B : ControlProfile} {kGlue sGlue c d : ℕ}
    (hC : PolynomiallyBounded chooseProfile.profile) (hB : PolynomiallyBounded B.profile) :
    (wordNextBitTwoStageControlProfile chooseProfile kGlue sGlue c d B).IsPolynomial :=
  ⟨hC, polynomiallyBounded_prepareControlProfile (polynomiallyBounded_oneCallControlProfile hB)⟩

private theorem exists_withinControlProfile_postprocess {α β γ : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {final : γ ↪ List Bool}
    {post : α × β → γ} (hpost : ComputableInPolyTime post (encProd input output) final) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (program : α → ProbComp β),
        WithinControlProfile input output n B program →
        WithinControlProfile input final n (postprocessControlProfile kGlue sGlue c d B)
          (fun a => (fun b => post (a, b)) <$> program a) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.of_eq (f := id) (encIn := input) fun _ => rfl)
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_pure_controlTime hpost
  let c := c₁ + c₂
  let d := d₁ + d₂
  refine ⟨t₁ + t₂ + 2, s₁ + s₂ + compOverheadStates, c, d, by omega, by omega,
    fun n B program hP => ?_⟩
  have hk : ComputesInControlTimeOn input (encProd input output) (t₁ + B.tapes) (s₁ + B.states)
      (fun a => gluePoly c d (input a).length + stepEnvelope B.profile (input a).length)
      (fun a => (fun b => (a, b)) <$> program a) :=
    (h1 hP).mono le_rfl le_rfl fun a => Nat.add_le_add
      (gluePoly_mono (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂) le_rfl)
      (le_stepEnvelope B.profile le_rfl)
  have hp : ComputesInControlTimeOn (encProd input output) final t₂ s₂
      (fun z => gluePoly c d (encProd input output z).length) (fun z => pure (post z)) :=
    h2.mono le_rfl le_rfl fun z =>
      gluePoly_mono (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁) le_rfl
  have hcomb := hk.bind_seqTime (t₁ := fun m => gluePoly c d m + stepEnvelope B.profile m)
    (gluePoly_mono_right c d) hp
  refine (hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun a => ?_
  · dsimp only [postprocessControlProfile]; omega
  · dsimp only [postprocessControlProfile]; omega
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.bind_map, ← PMF.bind_pure_comp]
  rfl

private theorem exists_oneCallWrapper_controlTime {S : Type} {encS : S ↪ List Bool}
    {samp : ℕ × List Bool → ProbComp S}
    {prep : (ℕ × List Bool) × S → ℕ × List Bool}
    {post : ((ℕ × List Bool) × S) × Bool → Bool}
    (hsamp : IsPPTOn (encProd encUnary encBits) encS samp)
    (hprep : ComputableInPolyTime prep (encProd (encProd encUnary encBits) encS)
      (encProd encUnary encBits))
    (hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encUnary encBits) encS) encBool) encBool) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (oneCallControlProfile kGlue sGlue c d B)
          fun m w => do
            let s ← samp (m, w)
            let accept ← adversary (prep ((m, w), s)).1 (prep ((m, w), s)).2
            return post (((m, w), s), accept) := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_prepare_controlTime hprep
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_withinControlProfile_postprocess hpost
  obtain ⟨k₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ :=
    exists_withinControlProfile_samplePrepare hsamp
      (ComputableInPolyTime.of_eq (f := id)
        (encIn := encProd (encProd encUnary encBits) encS) fun _ => rfl)
  let c := c₁ + c₂ + c₃
  let d := d₁ + d₂ + d₃
  refine ⟨(k₁ + 2) + k₂ + k₃, (s₁ + compOverheadStates) + s₂ + s₃, c, d,
    by omega, by omega, fun n B adversary hB => ?_⟩
  have hp1 : WithinControlProfile (encProd (encProd encUnary encBits) encS) encBool n
      (prepareControlProfile (k₁ + 2) (s₁ + compOverheadStates) c₁ d₁ B)
      (fun z => adversary (prep z).1 (prep z).2) :=
    (h1 hB).mono (by dsimp [prepareControlProfile]; omega)
      (by dsimp [prepareControlProfile]; omega) (fun _ => le_rfl)
  have hp2 := h2 n _ _ hp1
  have hp3 := h3 n _ _ hp2
  refine (hp3.mono ?_ ?_ fun z => ?_).congr ?_
  · dsimp [oneCallControlProfile, samplePrepareControlProfile, postprocessControlProfile,
      prepareControlProfile]; omega
  · dsimp [oneCallControlProfile, samplePrepareControlProfile, postprocessControlProfile,
      prepareControlProfile]; omega
  · exact samplePrepareSteps_le (by omega) (by omega)
      (fun m => postprocessSteps_le (by omega) (by omega)
        (prepareSteps_le (by omega) (by omega) (fun _ => le_rfl)) m) _
  · rintro ⟨m, w⟩
    simp only [id_eq, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
    exact congrArg _ (funext fun s => (PMF.bind_pure_comp _ _).symm)

private theorem exists_keep_prep_controlTime {α β : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {prepare : α → β}
    (hprep : ComputableInPolyTime prepare input middle) :
    ∃ t₀ s₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {γ : Type} {output : γ ↪ List Bool}
      {program : β → ProbComp γ} {tp sp : ℕ} {T : ℕ → ℕ},
      ComputesInControlTimeOn middle output tp sp (fun b => T (middle b).length) program →
      ComputesInControlTimeOn input (encProd input output) (tp + t₀) (sp + s₀)
        (fun a => nextBitKeepPrepStep c d T (input a).length)
        (fun a => (fun b => (a, b)) <$> program (prepare a)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_prepare_controlTime hprep
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.of_eq (f := id) (encIn := input) fun _ => rfl)
  refine ⟨t₂ + t₁ + 2, s₂ + s₁ + compOverheadStates, c₁ + c₂, d₁ + d₂, by omega, by omega,
    fun {γ} {output} {program} {tp} {sp} {T} hprog => ?_⟩
  refine (h2 (h1 hprog)).mono (by omega) (by omega) fun a => ?_
  have h₁_le := gluePoly_mono (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂)
    (le_refl (input a).length)
  have h₂_le := gluePoly_mono (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁)
    (le_refl (input a).length)
  have hstep := stepEnvelope_mono T h₁_le
  simp only [nextBitKeepPrepStep]
  omega

/-- Concrete-to-asymptotic recovery for PRGs under `WithinDistinguisherControl`. -/
theorem prg_indistinguishable_of_controlWithin {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ word, (generator word).length = length word.length) (hstretch : ∀ n, n < length n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    PseudorandomGenerator generator length := by
  refine PseudorandomGenerator.of_indistinguishable hg hlen hstretch ?_
  refine indistinguishable_of_controlWithin ?_ hneg
  intro n B adversary hB
  simpa only [eval_prgRealGame, eval_prgIdealGame] using hconc n B adversary hB

/-- Concrete-to-asymptotic recovery for PRGs under length-capped scalar finite-control budgets
`WithinControlTimeUpTo encBool length`. -/
theorem prg_indistinguishable_of_withinControlTimeUpTo {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ word, (generator word).length = length word.length) (hstretch : ∀ n, n < length n)
    {ε : ℕ → StageControlBudget → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      (Game.WithinControlTimeUpTo encBool length) ε)
    (hneg : ∀ budget : ℕ → StageControlBudget, StageControlBudget.IsPolynomial budget →
      Negligible fun n => ε n (budget n)) :
    PseudorandomGenerator generator length := by
  refine PseudorandomGenerator.of_indistinguishable hg hlen hstretch ?_
  intro adversary hadv
  have hl : ComputableInPolyTime length encUnary encUnary := PRG.polyTime_length hg hlen
  have hpoly : PolynomiallyBounded length := hl.polynomiallyBounded
  have hind := Game.indistinguishable_of_withinControlTimeUpTo hpoly hconc hneg adversary hadv
  simpa only [eval_prgRealGame, eval_prgIdealGame] using hind

/-- Extract polynomial `TwoStageNextBitControlProfile` bounds from `TwoStage.IsPPT`. -/
theorem twoStageNextBit_exists_withinControl_of_isPPT {σ : Type} {encσ : σ ↪ List Bool}
    {A : ℕ → TwoStage Unit ℕ (List Bool) Bool σ}
    (hA : TwoStage.IsPPT encUnit encNat encBits encBool encσ A) :
    ∃ B : TwoStageNextBitControlProfile, B.IsPolynomial ∧
      ∀ n, WithinTwoStageNextBitControl encσ n B A := by
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hA.choose
  obtain ⟨B₂, hB₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hA.guess
  exact ⟨⟨B₁, B₂⟩, ⟨hB₁, hB₂⟩, fun n => ⟨hw₁ n, hw₂ n⟩⟩

/-- Concrete-to-asymptotic recovery for `NextBitUnpredictable` from
`WithinTwoStageNextBitControl`. -/
theorem nextBitExperiment_indistinguishable_of_controlWithin
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    {ε : Type → ℕ → TwoStageNextBitControlProfile → ℝ≥0}
    (hconc : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.IndistinguishableWithin
        (fun (A : ℕ → TwoStage Unit ℕ (List Bool) Bool σ) n =>
          ProbComp.eval (nextBitExperiment generator length (A n) n))
        (fun _ _ => PMF.uniformOfFintype Bool)
        (WithinTwoStageNextBitControl encσ) (ε σ))
    (hneg : ∀ {σ : Type} (B : TwoStageNextBitControlProfile), B.IsPolynomial →
      Negligible fun n => ε σ n B) :
    NextBitUnpredictable generator length := by
  intro σ encσ A hA
  obtain ⟨B, hpoly, hw⟩ := twoStageNextBit_exists_withinControl_of_isPPT hA
  exact negligible_of_le (hneg B hpoly) fun n => hconc encσ n B A (hw n)

/-! ### Section 2: Concrete Modular Reduction ([BonehShoup2023], Ex. 3.2–3.3, pp. 86–87) -/

/-- Lift `WithinDistinguisherControl` across `modDistinguisher m` with fixed reduction constants
`(kGlue, sGlue, c, d)` independent of the adversary and security parameter. -/
theorem exists_withinControlProfile_modDistinguisher {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encNat) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (prepareControlProfile kGlue sGlue c d B)
          (modDistinguisher m adversary) := by
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, modWord (m p.1) p.2))
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    have _ := computableInPolyTime_modWord hm
    realize_ppt
  obtain ⟨t₀, s₀, c, d, hc, hd, hwrap⟩ := exists_prepare_controlTime hprep
  refine ⟨t₀ + 2, s₀ + compOverheadStates, c, d, hc, hd, fun n B adversary hB => ?_⟩
  exact ((hwrap hB).mono (by dsimp [prepareControlProfile]; omega)
    (by dsimp [prepareControlProfile]; omega) (fun _ => le_rfl)).congr fun _ => rfl

/-- Strict `< 1` regime helper for `modWordControlError`. -/
theorem modWordControlError_lt_one {ε : ℕ → ControlProfile → ℝ≥0}
    {m length : ℕ → ℕ} {kGlue sGlue c d n : ℕ} {B : ControlProfile}
    (hlt : ε n (prepareControlProfile kGlue sGlue c d B) + (m n : ℝ≥0) / 2 ^ length n < 1) :
    modWordControlError ε m length kGlue sGlue c d n B < 1 :=
  hlt

/-- Concrete `WithinDistinguisherControl` security bound for modular reduction of a word
distribution (e.g. a PRG output ensemble) modulo `m n` against uniform `Fin (m n)` residues. -/
theorem modWord_indistinguishableWithin_of_control
    {X : ℕ → PMF (List Bool)} {length m : ℕ → ℕ} [∀ n, NeZero (m n)]
    (hm : ComputableInPolyTime m encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hX : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame (X n) (adversary n))
      (fun adversary n => distinguishingGame (BitString.uniformList (length n)) (adversary n))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame ((X n).map (modWord (m n))) (adversary n))
        (fun adversary n => distinguishingGame
          ((PMF.uniformOfFintype (Fin (m n))).map fun i => encNat i.val) (adversary n))
        WithinDistinguisherControl (modWordControlError ε m length kGlue sGlue c d) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ := exists_withinControlProfile_modDistinguisher hm
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB => ?_⟩
  exact (advantage_distinguishingGame_map_modWord_le m adversary n (length n) (X n)).trans
    (add_le_add_left (hX n _ _ (hlift n B adversary hB)) _)

/-- Asymptotic recovery of `ComputationallyIndistinguishable` for modular reduction from
concrete `WithinDistinguisherControl` security. -/
theorem modWord_indistinguishable_of_controlWithin
    {X : ℕ → PMF (List Bool)} {length m : ℕ → ℕ} [∀ n, NeZero (m n)]
    (hm : ComputableInPolyTime m encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hX : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame (X n) (adversary n))
      (fun adversary n => distinguishingGame (BitString.uniformList (length n)) (adversary n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B)
    (hmodNeg : Negligible fun n => (m n : ℝ≥0) / 2 ^ length n) :
    ComputationallyIndistinguishable
      (fun n => (X n).map (modWord (m n)))
      (fun n => (PMF.uniformOfFintype (Fin (m n))).map fun i => encNat i.val) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hconc⟩ := modWord_indistinguishableWithin_of_control hm hX
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  exact (hneg _ (polynomiallyBounded_prepareControlProfile hB)).add hmodNeg

/-! ### Section 3: Concrete Next-Bit Prediction Equivalence ([BonehShoup2023], Thm. 3.3) -/

/-- Lift `WithinDistinguisherControl` across `wordNextBitPredictor length` with fixed constants
`(kGlue, sGlue, c, d)` independent of the adversary and security parameter. -/
theorem exists_withinControlProfile_wordNextBitPredictor {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (oneCallControlProfile kGlue sGlue c d B)
          (wordNextBitPredictor length adversary) := by
  let samp : ℕ × List Bool → ProbComp (Bool × List Bool) := fun p => do
    let candidate ← ProbComp.uniform Bool
    let suffix ← BitString.sampleList (length p.1 - (p.2.length + 1))
    return (candidate, suffix)
  let prep : (ℕ × List Bool) × (Bool × List Bool) → ℕ × List Bool := fun ⟨p, cs⟩ =>
    if p.2.length < length p.1 then (p.1, p.2 ++ cs.1 :: cs.2) else (p.1, [])
  let post : ((ℕ × List Bool) × (Bool × List Bool)) × Bool → Bool := fun ⟨⟨p, cs⟩, accept⟩ =>
    if p.2.length < length p.1 then (if accept then cs.1 else !cs.1) else cs.1
  have hsamp : IsPPTOn (encProd encUnary encBits) (encProd encBool encBits) samp := by
    realize_ppt [samp]
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) (encProd encBool encBits))
      (encProd encUnary encBits) := by
    realize_ppt [prep]
  have hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encUnary encBits) (encProd encBool encBits)) encBool) encBool := by
    realize_ppt [post]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_oneCallWrapper_controlTime hsamp hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB => (hwrap n B adversary hB).congr ?_⟩
  rintro ⟨m, prefixBits⟩
  rw [eval_wordNextBitPredictor]
  by_cases hlt : prefixBits.length < length m
  · simp only [samp, prep, post, hlt, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
      BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rfl
  · simp only [samp, prep, post, hlt, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
      BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.bind_const, PMF.bind_pure]

/-- Lift `WithinDistinguisherControl` across `nextBitDistinguisher length` with fixed constants
`(kGlue, sGlue, c, d)` independent of the predictor and security parameter. -/
theorem exists_withinControlProfile_nextBitDistinguisher {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (predictor : Distinguisher),
        WithinDistinguisherControl n B predictor →
        WithinDistinguisherControl n (oneCallControlProfile kGlue sGlue c d B)
          (nextBitDistinguisher length predictor) := by
  let samp : ℕ × List Bool → ProbComp (ℕ × Bool) := fun p => do
    let i ← ProbComp.sampleDyadicIndex (length p.1 - 1)
    let coin ← ProbComp.uniform Bool
    return (i, coin)
  let cond : (ℕ × List Bool) × (ℕ × Bool) → Bool := fun x =>
    if 0 < length x.1.1 then decide (x.2.1 < length x.1.1) else false
  let prep : (ℕ × List Bool) × (ℕ × Bool) → ℕ × List Bool := fun x =>
    if cond x then (x.1.1, x.1.2.take (min (length x.1.1) x.2.1)) else (x.1.1, [])
  let post : ((ℕ × List Bool) × (ℕ × Bool)) × Bool → Bool := fun z =>
    let idx := min (length z.1.1.1) z.1.2.1
    if cond z.1 then decide (z.2 = z.1.1.2.getD idx false) else z.1.2.2
  have hsamp : IsPPTOn (encProd encUnary encBits) (encProd encNat encBool) samp := by
    realize_ppt [samp]
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) (encProd encNat encBool)) (encProd encUnary encBits) := by
    realize_ppt [prep, cond]
  have hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encUnary encBits) (encProd encNat encBool)) encBool) encBool := by
    realize_ppt [post, cond]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_oneCallWrapper_controlTime hsamp hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B predictor hB => (hwrap n B predictor hB).congr ?_⟩
  rintro ⟨m, word⟩
  rw [eval_nextBitDistinguisher]
  by_cases hpos : 0 < length m
  · simp only [pmf_norm, samp, cond, prep, post, hpos, ↓reduceIte,
      ProbComp.eval_sampleDyadicIndex, ProbComp.eval_uniform]
    refine congrArg _ (funext fun i => ?_)
    by_cases hi : i.val < length m
    · have hmin : min (length m) i.val = i.val := Nat.min_eq_right hi.le
      simp only [hi, hmin, decide_true, ↓reduceIte, PMF.bind_const]
      exact (PMF.bind_pure_comp _ _).symm
    · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, PMF.bind_const,
        PMF.bind_pure]
  · simp only [pmf_norm, samp, cond, prep, post, hpos, ↓reduceIte, Bool.false_eq_true,
      ProbComp.eval_uniform, PMF.bind_const, PMF.bind_pure]

/-- Concrete `WithinDistinguisherControl` bound on random-index next-bit prediction derived from
concrete PRG indistinguishability (loss factor `2`, [BonehShoup2023], Thm. 3.3). -/
theorem nextBitPrediction_indistinguishableWithin_of_control
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary) (hpos : ∀ n, 0 < length n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun predictor n => nextBitPredictionGame generator length predictor n)
        (fun _ _ => PMF.uniformOfFintype Bool)
        WithinDistinguisherControl
        (fun n B => 2 * ε n (oneCallControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ :=
    exists_withinControlProfile_nextBitDistinguisher hl
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B predictor hB => ?_⟩
  exact (guessingAdvantage_nextBitPredictionGame_le generator length predictor (hpos n)).trans
    (mul_le_mul_of_nonneg_left (hPRG n _ _ (hlift n B predictor hB)) (by positivity))

/-- Concrete `WithinDistinguisherControl` PRG indistinguishability derived from concrete
random-index next-bit unpredictability (loss factor `length n`, [BonehShoup2023], Thm. 3.3). -/
theorem prg_indistinguishableWithin_of_nextBitRandomIndex_control
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary)
    (hlen : ∀ word, (generator word).length = length word.length) (hpos : ∀ n, 0 < length n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPred : Game.IndistinguishableWithin
      (fun predictor n => nextBitPredictionGame generator length predictor n)
      (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
        WithinDistinguisherControl
        (fun n B => (length n : ℝ≥0) * ε n (oneCallControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ :=
    exists_withinControlProfile_wordNextBitPredictor hl
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB => ?_⟩
  have hle := hPred n _ _ (hlift n B adversary hB)
  rw [show Game.advantage (nextBitPredictionGame generator length
      (wordNextBitPredictor length adversary) n) (PMF.uniformOfFintype Bool) =
      Game.guessingAdvantage (nextBitPredictionGame generator length
      (wordNextBitPredictor length adversary) n) from rfl,
    guessingAdvantage_nextBitPredictionGame_wordNextBitPredictor hlen adversary (hpos n)] at hle
  have hlenPos : (0 : ℝ≥0) < length n := Nat.cast_pos.mpr (hpos n)
  exact ((div_le_iff₀ hlenPos).mp hle).trans_eq (mul_comm _ _)

/-- Asymptotic recovery of `NextBitUnpredictableRandomIndex` from concrete PRG security. -/
theorem nextBitRandomIndex_of_controlWithin {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary) (hpos : ∀ n, 0 < length n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    NextBitUnpredictableRandomIndex generator length := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hconc⟩ :=
    nextBitPrediction_indistinguishableWithin_of_control hl hpos hPRG
  intro predictor hpred
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hpred
  have hbound : Negligible fun n => ε n (oneCallControlProfile kGlue sGlue c d B) :=
    hneg _ (polynomiallyBounded_oneCallControlProfile hB)
  have hmul : Negligible fun n => 2 * ε n (oneCallControlProfile kGlue sGlue c d B) := by
    negligible
  exact negligible_of_le hmul fun n => by simpa using hconc n B predictor (hw n)

/-- Asymptotic recovery of `PseudorandomGenerator` from concrete random-index next-bit
unpredictability under `WithinDistinguisherControl`. -/
theorem prg_of_nextBitRandomIndex_controlWithin {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ word, (generator word).length = length word.length) (hstretch : ∀ n, n < length n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPred : Game.IndistinguishableWithin
      (fun predictor n => nextBitPredictionGame generator length predictor n)
      (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    PseudorandomGenerator generator length := by
  have hl : ComputableInPolyTime length encUnary encUnary := PRG.polyTime_length hg hlen
  obtain ⟨kGlue, sGlue, c, d, -, -, hconc⟩ :=
    prg_indistinguishableWithin_of_nextBitRandomIndex_control hl hlen (fun n => by
      have := hstretch n; omega) hPred
  refine prg_indistinguishable_of_controlWithin hg hlen hstretch hconc fun B hB => ?_
  have hbound : Negligible fun n => ε n (oneCallControlProfile kGlue sGlue c d B) :=
    hneg _ (polynomiallyBounded_oneCallControlProfile hB)
  negligible

/-- Lift `WithinDistinguisherControl` across `wordNextBitTwoStage length` with fixed stage-1
profile `chooseProfile` and fixed stage-2 overheads `(kGlue, sGlue, c, d)`. -/
theorem exists_withinTwoStageNextBitControl_wordNextBitTwoStage {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary) :
    ∃ (chooseProfile : ControlProfile) (kGlue sGlue c d : ℕ),
      PolynomiallyBounded chooseProfile.profile ∧ 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinTwoStageNextBitControl encUnit n
          (wordNextBitTwoStageControlProfile chooseProfile kGlue sGlue c d B)
          (wordNextBitTwoStage length adversary) := by
  have hchoose : IsPPTOn (encProd encUnary encUnit) (encProd encNat encUnit)
      (fun x : ℕ × Unit => do
        let i ← ProbComp.sampleDyadicIndex (length x.1 - 1)
        return (i, ())) := by
    realize_ppt
  obtain ⟨chooseProfile, hpoly, hwChoose⟩ := exists_withinControlProfile_of_isPPTOn hchoose
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hguess⟩ :=
    exists_withinControlProfile_wordNextBitPredictor hl
  have hprep : ComputableInPolyTime (fun x : ℕ × Unit × List Bool => (x.1, x.2.2))
      (encProd encUnary (encProd encUnit encBits)) (encProd encUnary encBits) := by
    realize_ppt
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, hprepLift⟩ := exists_prepare_controlTime hprep
  let kGlue := max k₁ (t₂ + 2)
  let sGlue := max s₁ (s₂ + compOverheadStates)
  let c := c₁ + c₂
  let d := d₁ + d₂
  refine ⟨chooseProfile, kGlue, sGlue, c, d, hpoly, by omega, by omega, fun n B adversary hB => ?_⟩
  refine ⟨(hwChoose n).congr (fun _ => ?_), ?_⟩
  · rw [eval_wordNextBitTwoStage_choose]
    simp only [ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex, ProbComp.eval_pure,
      PMF.bind_map, Function.comp_def]
    exact (PMF.bind_pure_comp _ _).symm
  have hg : WithinControlProfile (encProd encUnary encBits) encBool n
      (oneCallControlProfile kGlue sGlue c d B)
      (fun p => (wordNextBitTwoStage length adversary p.1).guess () p.2) :=
    ((hguess n B adversary hB).mono
      (by dsimp [oneCallControlProfile]; omega)
      (by dsimp [oneCallControlProfile]; omega)
      (fun _ => oneCallControlSteps_le (by omega) (by omega) (fun _ => le_rfl) _)).congr
      (fun _ => by rw [wordNextBitTwoStage_guess])
  exact (hprepLift hg).mono
    (by dsimp [wordNextBitTwoStageControlProfile, prepareControlProfile]; omega)
    (by dsimp [wordNextBitTwoStageControlProfile, prepareControlProfile]; omega)
    (fun _ => prepareSteps_le (by omega) (by omega) (fun _ => le_rfl) _)

/-- Lift `WithinTwoStageNextBitControl` across `twoStageNextBitDistinguisher length` with fixed
overheads `(kGlue, sGlue, c, d)` independent of the adversary and security parameter. -/
theorem exists_withinDistinguisherControl_twoStageNextBitDistinguisher
    {σ : Type} {encσ : σ ↪ List Bool} {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : TwoStageNextBitControlProfile)
        (adversary : ℕ → TwoStage Unit ℕ (List Bool) Bool σ),
        WithinTwoStageNextBitControl encσ n B adversary →
        WithinDistinguisherControl n (twoStageNextBitDistControlProfile kGlue sGlue c d B)
          (twoStageNextBitDistinguisher length adversary) := by
  let sampCoin : ℕ × List Bool → ProbComp Bool := fun _ => ProbComp.uniform Bool
  let prepChoose : (ℕ × List Bool) × Bool → ℕ × Unit := fun ⟨p, _⟩ => (p.1, ())
  let prepGuess : ((ℕ × List Bool) × Bool) × (ℕ × σ) → ℕ × σ × List Bool :=
    fun ⟨⟨p, _⟩, ⟨i, st⟩⟩ =>
      let idx := min (length p.1) i
      if idx < length p.1 then (p.1, st, p.2.take idx) else (p.1, st, [])
  let post : (((ℕ × List Bool) × Bool) × (ℕ × σ)) × Bool → Bool :=
    fun ⟨⟨⟨p, coin⟩, ⟨i, _⟩⟩, guess⟩ =>
      let idx := min (length p.1) i
      if idx < length p.1 then decide (guess = p.2.getD idx false) else coin
  have hsamp : IsPPTOn (encProd encUnary encBits) encBool sampCoin := by
    realize_ppt [sampCoin]
  have hprep1 : ComputableInPolyTime prepChoose
      (encProd (encProd encUnary encBits) encBool) (encProd encUnary encUnit) := by
    realize_ppt [prepChoose]
  have hprep2 : ComputableInPolyTime prepGuess
      (encProd (encProd (encProd encUnary encBits) encBool) (encProd encNat encσ))
      (encProd encUnary (encProd encσ encBits)) := by
    realize_ppt [prepGuess]
  have hpost : ComputableInPolyTime post
      (encProd (encProd (encProd (encProd encUnary encBits) encBool) (encProd encNat encσ))
        encBool) encBool := by
    realize_ppt [post]
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_keep_ppt_controlTime hsamp
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_keep_prep_controlTime hprep1
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_keep_prep_controlTime hprep2
  obtain ⟨t₄, s₄, c₄, d₄, hc₄, hd₄, h4⟩ := exists_pure_controlTime hpost
  let c := c₁ + c₂ + c₃ + c₄
  let d := d₁ + d₂ + d₃ + d₄
  refine ⟨t₄ + t₃ + t₂ + t₁ + 6, s₁ + s₂ + s₃ + s₄ + compOverheadStates + compOverheadStates +
    compOverheadStates, c, d, by omega, by omega, fun n B adversary ⟨hch, hgu⟩ => ?_⟩
  have hs1 := h1.mono le_rfl le_rfl fun _ =>
    Nat.mul_le_mul_left 2 (gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl)
  have hs2 := (h2 hch).mono le_rfl le_rfl fun _ =>
    nextBitKeepPrepStep_le (c := c₂) (d := d₂) (c' := c) (d' := d) (by omega) (by omega)
      (fun _ => le_rfl) _
  have hs12 := hs1.bind_seqTime (t₁ := fun m => 2 * gluePoly c d m)
    (nextBitKeepPrepStep_mono c d B.choose.profile) hs2
  have hs3 := (h3 hgu).mono le_rfl le_rfl fun _ =>
    nextBitKeepPrepStep_le (c := c₃) (d := d₃) (c' := c) (d' := d) (by omega) (by omega)
      (fun _ => le_rfl) _
  have hs123 := hs12.bind_seqTime
    (t₁ := seqTime (fun m => 2 * gluePoly c d m) (nextBitKeepPrepStep c d B.choose.profile))
    (nextBitKeepPrepStep_mono c d B.guess.profile) hs3
  have hs4 := h4.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  have hcomb := hs123.bind_seqTime
    (t₁ := seqTime
      (seqTime (fun m => 2 * gluePoly c d m) (nextBitKeepPrepStep c d B.choose.profile))
      (nextBitKeepPrepStep c d B.guess.profile))
    (gluePoly_mono_right c d) hs4
  refine (hcomb.mono (by dsimp [twoStageNextBitDistControlProfile]; omega)
    (by dsimp [twoStageNextBitDistControlProfile]; omega) (fun _ => le_rfl)).congr ?_
  rintro ⟨m, word⟩
  rw [eval_twoStageNextBitDistinguisher_eq]
  simp only [pmf_norm, sampCoin, prepChoose, prepGuess, post, ProbComp.eval_uniform]
  pmf_hoist (ProbComp.eval ((adversary m).choose ()))
  refine congrArg _ (funext fun ⟨i, st⟩ => ?_)
  by_cases hi : i < length m
  · have hmin : min (length m) i = i := Nat.min_eq_right hi.le
    simp only [hmin, hi, ↓reduceIte, PMF.bind_const]
    exact (PMF.bind_pure_comp _ _).symm
  · have hmin : min (length m) i = length m := Nat.min_eq_left (Nat.le_of_not_lt hi)
    simp only [hmin, hi, lt_irrefl, ↓reduceIte, PMF.bind_const, PMF.bind_pure]

/-- Concrete two-stage next-bit prediction bound derived from concrete `WithinDistinguisherControl`
PRG indistinguishability (loss factor `1`, [BonehShoup2023], Thm. 3.3). -/
theorem nextBitExperiment_indistinguishableWithin_of_prg_control
    {σ : Type} (encσ : σ ↪ List Bool)
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun (A : ℕ → TwoStage Unit ℕ (List Bool) Bool σ) n =>
          ProbComp.eval (nextBitExperiment generator length (A n) n))
        (fun _ _ => PMF.uniformOfFintype Bool)
        (WithinTwoStageNextBitControl encσ)
        (fun n B => ε n (twoStageNextBitDistControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ :=
    exists_withinDistinguisherControl_twoStageNextBitDistinguisher (encσ := encσ) hl
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hB => ?_⟩
  rw [show Game.advantage (ProbComp.eval (nextBitExperiment generator length (A n) n))
      (PMF.uniformOfFintype Bool) =
      Game.guessingAdvantage (ProbComp.eval (nextBitExperiment generator length (A n) n))
      from rfl,
    guessingAdvantage_nextBitExperiment_eq]
  exact hPRG n _ _ (hlift n B A hB)

/-- Concrete `WithinDistinguisherControl` PRG bound derived from concrete two-stage next-bit
unpredictability (`WithinTwoStageNextBitControl`, loss `dyadicSize (length n - 1)`). -/
theorem prg_indistinguishableWithin_of_nextBitTwoStage_control
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hl : ComputableInPolyTime length encUnary encUnary)
    (hlen : ∀ word, (generator word).length = length word.length) (hpos : ∀ n, 0 < length n)
    {ε : ℕ → TwoStageNextBitControlProfile → ℝ≥0}
    (hPred : Game.IndistinguishableWithin
      (fun (A : ℕ → TwoStage Unit ℕ (List Bool) Bool Unit) n =>
        ProbComp.eval (nextBitExperiment generator length (A n) n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (WithinTwoStageNextBitControl encUnit) ε) :
    ∃ (chooseProfile : ControlProfile) (kGlue sGlue c d : ℕ),
      PolynomiallyBounded chooseProfile.profile ∧ 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
        WithinDistinguisherControl
        (fun n B => (dyadicSize (length n - 1) : ℝ≥0) *
          ε n (wordNextBitTwoStageControlProfile chooseProfile kGlue sGlue c d B)) := by
  obtain ⟨chooseProfile, kGlue, sGlue, c, d, hpoly, hc, hd, hlift⟩ :=
    exists_withinTwoStageNextBitControl_wordNextBitTwoStage hl
  refine ⟨chooseProfile, kGlue, sGlue, c, d, hpoly, hc, hd, fun n B adversary hB => ?_⟩
  have hle := hPred n _ _ (hlift n B adversary hB)
  rw [show Game.advantage (ProbComp.eval (nextBitExperiment generator length
        (wordNextBitTwoStage length adversary n) n)) (PMF.uniformOfFintype Bool) =
      Game.guessingAdvantage (ProbComp.eval (nextBitExperiment generator length
        (wordNextBitTwoStage length adversary n) n)) from rfl,
    guessingAdvantage_nextBitExperiment_wordNextBitTwoStage hlen adversary (hpos n)] at hle
  have hdyPos : (0 : ℝ≥0) < dyadicSize (length n - 1) :=
    Nat.cast_pos.mpr (Probability.dyadicSize_pos (length n - 1))
  exact ((div_le_iff₀ hdyPos).mp hle).trans_eq (mul_comm _ _)

/-- Asymptotic recovery of `NextBitUnpredictable` from concrete PRG security under
`WithinDistinguisherControl`. -/
theorem nextBitTwoStage_of_prg_controlWithin {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hl : ComputableInPolyTime length encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    NextBitUnpredictable generator length := by
  intro σ encσ A hA
  obtain ⟨kGlue, sGlue, c, d, -, -, hconc⟩ :=
    nextBitExperiment_indistinguishableWithin_of_prg_control encσ hl hPRG
  obtain ⟨B, hpoly, hw⟩ := twoStageNextBit_exists_withinControl_of_isPPT hA
  exact negligible_of_le
    (hneg _ (polynomiallyBounded_twoStageNextBitDistControlProfile hpoly))
    fun n => hconc n B A (hw n)

/-- Asymptotic recovery of `PseudorandomGenerator` from concrete two-stage next-bit
unpredictability (`WithinTwoStageNextBitControl`). -/
theorem prg_of_nextBitTwoStage_controlWithin {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ word, (generator word).length = length word.length) (hstretch : ∀ n, n < length n)
    {ε : ℕ → TwoStageNextBitControlProfile → ℝ≥0}
    (hPred : Game.IndistinguishableWithin
      (fun (A : ℕ → TwoStage Unit ℕ (List Bool) Bool Unit) n =>
        ProbComp.eval (nextBitExperiment generator length (A n) n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (WithinTwoStageNextBitControl encUnit) ε)
    (hneg : ∀ B : TwoStageNextBitControlProfile, B.IsPolynomial → Negligible fun n => ε n B) :
    PseudorandomGenerator generator length := by
  have hl : ComputableInPolyTime length encUnary encUnary := PRG.polyTime_length hg hlen
  obtain ⟨chooseProfile, kGlue, sGlue, c, d, hpoly, -, -, hconc⟩ :=
    prg_indistinguishableWithin_of_nextBitTwoStage_control hl hlen
      (fun n => by have := hstretch n; omega) hPred
  refine prg_indistinguishable_of_controlWithin hg hlen hstretch hconc fun B hB => ?_
  obtain ⟨c₀, d₀, hle⟩ := polynomiallyBounded_iff_le.mp hl.polynomiallyBounded
  have hsub : PolynomiallyBounded (fun n => length n - 1) :=
    PolynomiallyBounded.of_forall_le c₀ d₀ fun n => (Nat.sub_le (length n) 1).trans (hle n)
  have hdy : PolynomiallyBounded (fun n => dyadicSize (length n - 1)) :=
    Probability.dyadicSize_polynomiallyBounded.comp hsub
  have hbound : Negligible fun n =>
      ε n (wordNextBitTwoStageControlProfile chooseProfile kGlue sGlue c d B) :=
    hneg _ (TwoStageNextBitControlProfile.IsPolynomial.wordNextBitTwoStage hpoly hB)
  exact hbound.polynomiallyBounded_mul hdy

/-! ### Section 4: Concrete Parallel Composition ([BonehShoup2023], Thm. 3.2, pp. 54–59) -/

/-- `parallelDistinguisher` is uniformly strict PPT when `generator`, `length`, `count`, and
`adversary` are efficient. -/
@[program_certificate]
theorem isPPT_parallelDistinguisher {generator : List Bool → List Bool}
    {length count : ℕ → ℕ} {adversary : Distinguisher}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hl : ComputableInPolyTime length encUnary encUnary)
    (hc : ComputableInPolyTime count encUnary encUnary) (ha : IsPPT encBool adversary) :
    IsPPT encBool (parallelDistinguisher generator length count adversary) := by
  have htest : IsPPTOn (encProd encUnary (encList encBits)) encBool
      (fun p : ℕ × List (List Bool) => adversary p.1 p.2.flatten) := by
    have _ := ha.on
    realize_ppt
  realize_ppt [parallelDistinguisher]

/-- Lift `WithinDistinguisherControl` across `parallelDistinguisher` with fixed reduction
constants `(kGlue, sGlue, c, d)` independent of `adversary` and `n`. -/
theorem exists_withinControlProfile_parallelDistinguisher
    {generator : List Bool → List Bool} {length count : ℕ → ℕ}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hl : ComputableInPolyTime length encUnary encUnary)
    (hc : ComputableInPolyTime count encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (oneCallControlProfile kGlue sGlue c d B)
          (parallelDistinguisher generator length count adversary) := by
  let samp : ℕ × List Bool → ProbComp (ℕ × List (List Bool)) := fun p => do
    let split ← ProbComp.sampleDyadicIndex (count p.1)
    if split < count p.1 then
      let front ← OracleComp.replicate split (BitString.sampleList (length p.1))
      let back ← OracleComp.replicate (count p.1 - split - 1)
        (BitString.sampleList p.1 >>= fun s => pure (generator s))
      return (split, front ++ p.2 :: back)
    else
      return (split, [])
  let prep : (ℕ × List Bool) × (ℕ × List (List Bool)) → ℕ × List Bool :=
    fun ⟨p, _, rows⟩ => (p.1, rows.flatten)
  let post : ((ℕ × List Bool) × (ℕ × List (List Bool))) × Bool → Bool :=
    fun ⟨⟨p, split, _⟩, accept⟩ => if split < count p.1 then accept else false
  have hsamp : IsPPTOn (encProd encUnary encBits) (encProd encUnary (encList encBits)) samp := by
    realize_ppt [samp]
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) (encProd encUnary (encList encBits)))
      (encProd encUnary encBits) := by
    realize_ppt [prep]
  have hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encUnary encBits) (encProd encUnary (encList encBits))) encBool)
      encBool := by
    realize_ppt [post]
  obtain ⟨kGlue, sGlue, c, d, h1, h2, hwrap⟩ := exists_oneCallWrapper_controlTime hsamp hprep hpost
  refine ⟨kGlue, sGlue, c, d, h1, h2, fun n B adversary hB => (hwrap n B adversary hB).congr ?_⟩
  rintro ⟨m, challenge⟩
  simp only [samp, prep, post, parallelDistinguisher, sequenceTest, spliceTest,
    ProbComp.eval_bind, PMF.bind_bind]
  refine congrArg _ (funext fun split => ?_)
  by_cases hlt : split < count m
  · simp only [hlt, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure,
      PMF.pure_bind, List.flatten_append, List.flatten_cons]
    refine congrArg _ (funext fun front => congrArg _ (funext fun back => ?_))
    simp only [PMF.bind_pure]
  · simp [hlt, ProbComp.eval_pure, PMF.bind_const]

/-- Strict `< 1` regime helper for `parallelControlError`. -/
theorem parallelControlError_lt_one {ε : ℕ → ControlProfile → ℝ≥0}
    {count : ℕ → ℕ} {kGlue sGlue c d n : ℕ} {B : ControlProfile}
    (hlt : (dyadicSize (count n) : ℝ≥0) * ε n (oneCallControlProfile kGlue sGlue c d B) < 1) :
    parallelControlError ε count kGlue sGlue c d n B < 1 :=
  hlt

/-- Concrete `WithinDistinguisherControl` security bound for `count`-wise parallel PRG
composition ([BonehShoup2023], Thm. 3.2, pp. 54–59). -/
theorem parallelGenerator_indistinguishableWithin_of_control
    {generator : List Bool → List Bool} {length count : ℕ → ℕ}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hl : ComputableInPolyTime length encUnary encUnary)
    (hc : ComputableInPolyTime count encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame
          ((BitString.uniformList (count n * n)).map (parallelGenerator generator (count n) n))
          (adversary n))
        (fun adversary n => distinguishingGame
          (BitString.uniformList (count n * length n)) (adversary n))
        WithinDistinguisherControl (parallelControlError ε count kGlue sGlue c d) := by
  obtain ⟨kGlue, sGlue, c, d, h1, h2, hlift⟩ :=
    exists_withinControlProfile_parallelDistinguisher hg hl hc
  refine ⟨kGlue, sGlue, c, d, h1, h2, fun n B adversary hB => ?_⟩
  let orig := BitString.sampleList n >>= fun s => pure (generator s)
  let repl := BitString.sampleList (length n)
  have hreal : distinguishingGame
      ((BitString.uniformList (count n * n)).map (parallelGenerator generator (count n) n))
      (adversary n) =
      ProbComp.eval (OracleComp.replicate (count n) orig >>= fun xs => adversary n xs.flatten) := by
    have heval : ProbComp.eval
        (OracleComp.replicate (count n) orig >>= fun xs => pure xs.flatten) =
        (BitString.uniformList (count n * n)).map (parallelGenerator generator (count n) n) := by
      rw [ProbComp.eval_bind, ProbComp.eval_replicate_of_uniformList (count n) n _ generator (by
        simp only [orig, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
        exact PMF.bind_pure_comp _ _)]
      simp only [ProbComp.eval_pure]
      rw [show (fun a : List (List Bool) => PMF.pure a.flatten) = PMF.pure ∘ List.flatten from rfl,
        PMF.bind_pure_comp, PMF.map_comp]
      rfl
    rw [distinguishingGame_eq_bind, ← heval, ProbComp.eval_bind, PMF.monad_bind_eq_bind,
      PMF.bind_bind]
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    exact (ProbComp.eval_bind _ _).symm
  have hideal : distinguishingGame (BitString.uniformList (count n * length n)) (adversary n) =
      ProbComp.eval (OracleComp.replicate (count n) repl >>= fun xs => adversary n xs.flatten) := by
    have hunif : ProbComp.eval
        (OracleComp.replicate (count n) repl >>= fun xs => pure xs.flatten) =
        BitString.uniformList (count n * length n) := by
      rw [ProbComp.eval_bind]
      simpa [repl, ProbComp.eval_pure, PMF.map, Function.comp_def] using
        ProbComp.eval_replicate_sampleList_flatten (count n) (length n)
    rw [distinguishingGame_eq_bind, ← hunif, ProbComp.eval_bind, PMF.monad_bind_eq_bind,
      PMF.bind_bind]
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    exact (ProbComp.eval_bind _ _).symm
  dsimp only
  rw [hreal, hideal]
  have hseq := sequenceTest_advantage repl orig (count n) (fun xs => adversary n xs.flatten)
  have hred := hPRG n _ _ (hlift n B adversary hB)
  have hred' : Experiment.advantage (orig >>= sequenceTest repl orig (count n)
      (fun xs => adversary n xs.flatten))
      (repl >>= sequenceTest repl orig (count n) (fun xs => adversary n xs.flatten)) ≤
      ε n (oneCallControlProfile kGlue sGlue c d B) := by
    refine le_trans (le_of_eq ?_) hred
    simp only [Experiment.advantage, eval_prgRealGame, eval_prgIdealGame,
      distinguishingGame_eq_bind, ProbComp.eval_bind, parallelDistinguisher,
      BitString.eval_sampleList, generatorEnsemble, orig, repl]
    congr 2
  exact hseq.le.trans (mul_le_mul_of_nonneg_left hred' (by positivity))

/-- Asymptotic recovery of `ComputationallyIndistinguishable` for `parallelGenerator` from
concrete `WithinDistinguisherControl` PRG security. -/
theorem parallelGenerator_indistinguishable_of_controlWithin
    {generator : List Bool → List Bool} {length count : ℕ → ℕ}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hl : ComputableInPolyTime length encUnary encUnary)
    (hc : ComputableInPolyTime count encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    ComputationallyIndistinguishable
      (fun n => (BitString.uniformList (count n * n)).map
        (parallelGenerator generator (count n) n))
      (fun n => BitString.uniformList (count n * length n)) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hconc⟩ :=
    parallelGenerator_indistinguishableWithin_of_control hg hl hc hPRG
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  have hbound : Negligible fun n => ε n (oneCallControlProfile kGlue sGlue c d B) :=
    hneg _ (polynomiallyBounded_oneCallControlProfile hB)
  negligible [parallelControlError]

/-! ### Section 5: Concrete Breaks, Strict `< 1` Regime Witnesses, and Stretch Separations -/

/-- `PRG.LFSR.rerunDistinguisher taps ℓ` runs within a single polynomially bounded `ControlProfile`
across all security parameters whenever `taps` and `ℓ` are unary polynomial-time computable. -/
theorem exists_withinControlProfile_lfsr_rerunDistinguisher (taps : ℕ → List Bool) (ℓ : ℕ → ℕ)
    (htaps : ComputableInPolyTime taps encUnary encBits)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinDistinguisherControl n B (PRG.LFSR.rerunDistinguisher taps ℓ) :=
  exists_withinControlProfile_of_isPPTOn
    (PRG.LFSR.isPPT_rerunDistinguisher
      (PRG.LFSR.computableInPolyTime_wordGenerator htaps hℓ)).on

/-- Concrete finite-control refutation of LFSR PRG security under `WithinDistinguisherControl`:
any error surface taking a value strictly below `1 / 2` on the concrete `ControlProfile` of
`PRG.LFSR.rerunDistinguisher taps ℓ` is unconditionally violated. -/
theorem not_prg_controlWithin_lfsr (taps : ℕ → List Bool) (ℓ : ℕ → ℕ)
    (htaps : ComputableInPolyTime taps encUnary encBits)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hsmall : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∃ n, n < ℓ n ∧ ε n B < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame (PRG.LFSR.wordGenerator taps ℓ) adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame ℓ adversary n))
        WithinDistinguisherControl ε := by
  intro hconc
  obtain ⟨B, hpoly, hw⟩ := exists_withinControlProfile_lfsr_rerunDistinguisher taps ℓ htaps hℓ
  obtain ⟨n, hn, hlt⟩ := hsmall B hpoly
  have hle := hconc n B (PRG.LFSR.rerunDistinguisher taps ℓ) (hw n)
  rw [PRG.LFSR.advantage_prg_rerunDistinguisher taps hn] at hle
  exact not_lt_of_ge hle hlt

/-- Concrete length-capped scalar finite-control refutation of LFSR PRG security under
`WithinControlTimeUpTo encBool ℓ`. -/
theorem not_prg_withinControlTimeUpTo_lfsr (taps : ℕ → List Bool) (ℓ : ℕ → ℕ)
    (htaps : ComputableInPolyTime taps encUnary encBits)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {ε : ℕ → StageControlBudget → ℝ≥0}
    (hsmall : ∀ tapes states : ℕ, ∀ T : ℕ → ℕ, PolynomiallyBounded T →
      ∃ n, n < ℓ n ∧ ε n ⟨tapes, states, T n⟩ < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame (PRG.LFSR.wordGenerator taps ℓ) adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame ℓ adversary n))
        (Game.WithinControlTimeUpTo encBool ℓ) ε :=
  PRG.LFSR.not_indistinguishableWithin_wordGenerator
    (PRG.LFSR.computableInPolyTime_wordGenerator htaps hℓ) hsmall

/-- `padZeroBit` is deterministic polynomial-time computable. -/
theorem computableInPolyTime_padZeroBit : ComputableInPolyTime padZeroBit encBits encBits := by
  realize_ppt [padZeroBit]

/-- `lastZeroDistinguisher` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_lastZeroDistinguisher : IsPPT encBool lastZeroDistinguisher := by
  realize_ppt [lastZeroDistinguisher]

private theorem advantage_prg_zeroBitDistinguisher
    {generator : List Bool → List Bool} {D : ℕ → List Bool → ProbComp Bool} {n idx : ℕ}
    (hidx : idx < n + 1)
    (hreal : ProbComp.eval (prgRealGame generator D n) = PMF.pure true)
    (hD : ∀ word, ProbComp.eval (D n word) = PMF.pure (!word.getD idx true)) :
    Game.advantage
      (ProbComp.eval (prgRealGame generator D n))
      (ProbComp.eval (prgIdealGame (· + 1) D n)) = 1 / 2 := by
  have hideal : ProbComp.eval (prgIdealGame (· + 1) D n) = PMF.uniformOfFintype Bool := by
    simp only [prgIdealGame, ProbComp.eval_bind, BitString.eval_sampleList, hD]
    have hcongr :
        (BitString.uniformList (n + 1)).bind (fun word => PMF.pure (!word.getD idx true)) =
        (BitString.uniformList (n + 1)).bind fun word =>
          (PMF.pure false).map fun guess => decide (guess = word.getD idx false) := by
      refine PMF.bind_congr_on_support _ _ _ fun word hword => ?_
      have hlen := BitString.length_of_mem_support_uniformList hword
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : idx < word.length), Option.getD_some]
      change _ = (PMF.pure false).bind (PMF.pure ∘ fun guess => decide (guess = word[idx]))
      rw [PMF.pure_bind]
      simp only [Function.comp_apply]
      cases word[idx] <;> simp
    exact hcongr.trans (uniformList_bind_take_getD_eq_uniform_bool hidx fun _ => PMF.pure false)
  have h1 : Game.succProbability (ProbComp.eval (prgRealGame generator D n)) = 1 := by
    rw [hreal, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  have h2 : Game.succProbability (ProbComp.eval (prgIdealGame (· + 1) D n)) = 2⁻¹ := by
    rw [hideal, Game.succProbability, PMF.uniformOfFintype_apply]
    simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  ext
  rw [Game.coe_advantage, h1, h2]
  norm_num [abs_of_pos]

/-- Exact distinguishing advantage `1 / 2` of `lastZeroDistinguisher` against `padZeroBit`. -/
theorem advantage_prg_padZeroBit_lastZeroDistinguisher (n : ℕ) :
    Game.advantage
      (ProbComp.eval (prgRealGame padZeroBit lastZeroDistinguisher n))
      (ProbComp.eval (prgIdealGame (· + 1) lastZeroDistinguisher n)) = 1 / 2 := by
  refine advantage_prg_zeroBitDistinguisher (Nat.lt_succ_self n) ?_ fun _ => by
    simp [lastZeroDistinguisher, ProbComp.eval_pure]
  simp only [prgRealGame, lastZeroDistinguisher, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_pure]
  refine (PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans (PMF.bind_const _ _)
  have hlen := BitString.length_of_mem_support_uniformList hseed
  simp [padZeroBit, hlen, List.getD_eq_getElem?_getD]

/-- Concrete finite-control refutation of `padZeroBit` under `WithinDistinguisherControl`. -/
theorem not_prg_controlWithin_padZeroBit {ε : ℕ → ControlProfile → ℝ≥0}
    (hsmall : ∀ B : ControlProfile, PolynomiallyBounded B.profile → ∃ n, ε n B < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame padZeroBit adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (· + 1) adversary n))
        WithinDistinguisherControl ε := by
  intro hconc
  obtain ⟨B, hpoly, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_lastZeroDistinguisher.on
  obtain ⟨n, hlt⟩ := hsmall B hpoly
  have hle := hconc n B lastZeroDistinguisher (hw n)
  rw [advantage_prg_padZeroBit_lastZeroDistinguisher n] at hle
  exact not_lt_of_ge hle hlt

/-- `lastZeroTwoStage` is uniformly strict PPT. -/
theorem isPPT_lastZeroTwoStage :
    TwoStage.IsPPT encUnit encNat encBits encBool encUnit lastZeroTwoStage where
  choose := by realize_ppt [lastZeroTwoStage]
  guess := by realize_ppt [lastZeroTwoStage]

/-- Exact two-stage guessing advantage `1 / 2` of `lastZeroTwoStage` against `padZeroBit`. -/
theorem guessingAdvantage_nextBitExperiment_padZeroBit_lastZeroTwoStage (n : ℕ) :
    Game.guessingAdvantage
      (ProbComp.eval (nextBitExperiment padZeroBit (· + 1) (lastZeroTwoStage n) n)) = 1 / 2 := by
  have heval : ProbComp.eval (nextBitExperiment padZeroBit (· + 1) (lastZeroTwoStage n) n) =
      PMF.pure true := by
    simp only [nextBitExperiment, lastZeroTwoStage, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.pure_bind, Nat.lt_succ_self, ↓reduceIte]
    refine (PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans (PMF.bind_const _ _)
    have hlen := BitString.length_of_mem_support_uniformList hseed
    simp [padZeroBit, hlen, List.getD_eq_getElem?_getD]
  rw [heval]
  ext
  rw [Game.coe_guessingAdvantage]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one,
    NNReal.coe_div, NNReal.coe_ofNat]
  norm_num [abs_of_pos]

/-- Concrete finite-control two-stage refutation of `padZeroBit` under `TwoStageControlWithin`. -/
theorem not_nextBitExperiment_twoStageControlWithin_padZeroBit
    {ε : ℕ → TwoStageControlBudget → ℝ≥0}
    (hsmall : ∀ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget →
      ∃ n, ε n (budget n) < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → TwoStage Unit ℕ (List Bool) Bool Unit) n =>
          ProbComp.eval (nextBitExperiment padZeroBit (· + 1) (A n) n))
        (fun _ _ => PMF.uniformOfFintype Bool)
        (TwoStageControlWithin encUnit encNat encBits encBool encUnit) ε := by
  intro hconc
  obtain ⟨budget, hpoly, hw⟩ := twoStage_exists_polyControlSchedule isPPT_lastZeroTwoStage
  obtain ⟨n, hlt⟩ := hsmall budget hpoly
  have hle := hconc n (budget n) lastZeroTwoStage (hw n)
  rw [show Game.advantage
      (ProbComp.eval (nextBitExperiment padZeroBit (· + 1) (lastZeroTwoStage n) n))
      (PMF.uniformOfFintype Bool) =
      Game.guessingAdvantage
      (ProbComp.eval (nextBitExperiment padZeroBit (· + 1) (lastZeroTwoStage n) n)) from rfl,
    guessingAdvantage_nextBitExperiment_padZeroBit_lastZeroTwoStage n] at hle
  exact not_lt_of_ge hle hlt

/-- `modOverflowDistinguisher L` is uniformly strict PPT whenever `L` is unary polynomial time. -/
@[program_certificate]
theorem isPPT_modOverflowDistinguisher {L : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary) :
    IsPPT encBool (modOverflowDistinguisher L) := by
  realize_ppt [modOverflowDistinguisher]

/-- Exact modular-reduction overflow advantage `1 - 2 ^ L n / m n` whenever `2 ^ L n ≤ m n`:
no `L n`-bit word can wrap past `2 ^ L n`, so `modOverflowDistinguisher L` always accepts the
reduced ensemble while accepting only `2 ^ L n / m n` of uniform residues modulo `m n`. -/
theorem advantage_modWord_modOverflowDistinguisher (L m : ℕ → ℕ) {n : ℕ} [NeZero (m n)]
    (hle : 2 ^ L n ≤ m n) :
    Game.advantage
      (distinguishingGame ((BitString.uniformList (L n)).map (modWord (m n)))
        (modOverflowDistinguisher L n))
      (distinguishingGame ((PMF.uniformOfFintype (Fin (m n))).map fun i => encNat i.val)
        (modOverflowDistinguisher L n)) =
      1 - (2 ^ L n : ℝ≥0) / m n := by
  have hlenIff (k : ℕ) : (encNat k).length ≤ L n ↔ k < 2 ^ L n := by
    rw [encNat_apply, Nat.size_eq_bits_len (n := k), Nat.size_le]
  have hreal : distinguishingGame ((BitString.uniformList (L n)).map (modWord (m n)))
      (modOverflowDistinguisher L n) = PMF.pure true := by
    rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map]
    simp only [modOverflowDistinguisher, ProbComp.eval_pure, Function.comp_def]
    refine (PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans (PMF.bind_const _ _)
    have hlen := BitString.length_of_mem_support_uniformList hseed
    have hlt : BitString.binaryValue seed < m n :=
      lt_of_lt_of_le (BitString.binaryValue_lt_two_pow seed) (by rw [hlen]; exact hle)
    have hmod : (modWord (m n) seed).length ≤ L n := by
      rw [modWord, hlenIff, Nat.mod_eq_of_lt hlt]
      simpa [hlen] using BitString.binaryValue_lt_two_pow seed
    simp [hmod]
  have hidealSucc : Game.succProbability
      (distinguishingGame ((PMF.uniformOfFintype (Fin (m n))).map fun i => encNat i.val)
        (modOverflowDistinguisher L n)) = (2 ^ L n : ℝ≥0) / m n := by
    apply NNReal.eq
    rw [Game.succProbability, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map]
    simp only [modOverflowDistinguisher, ProbComp.eval_pure, Function.comp_def, PMF.bind_apply,
      tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply]
    have hsum : (∑ i : Fin (m n),
        (if true = decide ((encNat i.val).length ≤ L n) then (1 : ℝ≥0∞) else 0)) =
        (2 ^ L n : ℝ≥0∞) := by
      have hterm (k : ℕ) :
          (if true = decide ((encNat k).length ≤ L n) then (1 : ℝ≥0∞) else 0) =
          if k < 2 ^ L n then 1 else 0 := by
        by_cases hk : k < 2 ^ L n
        · have h1 : k.bits.length ≤ L n := by simpa [encNat_apply] using (hlenIff k).mpr hk
          simp [hk, h1]
        · have h1 : ¬ k.bits.length ≤ L n := fun h =>
            hk ((hlenIff k).mp (by simpa [encNat_apply] using h))
          simp [hk, h1]
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        if true = decide ((encNat k).length ≤ L n) then (1 : ℝ≥0∞) else 0) (m n),
        ← Finset.sum_range_add_sum_Ico _ hle]
      have hlo : ∑ k ∈ Finset.range (2 ^ L n),
          (if true = decide ((encNat k).length ≤ L n) then (1 : ℝ≥0∞) else 0) =
          (2 ^ L n : ℝ≥0∞) := by
        rw [Finset.sum_congr rfl fun k _ => hterm k]
        simp [Finset.filter_true_of_mem]
      have hhi : ∑ k ∈ Finset.Ico (2 ^ L n) (m n),
          (if true = decide ((encNat k).length ≤ L n) then (1 : ℝ≥0∞) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [hterm k, ite_eq_right_iff]
        intro hlt
        exfalso
        exact absurd hlt (not_lt_of_ge (Finset.mem_Ico.mp hk).1)
      rw [hlo, hhi, add_zero]
    have hmul : (∑ i : Fin (m n), (m n : ℝ≥0∞)⁻¹ *
        if true = decide ((encNat i.val).length ≤ L n) then (1 : ℝ≥0∞) else 0) =
        (m n : ℝ≥0∞)⁻¹ * (2 ^ L n : ℝ≥0∞) := by
      rw [← Finset.mul_sum, hsum]
    have hcoe : (∑ i : Fin (m n), (m n : ℝ≥0∞)⁻¹ *
        if true = decide ((encNat i.val).length ≤ L n) then (1 : ℝ≥0∞) else 0).toNNReal =
        (2 ^ L n : ℝ≥0) / m n := by
      have heq : (∑ i : Fin (m n), (m n : ℝ≥0∞)⁻¹ *
          if true = decide ((encNat i.val).length ≤ L n) then (1 : ℝ≥0∞) else 0) =
          (((2 ^ L n : ℝ≥0) / m n : ℝ≥0) : ℝ≥0∞) := by
        rw [hmul]
        ennreal_to_nnreal
        rw [mul_comm, div_eq_mul_inv]
      simpa [ENNReal.toNNReal_ofNat] using congrArg ENNReal.toNNReal heq
    convert congrArg NNReal.toReal hcoe
  have hleOne : (2 ^ L n : ℝ≥0) / m n ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (NeZero.pos (m n)))]
    exact_mod_cast hle
  apply NNReal.eq
  rw [Game.coe_advantage, hreal, hidealSucc]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one,
    NNReal.coe_sub hleOne]
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hleOne))]

/-- Concrete finite-control refutation of modular reduction in the overflow regime
`2 ^ L n ≤ m n` whenever `ε n B < 1 - 2 ^ L n / m n`. -/
theorem not_modWord_controlWithin_of_overflow (L m : ℕ → ℕ) [∀ n, NeZero (m n)]
    (hL : ComputableInPolyTime L encUnary encUnary) {ε : ℕ → ControlProfile → ℝ≥0}
    (hsmall : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∃ n, 2 ^ L n ≤ m n ∧ ε n B < 1 - (2 ^ L n : ℝ≥0) / m n) :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame ((BitString.uniformList (L n)).map (modWord (m n)))
          (adversary n))
        (fun adversary n => distinguishingGame
          ((PMF.uniformOfFintype (Fin (m n))).map fun i => encNat i.val) (adversary n))
        WithinDistinguisherControl ε := by
  intro hconc
  obtain ⟨B, hpoly, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_modOverflowDistinguisher hL).on
  obtain ⟨n, hle, hlt⟩ := hsmall B hpoly
  have hbound := hconc n B (modOverflowDistinguisher L) (hw n)
  rw [advantage_modWord_modOverflowDistinguisher L m hle] at hbound
  exact not_lt_of_ge hbound hlt

/-- The non-stretching identity generator `id` has zero distinguishing advantage against every
distinguisher at every parameter `n`. -/
theorem advantage_prg_id_eq_zero (adversary : Distinguisher) (n : ℕ) :
    Game.advantage (ProbComp.eval (prgRealGame id adversary n))
      (ProbComp.eval (prgIdealGame id adversary n)) = 0 := by
  simp [eval_prgRealGame, eval_prgIdealGame, generatorEnsemble, PMF.map_id]

/-- `constZeroGenerator` is deterministic polynomial-time computable. -/
theorem computableInPolyTime_constZeroGenerator :
    ComputableInPolyTime constZeroGenerator encBits encBits := by
  realize_ppt [constZeroGenerator]

/-- `constZeroDistinguisher` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_constZeroDistinguisher : IsPPT encBool constZeroDistinguisher := by
  realize_ppt [constZeroDistinguisher]

/-- Exact distinguishing advantage `1 / 2` of `constZeroDistinguisher` against
`constZeroGenerator`. -/
theorem advantage_prg_constZeroGenerator_distinguisher (n : ℕ) :
    Game.advantage
      (ProbComp.eval (prgRealGame constZeroGenerator constZeroDistinguisher n))
      (ProbComp.eval (prgIdealGame (· + 1) constZeroDistinguisher n)) = 1 / 2 := by
  refine advantage_prg_zeroBitDistinguisher (Nat.zero_lt_succ n) ?_ fun _ => by
    simp [constZeroDistinguisher, ProbComp.eval_pure]
  simp only [prgRealGame, constZeroDistinguisher, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_pure]
  refine (PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans (PMF.bind_const _ _)
  have hlen := BitString.length_of_mem_support_uniformList hseed
  simp [constZeroGenerator, hlen, List.getD_eq_getElem?_getD]

/-- Concrete finite-control refutation of `constZeroGenerator` under
`WithinDistinguisherControl`. -/
theorem not_prg_controlWithin_constZeroGenerator {ε : ℕ → ControlProfile → ℝ≥0}
    (hsmall : ∀ B : ControlProfile, PolynomiallyBounded B.profile → ∃ n, ε n B < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame constZeroGenerator adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (· + 1) adversary n))
        WithinDistinguisherControl ε := by
  intro hconc
  obtain ⟨B, hpoly, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn isPPT_constZeroDistinguisher.on
  obtain ⟨n, hlt⟩ := hsmall B hpoly
  have hle := hconc n B constZeroDistinguisher (hw n)
  rw [advantage_prg_constZeroGenerator_distinguisher n] at hle
  exact not_lt_of_ge hle hlt

end

end Cslib.Crypto
