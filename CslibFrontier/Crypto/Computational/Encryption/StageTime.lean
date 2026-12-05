/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Explicit step budgets for two-stage chosen-message adversaries

Concrete `(t, ε)` security theorems for public-key encryption measure a chosen-message adversary
`Encryption.AdversaryOf Msg` by a pair of step profiles `T : StageTime` (`T.choose` and `T.guess`):
`T.choose m` bounds message selection on encoded `(n, pk)` inputs of length `m`, and `T.guess m`
bounds guessing on encoded `(n, state, ct)` inputs of length `m`. A reduction from such an adversary
to a decisional problem typically runs message selection on a prepared public key, runs some fixed
polynomial-time glue (encryption, a challenge transformation), runs guessing on a prepared input,
and post-processes the guess. This module bounds the running time of every reduction of this shape
by the explicit function `twoStageWrapperTime c d T` of the adversary's profile, for glue constants
`(c, d)` that depend only on the glue, never on the adversary.

`WithinStageTime` and `WithinStageTimeUpTo` bound halting machine transitions via
`ComputesInTimeOn`, without bounding finite-control state count or description size (`#5285`,
`#11120`); accordingly they support finite conditional transfers at a given parameter rather than
concrete-to-asymptotic recovery of computational hardness assumptions.

## Main definitions

* `Cslib.Crypto.Encryption.StageTime`: named two-stage step profiles `(choose, guess)`.
* `Cslib.Crypto.Encryption.WithinStageTime`: the two-stage step-profile predicate on adversaries.
* `Cslib.Crypto.Encryption.WithinStageTimeUpTo`, `Cslib.Crypto.Encryption.stageChooseLen`,
  `Cslib.Crypto.Encryption.stageGuessLen`: scalar two-stage budgets up to explicit input-length
  thresholds.
* `Cslib.Crypto.Encryption.callTime`, `Cslib.Crypto.Encryption.twoStageWrapperTime`: the explicit
  polynomial overhead charged for one prepared adversary call and a whole wrapper.

## Main results

* `Cslib.Crypto.Encryption.exists_twoStageWrapper_time`: every two-stage wrapper with
  polynomial-time glue runs within `twoStageWrapperTime c d T` steps for fixed constants `(c, d)`.
* `Cslib.Crypto.Encryption.polynomiallyBounded_twoStageWrapperTime`: the overhead is polynomial in
  polynomial adversary profiles.
* `Cslib.Crypto.Encryption.withinStepProfileUpTo_of_twoStageWrapperTime`: scalar adversary budgets
  give scalar reduction budgets.
* `Cslib.Crypto.Encryption.AdversaryOf.IsPPT.exists_withinStageTime`: every uniform strict PPT
  adversary has a polynomial step profile.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], for the
  concrete reading of security reductions, in which the running time of a reduction is the running
  time of the adversary plus explicit overhead.
-/

@[expose] public section

namespace Cslib.Crypto.Encryption

open Cslib.Probability Turing.MultiTapeTM

/-! ### Step profiles and explicit overhead functions -/

/-- Named two-stage step profile for `Encryption.AdversaryOf Msg`: `choose m` bounds
`adversary.choose` on encoded `(n, pk)` inputs of length `m`, and `guess m` bounds `adversary.guess`
on `encGuessInput (n, state, ct)` inputs of length `m`. -/
structure StageTime where
  /-- Step profile bounding `adversary.choose` in encoded `(1ⁿ, pk)` input length. -/
  choose : ℕ → ℕ
  /-- Step profile bounding `adversary.guess` in encoded `(1ⁿ, state, ct)` input length. -/
  guess : ℕ → ℕ

/-- A two-stage step profile `T` for `adversary : Encryption.AdversaryOf Msg`: `T.choose m` bounds
`adversary.choose` on encoded `(n, pk)` inputs of length `m`, and `T.guess m` bounds
`adversary.guess` on `encGuessInput (n, state, ct)` inputs of length `m`. The parameter `n` is
unused, and the predicate bounds halting transitions without bounding finite-control size (`#5285`,
`#11120`), so it supports finite conditional transfers rather than asymptotic recovery. -/
def WithinStageTime {Msg : Type} (encMsg : Msg ↪ List Bool) (_n : ℕ)
    (T : StageTime) (adversary : AdversaryOf Msg) : Prop :=
  ComputesInTimeOn (encProd encUnary encBits) (encChoiceOut encMsg)
    (fun p => T.choose (encProd encUnary encBits p).length)
    (fun p => adversary.choose p.1 p.2) ∧
  ComputesInTimeOn encGuessInput encBool
    (fun x => T.guess (encGuessInput x).length)
    (fun (n, state, ct) => adversary.guess n state ct)

/-- The step charge of one adversary stage with profile `T`, run on an input prepared by
polynomial-time glue and returned together with the stage's own input. -/
def callTime (c d : ℕ) (T : ℕ → ℕ) (m : ℕ) : ℕ :=
  3 * gluePoly c d m + stepEnvelope T (gluePoly c d m) + 4

/-- **Explicit overhead of a two-stage wrapper.** The step budget, as a function of the encoded
input length of the reduction, of message selection (`T.choose`) on a prepared public key,
followed by polynomial-time glue, guessing (`T.guess`) on a prepared input, and polynomial-time
post-processing, with glue constants `(c, d)`. -/
def twoStageWrapperTime (c d : ℕ) (T : StageTime) : ℕ → ℕ :=
  seqTime (callTime c d T.choose)
    (seqTime (fun m => 2 * gluePoly c d m) (seqTime (callTime c d T.guess) (gluePoly c d)))

theorem callTime_mono (c d : ℕ) (T : ℕ → ℕ) : Monotone (callTime c d T) := fun _ _ h => by
  have hg := gluePoly_mono (c := c) (d := d) le_rfl le_rfl h
  have := stepEnvelope_mono T hg
  simp only [callTime]
  omega

theorem twoStageWrapperTime_mono (c d : ℕ) (T : StageTime) :
    Monotone (twoStageWrapperTime c d T) := by
  have hg : Monotone (gluePoly c d) := fun _ _ h => gluePoly_mono le_rfl le_rfl h
  exact seqTime_mono (callTime_mono c d T.choose) (seqTime_mono (fun _ _ h => Nat.mul_le_mul_left 2
    (hg h)) (seqTime_mono (callTime_mono c d T.guess) hg))

theorem callTime_le {c d c' d' : ℕ} (hc : c ≤ c') (hd : d ≤ d') (T : ℕ → ℕ) (m : ℕ) :
    callTime c d T m ≤ callTime c' d' T m := by
  have hg := gluePoly_mono (m := m) hc hd le_rfl
  have := stepEnvelope_mono T hg
  simp only [callTime]
  omega

/-- Larger glue constants give a larger wrapper overhead. -/
theorem twoStageWrapperTime_le {c d c' d' : ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (T : StageTime) (m : ℕ) :
    twoStageWrapperTime c d T m ≤ twoStageWrapperTime c' d' T m := by
  have hg : ∀ m, gluePoly c d m ≤ gluePoly c' d' m := fun _ => gluePoly_mono hc hd le_rfl
  have hgm : Monotone (gluePoly c' d') := fun _ _ h => gluePoly_mono le_rfl le_rfl h
  exact seqTime_le (callTime_le hc hd T.choose)
    (seqTime_le (fun m => Nat.mul_le_mul_left 2 (hg m))
      (seqTime_le (callTime_le hc hd T.guess) hg hgm)
      (seqTime_mono (callTime_mono c' d' T.guess) hgm))
    (seqTime_mono (fun _ _ h => Nat.mul_le_mul_left 2 (hgm h))
      (seqTime_mono (callTime_mono c' d' T.guess) hgm)) m

/-! ### Scalar budgets up to explicit input-length thresholds -/

/-- The encoded input-length threshold up to which message selection must respect a scalar budget,
for reductions on inputs of length at most `M`: the length `gluePoly c d M` of a prepared public
key. -/
def stageChooseLen (c d M : ℕ) : ℕ :=
  gluePoly c d M

/-- The encoded input-length threshold up to which guessing must respect the stage-2 budget
`tGuess`, for reductions on inputs of length at most `M` when message selection has stage-1 budget
`tChoose`: the length of a prepared guessing input after message selection within `tChoose` steps
and polynomial-time glue. -/
def stageGuessLen (c d tChoose M : ℕ) : ℕ :=
  gluePoly c d (2 * gluePoly c d (callTime c d (fun _ => tChoose) M))

private lemma callTime_le_const {c d t a A : ℕ} {T : ℕ → ℕ} (haA : a ≤ A)
    (hT : ∀ k ≤ gluePoly c d A, T k ≤ t) : callTime c d T a ≤ callTime c d (fun _ => t) A := by
  have hg := gluePoly_mono (c := c) (d := d) le_rfl le_rfl haA
  have := stepEnvelope_le fun k hk => hT k (hk.trans hg)
  simp only [callTime, stepEnvelope_const]
  omega

/-- **Scalar wrapper overhead.** If message selection respects `tChoose` on inputs up to
`stageChooseLen c d M` and guessing respects `tGuess` on inputs up to
`stageGuessLen c d tChoose M`, then on every input of length at most `M` the wrapper overhead is at
most that of the stage-constant profile `⟨fun _ => tChoose, fun _ => tGuess⟩`, evaluated at `M`.
Separating `tChoose` and `tGuess` lets `tGuess` dominate `stageGuessLen c d tChoose M` even when
`T.guess m ≥ m`. -/
theorem twoStageWrapperTime_le_const {c d tChoose tGuess M m : ℕ} {T : StageTime}
    (h₁ : ∀ k ≤ stageChooseLen c d M, T.choose k ≤ tChoose)
    (h₂ : ∀ k ≤ stageGuessLen c d tChoose M, T.guess k ≤ tGuess) (hm : m ≤ M) :
    twoStageWrapperTime c d T m ≤
      twoStageWrapperTime c d ⟨fun _ => tChoose, fun _ => tGuess⟩ M := by
  have hg : Monotone (gluePoly c d) := fun _ _ h => gluePoly_mono le_rfl le_rfl h
  have hA := callTime_le_const hm h₁
  have hgA := hg hA
  have hC := callTime_le_const (Nat.mul_le_mul_left 2 hgA) h₂
  have hgC := hg hC
  simp only [twoStageWrapperTime, seqTime]
  omega

/-- An adversary respects separate scalar stage budgets `t = (tChoose, tGuess)` up to the explicit
input-length thresholds `chooseLen n` (message selection, `t.1`) and `guessLen n t.1` (guessing,
`t.2`). Inputs longer than those thresholds are unconstrained (`#5285`, `#11120`). -/
def WithinStageTimeUpTo {Msg : Type} (encMsg : Msg ↪ List Bool) (chooseLen : ℕ → ℕ)
    (guessLen : ℕ → ℕ → ℕ) (n : ℕ) (t : ℕ × ℕ) (adversary : AdversaryOf Msg) : Prop :=
  ∃ T : StageTime,
    (∀ m ≤ chooseLen n, T.choose m ≤ t.1) ∧
    (∀ m ≤ guessLen n t.1, T.guess m ≤ t.2) ∧
    WithinStageTime encMsg n T adversary

/-- **Scalar reduction budgets.** If a reduction built from any adversary with profile `T` runs
within `twoStageWrapperTime c d T`, then a reduction built from an adversary respecting separate
scalar stage budgets `t = (tChoose, tGuess)` up to `stageChooseLen c d (maxLen n)` and
`stageGuessLen c d t.1 (maxLen n)` respects the scalar budget
`twoStageWrapperTime c d ⟨fun _ => t.1, fun _ => t.2⟩ (maxLen n)` on inputs up to `maxLen n`. -/
theorem withinStepProfileUpTo_of_twoStageWrapperTime {α β Msg : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {encMsg : Msg ↪ List Bool} {maxLen : ℕ → ℕ} {c d n : ℕ}
    {t : ℕ × ℕ} {adversary : AdversaryOf Msg} {program : α → ProbComp β}
    (hred : ∀ T, WithinStageTime encMsg n T adversary →
      WithinStepProfile input output n (twoStageWrapperTime c d T) program)
    (hA : WithinStageTimeUpTo encMsg (fun n => stageChooseLen c d (maxLen n))
      (fun n tChoose => stageGuessLen c d tChoose (maxLen n)) n t adversary) :
    WithinStepProfileUpTo input output maxLen n
      (twoStageWrapperTime c d ⟨fun _ => t.1, fun _ => t.2⟩ (maxLen n)) program := by
  obtain ⟨T, h₁, h₂, hT⟩ := hA
  exact ⟨_, fun m hm => twoStageWrapperTime_le_const h₁ h₂ hm, hred T hT⟩

/-! ### Polynomial bounds and wrapper realization -/

theorem polynomiallyBounded_callTime (c d : ℕ) {T : ℕ → ℕ} (hT : PolynomiallyBounded T) :
    PolynomiallyBounded (callTime c d T) :=
  (((PolynomiallyBounded.const 3).mul (polynomiallyBounded_gluePoly c d)).add
    ((polynomiallyBounded_stepEnvelope hT).comp (polynomiallyBounded_gluePoly c d))).add (.const 4)

/-- The explicit wrapper overhead is polynomial in polynomial adversary profiles. -/
theorem polynomiallyBounded_twoStageWrapperTime (c d : ℕ) {T : StageTime}
    (h₁ : PolynomiallyBounded T.choose) (h₂ : PolynomiallyBounded T.guess) :
    PolynomiallyBounded (twoStageWrapperTime c d T) :=
  polynomiallyBounded_seqTime (polynomiallyBounded_callTime c d h₁)
    (polynomiallyBounded_seqTime
      ((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c d))
      (polynomiallyBounded_seqTime (polynomiallyBounded_callTime c d h₂)
        (polynomiallyBounded_gluePoly c d)))

/-- Every uniform strict PPT adversary has a single polynomial two-stage step profile across all
security parameters. -/
theorem AdversaryOf.IsPPT.exists_withinStageTime {Msg : Type} {encMsg : Msg ↪ List Bool}
    {adversary : AdversaryOf Msg} (hA : adversary.IsPPT encMsg) :
    ∃ T : StageTime, PolynomiallyBounded T.choose ∧ PolynomiallyBounded T.guess ∧
      ∀ n, WithinStageTime encMsg n T adversary := by
  obtain ⟨t₁, ⟨T₁, hT₁, hle₁⟩, hc₁⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.choose.on
  obtain ⟨t₂, ⟨T₂, hT₂, hle₂⟩, hc₂⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.guess
  exact ⟨⟨T₁, T₂⟩, hT₁, hT₂, fun _ => ⟨hc₁.mono fun p => hle₁ p, hc₂.mono fun x => hle₂ x⟩⟩

private lemma keep_call_le_callTime {c₁ d₁ c₂ d₂ c d : ℕ} (T : ℕ → ℕ) (h₁ : c₁ ≤ c)
    (h₁' : d₁ ≤ d) (h₂ : c₂ ≤ c) (h₂' : d₂ ≤ d) (m : ℕ) :
    gluePoly c₁ d₁ m + (2 * gluePoly c₂ d₂ m + stepEnvelope T (gluePoly c₂ d₂ m) + 4) ≤
      callTime c d T m := by
  have ha := gluePoly_mono (m := m) h₁ h₁' le_rfl
  have hb := gluePoly_mono (m := m) h₂ h₂' le_rfl
  have he := stepEnvelope_mono T hb
  simp only [callTime]
  omega

private lemma add_gluePoly_le {c₁ d₁ c₂ d₂ c d : ℕ} (h₁ : c₁ ≤ c) (h₁' : d₁ ≤ d) (h₂ : c₂ ≤ c)
    (h₂' : d₂ ≤ d) (m : ℕ) : gluePoly c₁ d₁ m + gluePoly c₂ d₂ m ≤ 2 * gluePoly c d m := by
  have ha := gluePoly_mono (m := m) h₁ h₁' le_rfl
  have hb := gluePoly_mono (m := m) h₂ h₂' le_rfl
  omega

/-- **Explicit running time of two-stage wrappers.** Let a reduction on inputs `x : X` run message
selection on `prep₁ x`, then the polynomial-time probabilistic glue `glue (x, choice)`, then
guessing on `prep₂ ((x, choice), g)`, and return `post (((x, choice), g), b)` for the guess `b`.
If `prep₁`, `prep₂`, and `post` are polynomial-time and `glue` is uniform strict PPT, then there
are constants `(c, d)`, depending only on the glue, such that the reduction built from any
adversary with two-stage profile `T` runs within `twoStageWrapperTime c d T` steps of its encoded
input length. -/
theorem exists_twoStageWrapper_time {X Γ Msg : Type} {encX : X ↪ List Bool}
    {encΓ : Γ ↪ List Bool} {encMsg : Msg ↪ List Bool} {prep₁ : X → ℕ × List Bool}
    {glue : X × ChoiceOut Msg → ProbComp Γ}
    {prep₂ : (X × ChoiceOut Msg) × Γ → ℕ × List Bool × List Bool}
    {post : ((X × ChoiceOut Msg) × Γ) × Bool → Bool}
    (hprep₁ : ComputableInPolyTime prep₁ encX (encProd encUnary encBits))
    (hglue : IsPPTOn (encProd encX (encChoiceOut encMsg)) encΓ glue)
    (hprep₂ : ComputableInPolyTime prep₂
      (encProd (encProd encX (encChoiceOut encMsg)) encΓ) encGuessInput)
    (hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encX (encChoiceOut encMsg)) encΓ) encBool) encBool) :
    ∃ c d : ℕ, ∀ (n : ℕ) (adversary : AdversaryOf Msg) (T : StageTime),
      WithinStageTime encMsg n T adversary →
      ComputesInTimeOn encX encBool (fun x => twoStageWrapperTime c d T (encX x).length)
        (fun x => do
          let choice ← adversary.choose (prep₁ x).1 (prep₁ x).2
          let g ← glue (x, choice)
          let (n', state, ct) := prep₂ ((x, choice), g)
          let b ← adversary.guess n' state ct
          return post (((x, choice), g), b)) := by
  obtain ⟨c₁, d₁, -, -, hkeep₁⟩ := exists_keep_time (keep := fun x : X => x) (input := encX)
    ComputableInPolyTime.id'
  obtain ⟨c₂, d₂, -, -, hkeep₂⟩ := exists_keep_time (keep := fun y : X × ChoiceOut Msg => y)
    (input := encProd encX (encChoiceOut encMsg)) ComputableInPolyTime.id'
  obtain ⟨c₃, d₃, -, -, hkeep₃⟩ := exists_keep_time
    (keep := fun z : (X × ChoiceOut Msg) × Γ => z)
    (input := encProd (encProd encX (encChoiceOut encMsg)) encΓ) ComputableInPolyTime.id'
  obtain ⟨c₄, d₄, -, -, hcall₁⟩ := exists_prepare_time hprep₁
  obtain ⟨c₅, d₅, -, -, hcall₂⟩ := exists_prepare_time hprep₂
  obtain ⟨c₆, d₆, -, -, hpostT, -⟩ := exists_pure_time hpost
  obtain ⟨tg, ⟨Tg, hTg, hleg⟩, hcg⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hglue
  obtain ⟨c₇, d₇, -, -, hgle⟩ := exists_le_gluePoly hTg
  let c := c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇
  let d := d₁ + d₂ + d₃ + d₄ + d₅ + d₆ + d₇
  refine ⟨c, d, fun n adversary T hA => ?_⟩
  have stageA := (hkeep₁ (hcall₁ hA.1)).mono (t₂ := fun x => callTime c d T.choose (encX x).length)
    fun _ => keep_call_le_callTime T.choose (by omega) (by omega) (by omega) (by omega) _
  have stageB := (hkeep₂ (hcg.mono fun y => (hleg y).trans (hgle _))).mono
    (t₂ := fun y => 2 * gluePoly c d (encProd encX (encChoiceOut encMsg) y).length)
    fun _ => add_gluePoly_le (by omega) (by omega) (by omega) (by omega) _
  have stageC := (hkeep₃ (hcall₂ hA.2)).mono (t₂ := fun z =>
      callTime c d T.guess (encProd (encProd encX (encChoiceOut encMsg)) encΓ z).length)
    fun _ => keep_call_le_callTime T.guess (by omega) (by omega) (by omega) (by omega) _
  have stageD := hpostT.mono (t₂ := fun w => gluePoly c d
      (encProd (encProd (encProd encX (encChoiceOut encMsg)) encΓ) encBool w).length)
    fun _ => gluePoly_mono (by omega) (by omega) le_rfl
  have hgm : Monotone (gluePoly c d) := fun _ _ h => gluePoly_mono le_rfl le_rfl h
  have hCD := ComputesInTimeOn.bind_seqTime (t₁ := callTime c d T.guess) hgm stageC stageD
  have hBCD := ComputesInTimeOn.bind_seqTime (t₁ := fun m => 2 * gluePoly c d m)
    (seqTime_mono (callTime_mono c d T.guess) hgm) stageB hCD
  have hABCD := ComputesInTimeOn.bind_seqTime (t₁ := callTime c d T.choose)
    (seqTime_mono (fun _ _ h => Nat.mul_le_mul_left 2 (hgm h))
      (seqTime_mono (callTime_mono c d T.guess) hgm)) stageA hBCD
  exact hABCD.congr fun x => by simp only [bind_map_left]

end Cslib.Crypto.Encryption
