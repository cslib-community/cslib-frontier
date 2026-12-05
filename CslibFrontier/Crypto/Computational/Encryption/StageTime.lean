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
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelFacts

/-!
# Explicit step budgets for two-stage chosen-message adversaries

Concrete `(t, ε)` security theorems for public-key encryption measure a chosen-message adversary
`Encryption.AdversaryOf Msg` by a pair of step profiles `T = (T.1, T.2)`: `T.1 m` bounds message
selection on encoded `(n, pk)` inputs of length `m`, and `T.2 m` bounds guessing on encoded
`(n, state, ct)` inputs of length `m`. A reduction from such an adversary to a decisional problem
typically runs message selection on a prepared public key, runs some fixed polynomial-time glue
(encryption, a challenge transformation), runs guessing on a prepared input, and post-processes the
guess. This module bounds the running time of every reduction of this shape by the explicit
function `twoStageWrapperTime c d T` of the adversary's profile, for glue constants `(c, d)` that
depend only on the glue, never on the adversary.

## Main definitions

* `Cslib.Crypto.WithinStepProfile`, `Cslib.Crypto.WithinStepProfileUpTo`: a program runs within
  a length-indexed step profile, or within a scalar budget up to an input-length threshold.
* `Cslib.Crypto.Encryption.WithinStageTimeUpTo`, `Cslib.Crypto.Encryption.stageChooseLen`,
  `Cslib.Crypto.Encryption.stageGuessLen`: scalar two-stage budgets up to explicit input-length
  thresholds.
* `Cslib.Crypto.Encryption.WithinStageTime`: the two-stage step-profile predicate on adversaries.
* `Cslib.Crypto.Encryption.stepEnvelope`: the monotone envelope `max_{k ≤ m} T k` of a profile.
* `Cslib.Crypto.Encryption.gluePoly`, `Cslib.Crypto.Encryption.seqTime`,
  `Cslib.Crypto.Encryption.callTime`, `Cslib.Crypto.Encryption.twoStageWrapperTime`: the explicit
  polynomial overhead charged for glue, sequential composition, one prepared adversary call, and a
  whole wrapper.

## Main results

* `Cslib.Crypto.indistinguishable_of_withinStepProfile`: concrete step-profile security with a
  negligible error along polynomial profiles implies asymptotic security against strict PPT.
* `Cslib.Crypto.Encryption.exists_twoStageWrapper_time`: every two-stage wrapper with
  polynomial-time glue runs within `twoStageWrapperTime c d T` steps for fixed constants `(c, d)`.
* `Cslib.Crypto.Encryption.polynomiallyBounded_twoStageWrapperTime`: the overhead is polynomial in
  polynomial adversary profiles.
* `Cslib.Crypto.Encryption.withinStepProfileUpTo_of_twoStageWrapperTime`: scalar adversary budgets
  give scalar reduction budgets.
* `Cslib.Crypto.Encryption.AdversaryOf.IsPPT.exists_withinStageTime`: every uniform strict PPT
  adversary has a polynomial step profile.
* `Cslib.Crypto.Encryption.indistinguishable_of_twoStageWrapperBound`: concrete-to-asymptotic
  bridge for wrapper bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], for the
  concrete reading of security reductions, in which the running time of a reduction is the running
  time of the adversary plus explicit overhead.
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib.Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM

/-- A program on `input`-encoded arguments runs within the length-indexed step profile `T`: one
halting fair-coin machine realizes it within `T m` steps on every encoded input of length `m`. The
parameter `n` of the resource predicate is not used: the profile covers every input length. -/
def WithinStepProfile {α β : Type} (input : α ↪ List Bool) (output : β ↪ List Bool) (_n : ℕ)
    (T : ℕ → ℕ) (program : α → ProbComp β) : Prop :=
  ComputesInTimeOn input output (fun a => T (input a).length) program

/-- A program respects the scalar budget `t` on all encoded inputs of length at most `maxLen n`:
some step profile within `t` up to that length realizes it. -/
def WithinStepProfileUpTo {α β : Type} (input : α ↪ List Bool) (output : β ↪ List Bool)
    (maxLen : ℕ → ℕ) (n t : ℕ) (program : α → ProbComp β) : Prop :=
  ∃ T : ℕ → ℕ, (∀ m ≤ maxLen n, T m ≤ t) ∧ WithinStepProfile input output n T program

/-- Every uniform strict PPT program has a polynomial step profile. -/
theorem exists_withinStepProfile_of_isPPTOn {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {program : α → ProbComp β} (h : IsPPTOn input output program) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧ ∀ n, WithinStepProfile input output n T program := by
  obtain ⟨t, ⟨T, hT, hle⟩, hc⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp h
  exact ⟨T, hT, fun _ => hc.mono hle⟩

/-- **Concrete-to-asymptotic bridge for step profiles.** If every adversary whose program runs
within step profile `T` has advantage at most `ε n T`, and `ε` is negligible along every polynomial
profile, then the two game families are asymptotically indistinguishable against adversaries whose
programs are uniform strict PPT. -/
theorem indistinguishable_of_withinStepProfile {α β : Type} {Adversary : Type*}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {run : Adversary → α → ProbComp β}
    {game1 game2 : Adversary → ℕ → Game} {ε : ℕ → (ℕ → ℕ) → NNReal}
    (h : Game.IndistinguishableWithin game1 game2
      (fun n T adversary => WithinStepProfile input output n T (run adversary)) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε n T) :
    Game.Indistinguishable game1 game2 fun adversary => IsPPTOn input output (run adversary) := by
  intro adversary hA
  obtain ⟨T, hT, hW⟩ := exists_withinStepProfile_of_isPPTOn hA
  exact negligible_of_le (hneg T hT) fun n => h n T adversary (hW n)

namespace Encryption

/-! ### Step profiles and explicit overhead functions -/

/-- A two-stage step profile `T` for `adversary : Encryption.AdversaryOf Msg`: `T.1 m` bounds
`adversary.choose` on encoded `(n, pk)` inputs of length `m`, and `T.2 m` bounds `adversary.guess`
on `encGuessInput (n, state, ct)` inputs of length `m`. The parameter `n` of the resource predicate
is not used: the profile covers every input length. -/
def WithinStageTime {Msg : Type} (encMsg : Msg ↪ List Bool) (_n : ℕ)
    (T : (ℕ → ℕ) × (ℕ → ℕ)) (adversary : AdversaryOf Msg) : Prop :=
  ComputesInTimeOn (encProd encUnary encBits) (encChoiceOut encMsg)
    (fun p => T.1 (encProd encUnary encBits p).length)
    (fun p => adversary.choose p.1 p.2) ∧
  ComputesInTimeOn encGuessInput encBool
    (fun x => T.2 (encGuessInput x).length)
    (fun x => adversary.guess x.1 x.2.1 x.2.2)

/-- Monotone envelope `max_{k ≤ m} T k` of a step profile `T`. -/
def stepEnvelope (T : ℕ → ℕ) (m : ℕ) : ℕ :=
  Finset.sup (Finset.range (m + 1)) T

/-- The polynomial `c * (m + 1) ^ d` charged for fixed polynomial-time glue. -/
def gluePoly (c d m : ℕ) : ℕ :=
  c * (m + 1) ^ d

/-- The step charge `2 * t₁ m + t₂ (t₁ m) + 4` of running a length-`m` stage within `t₁` steps
followed by a stage within `t₂` steps of its (at most `t₁ m`-bit) intermediate input. -/
def seqTime (t₁ t₂ : ℕ → ℕ) (m : ℕ) : ℕ :=
  2 * t₁ m + t₂ (t₁ m) + 4

/-- The step charge of one adversary stage with profile `T`, run on an input prepared by
polynomial-time glue and returned together with the stage's own input. -/
def callTime (c d : ℕ) (T : ℕ → ℕ) (m : ℕ) : ℕ :=
  3 * gluePoly c d m + stepEnvelope T (gluePoly c d m) + 4

/-- **Explicit overhead of a two-stage wrapper.** The step budget, as a function of the encoded
input length of the reduction, of message selection with profile `T.1` on a prepared public key,
followed by polynomial-time glue, guessing with profile `T.2` on a prepared input, and
polynomial-time post-processing, with glue constants `(c, d)`. -/
def twoStageWrapperTime (c d : ℕ) (T : (ℕ → ℕ) × (ℕ → ℕ)) : ℕ → ℕ :=
  seqTime (callTime c d T.1)
    (seqTime (fun m => 2 * gluePoly c d m) (seqTime (callTime c d T.2) (gluePoly c d)))

theorem le_stepEnvelope (T : ℕ → ℕ) {k m : ℕ} (h : k ≤ m) : T k ≤ stepEnvelope T m :=
  Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem stepEnvelope_mono (T : ℕ → ℕ) : Monotone (stepEnvelope T) := fun _ _ h =>
  Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))

theorem stepEnvelope_le {T : ℕ → ℕ} {m t : ℕ} (h : ∀ k ≤ m, T k ≤ t) : stepEnvelope T m ≤ t :=
  Finset.sup_le fun k hk => h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

theorem gluePoly_mono {c d c' d' m m' : ℕ} (hc : c ≤ c') (hd : d ≤ d') (hm : m ≤ m') :
    gluePoly c d m ≤ gluePoly c' d' m' :=
  Nat.mul_le_mul hc (le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ hm) d)
    (Nat.pow_le_pow_right (Nat.succ_pos m') hd))

theorem le_gluePoly {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (m : ℕ) : m ≤ gluePoly c d m :=
  calc m ≤ (m + 1) ^ 1 := by simp
    _ ≤ (m + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos m) hd
    _ ≤ c * (m + 1) ^ d := Nat.le_mul_of_pos_left _ hc

theorem seqTime_mono {t₁ t₂ : ℕ → ℕ} (h₁ : Monotone t₁) (h₂ : Monotone t₂) :
    Monotone (seqTime t₁ t₂) := fun _ _ h => by
  have := h₁ h
  have := h₂ this
  simp only [seqTime]
  omega

theorem callTime_mono (c d : ℕ) (T : ℕ → ℕ) : Monotone (callTime c d T) := fun _ _ h => by
  have hg := gluePoly_mono (c := c) (d := d) le_rfl le_rfl h
  have := stepEnvelope_mono T hg
  simp only [callTime]
  omega

theorem twoStageWrapperTime_mono (c d : ℕ) (T : (ℕ → ℕ) × (ℕ → ℕ)) :
    Monotone (twoStageWrapperTime c d T) := by
  have hg : Monotone (gluePoly c d) := fun _ _ h => gluePoly_mono le_rfl le_rfl h
  exact seqTime_mono (callTime_mono c d T.1) (seqTime_mono (fun _ _ h => Nat.mul_le_mul_left 2
    (hg h)) (seqTime_mono (callTime_mono c d T.2) hg))

theorem seqTime_le {t₁ t₂ t₁' t₂' : ℕ → ℕ} (h₁ : ∀ m, t₁ m ≤ t₁' m) (h₂ : ∀ m, t₂ m ≤ t₂' m)
    (h₂' : Monotone t₂') (m : ℕ) : seqTime t₁ t₂ m ≤ seqTime t₁' t₂' m := by
  have := h₁ m
  have := (h₂ (t₁ m)).trans (h₂' (h₁ m))
  simp only [seqTime]
  omega

theorem callTime_le {c d c' d' : ℕ} (hc : c ≤ c') (hd : d ≤ d') (T : ℕ → ℕ) (m : ℕ) :
    callTime c d T m ≤ callTime c' d' T m := by
  have hg := gluePoly_mono (m := m) hc hd le_rfl
  have := stepEnvelope_mono T hg
  simp only [callTime]
  omega

/-- Larger glue constants give a larger wrapper overhead. -/
theorem twoStageWrapperTime_le {c d c' d' : ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (T : (ℕ → ℕ) × (ℕ → ℕ)) (m : ℕ) :
    twoStageWrapperTime c d T m ≤ twoStageWrapperTime c' d' T m := by
  have hg : ∀ m, gluePoly c d m ≤ gluePoly c' d' m := fun _ => gluePoly_mono hc hd le_rfl
  have hgm : Monotone (gluePoly c' d') := fun _ _ h => gluePoly_mono le_rfl le_rfl h
  exact seqTime_le (callTime_le hc hd T.1)
    (seqTime_le (fun m => Nat.mul_le_mul_left 2 (hg m))
      (seqTime_le (callTime_le hc hd T.2) hg hgm) (seqTime_mono (callTime_mono c' d' T.2) hgm))
    (seqTime_mono (fun _ _ h => Nat.mul_le_mul_left 2 (hgm h))
      (seqTime_mono (callTime_mono c' d' T.2) hgm)) m

/-! ### Scalar budgets up to explicit input-length thresholds -/

/-- The encoded input-length threshold up to which message selection must respect a scalar budget,
for reductions on inputs of length at most `M`: the length `gluePoly c d M` of a prepared public
key. -/
def stageChooseLen (c d M : ℕ) : ℕ :=
  gluePoly c d M

/-- The encoded input-length threshold up to which guessing must respect the scalar budget `t`, for
reductions on inputs of length at most `M`: the length of a prepared guessing input after message
selection within `t` steps and polynomial-time glue. -/
def stageGuessLen (c d t M : ℕ) : ℕ :=
  gluePoly c d (2 * gluePoly c d (callTime c d (fun _ => t) M))

theorem stepEnvelope_const (t m : ℕ) : stepEnvelope (fun _ => t) m = t :=
  Finset.sup_const ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ t

private lemma callTime_le_const {c d t a A : ℕ} {T : ℕ → ℕ} (haA : a ≤ A)
    (hT : ∀ k ≤ gluePoly c d A, T k ≤ t) : callTime c d T a ≤ callTime c d (fun _ => t) A := by
  have hg := gluePoly_mono (c := c) (d := d) le_rfl le_rfl haA
  have := stepEnvelope_le fun k hk => hT k (hk.trans hg)
  simp only [callTime, stepEnvelope_const]
  omega

/-- **Scalar wrapper overhead.** If message selection respects the budget `t` on inputs up to
`stageChooseLen c d M` and guessing respects it on inputs up to `stageGuessLen c d t M`, then on
every input of length at most `M` the wrapper overhead is at most that of the constant profile
`t`, evaluated at `M`. -/
theorem twoStageWrapperTime_le_const {c d t M m : ℕ} {T : (ℕ → ℕ) × (ℕ → ℕ)}
    (h₁ : ∀ k ≤ stageChooseLen c d M, T.1 k ≤ t) (h₂ : ∀ k ≤ stageGuessLen c d t M, T.2 k ≤ t)
    (hm : m ≤ M) :
    twoStageWrapperTime c d T m ≤ twoStageWrapperTime c d (fun _ => t, fun _ => t) M := by
  have hg : Monotone (gluePoly c d) := fun _ _ h => gluePoly_mono le_rfl le_rfl h
  have hA := callTime_le_const hm h₁
  have hgA := hg hA
  have hC := callTime_le_const (Nat.mul_le_mul_left 2 hgA) h₂
  have hgC := hg hC
  simp only [twoStageWrapperTime, seqTime]
  omega

/-- An adversary respects the scalar budget `t` in both stages up to the explicit input-length
thresholds `chooseLen n t` (message selection) and `guessLen n t` (guessing). -/
def WithinStageTimeUpTo {Msg : Type} (encMsg : Msg ↪ List Bool) (chooseLen guessLen : ℕ → ℕ → ℕ)
    (n t : ℕ) (adversary : AdversaryOf Msg) : Prop :=
  ∃ T : (ℕ → ℕ) × (ℕ → ℕ), (∀ m ≤ chooseLen n t, T.1 m ≤ t) ∧ (∀ m ≤ guessLen n t, T.2 m ≤ t) ∧
    WithinStageTime encMsg n T adversary

/-- **Scalar reduction budgets.** If a reduction built from any adversary with profile `T` runs
within `twoStageWrapperTime c d T`, then a reduction built from an adversary respecting the scalar
budget `t` up to the thresholds `stageChooseLen c d (maxLen n)` and
`stageGuessLen c d t (maxLen n)` respects the scalar budget
`twoStageWrapperTime c d (fun _ => t, fun _ => t) (maxLen n)` on inputs up to `maxLen n`. -/
theorem withinStepProfileUpTo_of_twoStageWrapperTime {α β Msg : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {encMsg : Msg ↪ List Bool} {maxLen : ℕ → ℕ} {c d n t : ℕ}
    {adversary : AdversaryOf Msg} {program : α → ProbComp β}
    (hred : ∀ T, WithinStageTime encMsg n T adversary →
      WithinStepProfile input output n (twoStageWrapperTime c d T) program)
    (hA : WithinStageTimeUpTo encMsg (fun n _ => stageChooseLen c d (maxLen n))
      (fun n t => stageGuessLen c d t (maxLen n)) n t adversary) :
    WithinStepProfileUpTo input output maxLen n
      (twoStageWrapperTime c d (fun _ => t, fun _ => t) (maxLen n)) program := by
  obtain ⟨T, h₁, h₂, hT⟩ := hA
  exact ⟨_, fun m hm => twoStageWrapperTime_le_const h₁ h₂ hm, hred T hT⟩

/-! ### Polynomial bounds -/

theorem polynomiallyBounded_stepEnvelope {T : ℕ → ℕ} (hT : PolynomiallyBounded T) :
    PolynomiallyBounded (stepEnvelope T) := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hT
  refine PolynomiallyBounded.of_forall_le c d fun m => stepEnvelope_le fun k hk => ?_
  exact le_trans (hle k) (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hk) d))

theorem polynomiallyBounded_gluePoly (c d : ℕ) : PolynomiallyBounded (gluePoly c d) :=
  (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)

theorem polynomiallyBounded_seqTime {t₁ t₂ : ℕ → ℕ} (h₁ : PolynomiallyBounded t₁)
    (h₂ : PolynomiallyBounded t₂) : PolynomiallyBounded (seqTime t₁ t₂) :=
  (((PolynomiallyBounded.const 2).mul h₁).add (h₂.comp h₁)).add (.const 4)

theorem polynomiallyBounded_callTime (c d : ℕ) {T : ℕ → ℕ} (hT : PolynomiallyBounded T) :
    PolynomiallyBounded (callTime c d T) :=
  (((PolynomiallyBounded.const 3).mul (polynomiallyBounded_gluePoly c d)).add
    ((polynomiallyBounded_stepEnvelope hT).comp (polynomiallyBounded_gluePoly c d))).add (.const 4)

/-- The explicit wrapper overhead is polynomial in polynomial adversary profiles. -/
theorem polynomiallyBounded_twoStageWrapperTime (c d : ℕ) {T : (ℕ → ℕ) × (ℕ → ℕ)}
    (h₁ : PolynomiallyBounded T.1) (h₂ : PolynomiallyBounded T.2) :
    PolynomiallyBounded (twoStageWrapperTime c d T) :=
  polynomiallyBounded_seqTime (polynomiallyBounded_callTime c d h₁)
    (polynomiallyBounded_seqTime
      ((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c d))
      (polynomiallyBounded_seqTime (polynomiallyBounded_callTime c d h₂)
        (polynomiallyBounded_gluePoly c d)))

/-- Every polynomially bounded function lies below some `gluePoly c d` with `1 ≤ c` and `1 ≤ d`. -/
theorem exists_le_gluePoly {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ m, f m ≤ gluePoly c d m := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hf
  exact ⟨c + 1, d + 1, Nat.le_add_left 1 c, Nat.le_add_left 1 d, fun m =>
    le_trans (hle m) (gluePoly_mono (Nat.le_succ c) (Nat.le_succ d) le_rfl)⟩

/-- Every uniform strict PPT adversary has a polynomial two-stage step profile. -/
theorem AdversaryOf.IsPPT.exists_withinStageTime {Msg : Type} {encMsg : Msg ↪ List Bool}
    {adversary : AdversaryOf Msg} (hA : adversary.IsPPT encMsg) :
    ∃ T : (ℕ → ℕ) × (ℕ → ℕ), PolynomiallyBounded T.1 ∧ PolynomiallyBounded T.2 ∧
      ∀ n, WithinStageTime encMsg n T adversary := by
  obtain ⟨t₁, ⟨T₁, hT₁, hle₁⟩, hc₁⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.choose.on
  obtain ⟨t₂, ⟨T₂, hT₂, hle₂⟩, hc₂⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.guess
  exact ⟨(T₁, T₂), hT₁, hT₂, fun _ => ⟨hc₁.mono fun p => hle₁ p, hc₂.mono fun x => hle₂ x⟩⟩

/-- **Concrete-to-asymptotic bridge for two-stage wrapper bounds.** A concrete bound
`2 * ε n (twoStageWrapperTime c d T) + K / 2 ^ n` against two-stage step profiles, with `ε`
negligible along every polynomial profile, implies asymptotic indistinguishability against uniform
strict PPT adversaries. -/
theorem indistinguishable_of_twoStageWrapperBound {Msg : Type} {encMsg : Msg ↪ List Bool}
    {game1 game2 : AdversaryOf Msg → ℕ → Game} {ε : ℕ → (ℕ → ℕ) → NNReal} {c d K : ℕ}
    (h : Game.IndistinguishableWithin game1 game2 (WithinStageTime encMsg)
      fun n T => 2 * ε n (twoStageWrapperTime c d T) + K / 2 ^ n)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε n T) :
    Game.Indistinguishable game1 game2 (AdversaryOf.IsPPT encMsg) := by
  refine h.indistinguishable (fun T => ∃ f : (ℕ → ℕ) × (ℕ → ℕ),
      (∀ n, T n = f) ∧ PolynomiallyBounded f.1 ∧ PolynomiallyBounded f.2) ?_ ?_
  · intro adversary hA
    obtain ⟨T, hT₁, hT₂, hW⟩ := hA.exists_withinStageTime
    exact ⟨fun _ => T, ⟨T, fun _ => rfl, hT₁, hT₂⟩, hW⟩
  · rintro T ⟨f, hT, hf₁, hf₂⟩
    simp only [hT]
    exact ((hneg _ (polynomiallyBounded_twoStageWrapperTime c d hf₁ hf₂)).const_mul 2).add
      (negligible_const_div_two_pow K)

/-! ### Timed composition helpers -/

section Helpers

private lemma runClosedConfigFrom_extendTapes_halted {k k' : ℕ} {Symbol State : Type}
    (machine : MultiTapePTM k Symbol State) (e : Fin k ↪ Fin k') (fuel : ℕ) (inp : List Symbol)
    (hhalt : ∀ final ∈ (machine.runClosedConfigFrom fuel
      (MultiTapeMachine.initialConfig machine inp)).eval.support, final.tapes.state = none) :
    ∀ final ∈ ((machine.extendTapes e).runClosedConfigFrom fuel
      (MultiTapeMachine.initialConfig (machine.extendTapes e) inp)).eval.support,
      final.tapes.state = none := by
  intro final hmem
  have hcfg : MultiTapeMachine.initialConfig (machine.extendTapes e) inp =
      (MultiTapeMachine.initialConfig machine inp).embed e (fun _ _ => none) (fun _ => 0) :=
    MultiTapeMachine.initialConfig_extendTapes machine e inp
  have hrun := MultiTapeMachine.runConfigFrom_embed machine e
    (fun choices => choices <$> ProbComp.uniform Bool)
    (fun _ _ => rfl) Empty.elim
    (MultiTapeMachine.initialConfig machine inp) (fun _ _ => none) (fun _ => 0) fuel
  change final ∈ (ProbComp.eval (MultiTapeMachine.runConfigFrom
    (MultiTapeMachine.extendTapes machine e) (fun choices => choices <$> ProbComp.uniform Bool)
    Empty.elim fuel (MultiTapeMachine.initialConfig (machine.extendTapes e) inp))).support at hmem
  rw [hcfg, hrun] at hmem
  simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
  obtain ⟨final₀, hfinal₀, rfl⟩ := hmem
  exact hhalt final₀ hfinal₀

private lemma computesInTimeOn_prepend_tidy {α κ β : Type} {input : α ↪ List Bool}
    {keepEnc : κ ↪ List Bool} {right : β ↪ List Bool} {keep : α → κ}
    {program : α → ProbComp β} {tk tp : α → ℕ}
    {k₁ : ℕ} {State₁ : Type} [Finite State₁] (tm : MultiTapeTM k₁ Bool State₁) {sk : α → ℕ}
    (htm : ∀ a,
      tm.ComputesTidilyInTimeAndSpace (input a) (delimit (keepEnc (keep a))) (tk a) (sk a))
    (hprog : ComputesInTimeOn input right tp program) :
    ComputesInTimeOn input (encProd keepEnc right) (fun a => tk a + tp a)
      (fun a => (fun b => (keep a, b)) <$> program a) := by
  obtain ⟨k₂, State₂, _, m₂, hm₂⟩ := hprog
  let e₁ : Fin k₁ ↪ Fin (max k₁ k₂) := Fin.castLEEmb (le_max_left k₁ k₂)
  let e₂ : Fin k₂ ↪ Fin (max k₁ k₂) := Fin.castLEEmb (le_max_right k₁ k₂)
  refine ⟨max k₁ k₂, State₁ ⊕ State₂, inferInstance,
    (MultiTapePTM.ofDeterministic (tm.extendTapes e₁)).seq (m₂.extendTapes e₂), fun a => ?_⟩
  obtain ⟨p, hhead, hlast, hpt, _⟩ := computesTidily_iff.mp ((htm a).extendTapes e₁)
  have hprep : MultiTapeTM.runFrom (tm := tm.extendTapes e₁) ((tm.extendTapes e₁).initCfg (input a))
      (tk a) = wordsCfg (input a) none (fun _ => []) (delimit (keepEnc (keep a))) := by
    have h1 : p.head = (tm.extendTapes e₁).initCfg (input a) :=
      hhead.trans (Cfg.init_eq_wordsCfg _ _).symm
    have h2 : MultiTapeTM.runFrom (tm := tm.extendTapes e₁) ((tm.extendTapes e₁).initCfg (input a))
        p.time = wordsCfg (input a) none (fun _ => []) (delimit (keepEnc (keep a))) :=
      h1 ▸ (runPath_apply_eq_runFrom p (.last _)).symm.trans hlast
    have hhalt : (MultiTapeTM.runFrom (tm := tm.extendTapes e₁)
        ((tm.extendTapes e₁).initCfg (input a)) p.time).state = none := by rw [h2]; rfl
    exact (MultiTapeTM.runFrom_eq_of_halt (tm.extendTapes e₁) _ hpt hhalt).trans h2
  have hsrc := runClosedConfigFrom_extendTapes_halted m₂ e₂ (tp a) (input a) (hm₂ a).2
  refine ⟨?_, seq_prependOutput_halted (tm.extendTapes e₁) (m₂.extendTapes e₂) (input a) _ (tk a)
    (tp a) hprep hsrc⟩
  rw [eval_seq_prependOutput (tm.extendTapes e₁) (m₂.extendTapes e₂) (input a) _ (tk a) (tp a)
    hprep hsrc, runClosed_extendTapes, ← (hm₂ a).1, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
  simp only [Function.comp_def, Encoding.encProd_apply]

end Helpers

/-- **Timed retention of polynomial-time data.** For a polynomial-time `keep`, there are constants
`(c, d)` such that pairing `keep a` with the output of any program running within `tp a` steps
takes at most `gluePoly c d (input a).length + tp a` steps. -/
theorem exists_keep_time {α κ : Type} {input : α ↪ List Bool} {keepEnc : κ ↪ List Bool}
    {keep : α → κ} (hkeep : ComputableInPolyTime keep input keepEnc) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {β : Type} {right : β ↪ List Bool} {program : α → ProbComp β}
      {tp : α → ℕ}, ComputesInTimeOn input right tp program →
      ComputesInTimeOn input (encProd keepEnc right)
        (fun a => gluePoly c d (input a).length + tp a)
        (fun a => (fun b => (keep a, b)) <$> program a) := by
  have hdel : ComputableInPolyTime (fun a => delimit (keepEnc (keep a))) input Encoding.encBits :=
    ComputableInPolyTime.delimit.comp (ComputableInPolyTime.of_enc_eq hkeep fun _ => rfl)
  obtain ⟨t, s, ht, hs, hcomp⟩ := hdel.exists_bounds
  obtain ⟨c₀, k₁, State₁, hfin, tm, htidy⟩ :=
    ComputableInTimeAndSpace.exists_computableTidilyInTimeAndSpace hcomp
  obtain ⟨c, d, hc, hd, hle⟩ := exists_le_gluePoly
    ((((PolynomiallyBounded.const 2).mul ht).add ((PolynomiallyBounded.const 3).mul hs)).add
      (PolynomiallyBounded.const c₀))
  refine ⟨c, d, hc, hd, fun hprog => ?_⟩
  exact (computesInTimeOn_prepend_tidy tm (fun a => htidy a) hprog).mono fun a =>
    Nat.add_le_add_right (hle _) _

/-- **Timed deterministic glue.** A polynomial-time function runs, as a probabilistic program,
within `gluePoly c d` steps of its encoded input length and has encoded output length at most
`gluePoly c d` of it. -/
theorem exists_pure_time {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f input output) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ComputesInTimeOn input output (fun a => gluePoly c d (input a).length) (fun a => pure (f a)) ∧
      ∀ a, (output (f a)).length ≤ gluePoly c d (input a).length := by
  obtain ⟨t, s, ht, _, hcomp⟩ := hf.exists_bounds
  obtain ⟨c, d, hc, hd, hle⟩ := exists_le_gluePoly ht
  have htime : ComputesInTimeOn input output (fun a => gluePoly c d (input a).length)
      (fun a => pure (f a)) := hcomp.computesInTimeOn.mono fun a => hle _
  refine ⟨c, d, hc, hd, htime, fun a => htime.length_le a ?_⟩
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff]

/-- **Timed preparation of an adversary stage.** For a polynomial-time `prepare`, there are
constants `(c, d)` such that running any program with profile `T` on `prepare a` takes at most
`2 * gluePoly c d m + stepEnvelope T (gluePoly c d m) + 4` steps, where `m` is the encoded length
of `a`. -/
theorem exists_prepare_time {α β : Type} {input : α ↪ List Bool} {middle : β ↪ List Bool}
    {prepare : α → β} (hprep : ComputableInPolyTime prepare input middle) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {γ : Type} {output : γ ↪ List Bool} {program : β → ProbComp γ}
      {T : ℕ → ℕ}, ComputesInTimeOn middle output (fun b => T (middle b).length) program →
      ComputesInTimeOn input output
        (fun a => 2 * gluePoly c d (input a).length +
          stepEnvelope T (gluePoly c d (input a).length) + 4)
        (fun a => program (prepare a)) := by
  obtain ⟨c, d, hc, hd, htime, hlen⟩ := exists_pure_time hprep
  refine ⟨c, d, hc, hd, fun hprog => ?_⟩
  refine ((htime.bind hprog (t₂' := fun a => stepEnvelope _ (gluePoly c d (input a).length))
    fun a b hb => ?_).congr fun a => by simp).mono fun a => le_rfl
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
  subst hb
  exact le_stepEnvelope _ (hlen a)

/-- Sequential composition of length-indexed budgets: the second budget is monotone, and the
intermediate encoded length is at most the first budget. -/
theorem ComputesInTimeOn.bind_seqTime {α β γ : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {output : γ ↪ List Bool} {t₁ t₂ : ℕ → ℕ}
    {first : α → ProbComp β} {second : β → ProbComp γ} (ht₂ : Monotone t₂)
    (h₁ : ComputesInTimeOn input middle (fun a => t₁ (input a).length) first)
    (h₂ : ComputesInTimeOn middle output (fun b => t₂ (middle b).length) second) :
    ComputesInTimeOn input output (fun a => seqTime t₁ t₂ (input a).length)
      (fun a => first a >>= second) :=
  h₁.bind h₂ fun a _ hb => ht₂ (h₁.length_le a hb)

/-! ### Two-stage wrappers -/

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
    ∃ c d : ℕ, ∀ (n : ℕ) (adversary : AdversaryOf Msg) (T : (ℕ → ℕ) × (ℕ → ℕ)),
      WithinStageTime encMsg n T adversary →
      ComputesInTimeOn encX encBool (fun x => twoStageWrapperTime c d T (encX x).length)
        (fun x => do
          let choice ← adversary.choose (prep₁ x).1 (prep₁ x).2
          let g ← glue (x, choice)
          let b ← adversary.guess (prep₂ ((x, choice), g)).1 (prep₂ ((x, choice), g)).2.1
            (prep₂ ((x, choice), g)).2.2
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
  have stageA := (hkeep₁ (hcall₁ hA.1)).mono (t₂ := fun x => callTime c d T.1 (encX x).length)
    fun _ => keep_call_le_callTime T.1 (by omega) (by omega) (by omega) (by omega) _
  have stageB := (hkeep₂ (hcg.mono fun y => (hleg y).trans (hgle _))).mono
    (t₂ := fun y => 2 * gluePoly c d (encProd encX (encChoiceOut encMsg) y).length)
    fun _ => add_gluePoly_le (by omega) (by omega) (by omega) (by omega) _
  have stageC := (hkeep₃ (hcall₂ hA.2)).mono (t₂ := fun z =>
      callTime c d T.2 (encProd (encProd encX (encChoiceOut encMsg)) encΓ z).length)
    fun _ => keep_call_le_callTime T.2 (by omega) (by omega) (by omega) (by omega) _
  have stageD := hpostT.mono (t₂ := fun w => gluePoly c d
      (encProd (encProd (encProd encX (encChoiceOut encMsg)) encΓ) encBool w).length)
    fun _ => gluePoly_mono (by omega) (by omega) le_rfl
  have hgm : Monotone (gluePoly c d) := fun _ _ h => gluePoly_mono le_rfl le_rfl h
  have hCD := ComputesInTimeOn.bind_seqTime (t₁ := callTime c d T.2) hgm stageC stageD
  have hBCD := ComputesInTimeOn.bind_seqTime (t₁ := fun m => 2 * gluePoly c d m)
    (seqTime_mono (callTime_mono c d T.2) hgm) stageB hCD
  have hABCD := ComputesInTimeOn.bind_seqTime (t₁ := callTime c d T.1)
    (seqTime_mono (fun _ _ h => Nat.mul_le_mul_left 2 (hgm h))
      (seqTime_mono (callTime_mono c d T.2) hgm)) stageA hBCD
  exact hABCD.congr fun x => by simp only [bind_map_left]

end Encryption

end Cslib.Crypto
