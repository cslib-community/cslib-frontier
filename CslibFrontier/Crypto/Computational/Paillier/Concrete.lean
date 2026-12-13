/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.Paillier.ModulusGeneration
public import CslibFrontier.Crypto.Computational.Paillier.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.CompositeResiduosity.Concrete
import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete security and breaks for Paillier encryption

This module gives finite-control concrete `(k, s, t, ε)` IND-CPA transfers for Paillier encryption
(`Paillier.keyGen`, `Paillier.nativeKeyGen`, `Paillier.encrypt`) in the framework of
`Game.IndistinguishableWithin`, from a concrete decisional composite residuosity (DCR) bound
against `WithinDCRControl` distinguishers (after [KatzLindell2020], Definition 15.10 and
Theorem 15.13, locators not verified), together with concrete fixed-modulus, factoring-induced,
and `n < 3` native-generator refutation witnesses.

Because `WithinDCRControl` and `Encryption.WithinStageControl` track finite-control bounds
`(tapes, states)` independent of `n` and the adversary together with halting step profiles (`#5285`,
`#11120`), these concrete transfers prevent exponential prefix-trie hardwiring and recover uniform
strict-PPT asymptotic security (`dcr_of_controlWithin`, `indcpaOn_paillier_of_controlWithin`,
`indcpaOn_nativePaillier_of_controlWithin`).

## Main definitions

* `Cslib.Crypto.Paillier.WithinDCRControl`: concrete finite-control predicate on DCR
  distinguishers.
* `Cslib.Crypto.Paillier.totientCPAAdv`: explicit constant-control two-stage IND-CPA distinguisher
  exploiting known factors `(p, q)` via `dcrTotientTest`.

## Main results

* `Cslib.Crypto.Paillier.exists_withinControlProfile_dcrDistinguisher`: explicit finite-control
  and step-count bound of the reduction in terms of the adversary's `StageControlProfile`.
* `Cslib.Crypto.Paillier.indcpaControlWithin_of_closeTo`,
  `Cslib.Crypto.Paillier.indcpaControlWithin_upTo_of_closeTo`,
  `Cslib.Crypto.Paillier.indcpaControlWithin_paillier`,
  `Cslib.Crypto.Paillier.indcpaControlWithin_upTo_paillier`,
  `Cslib.Crypto.Paillier.indcpaControlWithin_nativePaillier`,
  `Cslib.Crypto.Paillier.indcpaControlWithin_upTo_nativePaillier`: finite-control concrete IND-CPA
  transfers from concrete DCR for arbitrary close-to-`Desc` key generators, `keyGen gen`, and
  `nativeKeyGen` (`balancedModulusSetup`).
* `Cslib.Crypto.Paillier.dcr_of_controlWithin`,
  `Cslib.Crypto.Paillier.indcpaOn_of_controlWithin_of_closeTo`,
  `Cslib.Crypto.Paillier.indcpaOn_paillier_of_controlWithin`,
  `Cslib.Crypto.Paillier.indcpaOn_nativePaillier_of_controlWithin`: asymptotic recovery of `DCR` and
  `Encryption.INDCPAOn` when the concrete DCR error surface is negligible on polynomial step
  profiles.
* `Cslib.Crypto.Paillier.isPPT_totientCPAAdv`,
  `Cslib.Crypto.Paillier.exists_withinStageControl_totientCPAAdv`,
  `Cslib.Crypto.Paillier.advantage_gameOn_totientCPAAdv_eq_one`,
  `Cslib.Crypto.Paillier.not_indcpaControlWithin_fixedModulus`,
  `Cslib.Crypto.Paillier.not_indcpaControlWithin_native_lt_three`,
  `Cslib.Crypto.Paillier.not_dcrControlWithin_of_factorer`: exact `advantage = 1` fixed-modulus and
  `n < 3` native IND-CPA breaks, and `1 - Nmin⁻¹` factoring-induced `WithinDCRControl` refutation.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15,
  Definition 15.10 and Theorem 15.13.
-/

public section

namespace Cslib.Crypto.Paillier

open Probability Turing.MultiTapeTM BalancedModulus Encryption
open scoped ENNReal NNReal

/-- A DCR distinguisher runs within the finite-control profile `B` (`B.tapes`, `B.states`,
`B.profile`) on encoded inputs `encModulusChallengeInput (n, N, y)`. -/
abbrev WithinDCRControl (n : ℕ) (B : Probability.ControlTime.ControlProfile)
    (distinguisher : ℕ → ℕ × ℕ → ProbComp Bool) : Prop :=
  Probability.ControlTime.WithinControlProfile encModulusChallengeInput encBool n B fun x =>
    distinguisher x.1 x.2

/-! ### Running time of the reduction -/

section Timing

private def dcrPrepChoose : ℕ × ℕ × ℕ → ℕ × List Bool :=
  fun ⟨n, N, _⟩ => (n, encNat N)

private def dcrPrepGuess (bit : Bool) :
    ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit → ℕ × List Bool × List Bool :=
  fun ⟨⟨⟨n, N, y⟩, choice⟩, _⟩ =>
    (n, choice.state,
      encNat (powMod (N ^ 2) (1 + N)
        (if bit then choice.msg₁ else choice.msg₀) * y % N ^ 2))

private def dcrPost :
    (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool → Bool :=
  fun ⟨⟨⟨⟨n, N, _⟩, choice⟩, _⟩, b⟩ =>
    validMessages n (encNat N) choice.msg₀ choice.msg₁ && b

private theorem computableInPolyTime_dcrPost :
    ComputableInPolyTime dcrPost
      (encProd (encProd (encProd encModulusChallengeInput (encChoiceOut encNat))
        (encFinEnum Unit)) encBool) encBool := by
  have heq : dcrPost = fun ⟨⟨⟨⟨_, N, _⟩, choice⟩, _⟩, b⟩ =>
      decide (choice.msg₀ < N ∧ choice.msg₁ < N) && b := by
    funext ⟨⟨⟨⟨_, _, _⟩, _⟩, _⟩, _⟩
    simp only [dcrPost, validMessages, ofBits_encNat]
  rw [heq]
  realize_ppt

end Timing

attribute [local fun_prop] computableInPolyTime_powMod

/-- Explicit finite-control bound for `dcrDistinguisher adversary bit`: fixed reduction overheads
`(kGlue, sGlue, c, d)` independent of `adversary`, `n`, and `bit` lift any `WithinStageControl`
adversary to `WithinDCRControl`. -/
theorem exists_withinControlProfile_dcrDistinguisher :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : AdversaryOf ℕ) (B : StageControlProfile) (bit : Bool),
        WithinStageControl encNat n B adversary →
        WithinDCRControl n (twoStageWrapperControlProfile kGlue sGlue c d B)
          (dcrDistinguisher adversary bit) := by
  have hwrap (bit : Bool) := exists_twoStageWrapper_controlTime
    (hpost := computableInPolyTime_dcrPost) (prepChoose := dcrPrepChoose)
    (glue := fun _ => (pure () : ProbComp Unit)) (prepGuess := dcrPrepGuess bit)
    (by realize_ppt [dcrPrepChoose]) (by realize_ppt)
    (by cases bit <;> realize_ppt [dcrPrepGuess])
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, h₀⟩ := hwrap false
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h₁⟩ := hwrap true
  refine ⟨k₀ + k₁, s₀ + s₁, c₀ + c₁, d₀ + d₁, by omega, by omega,
    fun n adversary B bit hA => ?_⟩
  have hbit : ∃ k s c d, k ≤ k₀ + k₁ ∧ s ≤ s₀ + s₁ ∧ c ≤ c₀ + c₁ ∧ d ≤ d₀ + d₁ ∧
      Probability.ControlTime.WithinControlProfile encModulusChallengeInput encBool n
        (twoStageWrapperControlProfile k s c d B) fun x => do
          let choice ← adversary.choose (dcrPrepChoose x).1 (dcrPrepChoose x).2
          let g ← (pure () : ProbComp Unit)
          let b ← adversary.guess (dcrPrepGuess bit ((x, choice), g)).1
            (dcrPrepGuess bit ((x, choice), g)).2.1 (dcrPrepGuess bit ((x, choice), g)).2.2
          return dcrPost (((x, choice), g), b) := by
    cases bit
    · exact ⟨k₀, s₀, c₀, d₀, by omega, by omega, by omega, by omega, h₀ n adversary B hA⟩
    · exact ⟨k₁, s₁, c₁, d₁, by omega, by omega, by omega, by omega, h₁ n adversary B hA⟩
  obtain ⟨k, s, c, d, hk, hs, hc, hd, hctrl⟩ := hbit
  have hmono : WithinDCRControl n
      (twoStageWrapperControlProfile (k₀ + k₁) (s₀ + s₁) (c₀ + c₁) (d₀ + d₁) B)
      (fun m inp => do
        let choice ← adversary.choose (dcrPrepChoose (m, inp)).1 (dcrPrepChoose (m, inp)).2
        let g ← (pure () : ProbComp Unit)
        let b ← adversary.guess (dcrPrepGuess bit (((m, inp), choice), g)).1
          (dcrPrepGuess bit (((m, inp), choice), g)).2.1
          (dcrPrepGuess bit (((m, inp), choice), g)).2.2
        return dcrPost ((((m, inp), choice), g), b)) :=
    hctrl.mono (by dsimp only [twoStageWrapperControlProfile]; omega)
      (by dsimp only [twoStageWrapperControlProfile]; omega) fun _ =>
      twoStageWrapperSteps_le hc hd (fun _ => le_rfl) (fun _ => le_rfl) _
  refine hmono.congr fun x => ?_
  simp only [dcrDistinguisher, dcrPrepChoose, dcrPrepGuess, dcrPost, ProbComp.eval_bind,
    ProbComp.eval_pure]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : validMessages x.1 (encNat x.2.1) choice.msg₀ choice.msg₁
  · simp only [hv, Bool.true_and, ↓reduceIte, PMF.bind_pure]
  · simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.bind_const,
      ProbComp.eval_pure]

/-! ### Finite conditional concrete IND-CPA transfers and asymptotic recovery -/

private theorem map_fst_eval_keyGen {gen : ℕ → ProbComp Desc} (n : ℕ) :
    (ProbComp.eval (keyGen gen n)).map Prod.fst =
      (ProbComp.eval (gen n)).map fun d => encNat d.modulus := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  exact PMF.bind_pure_comp _ _

/-- **Finite-control concrete `(k, s, t, ε)` IND-CPA transfer via `CloseTo`** (after
[KatzLindell2020], Definition 15.10 and Theorem 15.13, locators not verified): lifts concrete
`WithinDCRControl` security relative to `setup` to any key generator whose public-key marginal is
within `εKey n` statistical distance of `(setup n).map (fun d => encNat d.modulus)`. -/
theorem indcpaControlWithin_of_closeTo
    {keyGen : ℕ → ProbComp (List Bool × List Bool)} {setup : ℕ → PMF Desc}
    {εKey : ℕ → ℝ≥0} {εDCR : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hclose : ∀ n, CloseTo ((ProbComp.eval (keyGen n)).map Prod.fst)
      ((setup n).map fun d => encNat d.modulus) (εKey n))
    (hsize : ∀ n, ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame setup) (dcrRandomGame setup)
      WithinDCRControl εDCR) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (gameOn validMessages keyGen encrypt adversary false n))
      (fun adversary n => ProbComp.eval (gameOn validMessages keyGen encrypt adversary true n))
      (WithinStageControl encNat)
      fun n B => 2 * εDCR n (twoStageWrapperControlProfile kGlue sGlue c d B) +
        (2 * εKey n + 10 / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ := exists_withinControlProfile_dcrDistinguisher
  refine ⟨kGlue, sGlue, c, d, fun n B adversary hA =>
    (advantage_gameOn_le_dcr_of_closeTo (hclose n) (hsize n) adversary).trans ?_⟩
  dsimp only
  rw [two_mul (εDCR n _)]
  exact add_le_add (add_le_add (hDCR n _ _ (htime n adversary B false hA))
    (hDCR n _ _ (htime n adversary B true hA))) le_rfl

/-- **Finite-control scalar `(k, s, t, ε)` IND-CPA transfer via `CloseTo`** (after
[KatzLindell2020], Definition 15.10 and Theorem 15.13, locators not verified), with separate
`(choose, guess)` finite-control `StageControlBudget`s. -/
theorem indcpaControlWithin_upTo_of_closeTo
    {keyGen : ℕ → ProbComp (List Bool × List Bool)} {setup : ℕ → PMF Desc}
    {maxLen : ℕ → ℕ} {εKey : ℕ → ℝ≥0} {εDCR : ℕ → StageControlBudget → ℝ≥0}
    (hclose : ∀ n, CloseTo ((ProbComp.eval (keyGen n)).map Prod.fst)
      ((setup n).map fun d => encNat d.modulus) (εKey n))
    (hsize : ∀ n, ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame setup) (dcrRandomGame setup)
      (fun n b D => Probability.ControlTime.WithinControlProfileUpTo
        encModulusChallengeInput encBool maxLen n b fun x => D x.1 x.2) εDCR) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (gameOn validMessages keyGen encrypt adversary false n))
      (fun adversary n => ProbComp.eval (gameOn validMessages keyGen encrypt adversary true n))
      (WithinStageControlUpTo encNat
        (fun n => Probability.ControlTime.gluePoly c d (maxLen n))
        (fun n tChoose => stageGuessControlLen c d tChoose (maxLen n)))
      fun n B => 2 * εDCR n (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) +
        (2 * εKey n + 10 / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ := exists_withinControlProfile_dcrDistinguisher
  refine ⟨kGlue, sGlue, c, d, fun n B adversary hA =>
    (advantage_gameOn_le_dcr_of_closeTo (hclose n) (hsize n) adversary).trans ?_⟩
  dsimp only
  rw [two_mul (εDCR n _)]
  exact add_le_add (add_le_add
    (hDCR n _ _ (withinControlProfileUpTo_of_twoStageWrapperControl
      (fun B' hB' => htime n adversary B' false hB') hA))
    (hDCR n _ _ (withinControlProfileUpTo_of_twoStageWrapperControl
      (fun B' hB' => htime n adversary B' true hB') hA))) le_rfl

/-- **Finite-control concrete `(k, s, t, ε)` IND-CPA transfer for Paillier encryption**
(formal adaptation of [KatzLindell2020], Definition 15.10 and Theorem 15.13, locators not
verified). Because `WithinDCRControl` and `WithinStageControl` track fixed `(tapes, states)`
independent of `n` (`#5285`, `#11120`), this concrete transfer recovers asymptotic `DCR` and
`Encryption.INDCPAOn` (`dcr_of_controlWithin`, `indcpaOn_paillier_of_controlWithin`). -/
theorem indcpaControlWithin_paillier {gen : ℕ → ProbComp Desc}
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n)) WithinDCRControl ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary true n))
      (WithinStageControl encNat)
      fun n B => 2 * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) + 10 / 2 ^ n := by
  simpa only [mul_zero, zero_add] using indcpaControlWithin_of_closeTo
    (εKey := fun _ => 0)
    (fun n => (map_fst_eval_keyGen (gen := gen) n).symm ▸ CloseTo.refl _) hsize hDCR

/-- **Finite-control scalar `(k, s, t, ε)` IND-CPA transfer for Paillier encryption**
(formal adaptation of [KatzLindell2020], Definition 15.10 and Theorem 15.13, locators not
verified), with separate `(choose, guess)` finite-control `StageControlBudget`s. -/
theorem indcpaControlWithin_upTo_paillier {gen : ℕ → ProbComp Desc} {maxLen : ℕ → ℕ}
    {ε : ℕ → StageControlBudget → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n))
      (fun n b D => Probability.ControlTime.WithinControlProfileUpTo
        encModulusChallengeInput encBool maxLen n b fun x => D x.1 x.2) ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary true n))
      (WithinStageControlUpTo encNat
        (fun n => Probability.ControlTime.gluePoly c d (maxLen n))
        (fun n tChoose => stageGuessControlLen c d tChoose (maxLen n)))
      fun n B => 2 * ε n (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) +
        10 / 2 ^ n := by
  simpa only [mul_zero, zero_add] using indcpaControlWithin_upTo_of_closeTo
    (εKey := fun _ => 0)
    (fun n => (map_fst_eval_keyGen (gen := gen) n).symm ▸ CloseTo.refl _) hsize hDCR

/-- **Finite-control concrete `(k, s, t, ε)` IND-CPA transfer for native Paillier** (`nativeKeyGen`
against `balancedModulusSetup`; step after [KatzLindell2020], Theorem 15.13, locator not verified;
closing the setup gap is tracked in #5293). -/
theorem indcpaControlWithin_nativePaillier
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hDCR : Game.IndistinguishableWithin (dcrRealGame balancedModulusSetup)
      (dcrRandomGame balancedModulusSetup) WithinDCRControl ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages nativeKeyGen encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages nativeKeyGen encrypt adversary true n))
      (WithinStageControl encNat)
      fun n B => 2 * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) +
        ((12 * n ^ 2 + 12 * n + 14 : ℕ) : ℝ≥0) / 2 ^ n := by
  have h := indcpaControlWithin_of_closeTo closeTo_nativeKeyGen_idealKeyGen
    mem_support_balancedModulusSetup_size hDCR
  refine h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => ?_
  convert h using 4
  dsimp only [nativeModulusErr]
  push_cast
  ring

/-- **Finite-control scalar `(k, s, t, ε)` IND-CPA transfer for native Paillier** (`nativeKeyGen`
against `balancedModulusSetup`), with separate `(choose, guess)` `StageControlBudget`s. -/
theorem indcpaControlWithin_upTo_nativePaillier {maxLen : ℕ → ℕ}
    {ε : ℕ → StageControlBudget → ℝ≥0}
    (hDCR : Game.IndistinguishableWithin (dcrRealGame balancedModulusSetup)
      (dcrRandomGame balancedModulusSetup)
      (fun n b D => Probability.ControlTime.WithinControlProfileUpTo
        encModulusChallengeInput encBool maxLen n b fun x => D x.1 x.2) ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages nativeKeyGen encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages nativeKeyGen encrypt adversary true n))
      (WithinStageControlUpTo encNat
        (fun n => Probability.ControlTime.gluePoly c d (maxLen n))
        (fun n tChoose => stageGuessControlLen c d tChoose (maxLen n)))
      fun n B => 2 * ε n (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) +
        ((12 * n ^ 2 + 12 * n + 14 : ℕ) : ℝ≥0) / 2 ^ n := by
  have h := indcpaControlWithin_upTo_of_closeTo closeTo_nativeKeyGen_idealKeyGen
    mem_support_balancedModulusSetup_size hDCR
  refine h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => ?_
  convert h using 4
  dsimp only [nativeModulusErr]
  push_cast
  ring

/-- Recover uniform strict-PPT `DCR` from finite-control concrete `WithinDCRControl` bounds
that are negligible for every polynomially bounded step profile (`#11120`). -/
theorem dcr_of_controlWithin {setup : ℕ → PMF Desc}
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hDCR : Game.IndistinguishableWithin (dcrRealGame setup) (dcrRandomGame setup)
      WithinDCRControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    DCR setup := by
  intro D hD
  obtain ⟨b, hb, hw⟩ := Probability.ControlTime.exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg b hb) fun n => hDCR n b D (hw n)

/-- Recover asymptotic `Encryption.INDCPAOn` via `CloseTo` from finite-control concrete
`WithinDCRControl` bounds `hDCR` that are negligible on polynomial `ControlProfile`s. -/
theorem indcpaOn_of_controlWithin_of_closeTo
    {keyGen : ℕ → ProbComp (List Bool × List Bool)} {setup : ℕ → PMF Desc}
    {εKey : ℕ → ℝ≥0} {εDCR : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hclose : ∀ n, CloseTo ((ProbComp.eval (keyGen n)).map Prod.fst)
      ((setup n).map fun d => encNat d.modulus) (εKey n))
    (hnegKey : Negligible εKey)
    (hsize : ∀ n, ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame setup) (dcrRandomGame setup)
      WithinDCRControl εDCR)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => εDCR n b) :
    INDCPAOn validMessages encNat keyGen encrypt := by
  obtain ⟨kGlue, sGlue, c, d, hconc⟩ := indcpaControlWithin_of_closeTo hclose hsize hDCR
  intro adversary hA
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hA.exists_withinStageControl
  have _ := hneg (twoStageWrapperControlProfile kGlue sGlue c d B)
    (polynomiallyBounded_twoStageWrapperSteps hB₁ hB₂)
  negligible using fun n => hconc n B adversary (hwB n)

/-- Recover asymptotic `Encryption.INDCPAOn` for Paillier encryption directly from finite-control
concrete DCR security `hDCR` (`indcpaControlWithin_paillier`) and negligibility along
polynomially bounded `ControlProfile`s. -/
theorem indcpaOn_paillier_of_controlWithin {gen : ℕ → ProbComp Desc}
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n)) WithinDCRControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    INDCPAOn validMessages encNat (keyGen gen) encrypt :=
  indcpaOn_of_controlWithin_of_closeTo
    (fun n => (map_fst_eval_keyGen (gen := gen) n).symm ▸ CloseTo.refl _)
    negligible_zero hsize hDCR hneg

/-- Recover asymptotic `Encryption.INDCPAOn` for native Paillier (`nativeKeyGen`, `encrypt`)
directly from finite-control concrete DCR security on `balancedModulusSetup`. -/
theorem indcpaOn_nativePaillier_of_controlWithin
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hDCR : Game.IndistinguishableWithin (dcrRealGame balancedModulusSetup)
      (dcrRandomGame balancedModulusSetup) WithinDCRControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    INDCPAOn validMessages encNat nativeKeyGen encrypt :=
  indcpaOn_of_controlWithin_of_closeTo closeTo_nativeKeyGen_idealKeyGen
    (PolynomiallyBounded.negligible_div_two_pow (by fun_prop))
    mem_support_balancedModulusSetup_size hDCR hneg

/-! ### Sharpness and concrete refutation witnesses -/

/-- Explicit two-stage IND-CPA distinguisher using candidate factors `(p, q)` via
`factorToDCR` (`dcrTotientTest`) to test whether the challenge ciphertext encrypts `0` (`true`) or
`1` (`false`). -/
@[expose] noncomputable def totientCPAAdv (p q : ℕ) : AdversaryOf ℕ where
  choose _ pk := pure { msg₀ := 0, msg₁ := 1, state := pk }
  guess _ pk ct := factorToDCR (fun _ _ => pure (p, q)) 0 (ofBits pk, ofBits ct)

/-- For any `(p, q)`, `totientCPAAdv p q` is uniform strict PPT. -/
theorem isPPT_totientCPAAdv (p q : ℕ) : (totientCPAAdv p q).IsPPT encNat := by
  have _ := isPPTOn_factorToDCR (F := fun _ _ => pure (p, q))
    (ComputableInPolyTime.const (encIn := encProd encUnary encNat)
      (encOut := encProd encNat encNat) (p, q)).isPPTOn
  exact ⟨by realize_ppt [totientCPAAdv], by realize_ppt [totientCPAAdv]⟩

/-- For any `(p, q)`, `totientCPAAdv p q` runs within a single polynomial-profile
`StageControlProfile` across all security parameters `n`. -/
theorem exists_withinStageControl_totientCPAAdv (p q : ℕ) :
    ∃ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
        ∀ n, WithinStageControl encNat n B (totientCPAAdv p q) := by
  obtain ⟨B, hB₁, hB₂, hw⟩ := (isPPT_totientCPAAdv p q).exists_withinStageControl
  exact ⟨B, hB₁, hB₂, fun n => hw n⟩

private theorem dcrTotientTest_ciphertext_zero (d : Desc) (r : ℕ) :
    dcrTotientTest d.modulus (ciphertext d.modulus 0 (unitOrOne d.modulus r)) d.p d.q = true := by
  have hr : (unitOrOne d.modulus r).Coprime d.modulus := coprime_unitOrOne d.modulus r
  have hpos : 0 < d.modulus := Nat.zero_lt_of_lt d.one_lt_modulus
  let u : (ZMod (d.modulus ^ 2))ˣ := powSelfHom d.modulus (ZMod.unitOfCoprime _ hr)
  have hval : ciphertext d.modulus 0 (unitOrOne d.modulus r) =
      (u : ZMod (d.modulus ^ 2)).val := by
    have : NeZero d.modulus := ⟨hpos.ne'⟩
    have hmod : ciphertext d.modulus 0 (unitOrOne d.modulus r) < d.modulus ^ 2 :=
      Nat.mod_lt _ (pow_pos hpos 2)
    rw [← ZMod.val_natCast_of_lt hmod]
    congr 1
    rw [natCast_ciphertext hpos.ne']
    simp [u, powSelfHom_apply, coe_liftUnit, ← ZMod.natCast_pow_self_mod]
  rw [hval, dcrTotientTest_eq_decide, decide_eq_true_eq]
  refine ⟨d.property.two_lt_fst.trans' Nat.one_lt_two,
    d.property.two_lt_snd.trans' Nat.one_lt_two, rfl, ?_⟩
  exact powSelfHom_pow_totient d.modulus _

private theorem dcrTotientTest_ciphertext_one (d : Desc) (r : ℕ) :
    dcrTotientTest d.modulus (ciphertext d.modulus 1 (unitOrOne d.modulus r)) d.p d.q = false := by
  have hr : (unitOrOne d.modulus r).Coprime d.modulus := coprime_unitOrOne d.modulus r
  have hpos : 0 < d.modulus := Nat.zero_lt_of_lt d.one_lt_modulus
  have : NeZero d.modulus := ⟨hpos.ne'⟩
  let u : (ZMod (d.modulus ^ 2))ˣ :=
    oneAddUnit d.modulus * powSelfHom d.modulus (ZMod.unitOfCoprime _ hr)
  have hval : ciphertext d.modulus 1 (unitOrOne d.modulus r) =
      (u : ZMod (d.modulus ^ 2)).val := by
    have hmod : ciphertext d.modulus 1 (unitOrOne d.modulus r) < d.modulus ^ 2 :=
      Nat.mod_lt _ (pow_pos hpos 2)
    rw [← ZMod.val_natCast_of_lt hmod]
    congr 1
    rw [natCast_ciphertext hpos.ne']
    simp [u, powSelfHom_apply, coe_liftUnit, coe_oneAddUnit, ← ZMod.natCast_pow_self_mod]
  rw [hval, dcrTotientTest_eq_decide]
  simp only [decide_eq_false_iff_not, not_and]
  intro _ _ _ hpow
  have hkill : (powSelfHom d.modulus (ZMod.unitOfCoprime _ hr)) ^ d.modulus.totient = 1 :=
    powSelfHom_pow_totient d.modulus _
  have hone : (1 + (d.modulus : ZMod (d.modulus ^ 2))) ^ d.modulus.totient = 1 := by
    change (oneAddUnit d.modulus * powSelfHom d.modulus (ZMod.unitOfCoprime _ hr)) ^
      d.modulus.totient = 1 at hpow
    rw [mul_pow (oneAddUnit d.modulus), hkill, mul_one] at hpow
    have hu := congrArg Units.val hpow
    simpa [coe_oneAddUnit] using hu
  have hdvd : d.modulus ∣ d.modulus.totient := by
    have h := orderOf_dvd_of_pow_eq_one hone
    rwa [ZMod.orderOf_one_add_natCast hpos] at h
  have htotpos : 0 < d.modulus.totient := Nat.totient_pos.mpr hpos
  have hlt : d.modulus.totient < d.modulus := Nat.totient_lt d.modulus d.one_lt_modulus
  exact absurd (Nat.le_of_dvd htotpos hdvd) (not_le_of_gt hlt)

/-- Whenever `keyGen n` produces public key `encNat d.modulus` almost surely,
`totientCPAAdv d.p d.q` distinguishes `encrypt _ 0` from `encrypt _ 1` with exact IND-CPA
advantage `1` at `n`. -/
theorem advantage_gameOn_totientCPAAdv_eq_one
    {keyGen : ℕ → ProbComp (List Bool × List Bool)} {n : ℕ} (d : Desc)
    (hpk : (ProbComp.eval (keyGen n)).map Prod.fst = PMF.pure (encNat d.modulus)) :
    Encryption.advantage (gameOn validMessages keyGen encrypt (totientCPAAdv d.p d.q)) n = 1 := by
  have hvalid : validMessages n (encNat d.modulus) 0 1 = true := by
    simp only [validMessages, ofBits_encNat, decide_eq_true_eq]
    exact ⟨Nat.zero_lt_of_lt d.one_lt_modulus, d.one_lt_modulus⟩
  have heval (bit : Bool) :
      ProbComp.eval (gameOn validMessages keyGen encrypt (totientCPAAdv d.p d.q) bit n) =
        PMF.pure (decide (bit = false)) := by
    rw [eval_gameOn_eq_publicKeyGameOn, hpk]
    simp only [publicKeyGameOn, totientCPAAdv, factorToDCR, encrypt, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, hvalid, ↓reduceIte, ofBits_encNat,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    cases bit
    · simp [dcrTotientTest_ciphertext_zero]
    · simp [dcrTotientTest_ciphertext_one]
  rw [Encryption.advantage, heval false, heval true]
  simp [Game.advantage, Game.succProbability]

/-- **Fixed-modulus IND-CPA refutation:** for every fixed `d : Desc`, constant-key-generation
Paillier is concretely broken with exact advantage `1` at every `n` by a single polynomial
`StageControlProfile`, refuting any `Game.IndistinguishableWithin` bound `< 1`. -/
theorem not_indcpaControlWithin_fixedModulus (d : Desc)
    {ε : ℕ → StageControlProfile → ℝ≥0} (n : ℕ) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      (∀ m, WithinStageControl encNat m B (totientCPAAdv d.p d.q)) ∧
      (ε n B < 1 → ¬ Game.IndistinguishableWithin
        (fun adv k =>
          ProbComp.eval (gameOn validMessages (keyGen fun _ => pure d) encrypt adv false k))
        (fun adv k =>
          ProbComp.eval (gameOn validMessages (keyGen fun _ => pure d) encrypt adv true k))
        (WithinStageControl encNat) ε) := by
  obtain ⟨B, hB₁, hB₂, hw⟩ := exists_withinStageControl_totientCPAAdv d.p d.q
  refine ⟨B, hB₁, hB₂, hw, fun hε => Game.IndistinguishableWithin.not_of_lt n B _ (hw n) ?_⟩
  have hpk : (ProbComp.eval (keyGen (fun _ => pure d) n)).map Prod.fst =
      PMF.pure (encNat d.modulus) := by
    simp [map_fst_eval_keyGen]
  simpa only [Encryption.advantage, advantage_gameOn_totientCPAAdv_eq_one d hpk] using hε

/-- **Small-parameter `n < 3` native IND-CPA sharpness:** for `n < 3`, `nativeKeyGen n` falls back
deterministically to `balancedFallback = (5, 7)` (`N = 35`), so `totientCPAAdv 5 7` achieves exact
IND-CPA advantage `1`, witnessing why `nativeModulusErr` cannot tighten below `1` on `n < 3`. -/
theorem advantage_nativeGame_totientCPAAdv_lt_three {n : ℕ} (hn : n < 3) :
    Encryption.advantage (gameOn validMessages nativeKeyGen encrypt (totientCPAAdv 5 7)) n = 1 := by
  let d : Desc := ⟨balancedFallback, valid_balancedFallback⟩
  have hpk : (ProbComp.eval (nativeKeyGen n)).map Prod.fst = PMF.pure (encNat d.modulus) := by
    simp only [nativeKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_map,
      eval_genBalancedModulus_lt_three hn, PMF.pure_bind]
    rfl
  exact advantage_gameOn_totientCPAAdv_eq_one d hpk

/-- For every `n < 3`, native Paillier fails `Game.IndistinguishableWithin` against
`WithinStageControl` at any concrete bound `< 1` at `n`. -/
theorem not_indcpaControlWithin_native_lt_three {ε : ℕ → StageControlProfile → ℝ≥0}
    {n : ℕ} (hn : n < 3) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      (∀ m, WithinStageControl encNat m B (totientCPAAdv 5 7)) ∧
      (ε n B < 1 → ¬ Game.IndistinguishableWithin
        (fun adv k =>
          ProbComp.eval (gameOn validMessages nativeKeyGen encrypt adv false k))
        (fun adv k =>
          ProbComp.eval (gameOn validMessages nativeKeyGen encrypt adv true k))
        (WithinStageControl encNat) ε) := by
  obtain ⟨B, hB₁, hB₂, hw⟩ := exists_withinStageControl_totientCPAAdv 5 7
  refine ⟨B, hB₁, hB₂, hw, fun hε => Game.IndistinguishableWithin.not_of_lt n B _ (hw n) ?_⟩
  simpa only [Encryption.advantage, advantage_nativeGame_totientCPAAdv_lt_three hn] using hε

/-- **Factoring-induced `WithinDCRControl` refutation:** any uniform strict-PPT factorer `F` of
supported moduli `≥ Nmin > 0` lifts via `factorToDCR F` into a single polynomial `ControlProfile`
witnessing `WithinDCRControl`, refuting any `Game.IndistinguishableWithin` DCR bound below
`1 - (Nmin : ℝ≥0)⁻¹`. -/
theorem not_dcrControlWithin_of_factorer (setup : ℕ → PMF Desc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ))
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => F input.1 input.2))
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0} (n Nmin : ℕ) (hNmin : 0 < Nmin)
    (hle : ∀ d ∈ (setup n).support, Nmin ≤ d.modulus)
    (hfac : ∀ d ∈ (setup n).support, ∀ ab ∈ (ProbComp.eval (F n d.modulus)).support,
      1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus) :
    ∃ b : Probability.ControlTime.ControlProfile, PolynomiallyBounded b.profile ∧
      (∀ m, WithinDCRControl m b (factorToDCR F)) ∧
      (ε n b < 1 - (Nmin : ℝ≥0)⁻¹ →
        ¬ Game.IndistinguishableWithin (dcrRealGame setup) (dcrRandomGame setup)
          WithinDCRControl ε) := by
  obtain ⟨b, hb, hw⟩ :=
    Probability.ControlTime.exists_withinControlProfile_of_isPPTOn (isPPTOn_factorToDCR hF)
  refine ⟨b, hb, hw, fun hε => Game.IndistinguishableWithin.not_of_lt n b (factorToDCR F) (hw n)
    (lt_of_lt_of_le hε (advantage_dcrGame_factorToDCR_ge setup F n Nmin hNmin hle hfac))⟩

end Cslib.Crypto.Paillier
