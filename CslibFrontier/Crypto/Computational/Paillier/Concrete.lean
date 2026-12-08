/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.Paillier.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.PolyTime

/-!
# Finite-control concrete security for Paillier encryption

This module gives finite-control concrete `(k, s, t, ε)` IND-CPA transfers for Paillier encryption
(`Paillier.keyGen`, `Paillier.encrypt`) in the framework of `Game.IndistinguishableWithin`, from a
concrete decisional composite residuosity (DCR) bound against `WithinDCRControl` distinguishers
(after [KatzLindell2020], Definition 15.10 and Theorem 15.13, locators not verified).

Because `WithinDCRControl` and `Encryption.WithinStageControl` track finite-control bounds
`(tapes, states)` independent of `n` and the adversary together with halting step profiles (`#5285`,
`#11120`), these concrete transfers prevent exponential prefix-trie hardwiring and recover uniform
strict-PPT asymptotic security (`dcr_of_controlWithin`, `indcpaOn_paillier_of_controlWithin`).

## Main definitions

* `Cslib.Crypto.Paillier.WithinDCRControl`: concrete finite-control predicate on DCR
  distinguishers.

## Main results

* `Cslib.Crypto.Paillier.exists_withinControlProfile_dcrDistinguisher`: explicit finite-control
  and step-count bound of the reduction in terms of the adversary's `StageControlProfile`.
* `Cslib.Crypto.Paillier.indcpaControlWithin_paillier`,
  `Cslib.Crypto.Paillier.indcpaControlWithin_upTo_paillier`: finite-control concrete IND-CPA
  transfers from concrete DCR for `StageControlProfile` and scalar `StageControlBudgets`.
* `Cslib.Crypto.Paillier.dcr_of_controlWithin`,
  `Cslib.Crypto.Paillier.indcpaOn_paillier_of_controlWithin`: asymptotic recovery of `DCR` and
  `Encryption.INDCPAOn` when the concrete DCR error surface is negligible on polynomial step
  profiles.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15,
  Definition 15.10 and Theorem 15.13.
-/

@[expose] public section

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
    (n, ChoiceOut.state choice,
      encNat (powMod (N ^ 2) (1 + N)
        (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice) * y % N ^ 2))

private def dcrPost :
    (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool → Bool :=
  fun ⟨⟨⟨⟨n, N, _⟩, choice⟩, _⟩, b⟩ =>
    validMessages n (encNat N) (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) && b

private theorem computableInPolyTime_dcrPrepChoose :
    ComputableInPolyTime dcrPrepChoose encModulusChallengeInput (encProd encUnary encBits) := by
  unfold dcrPrepChoose
  polytime

private theorem computableInPolyTime_dcrPrepGuess (bit : Bool) :
    ComputableInPolyTime (dcrPrepGuess bit)
      (encProd (encProd encModulusChallengeInput (encChoiceOut encNat)) (encFinEnum Unit))
      encGuessInput := by
  let EIn := encProd encModulusChallengeInput (encChoiceOut encNat)
  let EDom := encProd EIn (encFinEnum Unit)
  have h1 : ComputableInPolyTime (fun z : ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit => z.1)
      EDom EIn := ComputableInPolyTime.fst EIn (encFinEnum Unit)
  have hx : ComputableInPolyTime (fun z : ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit => z.1.1)
      EDom encModulusChallengeInput := (ComputableInPolyTime.fst _ _).comp h1
  have hn : ComputableInPolyTime (fun z : ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit => z.1.1.1)
      EDom encUnary := (ComputableInPolyTime.fst _ _).comp hx
  have hstate : ComputableInPolyTime
      (fun z : ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit => ChoiceOut.state z.1.2) EDom encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp h1)
  have hN := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hx)
  have hy := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hx)
  have hm₀ : ComputableInPolyTime (fun z : ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit =>
      ChoiceOut.msg₀ z.1.2) EDom encNat := by polytime
  have hm₁ : ComputableInPolyTime (fun z : ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit =>
      ChoiceOut.msg₁ z.1.2) EDom encNat := by polytime
  have hm : ComputableInPolyTime (fun z : ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit =>
      if bit then ChoiceOut.msg₁ z.1.2 else ChoiceOut.msg₀ z.1.2) EDom encNat := by
    cases bit <;> assumption
  have hN2 := computableInPolyTime_sq hN
  have hct := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul'
      (computableInPolyTime_powMod hN2
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1) hN) hm) hy) hN2
  exact hn.prod (hstate.prod hct.encoding_comp)

private theorem computableInPolyTime_dcrPost :
    ComputableInPolyTime dcrPost
      (encProd (encProd (encProd encModulusChallengeInput (encChoiceOut encNat))
        (encFinEnum Unit)) encBool) encBool := by
  let EIn := encProd encModulusChallengeInput (encChoiceOut encNat)
  let EZ := encProd EIn (encFinEnum Unit)
  let EDom := encProd EZ encBool
  have h1 : ComputableInPolyTime
      (fun v : (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool => v.1.1) EDom EIn :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hN : ComputableInPolyTime
      (fun v : (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool => v.1.1.1.2.1) EDom encNat :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp h1))
  have hm₀ : ComputableInPolyTime
      (fun v : (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool => ChoiceOut.msg₀ v.1.1.2)
      EDom encNat := by polytime
  have hm₁ : ComputableInPolyTime
      (fun v : (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool => ChoiceOut.msg₁ v.1.1.2)
      EDom encNat := by polytime
  have hv : ComputableInPolyTime
      (fun v : (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool =>
        validMessages v.1.1.1.1 (encNat v.1.1.1.2.1)
          (ChoiceOut.msg₀ v.1.1.2) (ChoiceOut.msg₁ v.1.1.2))
      EDom encBool := by
    simpa only [validMessages, ofBits_encNat, Function.comp_def] using
      ComputableInPolyTime.decide_and
        (ComputableInPolyTime.binary_lt' hm₀ hN)
        (ComputableInPolyTime.binary_lt' hm₁ hN)
  exact (ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 && p.2)).comp
    (hv.prod (ComputableInPolyTime.snd _ _))

end Timing

/-- Explicit finite-control bound for `dcrDistinguisher adversary bit`: fixed reduction overheads
`(kGlue, sGlue, c, d)` independent of `adversary`, `n`, and `bit` lift any `WithinStageControl`
adversary to `WithinDCRControl`. -/
theorem exists_withinControlProfile_dcrDistinguisher :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : AdversaryOf ℕ) (B : StageControlProfile) (bit : Bool),
        WithinStageControl encNat n B adversary →
        WithinDCRControl n (twoStageWrapperControlProfile kGlue sGlue c d B)
          (dcrDistinguisher adversary bit) := by
  have hwrap (bit : Bool) := exists_twoStageWrapper_controlTime (encΓ := encFinEnum Unit)
    (glue := fun _ => (pure () : ProbComp Unit)) computableInPolyTime_dcrPrepChoose
    (ComputableInPolyTime.const ()).isPPTOn (computableInPolyTime_dcrPrepGuess bit)
    computableInPolyTime_dcrPost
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
  by_cases hv : validMessages x.1 (encNat x.2.1) (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice)
  · simp only [hv, Bool.true_and, ↓reduceIte, PMF.bind_pure]
  · simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.bind_const,
      ProbComp.eval_pure]

/-! ### Finite conditional concrete IND-CPA transfers and asymptotic recovery -/

private theorem advantage_gameOn_le_dcr {gen : ℕ → ProbComp Desc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : AdversaryOf ℕ) :
    Encryption.advantage (gameOn validMessages (keyGen gen) encrypt adversary) n ≤
      Game.advantage
        (dcrRealGame (fun k => ProbComp.eval (gen k)) (dcrDistinguisher adversary false) n)
        (dcrRandomGame (fun k => ProbComp.eval (gen k)) (dcrDistinguisher adversary false) n) +
      Game.advantage
        (dcrRealGame (fun k => ProbComp.eval (gen k)) (dcrDistinguisher adversary true) n)
        (dcrRandomGame (fun k => ProbComp.eval (gen k)) (dcrDistinguisher adversary true) n) +
      10 / 2 ^ n := by
  have hpk : (ProbComp.eval (keyGen gen n)).map Prod.fst =
      (ProbComp.eval (gen n)).map fun d => encNat d.modulus := by
    simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    exact PMF.bind_pure_comp _ _
  have hclose : CloseTo ((ProbComp.eval (keyGen gen n)).map Prod.fst)
      ((ProbComp.eval (gen n)).map fun d => encNat d.modulus) ((0 : ℝ≥0) : ℝ≥0∞) := by
    rw [hpk]
    exact CloseTo.refl _
  refine (advantage_gameOn_le_dcr_of_closeTo (keyGen := keyGen gen)
    (setup := fun k => ProbComp.eval (gen k)) (n := n) (ε := 0) hclose hsize
    adversary).trans_eq ?_
  simp only [mul_zero, zero_add]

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
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ := exists_withinControlProfile_dcrDistinguisher
  refine ⟨kGlue, sGlue, c, d, fun n B adversary hA =>
    (advantage_gameOn_le_dcr (hsize n) adversary).trans ?_⟩
  dsimp only
  rw [two_mul]
  exact add_le_add (add_le_add (hDCR n _ _ (htime n adversary B false hA))
    (hDCR n _ _ (htime n adversary B true hA))) le_rfl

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
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ := exists_withinControlProfile_dcrDistinguisher
  refine ⟨kGlue, sGlue, c, d, fun n B adversary hA =>
    (advantage_gameOn_le_dcr (hsize n) adversary).trans ?_⟩
  dsimp only
  rw [two_mul]
  exact add_le_add (add_le_add
    (hDCR n _ _ (withinControlProfileUpTo_of_twoStageWrapperControl
      (fun B' hB' => htime n adversary B' false hB') hA))
    (hDCR n _ _ (withinControlProfileUpTo_of_twoStageWrapperControl
      (fun B' hB' => htime n adversary B' true hB') hA))) le_rfl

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
    INDCPAOn validMessages encNat (keyGen gen) encrypt := by
  obtain ⟨kGlue, sGlue, c, d, hconc⟩ := indcpaControlWithin_paillier hsize hDCR
  intro adversary hA
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hA.exists_withinStageControl
  have hwrap : PolynomiallyBounded
      (twoStageWrapperControlProfile kGlue sGlue c d B).profile :=
    polynomiallyBounded_twoStageWrapperSteps hB₁ hB₂
  have herr := ((hneg _ hwrap).const_mul 2).add (negligible_const_div_two_pow 10)
  exact negligible_of_le herr fun n => hconc n B adversary (hwB n)

end Cslib.Crypto.Paillier
