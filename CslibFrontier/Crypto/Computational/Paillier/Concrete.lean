/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Paillier.Security
public import CslibFrontier.Crypto.Computational.Encryption.StageTime
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete security for Paillier encryption

This module gives finite conditional `(t, ε)` IND-CPA transfers for Paillier encryption
(`Paillier.keyGen`, `Paillier.encrypt`) in the framework of `Game.IndistinguishableWithin`, from a
concrete decisional composite residuosity (DCR) bound against step-profile distinguishers (after
[KatzLindell2020], Definition 15.10 and Theorem 15.13, locators not verified).

The adversary is measured by a two-stage step profile `T : Encryption.StageTime`
(`Encryption.WithinStageTime`) and a DCR distinguisher by a step profile in its encoded input
length (`WithinStepProfile`). The reduction `Paillier.dcrDistinguisher` runs message selection on
`encNat N`, checks the challenge pair, and runs guessing on `(1 + N) ^ m * y mod N ^ 2`; it runs
within `twoStageWrapperTime c d T` steps for glue constants `(c, d)` that do not depend on the
adversary (`exists_withinStepProfile_dcrDistinguisher`). Using `Paillier.advantage_gameOn_le_dcr`
from `CslibFrontier.Crypto.Computational.Paillier.Security`, the bound is

  `Adv_IND-CPA(A) ≤ 2 * ε n (twoStageWrapperTime c d T) + 10 / 2 ^ n`,

where `10 / 2 ^ n` is the statistical distance of the dyadic `sampleModNat` + `unitOrOne`
encryption randomness from a uniform unit modulo `N` for primes of at least `n` bits (`hsize`),
counted once per challenge bit, and `gen` is an arbitrary balanced-modulus generator drawing primes
of at least `n` bits.

Because `WithinDCRTime`, `WithinStepProfileUpTo`, `WithinStageTime`, and `WithinStageTimeUpTo`
constrain halting transitions without bounding finite-control state count or description size
(`#5285`, `#11120`), these theorems are **finite conditional transfers**: they transfer a concrete
DCR bound at a given parameter `n` and step budget to a concrete IND-CPA bound on `adversary`,
without recovering the asymptotic `DCR` assumption across parameters. Uniform strict-PPT
asymptotic security remains `Paillier.DCR.indcpaOn_paillier`.

## Main definitions

* `Cslib.Crypto.Paillier.WithinDCRTime`: concrete step-profile predicate on DCR distinguishers.

## Main results

* `Cslib.Crypto.Paillier.exists_withinStepProfile_dcrDistinguisher`: explicit step-count bound of
  the reduction in terms of the adversary's `StageTime` profile.
* `Cslib.Crypto.Paillier.indcpaWithin_paillier`: finite conditional `(t, ε)` IND-CPA transfer from
  concrete DCR, for `StageTime` profiles.
* `Cslib.Crypto.Paillier.indcpaWithin_upTo_paillier`: finite conditional `(t, ε)` IND-CPA transfer
  for scalar budgets up to explicit input-length thresholds.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15,
  Definition 15.10 and Theorem 15.13 (formal adaptations with dyadic `sampleModNat` + `unitOrOne`
  randomness, primes of at least `n` bits, and arbitrary modulus generators `gen`).
-/

@[expose] public section

namespace Cslib.Crypto.Paillier

open Probability Turing.MultiTapeTM BalancedModulus Encryption
open scoped NNReal

/-- A DCR distinguisher runs within the step profile `T` of its encoded input
`encModulusChallengeInput (n, N, y)`. Because `WithinStepProfile` bounds halting transitions without
bounding finite-control size (`#5285`, `#11120`), this predicate supports finite conditional
transfers rather than asymptotic recovery. -/
abbrev WithinDCRTime (n : ℕ) (T : ℕ → ℕ) (distinguisher : ℕ → ℕ × ℕ → ProbComp Bool) : Prop :=
  WithinStepProfile encModulusChallengeInput encBool n T (fun x => distinguisher x.1 x.2)

/-! ### Running time of the reduction -/

section Timing

private def dcrPrepChoose (x : ℕ × ℕ × ℕ) : ℕ × List Bool :=
  (x.1, encNat x.2.1)

private def dcrPrepGuess (bit : Bool) (z : ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) :
    ℕ × List Bool × List Bool :=
  (z.1.1.1, ChoiceOut.state z.1.2, encNat (powMod (z.1.1.2.1 ^ 2) (1 + z.1.1.2.1)
    (if bit then ChoiceOut.msg₁ z.1.2 else ChoiceOut.msg₀ z.1.2) * z.1.1.2.2 % z.1.1.2.1 ^ 2))

private def dcrPost (w : (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool) : Bool :=
  validMessages w.1.1.1.1 (encNat w.1.1.1.2.1) (ChoiceOut.msg₀ w.1.1.2) (ChoiceOut.msg₁ w.1.1.2) &&
    w.2

private theorem computableInPolyTime_dcrPrepChoose :
    ComputableInPolyTime dcrPrepChoose encModulusChallengeInput (encProd encUnary encBits) := by
  unfold dcrPrepChoose
  polytime

private theorem computableInPolyTime_dcrPrepGuess (bit : Bool) :
    ComputableInPolyTime (dcrPrepGuess bit)
      (encProd (encProd encModulusChallengeInput (encChoiceOut encNat)) (encFinEnum Unit))
      encGuessInput := by
  let E := encProd (encProd encModulusChallengeInput (encChoiceOut encNat)) (encFinEnum Unit)
  have hN : ComputableInPolyTime
      (fun z : ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit => z.1.1.2.1) E encNat := by polytime
  have hy : ComputableInPolyTime
      (fun z : ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit => z.1.1.2.2) E encNat := by polytime
  have hm : ComputableInPolyTime
      (fun z : ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit =>
        if bit then ChoiceOut.msg₁ z.1.2 else ChoiceOut.msg₀ z.1.2) E encNat := by
    cases bit <;> polytime
  have hN2 := computableInPolyTime_sq hN
  have hct := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul'
      (computableInPolyTime_powMod hN2
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1) hN) hm) hy) hN2
  have hn : ComputableInPolyTime
      (fun z : ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit => z.1.1.1) E encUnary := by polytime
  have hst : ComputableInPolyTime
      (fun z : ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit => ChoiceOut.state z.1.2) E encBits := by
    polytime
  exact hn.prod (hst.prod hct.encoding_comp)

private theorem computableInPolyTime_dcrPost :
    ComputableInPolyTime dcrPost
      (encProd (encProd (encProd encModulusChallengeInput (encChoiceOut encNat))
        (encFinEnum Unit)) encBool) encBool := by
  let E := encProd (encProd (encProd encModulusChallengeInput (encChoiceOut encNat))
    (encFinEnum Unit)) encBool
  have hN : ComputableInPolyTime
      (fun w : (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool => w.1.1.1.2.1) E encNat := by polytime
  have hm0 : ComputableInPolyTime
      (fun w : (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool => ChoiceOut.msg₀ w.1.1.2)
      E encNat := by polytime
  have hm1 : ComputableInPolyTime
      (fun w : (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool => ChoiceOut.msg₁ w.1.1.2)
      E encNat := by polytime
  have hb : ComputableInPolyTime
      (fun w : (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool => w.2) E encBool := by polytime
  have hvalid : ComputableInPolyTime
      (fun w : (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool =>
        validMessages w.1.1.1.1 (encNat w.1.1.1.2.1) (ChoiceOut.msg₀ w.1.1.2)
          (ChoiceOut.msg₁ w.1.1.2)) E encBool := by
    simpa only [validMessages, ofBits_encNat, Function.comp_def] using
      ComputableInPolyTime.decide_and
        (ComputableInPolyTime.binary_lt' hm0 hN)
        (ComputableInPolyTime.binary_lt' hm1 hN)
  exact ComputableInPolyTime.bool_and.comp (hvalid.prod hb)

end Timing

/-- **Explicit running time of the Paillier-to-DCR reduction.** There are glue constants `(c, d)`
such that for every adversary with `StageTime` profile `T` and both challenge bits, the DCR
distinguisher `dcrDistinguisher adversary bit` runs within `twoStageWrapperTime c d T` steps of its
encoded input length. -/
theorem exists_withinStepProfile_dcrDistinguisher :
    ∃ c d : ℕ, ∀ (n : ℕ) (adversary : AdversaryOf ℕ) (T : StageTime) (bit : Bool),
      WithinStageTime encNat n T adversary →
      WithinDCRTime n (twoStageWrapperTime c d T) (dcrDistinguisher adversary bit) := by
  have hwrap (bit : Bool) := exists_twoStageWrapper_time (encΓ := encFinEnum Unit)
    (glue := fun _ => (pure () : ProbComp Unit)) computableInPolyTime_dcrPrepChoose
    (ComputableInPolyTime.const ()).isPPTOn (computableInPolyTime_dcrPrepGuess bit)
    computableInPolyTime_dcrPost
  obtain ⟨c₀, d₀, h₀⟩ := hwrap false
  obtain ⟨c₁, d₁, h₁⟩ := hwrap true
  refine ⟨c₀ + c₁, d₀ + d₁, fun n adversary T bit hA => ?_⟩
  have hbit : ∃ c d, c ≤ c₀ + c₁ ∧ d ≤ d₀ + d₁ ∧ ComputesInTimeOn encModulusChallengeInput encBool
      (fun x => twoStageWrapperTime c d T (encModulusChallengeInput x).length) (fun x => do
        let choice ← adversary.choose (dcrPrepChoose x).1 (dcrPrepChoose x).2
        let g ← (pure () : ProbComp Unit)
        let b ← adversary.guess (dcrPrepGuess bit ((x, choice), g)).1
          (dcrPrepGuess bit ((x, choice), g)).2.1 (dcrPrepGuess bit ((x, choice), g)).2.2
        return dcrPost (((x, choice), g), b)) := by
    cases bit
    · exact ⟨c₀, d₀, by omega, by omega, h₀ n adversary T hA⟩
    · exact ⟨c₁, d₁, by omega, by omega, h₁ n adversary T hA⟩
  obtain ⟨c, d, hc, hd, htime⟩ := hbit
  refine (htime.congr fun x => ?_).mono fun x => twoStageWrapperTime_le hc hd T _
  simp only [dcrDistinguisher, dcrPrepChoose, dcrPrepGuess, dcrPost, ProbComp.eval_bind,
    ProbComp.eval_pure]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : validMessages x.1 (encNat x.2.1) (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice)
  · simp only [hv, Bool.true_and, ↓reduceIte, PMF.bind_pure]
  · simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.bind_const,
      ProbComp.eval_pure]

/-! ### Finite conditional concrete IND-CPA transfers -/

/-- **Finite conditional `(t, ε)` IND-CPA transfer for Paillier encryption** (formal adaptation of
[KatzLindell2020], Definition 15.10 and Theorem 15.13, locators not verified, with dyadic
`sampleModNat` + `unitOrOne` encryption randomness, primes of at least `n` bits, and arbitrary
generator `gen`). If every DCR distinguisher with step profile `T'` has advantage at most `ε n T'`
relative to `gen`, and `gen n` draws primes of at least `n` bits, then every adversary with
`StageTime` profile `T` has IND-CPA advantage at most
`2 * ε n (twoStageWrapperTime c d T) + 10 / 2 ^ n`, for glue constants `(c, d)` independent of the
adversary. This finite transfer does not recover the asymptotic `DCR` assumption (`#5285`,
`#11120`). -/
theorem indcpaWithin_paillier {gen : ℕ → ProbComp Desc} {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n)) WithinDCRTime ε) :
    ∃ c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary true n))
      (WithinStageTime encNat) fun n T => 2 * ε n (twoStageWrapperTime c d T) + 10 / 2 ^ n := by
  obtain ⟨c, d, htime⟩ := exists_withinStepProfile_dcrDistinguisher
  refine ⟨c, d, fun n T adversary hA => (advantage_gameOn_le_dcr (hsize n) adversary).trans ?_⟩
  dsimp only
  rw [two_mul]
  exact add_le_add (add_le_add (hDCR n _ _ (htime n adversary T false hA))
    (hDCR n _ _ (htime n adversary T true hA))) le_rfl

/-- **Finite conditional scalar `(t, ε)` IND-CPA transfer for Paillier encryption** (formal
adaptation of [KatzLindell2020], Definition 15.10 and Theorem 15.13, locators not verified). `hDCR`
assumes that every DCR distinguisher respecting the scalar budget `t'` on encoded inputs
`encModulusChallengeInput (n, N, y)` of length at most `maxLen n` has advantage at most `ε n t'`
relative to `gen` (inputs longer than `maxLen n` are unconstrained in `hDCR`, so meaningful callers
choose `maxLen n` to cover supported `(n, N, y)` encodings). When `gen n` draws primes of at least
`n` bits, every adversary respecting separate scalar stage budgets `t = (t₁, t₂)` up to the explicit
input-length thresholds `stageChooseLen c d (maxLen n)` and `stageGuessLen c d t.1 (maxLen n)` has
IND-CPA advantage at most
`2 * ε n (twoStageWrapperTime c d ⟨fun _ => t.1, fun _ => t.2⟩ (maxLen n)) + 10 / 2 ^ n`. -/
theorem indcpaWithin_upTo_paillier {gen : ℕ → ProbComp Desc} {maxLen : ℕ → ℕ}
    {ε : ℕ → ℕ → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n))
      (fun n t D => WithinStepProfileUpTo encModulusChallengeInput encBool maxLen n t
        (fun x => D x.1 x.2)) ε) :
    ∃ c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary true n))
      (WithinStageTimeUpTo encNat (fun n => stageChooseLen c d (maxLen n))
        (fun n tChoose => stageGuessLen c d tChoose (maxLen n)))
      fun n (t : ℕ × ℕ) =>
        2 * ε n (twoStageWrapperTime c d ⟨fun _ => t.1, fun _ => t.2⟩ (maxLen n)) +
          10 / 2 ^ n := by
  obtain ⟨c, d, htime⟩ := exists_withinStepProfile_dcrDistinguisher
  refine ⟨c, d, fun n t adversary hA => (advantage_gameOn_le_dcr (hsize n) adversary).trans ?_⟩
  dsimp only
  rw [two_mul]
  exact add_le_add (add_le_add
    (hDCR n _ _ (withinStepProfileUpTo_of_twoStageWrapperTime
      (fun T hT => htime n adversary T false hT) hA))
    (hDCR n _ _ (withinStepProfileUpTo_of_twoStageWrapperTime
      (fun T hT => htime n adversary T true hT) hA))) le_rfl

end Cslib.Crypto.Paillier
