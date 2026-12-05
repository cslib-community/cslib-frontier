/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen
public import CslibFrontier.Crypto.Computational.Encryption.StageTime
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete security for Goldwasser–Micali encryption

This module gives finite conditional `(t, ε)` IND-CPA transfers for single-bit Goldwasser–Micali
encryption with textbook key generation (`GoldwasserMicali.textbookKeyGen`,
`GoldwasserMicali.encrypt`) in the framework of `Game.IndistinguishableWithin`, from a concrete
quadratic residuosity (QR) bound against step-profile distinguishers (after [KatzLindell2020],
Sections 15.4.3–15.4.4, Definition 15.27, Construction 15.28, and Theorem 15.29, locators not
verified).

The reduction `GoldwasserMicali.qrDistinguisher` runs message selection on the public key
`(N, y)`, encrypts a uniformly chosen challenge message under `(N, y)`, runs guessing on the
ciphertext, and compares the guess with its hidden bit. It runs within
`twoStageWrapperTime c d T` steps for glue constants `(c, d)` that do not depend on the adversary
(`exists_withinStepProfile_qrDistinguisher`). The bound is

  `Adv_IND-CPA(A) ≤ 2 * ε n (twoStageWrapperTime c d T) + 12 / 2 ^ n`,

where `10 / 2 ^ n` comes from the dyadic `sampleModNat` + `unitOrOne` encryption randomness and
`2 / 2 ^ n` from capped `sampleNonresidueModPrime` key generation (`textbookKeyGen`), for arbitrary
modulus generators `gen` drawing distinct odd primes of at least `n` bits (`hsize`).

Because `WithinQRTime`, `WithinStepProfileUpTo`, `WithinStageTime`, and `WithinStageTimeUpTo`
constrain halting transitions without bounding finite-control state count or description size
(`#5285`, `#11120`), these theorems are **finite conditional transfers**: they transfer a
concrete QR bound at a given parameter `n` and step budget to a concrete IND-CPA bound on
`adversary`, without recovering the asymptotic `QuadraticResiduosityHard` assumption across
parameters. Uniform strict-PPT asymptotic security remains
`GoldwasserMicali.indcpa_textbookGoldwasserMicali`.

## Main definitions

* `Cslib.Crypto.GoldwasserMicali.WithinQRTime`: concrete step-profile predicate on QR
  distinguishers.

## Main results

* `Cslib.Crypto.GoldwasserMicali.exists_withinStepProfile_qrDistinguisher`: explicit step-count
  bound of the reduction in terms of the adversary's `StageTime` profile.
* `Cslib.Crypto.GoldwasserMicali.indcpaWithin_textbookGoldwasserMicali`: finite conditional
  `(t, ε)` IND-CPA transfer from concrete QR, for `StageTime` profiles.
* `Cslib.Crypto.GoldwasserMicali.indcpaWithin_upTo_textbookGoldwasserMicali`: finite conditional
  `(t, ε)` IND-CPA transfer for scalar budgets up to explicit input-length thresholds.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 15.4.3
  (Definition 15.27) and Section 15.4.4 (Construction 15.28 and Theorem 15.29), formal adaptations
  with capped rejection sampling, dyadic `sampleModNat` + `unitOrOne` encryption randomness, and
  arbitrary `n`-bit prime generators `gen`.
-/

@[expose] public section

namespace Cslib.Crypto.GoldwasserMicali

open Probability Turing.MultiTapeTM Encryption
open scoped NNReal

/-- A QR distinguisher runs within the step profile `T` of its encoded input `encQRInput (n, N, y)`.
Because `WithinStepProfile` bounds halting transitions without bounding finite-control size
(`#5285`, `#11120`), this predicate supports finite conditional transfers rather than asymptotic
recovery. -/
abbrev WithinQRTime (n : ℕ) (T : ℕ → ℕ) (distinguisher : ℕ → ℕ × ℕ → ProbComp Bool) : Prop :=
  WithinStepProfile encQRInput encBool n T (fun x => distinguisher x.1 x.2)

/-! ### Running time of the reduction -/

section Timing

private def qrPrepChoose (x : ℕ × ℕ × ℕ) : ℕ × List Bool :=
  (x.1, encProd encNat encNat x.2)

private noncomputable def qrGlue (z : (ℕ × ℕ × ℕ) × ChoiceOut Bool) :
    ProbComp (Bool × List Bool) := do
  let bit ← ProbComp.uniform Bool
  (fun ct => (bit, ct)) <$> encrypt z.1.1 (encProd encNat encNat z.1.2)
    (if bit then ChoiceOut.msg₁ z.2 else ChoiceOut.msg₀ z.2)

private def qrPrepGuess (w : ((ℕ × ℕ × ℕ) × ChoiceOut Bool) × (Bool × List Bool)) :
    ℕ × List Bool × List Bool :=
  (w.1.1.1, ChoiceOut.state w.1.2, w.2.2)

private def qrPost (v : (((ℕ × ℕ × ℕ) × ChoiceOut Bool) × (Bool × List Bool)) × Bool) : Bool :=
  v.2 ^^ v.1.2.1

private theorem computableInPolyTime_qrPrepChoose :
    ComputableInPolyTime qrPrepChoose encQRInput (encProd encUnary encBits) := by
  unfold qrPrepChoose
  polytime

private theorem isPPTOn_qrGlue :
    IsPPTOn (encProd encQRInput (encChoiceOut encBool)) (encProd encBool encBits) qrGlue := by
  let E := encProd encQRInput (encChoiceOut encBool)
  have hm : ComputableInPolyTime
      (fun p : ((ℕ × ℕ × ℕ) × ChoiceOut Bool) × Bool =>
        if p.2 then ChoiceOut.msg₁ p.1.2 else ChoiceOut.msg₀ p.1.2)
      (encProd E encBool) encBool :=
    ComputableInPolyTime.ite' (by polytime) (by polytime) (by polytime)
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × ℕ × ℕ) × ChoiceOut Bool) × Bool => p.1.1.1)
      (encProd E encBool) encUnary := by polytime
  have hpk : ComputableInPolyTime
      (fun p : ((ℕ × ℕ × ℕ) × ChoiceOut Bool) × Bool => encProd encNat encNat p.1.1.2)
      (encProd E encBool) encBits := by
    have hpair : ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ) × ChoiceOut Bool) × Bool => p.1.1.2)
        (encProd E encBool) (encProd encNat encNat) := by polytime
    exact hpair.encoding_comp
  have henc : IsPPTOn (encProd E encBool) encBits (fun p =>
      encrypt p.1.1.1 (encProd encNat encNat p.1.1.2)
        (if p.2 then ChoiceOut.msg₁ p.1.2 else ChoiceOut.msg₀ p.1.2)) :=
    (isPPTOn_encrypt.preprocess (prepare := fun p : ((ℕ × ℕ × ℕ) × ChoiceOut Bool) × Bool =>
      (p.1.1.1, encProd encNat encNat p.1.1.2,
        if p.2 then ChoiceOut.msg₁ p.1.2 else ChoiceOut.msg₀ p.1.2))
      (hn.prod (hpk.prod hm))).congr fun _ => by dsimp only
  exact ((ComputesInTimeOn.uniform_bool E).isPPTOn (PolyBounded.of_forall_le 1 0 fun _ => by
    simp)).bind_with (henc.pair (by polytime))

private theorem computableInPolyTime_qrPrepGuess :
    ComputableInPolyTime qrPrepGuess
      (encProd (encProd encQRInput (encChoiceOut encBool)) (encProd encBool encBits))
      encGuessInput := by
  unfold qrPrepGuess
  polytime

private theorem computableInPolyTime_qrPost :
    ComputableInPolyTime qrPost
      (encProd (encProd (encProd encQRInput (encChoiceOut encBool)) (encProd encBool encBits))
        encBool) encBool := by
  unfold qrPost
  polytime

end Timing

/-- **Explicit running time of the Goldwasser–Micali-to-QR reduction.** There are glue constants
`(c, d)` such that for every single-bit adversary with `StageTime` profile `T`, the QR
distinguisher `qrDistinguisher adversary` runs within `twoStageWrapperTime c d T` steps of its
encoded input length. -/
theorem exists_withinStepProfile_qrDistinguisher :
    ∃ c d : ℕ, ∀ (n : ℕ) (adversary : Adversary) (T : StageTime),
      WithinStageTime encBool n T adversary →
      WithinQRTime n (twoStageWrapperTime c d T) (qrDistinguisher adversary) := by
  obtain ⟨c, d, h⟩ := exists_twoStageWrapper_time computableInPolyTime_qrPrepChoose isPPTOn_qrGlue
    computableInPolyTime_qrPrepGuess computableInPolyTime_qrPost
  refine ⟨c, d, fun n adversary T hA => (h n adversary T hA).congr fun x => ?_⟩
  simp only [qrDistinguisher, keyDistinguisherOn, qrPrepChoose, qrGlue, qrPrepGuess, qrPost,
    ↓reduceIte, bind_assoc, bind_map_left]

/-! ### Finite conditional concrete IND-CPA transfers -/

/-- **Finite conditional `(t, ε)` IND-CPA transfer for textbook Goldwasser–Micali encryption**
(formal adaptation of [KatzLindell2020], Definition 15.27, Construction 15.28, and Theorem 15.29,
locators not verified, with capped QNR rejection sampling, dyadic encryption randomness, and
arbitrary generator `gen`). If every QR distinguisher with step profile `T'` has advantage at most
`ε n T'` relative to `gen`, and `gen n` draws distinct odd primes of at least `n` bits, then every
single-bit adversary with `StageTime` profile `T` has IND-CPA advantage at most
`2 * ε n (twoStageWrapperTime c d T) + 12 / 2 ^ n`, for glue constants `(c, d)` independent of the
adversary. This finite transfer does not recover the asymptotic `QuadraticResiduosityHard`
assumption (`#5285`, `#11120`). -/
theorem indcpaWithin_textbookGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRTime ε) :
    ∃ c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (game (textbookKeyGen gen) encrypt adversary false n))
      (fun adversary n => ProbComp.eval (game (textbookKeyGen gen) encrypt adversary true n))
      (WithinStageTime encBool) fun n T => 2 * ε n (twoStageWrapperTime c d T) + 12 / 2 ^ n := by
  obtain ⟨c, d, htime⟩ := exists_withinStepProfile_qrDistinguisher
  refine ⟨c, d, fun n T adversary hA =>
    (advantage_textbookGame_le_qr (hsize n) adversary).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hQR n _ _ (htime n adversary T hA)) zero_le)
    le_rfl

/-- **Finite conditional scalar `(t, ε)` IND-CPA transfer for textbook Goldwasser–Micali
encryption** (formal adaptation of [KatzLindell2020], Definition 15.27 and Theorem 15.29, locators
not verified). `hQR` assumes that every QR distinguisher respecting the scalar budget `t'` on
encoded inputs `encQRInput (n, N, y)` of length at most `maxLen n` has advantage at most `ε n t'`
relative to `gen` (inputs longer than `maxLen n` are unconstrained in `hQR`, so meaningful
callers choose `maxLen n` to cover supported `(n, N, y)` encodings). When `gen n` draws distinct odd
primes of at least `n` bits, every single-bit adversary respecting separate stage budgets
`t = (t₁, t₂)` up to `stageChooseLen c d (maxLen n)` and `stageGuessLen c d t.1 (maxLen n)` has
IND-CPA advantage at most
`2 * ε n (twoStageWrapperTime c d ⟨fun _ => t.1, fun _ => t.2⟩ (maxLen n)) + 12 / 2 ^ n`. -/
theorem indcpaWithin_upTo_textbookGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    {maxLen : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun n t D => WithinStepProfileUpTo encQRInput encBool maxLen n t (fun x => D x.1 x.2)) ε) :
    ∃ c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (game (textbookKeyGen gen) encrypt adversary false n))
      (fun adversary n => ProbComp.eval (game (textbookKeyGen gen) encrypt adversary true n))
      (WithinStageTimeUpTo encBool (fun n => stageChooseLen c d (maxLen n))
        (fun n tChoose => stageGuessLen c d tChoose (maxLen n)))
      fun n (t : ℕ × ℕ) =>
        2 * ε n (twoStageWrapperTime c d ⟨fun _ => t.1, fun _ => t.2⟩ (maxLen n)) +
          12 / 2 ^ n := by
  obtain ⟨c, d, htime⟩ := exists_withinStepProfile_qrDistinguisher
  refine ⟨c, d, fun n t adversary hA =>
    (advantage_textbookGame_le_qr (hsize n) adversary).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hQR n _ _
    (withinStepProfileUpTo_of_twoStageWrapperTime (fun T hT => htime n adversary T hT) hA))
    zero_le) le_rfl

end Cslib.Crypto.GoldwasserMicali
