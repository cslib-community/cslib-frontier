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

/-!
# Concrete security for Goldwasser–Micali encryption

This module gives a concrete `(t, ε)` IND-CPA bound for single-bit Goldwasser–Micali encryption
with textbook key generation (`GoldwasserMicali.textbookKeyGen`, `GoldwasserMicali.encrypt`) in the
framework of `Game.IndistinguishableWithin`, from a concrete quadratic residuosity (QR) bound
against step-bounded distinguishers, and recovers the asymptotic theorem
`GoldwasserMicali.indcpa_textbookGoldwasserMicali` from it.

The reduction `GoldwasserMicali.qrDistinguisher` runs message selection on the public key
`(N, y)`, encrypts a uniformly chosen challenge message under `(N, y)`, runs guessing on the
ciphertext, and compares the guess with its hidden bit. It runs within
`twoStageWrapperTime c d T` steps for glue constants `(c, d)` that do not depend on the adversary
(`exists_withinStepProfile_qrDistinguisher`). The bound is

  `Adv_IND-CPA(A) ≤ 2 * ε n (twoStageWrapperTime c d T) + 12 / 2 ^ n`,

where `10 / 2 ^ n` comes from the encryption randomness and `2 / 2 ^ n` from capped key
generation, for primes of at least `n` bits.

## Main definitions

* `Cslib.Crypto.GoldwasserMicali.WithinQRTime`: concrete step-profile predicate on QR
  distinguishers.

## Main results

* `Cslib.Crypto.GoldwasserMicali.exists_withinStepProfile_qrDistinguisher`: explicit step-count
  bound of the reduction in terms of the adversary's profile.
* `Cslib.Crypto.GoldwasserMicali.indcpaWithin_textbookGoldwasserMicali`: concrete `(t, ε)` IND-CPA
  security from concrete QR, for step profiles.
* `Cslib.Crypto.GoldwasserMicali.indcpaWithin_upTo_textbookGoldwasserMicali`: concrete `(t, ε)`
  IND-CPA security for scalar budgets up to explicit input-length thresholds.
* `Cslib.Crypto.GoldwasserMicali.indcpa_textbookGoldwasserMicali_of_qrWithin`:
  concrete-to-asymptotic recovery of `Encryption.INDCPA`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 15.4.3 and
  Section 15.4.4, Construction 15.28 and Theorem 15.29.
-/

@[expose] public section

namespace Cslib.Crypto.GoldwasserMicali

open Probability Turing.MultiTapeTM Encryption
open scoped NNReal

/-- A QR distinguisher runs within the step profile `T` of its encoded input
`encQRInput (n, N, y)`. -/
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
    ComputableInPolyTime qrPrepChoose encQRInput (encProd encUnary encBits) :=
  (ComputableInPolyTime.fst encUnary (encProd encNat encNat)).prod
    (ComputableInPolyTime.snd encUnary (encProd encNat encNat)).encoding_comp

private theorem isPPTOn_qrGlue :
    IsPPTOn (encProd encQRInput (encChoiceOut encBool)) (encProd encBool encBits) qrGlue := by
  let E := encProd encQRInput (encChoiceOut encBool)
  have hp := ComputableInPolyTime.fst E encBool
  have hbit := ComputableInPolyTime.snd E encBool
  have hx := (ComputableInPolyTime.fst encQRInput (encChoiceOut encBool)).comp hp
  have hch := (ComputableInPolyTime.snd encQRInput (encChoiceOut encBool)).comp hp
  have hn := (ComputableInPolyTime.fst encUnary (encProd encNat encNat)).comp hx
  have hNy := (ComputableInPolyTime.snd encUnary (encProd encNat encNat)).comp hx
  have hmsgs := (ComputableInPolyTime.fst (encProd encBool encBool) encBits).comp hch
  have hm := ComputableInPolyTime.ite' hbit
    ((ComputableInPolyTime.snd encBool encBool).comp hmsgs)
    ((ComputableInPolyTime.fst encBool encBool).comp hmsgs)
  have henc := isPPTOn_encrypt.preprocess (hn.prod (hNy.encoding_comp.prod hm))
  exact ((ComputesInTimeOn.uniform_bool E).isPPTOn (PolyBounded.of_forall_le 1 0 fun _ => by
    simp)).bind_with (henc.pair hbit)

private theorem computableInPolyTime_qrPrepGuess :
    ComputableInPolyTime qrPrepGuess
      (encProd (encProd encQRInput (encChoiceOut encBool)) (encProd encBool encBits))
      encGuessInput := by
  let E := encProd encQRInput (encChoiceOut encBool)
  have hp := ComputableInPolyTime.fst E (encProd encBool encBits)
  have hx := (ComputableInPolyTime.fst encQRInput (encChoiceOut encBool)).comp hp
  have hch := (ComputableInPolyTime.snd encQRInput (encChoiceOut encBool)).comp hp
  have hn := (ComputableInPolyTime.fst encUnary (encProd encNat encNat)).comp hx
  have hst := (ComputableInPolyTime.snd (encProd encBool encBool) encBits).comp hch
  have hct := (ComputableInPolyTime.snd encBool encBits).comp
    (ComputableInPolyTime.snd E (encProd encBool encBits))
  exact hn.prod (hst.prod hct)

private theorem computableInPolyTime_qrPost :
    ComputableInPolyTime qrPost
      (encProd (encProd (encProd encQRInput (encChoiceOut encBool)) (encProd encBool encBits))
        encBool) encBool := by
  let E := encProd (encProd encQRInput (encChoiceOut encBool)) (encProd encBool encBits)
  have hbit := (ComputableInPolyTime.fst encBool encBits).comp
    ((ComputableInPolyTime.snd (encProd encQRInput (encChoiceOut encBool))
      (encProd encBool encBits)).comp (ComputableInPolyTime.fst E encBool))
  exact ComputableInPolyTime.bool_xor.comp ((ComputableInPolyTime.snd E encBool).prod hbit)

end Timing

/-- **Explicit running time of the Goldwasser–Micali-to-QR reduction.** There are glue constants
`(c, d)` such that for every single-bit adversary with two-stage step profile `T`, the QR
distinguisher `qrDistinguisher adversary` runs within `twoStageWrapperTime c d T` steps of its
encoded input length. -/
theorem exists_withinStepProfile_qrDistinguisher :
    ∃ c d : ℕ, ∀ (n : ℕ) (adversary : Adversary) (T : (ℕ → ℕ) × (ℕ → ℕ)),
      WithinStageTime encBool n T adversary →
      WithinQRTime n (twoStageWrapperTime c d T) (qrDistinguisher adversary) := by
  obtain ⟨c, d, h⟩ := exists_twoStageWrapper_time computableInPolyTime_qrPrepChoose isPPTOn_qrGlue
    computableInPolyTime_qrPrepGuess computableInPolyTime_qrPost
  refine ⟨c, d, fun n adversary T hA => (h n adversary T hA).congr fun x => ?_⟩
  simp only [qrDistinguisher, keyDistinguisherOn, qrPrepChoose, qrGlue, qrPrepGuess, qrPost,
    ↓reduceIte, bind_assoc, bind_map_left]

/-! ### Concrete IND-CPA security -/

/-- **Concrete `(t, ε)` IND-CPA security of textbook Goldwasser–Micali encryption from concrete
quadratic residuosity** (after [KatzLindell2020], Section 15.4.4, Theorem 15.29, locator not
verified). If every QR distinguisher with step profile `T'` has advantage at most `ε n T'`
relative to `gen`, and `gen n` draws distinct odd primes of at least `n` bits, then every single-bit
adversary with two-stage step profile `T` has IND-CPA advantage at most
`2 * ε n (twoStageWrapperTime c d T) + 12 / 2 ^ n`, for glue constants `(c, d)` independent of the
adversary. -/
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

/-- **Scalar `(t, ε)` IND-CPA security of textbook Goldwasser–Micali encryption** (after
[KatzLindell2020], Section 15.4.4, Theorem 15.29, locator not verified). If every QR distinguisher
respecting the scalar budget `t'` on encoded inputs of length at most `maxLen n` has advantage at
most `ε n t'` relative to `gen`, and `gen n` draws distinct odd primes of at least `n` bits, then
every single-bit adversary respecting the scalar budget `t` up to the explicit thresholds
`stageChooseLen c d (maxLen n)` and `stageGuessLen c d t (maxLen n)` has IND-CPA advantage at most
`2 * ε n (twoStageWrapperTime c d (fun _ => t, fun _ => t) (maxLen n)) + 12 / 2 ^ n`. -/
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
      (WithinStageTimeUpTo encBool (fun n _ => stageChooseLen c d (maxLen n))
        (fun n t => stageGuessLen c d t (maxLen n)))
      fun n t => 2 * ε n (twoStageWrapperTime c d (fun _ => t, fun _ => t) (maxLen n)) +
        12 / 2 ^ n := by
  obtain ⟨c, d, htime⟩ := exists_withinStepProfile_qrDistinguisher
  refine ⟨c, d, fun n t adversary hA =>
    (advantage_textbookGame_le_qr (hsize n) adversary).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hQR n _ _
    (withinStepProfileUpTo_of_twoStageWrapperTime (fun T hT => htime n adversary T hT) hA))
    zero_le) le_rfl

/-- **Concrete-to-asymptotic recovery** (after [KatzLindell2020], Section 15.4.4, Theorem 15.29,
locator not verified): concrete QR against step-profile distinguishers, with `ε` negligible along
every polynomial profile, implies asymptotic IND-CPA security `Encryption.INDCPA` of
`(textbookKeyGen gen, encrypt)` when `gen n` draws distinct odd primes of at least `n` bits. -/
theorem indcpa_textbookGoldwasserMicali_of_qrWithin {gen : ℕ → ProbComp ModulusDesc}
    {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRTime ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε n T) :
    INDCPA (textbookKeyGen gen) encrypt := by
  obtain ⟨c, d, hconc⟩ := indcpaWithin_textbookGoldwasserMicali hsize hQR
  exact indistinguishable_of_twoStageWrapperBound hconc hneg

end Cslib.Crypto.GoldwasserMicali
