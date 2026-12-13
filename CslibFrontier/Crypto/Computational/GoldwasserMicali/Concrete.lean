/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security for Blum-Modulus and Multi-Bit Goldwasser–Micali Encryption

Complements `CslibFrontier/Crypto/Computational/GoldwasserMicali/TextbookKeyGen/Concrete.lean`
with finite-control concrete IND-CPA transfers and necessity/sharpness witnesses for Goldwasser–
Micali encryption (`[KatzLindell2020]`, `[BonehShoup2023]`):

1. **Blum-modulus concrete IND-CPA (`blumKeyGen`, `blumQRDistinguisher`):**
   Certifies finite-control wrapper bounds (`exists_withinControlProfile_blumQRDistinguisher`)
   and transfers concrete `WithinQRControl` bounds to `Encryption.WithinStageControl` and scalar
   `WithinStageControlUpTo` on `(blumKeyGen gen, encrypt)` with **factor-`1`** QR loss plus
   `20 / 2 ^ n` (`indcpaControlWithin_blumGoldwasserMicali`,
   `indcpaControlWithin_upTo_blumGoldwasserMicali`), recovering asymptotic
   `Encryption.INDCPA` (`indcpa_blumGoldwasserMicali_of_controlWithin`) and `Encryption.WordINDCPA`
   (`wordINDCPA_blumGoldwasserMicali_of_controlWithin`).
2. **Multi-bit bitwise textbook concrete IND-CPA (`qrWordDistinguisher`, `encryptWord`):**
   Certifies finite-control wrapper bounds for `qrWordDistinguisher maxLen`
   (`exists_withinControlProfile_qrWordDistinguisher`), transfers `WithinQRControl` to bounded-word
   `WithinStageControl` / `WithinStageControlUpTo` with factor-`2` QR loss independent of message
   length plus `(10 * maxLen n + 2) / 2 ^ n` (`indcpaWordControlWithin_textbookGoldwasserMicali`,
   `indcpaWordControlWithin_upTo_textbookGoldwasserMicali`), and recovers both
   `Encryption.INDCPAOn (validBoundedWords maxLen)` and full `Encryption.WordINDCPA`
   (`wordINDCPA_textbookGoldwasserMicali_of_controlWithin`).
3. **Concrete `< 1` parameter regimes, `< 1` sharpness, and boundary refutations:**
   * Explicit `< 1` error-regime lemmas (`textbookTail_lt_one`, `blumTail_lt_one`,
     `textbookWordTail_lt_one`).
   * Certified uniform strict-PPT fixed-modulus breaks (`fixedBlumModulusAdv`,
     `halfLeakBlumAdversary`) achieving exact `1` and `1 / 2` advantage on `blumKeyGen` and at
     least `1 - 2 / 2 ^ n` on `textbookKeyGen`, refuting concrete `WithinStageControl` bounds and
     asymptotic `INDCPA` for fixed-modulus generators even with fresh `QNR_N^{+1}` sampling.
   * Non-Blum modulus boundary refutations for `blumKeyGen`: when `p ≡ 1 (mod 4)` and
     `q ≡ 1 (mod 4)`, `-1` is a square modulo `p * q` and decryption fails with exact probability
     `1`; when `p % 4 ≠ q % 4`, `-1 ∈ jacobiNegSet p q` and `jacobiAttackAdversary` breaks
     `blumKeyGen` IND-CPA with exact advantage `1`.

## Main definitions

* `Cslib.Crypto.GoldwasserMicali.fixedBlumModulusAdv`: uniform strict-PPT adversary storing prime
  factors `(d.p, d.q)` and decrypting bit ciphertexts with `decrypt`.
* `Cslib.Crypto.GoldwasserMicali.halfLeakBlumAdversary`: uniform strict-PPT `1 / 2`-advantage
  sharpness adversary gating `decrypt` on one fair coin flip.

## Main results

* `Cslib.Crypto.GoldwasserMicali.exists_withinControlProfile_blumQRDistinguisher`,
  `Cslib.Crypto.GoldwasserMicali.indcpaControlWithin_blumGoldwasserMicali`,
  `Cslib.Crypto.GoldwasserMicali.indcpaControlWithin_upTo_blumGoldwasserMicali`,
  `Cslib.Crypto.GoldwasserMicali.indcpa_blumGoldwasserMicali_of_controlWithin`,
  `Cslib.Crypto.GoldwasserMicali.wordINDCPA_blumGoldwasserMicali_of_controlWithin`: finite-control
  concrete IND-CPA transfers and asymptotic single-bit / multi-bit recovery for `blumKeyGen`.
* `Cslib.Crypto.GoldwasserMicali.exists_withinControlProfile_qrWordDistinguisher`,
  `Cslib.Crypto.GoldwasserMicali.indcpaWordControlWithin_textbookGoldwasserMicali`,
  `Cslib.Crypto.GoldwasserMicali.indcpaWordControlWithin_upTo_textbookGoldwasserMicali`,
  `Cslib.Crypto.GoldwasserMicali.wordINDCPA_textbookGoldwasserMicali_of_controlWithin`,
`Cslib.Crypto.GoldwasserMicali.indcpaOn_validBoundedWords_textbookGoldwasserMicali_of_controlWithin`
  provide concrete bounded-word IND-CPA transfers and asymptotic `WordINDCPA` recovery for
  `textbookKeyGen`.
* `Cslib.Crypto.GoldwasserMicali.textbookTail_lt_one`,
  `Cslib.Crypto.GoldwasserMicali.blumTail_lt_one`,
  `Cslib.Crypto.GoldwasserMicali.textbookWordTail_lt_one`: explicit `< 1` statistical-tail regimes.
* `Cslib.Crypto.GoldwasserMicali.advantage_fixedBlumModulusAdv_eq_one`,
  `Cslib.Crypto.GoldwasserMicali.advantage_halfLeakBlumAdversary_eq_half`,
  `Cslib.Crypto.GoldwasserMicali.advantage_fixedTextbookModulusAdv_ge`,
  `Cslib.Crypto.GoldwasserMicali.not_indcpa_blumGoldwasserMicali_fixedModulus`,
  `Cslib.Crypto.GoldwasserMicali.not_indcpa_textbookGoldwasserMicali_fixedModulus`: fixed-modulus
  breaks (`= 1`, `= 1 / 2`, `≥ 1 - 2 / 2 ^ n`).
* `Cslib.Crypto.GoldwasserMicali.succProbability_fixedBlumDecryptErrorGame_of_mod_four_one_one`,
  `Cslib.Crypto.GoldwasserMicali.advantage_blumGame_jacobiAttackAdversary_eq_one`,
  `Cslib.Crypto.GoldwasserMicali.not_indcpa_blumGoldwasserMicali_of_mod_four_ne`: necessity of
  `IsBlumModulus` for `blumKeyGen`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]
-/

public section

namespace Cslib.Crypto.GoldwasserMicali

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal

/-! ### 1. Finite-control concrete IND-CPA for Blum-modulus Goldwasser–Micali -/

section BlumConcreteTiming

private def blumPrepChoose : ℕ × ℕ × ℕ → ℕ × List Bool :=
  fun ⟨n, N, _⟩ => (n, blumPublicKey N)

private noncomputable def blumGlue :
    (ℕ × ℕ × ℕ) × Encryption.ChoiceOut Bool → ProbComp (List Bool) :=
  fun ⟨⟨n, N, y⟩, choice⟩ => do
    let ct ← encrypt n (blumPublicKey N) choice.msg₀
    return mulCiphertexts (blumPublicKey N) ct
      (encNat (if choice.msg₀ ^^ choice.msg₁ then y else 1))

private def blumPrepGuess :
    ((ℕ × ℕ × ℕ) × Encryption.ChoiceOut Bool) × List Bool → ℕ × List Bool × List Bool :=
  fun ⟨⟨⟨n, _, _⟩, choice⟩, ct⟩ => (n, choice.state, ct)

private def blumPost :
    (((ℕ × ℕ × ℕ) × Encryption.ChoiceOut Bool) × List Bool) × Bool → Bool :=
  fun ⟨_, b⟩ => b

end BlumConcreteTiming

/-- Explicit finite-control bound for `blumQRDistinguisher adversary`: fixed reduction overheads
`(kGlue, sGlue, c, d)` independent of `adversary` and `n` lift any `WithinStageControl` adversary
to `WithinQRControl`. -/
theorem exists_withinControlProfile_blumQRDistinguisher :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : Encryption.Adversary) (B : Encryption.StageControlProfile),
        Encryption.WithinStageControl encBool n B adversary →
        WithinQRControl n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
          (blumQRDistinguisher adversary) := by
  have _ := isPPTOn_encrypt
  have _ := computableInPolyTime_blumPublicKey
  have _ := computableInPolyTime_mulCiphertexts
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := Encryption.exists_twoStageWrapper_controlTime
    (encX := encQRInput) (encΓ := encBits) (encOut := encBool) (encMsg := encBool)
    (prepChoose := blumPrepChoose) (glue := blumGlue)
    (prepGuess := blumPrepGuess) (post := blumPost)
    (by realize_ppt [blumPrepChoose]) (by realize_ppt [blumGlue])
    (by realize_ppt [blumPrepGuess]) (by realize_ppt [blumPost])
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n adversary B hA =>
    (h n adversary B hA).congr fun x => ?_⟩
  simp only [blumQRDistinguisher, blumPrepChoose, blumGlue, blumPrepGuess, blumPost, pmf_norm]

/-- **Finite conditional concrete IND-CPA transfer for Blum-modulus Goldwasser–Micali:** transfers
any finite-control concrete `WithinQRControl` bound `hQR` to `Encryption.WithinStageControl` on
`(blumKeyGen gen, encrypt)` with factor-`1` QR loss plus `20 / 2 ^ n`. -/
theorem indcpaControlWithin_blumGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRControl ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (Encryption.game (blumKeyGen gen) encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (Encryption.game (blumKeyGen gen) encrypt adversary true n))
      (Encryption.WithinStageControl encBool)
      fun n B => ε n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B) +
        20 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ := exists_withinControlProfile_blumQRDistinguisher
  refine ⟨kGlue, sGlue, c, d, fun n B adversary hA =>
    (advantage_blumGame_le_qr (hblum n) (hsize n) adversary).trans ?_⟩
  exact add_le_add (hQR n _ _ (htime n adversary B hA)) le_rfl

/-- Scalar `(k, s, t, ε)` finite-control IND-CPA transfer for Blum-modulus Goldwasser–Micali with
separate `(choose, guess)` `StageControlBudget`s. -/
theorem indcpaControlWithin_upTo_blumGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    {maxLen : ℕ → ℕ} {ε : ℕ → Probability.StageControlBudget → ℝ≥0}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun n b D => Probability.ControlTime.WithinControlProfileUpTo encQRInput encBool maxLen n b
        fun x => D x.1 x.2) ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (Encryption.game (blumKeyGen gen) encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (Encryption.game (blumKeyGen gen) encrypt adversary true n))
      (Encryption.WithinStageControlUpTo encBool
        (fun n => Probability.ControlTime.gluePoly c d (maxLen n))
        (fun n tChoose => Encryption.stageGuessControlLen c d tChoose (maxLen n)))
      fun n B => ε n (Encryption.twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) +
        20 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ := exists_withinControlProfile_blumQRDistinguisher
  refine ⟨kGlue, sGlue, c, d, fun n B adversary hA =>
    (advantage_blumGame_le_qr (hblum n) (hsize n) adversary).trans ?_⟩
  exact add_le_add (hQR n _ _
    (Encryption.withinControlProfileUpTo_of_twoStageWrapperControl
      (fun B' hB' => htime n adversary B' hB') hA)) le_rfl

/-- Recover asymptotic single-bit `Encryption.INDCPA (blumKeyGen gen) encrypt` from finite-control
concrete `WithinQRControl` security and negligibility along polynomially bounded profiles. -/
theorem indcpa_blumGoldwasserMicali_of_controlWithin {gen : ℕ → ProbComp ModulusDesc}
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    Encryption.INDCPA (blumKeyGen gen) encrypt := by
  obtain ⟨kGlue, sGlue, c, d, hconc⟩ := indcpaControlWithin_blumGoldwasserMicali hblum hsize hQR
  intro adversary hA
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hA.exists_withinStageControl
  have _ := hneg (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
    (Encryption.polynomiallyBounded_twoStageWrapperSteps hB₁ hB₂)
  negligible using fun n => hconc n B adversary (hwB n)

/-- Recover asymptotic multi-bit `Encryption.WordINDCPA (blumKeyGen gen) encryptWord` from
finite-control concrete `WithinQRControl` security and polynomially bounded prime upper sizes. -/
theorem wordINDCPA_blumGoldwasserMicali_of_controlWithin {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    Encryption.WordINDCPA (blumKeyGen gen) encryptWord := by
  have hpkBound : PolynomiallyBounded (fun n => 6 * sizeBound n + 1) := by fun_prop
  refine (indcpa_blumGoldwasserMicali_of_controlWithin hblum hsize hQR
    hneg).wordINDCPA_bitwiseEncrypt_of_publicKey_length_le hpkBound (fun n keys hkeys => ?_)
    isPPTOn_encrypt
  supp_cases hkeys [blumKeyGen] with ⟨d, hd, rfl⟩
  exact length_blumPublicKey_le (hupper n d hd).1 (hupper n d hd).2

/-! ### 2. Finite-control concrete multi-bit IND-CPA for textbook Goldwasser–Micali -/

section WordConcreteTiming

private def qrWordPrepChoose : ℕ × ℕ × ℕ → ℕ × List Bool :=
  fun ⟨n, Ny⟩ => (n, encProd encNat encNat Ny)

private noncomputable def qrWordGlue (maxLen : ℕ → ℕ) :
    (ℕ × ℕ × ℕ) × Encryption.ChoiceOut (List Bool) → ProbComp (Bool × List Bool) :=
  fun ⟨⟨n, Ny⟩, choice⟩ => do
    let pk := encProd encNat encNat Ny
    let bit ← ProbComp.uniform Bool
    if validBoundedWords maxLen n pk choice.msg₀ choice.msg₁ then
      let ct ← encryptWord n pk (if bit then choice.msg₁ else choice.msg₀)
      return (bit, ct)
    else
      return (bit, [])

private def qrWordPrepGuess :
    ((ℕ × ℕ × ℕ) × Encryption.ChoiceOut (List Bool)) × (Bool × List Bool) →
      ℕ × List Bool × List Bool :=
  fun ⟨⟨⟨n, _⟩, choice⟩, ⟨_, ct⟩⟩ => (n, choice.state, ct)

private def qrWordPost (maxLen : ℕ → ℕ) :
    (((ℕ × ℕ × ℕ) × Encryption.ChoiceOut (List Bool)) × (Bool × List Bool)) × Bool → Bool :=
  fun ⟨⟨⟨⟨n, Ny⟩, choice⟩, ⟨bit, _⟩⟩, b⟩ =>
    if validBoundedWords maxLen n (encProd encNat encNat Ny) choice.msg₀ choice.msg₁ then
      b ^^ bit
    else
      false ^^ bit

end WordConcreteTiming

/-- Explicit finite-control bound for `qrWordDistinguisher maxLen adversary`: fixed reduction
overheads `(kGlue, sGlue, c, d)` independent of `adversary` and `n` lift any
`WithinStageControl encBits` word adversary to `WithinQRControl`. -/
theorem exists_withinControlProfile_qrWordDistinguisher {maxLen : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxLen encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : Encryption.WordAdversary) (B : Encryption.StageControlProfile),
        Encryption.WithinStageControl encBits n B adversary →
        WithinQRControl n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
          (qrWordDistinguisher maxLen adversary) := by
  have _ := computableInPolyTime_validBoundedWords hmax
  have _ := isPPTOn_encryptWord
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := Encryption.exists_twoStageWrapper_controlTime
    (encX := encQRInput) (encΓ := encProd encBool encBits) (encOut := encBool) (encMsg := encBits)
    (prepChoose := qrWordPrepChoose) (glue := qrWordGlue maxLen)
    (prepGuess := qrWordPrepGuess) (post := qrWordPost maxLen)
    (by realize_ppt [qrWordPrepChoose]) (by realize_ppt [qrWordGlue])
    (by realize_ppt [qrWordPrepGuess]) (by realize_ppt [qrWordPost])
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n adversary B hA =>
    (h n adversary B hA).congr fun x => ?_⟩
  simp only [qrWordDistinguisher, Encryption.keyDistinguisherOn, qrWordPrepChoose, qrWordGlue,
    qrWordPrepGuess, qrWordPost, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun choice => ?_)
  by_cases hv : validBoundedWords maxLen x.1 (encProd encNat encNat x.2)
      choice.msg₀ choice.msg₁ = true
  · simp only [hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_const]

/-- **Finite conditional concrete bounded-word IND-CPA transfer for textbook Goldwasser–Micali:**
transfers any finite-control concrete `WithinQRControl` bound `hQR` to `WithinStageControl encBits`
on `(textbookKeyGen gen, encryptWord)` over `validBoundedWords maxLen`, with factor-`2` QR loss
independent of `maxLen` plus `(10 * maxLen n + 2) / 2 ^ n`. -/
theorem indcpaWordControlWithin_textbookGoldwasserMicali (maxLen : ℕ → ℕ)
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    {gen : ℕ → ProbComp ModulusDesc} {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRControl ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval
        (Encryption.gameOn (validBoundedWords maxLen) (textbookKeyGen gen) encryptWord
          adversary false n))
      (fun adversary n => ProbComp.eval
        (Encryption.gameOn (validBoundedWords maxLen) (textbookKeyGen gen) encryptWord
          adversary true n))
      (Encryption.WithinStageControl encBits)
      fun n B => 2 * ε n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B) +
        (10 * maxLen n + 2 : ℝ≥0) / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ := exists_withinControlProfile_qrWordDistinguisher hmax
  refine ⟨kGlue, sGlue, c, d, fun n B adversary hA =>
    (advantage_textbookWordGame_le_qr maxLen (hsize n) adversary).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hQR n _ _ (htime n adversary B hA)) zero_le)
    le_rfl

/-- Scalar `(k, s, t, ε)` finite-control bounded-word IND-CPA transfer for textbook
Goldwasser–Micali over `validBoundedWords maxLen`. -/
theorem indcpaWordControlWithin_upTo_textbookGoldwasserMicali (maxLen : ℕ → ℕ)
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    {gen : ℕ → ProbComp ModulusDesc} {wordLen : ℕ → ℕ}
    {ε : ℕ → Probability.StageControlBudget → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun n b D => Probability.ControlTime.WithinControlProfileUpTo encQRInput encBool wordLen n b
        fun x => D x.1 x.2) ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval
        (Encryption.gameOn (validBoundedWords maxLen) (textbookKeyGen gen) encryptWord
          adversary false n))
      (fun adversary n => ProbComp.eval
        (Encryption.gameOn (validBoundedWords maxLen) (textbookKeyGen gen) encryptWord
          adversary true n))
      (Encryption.WithinStageControlUpTo encBits
        (fun n => Probability.ControlTime.gluePoly c d (wordLen n))
        (fun n tChoose => Encryption.stageGuessControlLen c d tChoose (wordLen n)))
      fun n B => 2 * ε n (Encryption.twoStageWrapperControlBudget kGlue sGlue c d B (wordLen n)) +
        (10 * maxLen n + 2 : ℝ≥0) / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ := exists_withinControlProfile_qrWordDistinguisher hmax
  refine ⟨kGlue, sGlue, c, d, fun n B adversary hA =>
    (advantage_textbookWordGame_le_qr maxLen (hsize n) adversary).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hQR n _ _
    (Encryption.withinControlProfileUpTo_of_twoStageWrapperControl
      (fun B' hB' => htime n adversary B' hB') hA)) zero_le) le_rfl

/-- Recover asymptotic length-bounded `Encryption.INDCPAOn (validBoundedWords maxLen)` for
`(textbookKeyGen gen, encryptWord)` from finite-control `WithinQRControl` bounds. -/
theorem indcpaOn_validBoundedWords_textbookGoldwasserMicali_of_controlWithin
    {gen : ℕ → ProbComp ModulusDesc} {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b)
    {maxLen : ℕ → ℕ} (hmax : ComputableInPolyTime maxLen encUnary encUnary) :
    Encryption.INDCPAOn (Encryption.validBoundedWords maxLen) encBits
      (textbookKeyGen gen) encryptWord := by
  obtain ⟨kGlue, sGlue, c, d, hconc⟩ :=
    indcpaWordControlWithin_textbookGoldwasserMicali maxLen hmax hsize hQR
  intro adversary hA
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hA.exists_withinStageControl
  have _ := hneg (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
    (Encryption.polynomiallyBounded_twoStageWrapperSteps hB₁ hB₂)
  have hpow : Negligible fun n => (10 * maxLen n + 2 : ℝ≥0) / 2 ^ n := by
    have _ : PolynomiallyBounded maxLen := hmax.polynomiallyBounded
    have hpoly : Negligible fun n => ((10 * maxLen n + 2 : ℕ) : ℝ≥0) * 2⁻¹ ^ n := by
      negligible
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, inv_pow] using hpoly
  negligible using fun n => hconc n B adversary (hwB n)

/-- Recover full asymptotic `Encryption.WordINDCPA (textbookKeyGen gen) encryptWord` from
finite-control `WithinQRControl` bounds and polynomially bounded prime sizes. -/
theorem wordINDCPA_textbookGoldwasserMicali_of_controlWithin
    {gen : ℕ → ProbComp ModulusDesc} {sizeBound : ℕ → ℕ}
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hbound : PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    Encryption.WordINDCPA (textbookKeyGen gen) encryptWord :=
  wordINDCPA_textbookGoldwasserMicali hbound hsize hupper
    (quadraticResiduosityHard_of_controlWithin hQR hneg)

/-! ### 3. Concrete `< 1` regimes, sharpness witnesses, and boundary refutations -/

/-- Explicit `< 1` regime for the textbook single-bit statistical tail: `12 / 2 ^ n < 1` whenever
`4 ≤ n`. -/
theorem textbookTail_lt_one {n : ℕ} (hn : 4 ≤ n) : (12 : ℝ≥0) / 2 ^ n < 1 := by
  have h12 : (12 : ℕ) < 2 ^ n := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hn)
  exact (div_lt_one (by positivity)).mpr (by exact_mod_cast h12)

/-- Explicit `< 1` regime for the Blum-modulus single-bit statistical tail: `20 / 2 ^ n < 1`
whenever `5 ≤ n`. -/
theorem blumTail_lt_one {n : ℕ} (hn : 5 ≤ n) : (20 : ℝ≥0) / 2 ^ n < 1 := by
  have h20 : (20 : ℕ) < 2 ^ n := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hn)
  exact (div_lt_one (by positivity)).mpr (by exact_mod_cast h20)

/-- Explicit `< 1` regime for the textbook bounded-word statistical tail:
`(10 * L + 2) / 2 ^ n < 1` whenever `10 * L + 2 < 2 ^ n`. -/
theorem textbookWordTail_lt_one {n L : ℕ} (hL : 10 * L + 2 < 2 ^ n) :
    (10 * L + 2 : ℝ≥0) / 2 ^ n < 1 :=
  (div_lt_one (by positivity)).mpr (by exact_mod_cast hL)

/-- Uniform strict-PPT adversary storing prime factors `(d.p, d.q)` for a fixed modulus
`d : ModulusDesc` and decrypting challenge ciphertexts via `decrypt`. -/
@[expose] def fixedBlumModulusAdv (d : ModulusDesc) : Encryption.Adversary where
  choose := fun _ _ =>
    pure { msg₀ := false, msg₁ := true, state := encProd encNat encNat (d.p, d.q) }
  guess := fun _ sk ct => pure (decrypt sk ct)

/-- `fixedBlumModulusAdv d` is uniform strict PPT. -/
theorem isPPT_fixedBlumModulusAdv (d : ModulusDesc) : (fixedBlumModulusAdv d).IsPPT where
  choose := (ComputableInPolyTime.const _).isPPT
  guess := by
    have _ := computableInPolyTime_decrypt
    realize_ppt [fixedBlumModulusAdv]

private theorem eval_encrypt_blumPublicKey_bind {d : ModulusDesc} (hblum : IsBlumModulus d.p d.q)
    (bit : Bool) (n : ℕ) {α : Type} (g : Bool → PMF α) :
    (ProbComp.eval (encrypt n (blumPublicKey (d.p * d.q)) bit)).bind
      (fun ct => g (decrypt (encProd encNat encNat (d.p, d.q)) ct)) = g bit := by
  let k := KeyDesc.ofBlum d hblum
  have hpk : blumPublicKey (d.p * d.q) = encProd encNat encNat (k.modulus, k.z) := by
    rw [blumPublicKey]; rfl
  refine (Probability.PMF.bind_congr_on_support
    (ProbComp.eval (encrypt n (blumPublicKey (d.p * d.q)) bit)) _ (fun _ => g bit)
    fun ct hct => ?_).trans (PMF.bind_const _ _)
  have hdec : decrypt (encProd encNat encNat (d.p, d.q)) ct = bit := by
    rw [hpk] at hct
    exact k.decrypt_encrypt bit hct
  rw [hdec]

/-- Exact distribution of `Encryption.game (blumKeyGen fun _ => pure d) encrypt` against
`fixedBlumModulusAdv d`: outputs `bit` deterministically whenever `IsBlumModulus d.p d.q`. -/
private theorem eval_game_fixedBlumModulusAdv {d : ModulusDesc} (hblum : IsBlumModulus d.p d.q)
    (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.game (blumKeyGen fun _ => pure d) encrypt
      (fixedBlumModulusAdv d) bit n) = PMF.pure bit := by
  cases bit <;>
    simp only [Encryption.game, Encryption.gameOn, blumKeyGen, fixedBlumModulusAdv, pmf_norm,
      Bool.false_eq_true, ↓reduceIte, eval_encrypt_blumPublicKey_bind hblum]

/-- **Exact `= 1` fixed-modulus break for `blumKeyGen`:** `fixedBlumModulusAdv d` achieves
advantage `1` at every security parameter `n` whenever `IsBlumModulus d.p d.q`. -/
theorem advantage_fixedBlumModulusAdv_eq_one {d : ModulusDesc} (hblum : IsBlumModulus d.p d.q)
    (n : ℕ) :
    Encryption.advantage (Encryption.game (blumKeyGen fun _ => pure d) encrypt
      (fixedBlumModulusAdv d)) n = 1 := by
  rw [Encryption.advantage, eval_game_fixedBlumModulusAdv hblum false n,
    eval_game_fixedBlumModulusAdv hblum true n]
  exact NNReal.coe_injective (by simp [Game.succProbability])

/-- `fixedBlumModulusAdv d` refutes asymptotic `Encryption.INDCPA (blumKeyGen fun _ => pure d)
encrypt` for any fixed Blum modulus `d`. -/
theorem not_indcpa_blumGoldwasserMicali_fixedModulus {d : ModulusDesc}
    (hblum : IsBlumModulus d.p d.q) :
    ¬ Encryption.INDCPA (blumKeyGen fun _ => pure d) encrypt :=
  fun hind => not_negligible_const one_ne_zero
    (by simpa only [advantage_fixedBlumModulusAdv_eq_one hblum] using
      hind (fixedBlumModulusAdv d) (isPPT_fixedBlumModulusAdv d))

/-- Concrete finite-control refutation: no `Game.IndistinguishableWithin` bound `< 1` over
`WithinStageControl encBool` can hold for `blumKeyGen (fun _ => pure d)` when
`IsBlumModulus d.p d.q`. -/
theorem not_indcpaControlWithin_fixedBlumModulus {d : ModulusDesc}
    (hblum : IsBlumModulus d.p d.q) {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hε : ∀ n B, ε n B < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (Encryption.game (blumKeyGen fun _ => pure d) encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (Encryption.game (blumKeyGen fun _ => pure d) encrypt adversary true n))
      (Encryption.WithinStageControl encBool) ε := by
  intro hind
  obtain ⟨B, _, _, hwB⟩ := (isPPT_fixedBlumModulusAdv d).exists_withinStageControl
  have hadv := advantage_fixedBlumModulusAdv_eq_one hblum 0
  rw [Encryption.advantage] at hadv
  have hle := hind 0 B (fixedBlumModulusAdv d) (hwB 0)
  dsimp only at hle
  rw [hadv] at hle
  exact not_le_of_gt (hε 0 B) hle

/-- Uniform strict-PPT `< 1` sharpness adversary: flips one fair coin and runs `decrypt` under
the fixed secret primes `(d.p, d.q)` iff the coin is `true` (`advantage = 1 / 2`). -/
@[expose] noncomputable def halfLeakBlumAdversary (d : ModulusDesc) : Encryption.Adversary where
  choose := (fixedBlumModulusAdv d).choose
  guess := fun _ sk ct => do
    let coin ← ProbComp.uniform Bool
    return if coin then decrypt sk ct else false

/-- `halfLeakBlumAdversary d` is uniform strict PPT. -/
theorem isPPT_halfLeakBlumAdversary (d : ModulusDesc) : (halfLeakBlumAdversary d).IsPPT where
  choose := (isPPT_fixedBlumModulusAdv d).choose
  guess := by
    have _ := computableInPolyTime_decrypt
    realize_ppt [halfLeakBlumAdversary, fixedBlumModulusAdv]

private theorem eval_game_halfLeakBlumAdversary {d : ModulusDesc} (hblum : IsBlumModulus d.p d.q)
    (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.game (blumKeyGen fun _ => pure d) encrypt
      (halfLeakBlumAdversary d) bit n) =
      if bit then PMF.uniformOfFintype Bool else PMF.pure false := by
  cases bit
  · simp only [Encryption.game, Encryption.gameOn, halfLeakBlumAdversary, fixedBlumModulusAdv,
      blumKeyGen, pmf_norm, Bool.false_eq_true, ↓reduceIte]
    rw [eval_encrypt_blumPublicKey_bind hblum false n
      (fun b => (ProbComp.eval (ProbComp.uniform Bool)).bind fun coin =>
        PMF.pure (if coin then b else false))]
    simp only [ite_self, PMF.bind_const]
  · simp only [Encryption.game, Encryption.gameOn, halfLeakBlumAdversary, fixedBlumModulusAdv,
      blumKeyGen, pmf_norm, ↓reduceIte]
    rw [eval_encrypt_blumPublicKey_bind hblum true n
      (fun b => (ProbComp.eval (ProbComp.uniform Bool)).bind fun coin =>
        PMF.pure (if coin then b else false))]
    have hfun : (fun coin : Bool => PMF.pure (if coin then true else false)) = PMF.pure := by
      funext coin
      cases coin <;> rfl
    rw [hfun, PMF.bind_pure, ProbComp.eval_uniform]

/-- **Concrete `< 1` sharpness (`advantage = 1 / 2`):** `halfLeakBlumAdversary d` achieves exact
IND-CPA advantage `2⁻¹` (`< 1`) against `blumKeyGen (fun _ => pure d)` at every `n`. -/
theorem advantage_halfLeakBlumAdversary_eq_half {d : ModulusDesc} (hblum : IsBlumModulus d.p d.q)
    (n : ℕ) :
    Encryption.advantage (Encryption.game (blumKeyGen fun _ => pure d) encrypt
      (halfLeakBlumAdversary d)) n = 2⁻¹ := by
  have hsp : Game.succProbability (PMF.uniformOfFintype Bool) = 2⁻¹ := by
    apply NNReal.eq
    rw [Game.coe_succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool]
    norm_num
  rw [Encryption.advantage, eval_game_halfLeakBlumAdversary hblum false n,
    eval_game_halfLeakBlumAdversary hblum true n]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Game.advantage_pure_false_left, hsp]

/-- Concrete `< 1` sharpness refutation: no `WithinStageControl encBool` bound `< 1 / 2` holds
for `blumKeyGen (fun _ => pure d)`. -/
theorem not_indcpaControlWithin_fixedBlumModulus_half {d : ModulusDesc}
    (hblum : IsBlumModulus d.p d.q) {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hε : ∀ n B, ε n B < 2⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (Encryption.game (blumKeyGen fun _ => pure d) encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (Encryption.game (blumKeyGen fun _ => pure d) encrypt adversary true n))
      (Encryption.WithinStageControl encBool) ε := by
  intro hind
  obtain ⟨B, _, _, hwB⟩ := (isPPT_halfLeakBlumAdversary d).exists_withinStageControl
  have hadv := advantage_halfLeakBlumAdversary_eq_half hblum 0
  rw [Encryption.advantage] at hadv
  have hle := hind 0 B (halfLeakBlumAdversary d) (hwB 0)
  dsimp only at hle
  rw [hadv] at hle
  exact not_le_of_gt (hε 0 B) hle

private theorem eval_game_fixedTextbookModulusAdv_eq (d : ModulusDesc) (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.game (textbookKeyGen fun _ => pure d) encrypt
      (fixedBlumModulusAdv d) bit n) =
      ProbComp.eval (do
        let keys ← textbookKeyGen (fun _ => pure d) n
        let ct ← encrypt n keys.1 bit
        return decrypt keys.2 ct) := by
  simp only [Encryption.game, Encryption.gameOn, fixedBlumModulusAdv, pmf_norm, ↓reduceIte]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  obtain ⟨d', hd', _, _, rfl⟩ := exists_of_mem_support_textbookKeyGen hkeys
  simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd'
  subst hd'
  cases bit <;> rfl

/-- **Fixed-modulus break for `textbookKeyGen` even with fresh `QNR_N^{+1}` sampling:**
`fixedBlumModulusAdv d` achieves IND-CPA advantage at least `1 - 2 / 2 ^ n` against
`textbookKeyGen (fun _ => pure d)` for any `d : ModulusDesc`. -/
theorem advantage_fixedTextbookModulusAdv_ge (d : ModulusDesc) (n : ℕ) :
    (1 : ℝ≥0) - 2 / 2 ^ n ≤
      Encryption.advantage (Encryption.game (textbookKeyGen fun _ => pure d) encrypt
        (fixedBlumModulusAdv d)) n := by
  have hclose (bit : Bool) :
      CloseTo (ProbComp.eval (Encryption.game (textbookKeyGen fun _ => pure d) encrypt
        (fixedBlumModulusAdv d) bit n)) (PMF.pure bit) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [eval_game_fixedTextbookModulusAdv_eq]
    exact closeTo_decrypt_encrypt_textbookKeyGen (fun _ => pure d) n bit
  have hpf : (Game.succProbability (PMF.pure false) : ℝ) = 0 := by
    rw [Game.coe_succProbability]; simp
  have hpt : (Game.succProbability (PMF.pure true) : ℝ) = 1 := by
    rw [Game.coe_succProbability]; simp
  have h0 : (Game.succProbability (ProbComp.eval (Encryption.game
      (textbookKeyGen fun _ => pure d) encrypt (fixedBlumModulusAdv d) false n)) : ℝ) ≤
      1 / (2 ^ n : ℝ) := by
    have h := Game.closeTo_iff_advantage_le.mp (hclose false)
    rw [← NNReal.coe_le_coe, Game.coe_advantage] at h
    rw [hpf, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at h
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_pow] using h
  have h1 : (1 : ℝ) - 1 / (2 ^ n : ℝ) ≤ (Game.succProbability (ProbComp.eval (Encryption.game
      (textbookKeyGen fun _ => pure d) encrypt (fixedBlumModulusAdv d) true n)) : ℝ) := by
    have h := Game.closeTo_iff_advantage_le.mp (hclose true)
    rw [← NNReal.coe_le_coe, Game.coe_advantage, hpt, abs_sub_le_iff] at h
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_pow] at h
    linarith
  rw [Encryption.advantage, tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add]
  simp only [NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_pow]
  have hring : (1 : ℝ) - 2 / (2 ^ n : ℝ) = (1 : ℝ) - 1 / (2 ^ n : ℝ) - 1 / (2 ^ n : ℝ) := by
    ring
  have hdiff : (1 : ℝ) - 2 / (2 ^ n : ℝ) ≤
      (Game.succProbability (ProbComp.eval (Encryption.game
        (textbookKeyGen fun _ => pure d) encrypt (fixedBlumModulusAdv d) true n)) : ℝ) -
      (Game.succProbability (ProbComp.eval (Encryption.game
        (textbookKeyGen fun _ => pure d) encrypt (fixedBlumModulusAdv d) false n)) : ℝ) := by
    linarith [h0, h1, hring]
  have habs : (1 : ℝ) - 2 / (2 ^ n : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (Encryption.game (textbookKeyGen fun _ => pure d) encrypt
          (fixedBlumModulusAdv d) false n))
        (ProbComp.eval (Encryption.game (textbookKeyGen fun _ => pure d) encrypt
          (fixedBlumModulusAdv d) true n)) : ℝ) := by
    rw [Game.coe_advantage]
    calc (1 : ℝ) - 2 / (2 ^ n : ℝ)
        ≤ _ := hdiff
      _ ≤ |(Game.succProbability (ProbComp.eval (Encryption.game
            (textbookKeyGen fun _ => pure d) encrypt (fixedBlumModulusAdv d) true n)) : ℝ) -
          (Game.succProbability (ProbComp.eval (Encryption.game
            (textbookKeyGen fun _ => pure d) encrypt (fixedBlumModulusAdv d) false n)) : ℝ)| :=
          le_abs_self _
      _ = _ := abs_sub_comm _ _
  linarith

/-- Randomizing `z` alone cannot save a fixed modulus: `textbookKeyGen (fun _ => pure d)` fails
asymptotic `Encryption.INDCPA` for every `d : ModulusDesc`. -/
theorem not_indcpa_textbookGoldwasserMicali_fixedModulus (d : ModulusDesc) :
    ¬ Encryption.INDCPA (textbookKeyGen fun _ => pure d) encrypt := by
  intro hind
  have hneg := hind (fixedBlumModulusAdv d) (isPPT_fixedBlumModulusAdv d)
  have hge : ∀ n ≥ 2, (2⁻¹ : ℝ≥0) ≤ Encryption.advantage
      (Encryption.game (textbookKeyGen fun _ => pure d) encrypt (fixedBlumModulusAdv d)) n :=
    fun n hn => by
      have h2 : (4 : ℕ) ≤ 2 ^ n := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hn)
      have hdiv : (2 : ℝ) / (2 ^ n : ℝ) ≤ 2⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        calc (2 : ℝ) = 2⁻¹ * 4 := by norm_num
          _ ≤ 2⁻¹ * (2 ^ n : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity)
      refine NNReal.coe_le_coe.mp ?_
      have hsub : (2⁻¹ : ℝ) ≤ (1 : ℝ) - 2 / (2 ^ n : ℝ) := by linarith
      have hadd := NNReal.coe_le_coe.mpr
        (tsub_le_iff_right.mp (advantage_fixedTextbookModulusAdv_ge d n))
      simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_pow]
        at hadd
      simp only [NNReal.coe_inv, NNReal.coe_ofNat]
      linarith
  have hneg' : Negligible fun n => if 2 ≤ n then
      Encryption.advantage (Encryption.game (textbookKeyGen fun _ => pure d) encrypt
        (fixedBlumModulusAdv d)) n else 2⁻¹ :=
    hneg.congr' (Filter.eventually_atTop.mpr ⟨2, fun _ hn => by simp [hn]⟩)
  exact not_negligible_const (c := 2⁻¹) (by norm_num)
    (negligible_of_le hneg' fun n => by
      split_ifs with hn
      · exact hge n hn
      · exact le_rfl)

private theorem mod_four_eq_one_or_three_of_two_lt_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  omega

private theorem isSquare_neg_one_zmod_prime_iff {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    IsSquare (-1 : (ZMod p)ˣ) ↔ p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcases := mod_four_eq_one_or_three_of_two_lt_prime hp hp2
  have hsq : IsSquare (-1 : (ZMod p)ˣ) ↔ IsSquare (-1 : ZMod p) := by
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, by rw [← Units.val_mul, ← hu, Units.val_neg, Units.val_one]⟩
    · rintro ⟨x, hx⟩
      have hx0 : x ≠ 0 := by
        rintro rfl
        have : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
        exact this (by rw [hx, mul_zero])
      exact ⟨Units.mk0 x hx0, Units.ext hx⟩
  rw [hsq, ZMod.exists_sq_eq_neg_one_iff]
  rcases hcases with h1 | h3 <;> omega

private theorem legendreSym_neg_one_eq_of_mod_four {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    (p % 4 = 1 → legendreSym p ((-1 : (ZMod p)ˣ).val.val : ℤ) = 1) ∧
      (p % 4 = 3 → legendreSym p ((-1 : (ZMod p)ˣ).val.val : ℤ) = -1) := by
  have hp : p.Prime := Fact.out
  have hne0 : (((-1 : (ZMod p)ˣ).val.val : ℤ) : ZMod p) ≠ 0 := by
    simp
  have hsq_iff : IsSquare (-1 : (ZMod p)ˣ) ↔
      legendreSym p ((-1 : (ZMod p)ˣ).val.val : ℤ) = 1 := by
    rw [legendreSym.eq_one_iff p hne0]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Units.val_neg, Units.val_one]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, by rw [← Units.val_mul, ← hu, Units.val_neg, Units.val_one]⟩
    · rintro ⟨x, hx⟩
      have hx0 : x ≠ 0 := by
        rintro rfl
        have : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
        exact this (by rw [hx, mul_zero])
      exact ⟨Units.mk0 x hx0, Units.ext hx⟩
  constructor
  · intro h1
    exact hsq_iff.mp ((isSquare_neg_one_zmod_prime_iff hp hp2).mpr h1)
  · intro h3
    have hnsq : ¬ IsSquare (-1 : (ZMod p)ˣ) := by
      rw [isSquare_neg_one_zmod_prime_iff hp hp2]
      omega
    refine (legendreSym.eq_neg_one_iff' p).mpr fun h => hnsq ?_
    exact hsq_iff.mpr ((legendreSym.eq_one_iff p hne0).mpr (by simpa using h))

/-- When `d.p ≡ 1 (mod 4)` and `d.q ≡ 1 (mod 4)`, `-1` is a quadratic residue modulo `d.p * d.q`,
so `alwaysTrueMsg` causes `blumPublicKey (d.p * d.q)` decryption to fail with probability `1`. -/
theorem succProbability_fixedBlumDecryptErrorGame_of_mod_four_one_one (d : ModulusDesc)
    (hp : d.p % 4 = 1) (hq : d.q % 4 = 1) (n : ℕ) :
    Game.succProbability (fixedKeyDecryptErrorGame d (d.p * d.q - 1) alwaysTrueMsg n) = 1 := by
  have : Fact d.p.Prime := ⟨d.prime_p⟩
  have : Fact d.q.Prime := ⟨d.prime_q⟩
  have hcop : Nat.Coprime d.p d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  have hz : (d.p * d.q - 1).Coprime (d.p * d.q) := by
    rw [← d.val_neg_one]
    exact ZMod.val_coe_unit_coprime _
  have hsq : IsSquare (ZMod.unitOfCoprime (d.p * d.q - 1) hz) := by
    have hu : ZMod.unitOfCoprime (d.p * d.q - 1) hz = (-1 : (ZMod (d.p * d.q))ˣ) := by
      apply Units.ext
      rw [ZMod.coe_unitOfCoprime, ← d.val_neg_one, ZMod.natCast_zmod_val]
    have hfst : (ZMod.unitsChineseRemainder hcop (-1)).1 = (-1 : (ZMod d.p)ˣ) :=
      Units.ext (by
        have h : ((ZMod.unitsChineseRemainder hcop (-1)).1 : ZMod d.p) =
            (ZMod.chineseRemainder hcop (-1 : ZMod (d.p * d.q))).1 := rfl
        rw [h, map_neg, map_one]; rfl)
    have hsnd : (ZMod.unitsChineseRemainder hcop (-1)).2 = (-1 : (ZMod d.q)ˣ) :=
      Units.ext (by
        have h : ((ZMod.unitsChineseRemainder hcop (-1)).2 : ZMod d.q) =
            (ZMod.chineseRemainder hcop (-1 : ZMod (d.p * d.q))).2 := rfl
        rw [h, map_neg, map_one]; rfl)
    rw [hu, ZMod.isSquare_iff_unitsChineseRemainder hcop, hfst, hsnd]
    exact ⟨(isSquare_neg_one_zmod_prime_iff d.prime_p d.two_lt_p).mpr hp,
      (isSquare_neg_one_zmod_prime_iff d.prime_q d.two_lt_q).mpr hq⟩
  exact succProbability_fixedKeyDecryptErrorGame_of_isSquare d hz hsq n

private theorem neg_one_mem_jacobiNegSet_of_mod_four_ne (d : ModulusDesc)
    [Fact d.p.Prime] [Fact d.q.Prime] (hne : d.p % 4 ≠ d.q % 4) :
    (-1 : (ZMod (d.p * d.q))ˣ) ∈ jacobiNegSet d.p d.q := by
  have hp := mod_four_eq_one_or_three_of_two_lt_prime d.prime_p d.two_lt_p
  have hq := mod_four_eq_one_or_three_of_two_lt_prime d.prime_q d.two_lt_q
  have hlegp := legendreSym_neg_one_eq_of_mod_four d.two_lt_p
  have hlegq := legendreSym_neg_one_eq_of_mod_four d.two_lt_q
  have hj : jacobiSymbol d.p d.q (-1) = -1 := by
    rw [jacobiSymbol]
    have hfst : legendreSym d.p (((-1 : (ZMod (d.p * d.q))ˣ).val.val : ℤ)) =
        legendreSym d.p (((-1 : (ZMod d.p)ˣ).val.val : ℤ)) := by
      have hm : ((-1 : (ZMod (d.p * d.q))ˣ).val.val : ℤ) ≡
          ((-1 : (ZMod d.p)ˣ).val.val : ℤ) [ZMOD d.p] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simp
      rw [legendreSym.mod d.p, hm, ← legendreSym.mod d.p]
    have hsnd : legendreSym d.q (((-1 : (ZMod (d.p * d.q))ˣ).val.val : ℤ)) =
        legendreSym d.q (((-1 : (ZMod d.q)ˣ).val.val : ℤ)) := by
      have hm : ((-1 : (ZMod (d.p * d.q))ˣ).val.val : ℤ) ≡
          ((-1 : (ZMod d.q)ˣ).val.val : ℤ) [ZMOD d.q] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simp
      rw [legendreSym.mod d.q, hm, ← legendreSym.mod d.q]
    rw [hfst, hsnd]
    rcases hp with hp1 | hp3 <;> rcases hq with hq1 | hq3
    · exact absurd (hp1.trans hq1.symm) hne
    · rw [hlegp.1 hp1, hlegq.2 hq3]; norm_num
    · rw [hlegp.2 hp3, hlegq.1 hq1]; norm_num
    · exact absurd (hp3.trans hq3.symm) hne
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩

/-- When `d.p % 4 ≠ d.q % 4`, `jacobiAttackAdversary` breaks `(blumKeyGen fun _ => pure d, encrypt)`
with exact advantage `1` at every security parameter `n`. -/
theorem advantage_blumGame_jacobiAttackAdversary_eq_one (d : ModulusDesc)
    (hne : d.p % 4 ≠ d.q % 4) (n : ℕ) :
    Encryption.advantage (Encryption.game (blumKeyGen fun _ => pure d) encrypt
      jacobiAttackAdversary) n = 1 := by
  have : Fact d.p.Prime := ⟨d.prime_p⟩
  have : Fact d.q.Prime := ⟨d.prime_q⟩
  have hrel (bit : Bool) :
      ProbComp.eval (Encryption.game (blumKeyGen fun _ => pure d) encrypt
        jacobiAttackAdversary bit n) =
      Encryption.publicKeyGame
        (PMF.pure (encProd encNat encNat (d.p * d.q, (-1 : (ZMod (d.p * d.q))ˣ).val.val)))
        encrypt jacobiAttackAdversary bit n := by
    rw [Encryption.eval_game_eq_publicKeyGame]
    simp [blumKeyGen, blumPublicKey_eq d]
  rw [Encryption.advantage, hrel false, hrel true]
  exact advantage_jacobiAttackAdversary_eq_one d
    (-1 : (ZMod (d.p * d.q))ˣ) (neg_one_mem_jacobiNegSet_of_mod_four_ne d hne) n

/-- **Necessity of `IsBlumModulus` for `blumKeyGen`:** whenever `d.p % 4 ≠ d.q % 4`,
`(blumKeyGen fun _ => pure d, encrypt)` fails `Encryption.INDCPA`. -/
theorem not_indcpa_blumGoldwasserMicali_of_mod_four_ne (d : ModulusDesc)
    (hne : d.p % 4 ≠ d.q % 4) :
    ¬ Encryption.INDCPA (blumKeyGen fun _ => pure d) encrypt :=
  fun hind => not_negligible_const one_ne_zero
    (by simpa only [advantage_blumGame_jacobiAttackAdversary_eq_one d hne] using
      hind jacobiAttackAdversary jacobiAttackAdversary_isPPT)

end Cslib.Crypto.GoldwasserMicali
