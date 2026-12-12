/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise.Nonuniform
public import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity.Nonuniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Nonuniform IND-CPA security of Goldwasser–Micali encryption

Nonuniform counterpart of the Goldwasser–Micali security reductions in
`CslibFrontier.Crypto.Computational.GoldwasserMicali` and
`CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen`: lifts both the Blum-modulus
(`blumKeyGen`) and textbook (`textbookKeyGen`) single-bit, length-bounded bitwise, and full
multi-bit IND-CPA reductions to polynomial-advice adversaries under
`NonuniformQuadraticResiduosityHard`.

Because length bounds can be supplied in unary inside the advice word, the length-bounded bitwise
security results accept any `PolynomiallyBounded` length cap `maxLen` (computable or not), while
textbook key generation retains its factor-`2` QR reduction loss independent of `maxLen`.

## Main results

Under `Cslib.Crypto.GoldwasserMicali.NonuniformQuadraticResiduosityHard`:

* `nonuniformINDCPA_blum`, `nonuniformINDCPAOn_validBoundedWords_blum`,
  `nonuniformWordINDCPA_blum`: single-bit, bounded-word, and full word nonuniform IND-CPA for
  Blum-modulus Goldwasser–Micali.
* `nonuniformINDCPA_textbook`, `nonuniformINDCPAOn_validBoundedWords_textbook`,
  `nonuniformWordINDCPA_textbook`: single-bit, bounded-word, and full word nonuniform IND-CPA for
  textbook Goldwasser–Micali.
-/

public section

namespace Cslib.Crypto.GoldwasserMicali

open Probability Turing.MultiTapeTM Encryption
open scoped NNReal

namespace NonuniformQuadraticResiduosityHard

/-! ### Blum-modulus Goldwasser–Micali nonuniform IND-CPA -/

/-- Single-bit nonuniform IND-CPA security of Blum-modulus Goldwasser–Micali encryption
(`blumKeyGen gen`, `encrypt`) from `NonuniformQuadraticResiduosityHard` when `gen` draws Blum
moduli with `n`-bit primes. -/
theorem nonuniformINDCPA_blum
    {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Cslib.Crypto.NonuniformQuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.NonuniformINDCPA (blumKeyGen gen) encrypt := by
  intro advice hadvice adversary hA
  let D : (ℕ × List Bool) × (ℕ × ℕ) → ProbComp Bool := fun ⟨⟨n, a⟩, Ny⟩ =>
    blumQRDistinguisher (adversary.withAdvice fun _ => a) n Ny
  have hD : IsPPTOn (encProd (encProd encUnary encBits) (encProd encNat encNat)) encBool D := by
    have hc := hA.choose
    have _ := hA.guess
    have _ := computableInPolyTime_blumPublicKey
    have _ := computableInPolyTime_mulCiphertexts
    unfold encAdvisedInput encAdvisedInputWith at hc
    dsimp only [D]
    realize_ppt [blumQRDistinguisher, AdvisedAdversaryOf.withAdvice]
  have hneg := hQR.negligible_advised hadvice hD
  negligible using fun n =>
    advantage_blumGame_le_qr (hblum n) (hsize n) (adversary.withAdvice advice)

/-- Length-bounded bitwise `NonuniformINDCPAOn` for `(blumKeyGen gen, encryptWord)` for any
`PolynomiallyBounded` length cap `maxLen` (computable or not), from
`NonuniformQuadraticResiduosityHard` on Blum moduli without any prime-size upper bound. -/
theorem nonuniformINDCPAOn_validBoundedWords_blum
    {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Cslib.Crypto.NonuniformQuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    {maxLen : ℕ → ℕ} (hmax : PolynomiallyBounded maxLen) :
    Encryption.NonuniformINDCPAOn (Encryption.validBoundedWords maxLen) encBits
      (blumKeyGen gen) encryptWord :=
  (nonuniformINDCPA_blum hblum hsize hQR).nonuniformINDCPAOn_validBoundedWords_bitwiseEncrypt
    isPPTOn_encrypt hmax

/-- Multi-bit `NonuniformWordINDCPA` for Blum-modulus bitwise Goldwasser–Micali encryption
(`blumKeyGen gen`, `encryptWord`) from `NonuniformQuadraticResiduosityHard` when generated primes
have bit-length between `n` and a `PolynomiallyBounded` cap `sizeBound n`. -/
theorem nonuniformWordINDCPA_blum
    {gen : ℕ → ProbComp ModulusDesc} {sizeBound : ℕ → ℕ}
    (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : Cslib.Crypto.NonuniformQuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.NonuniformWordINDCPA (blumKeyGen gen) encryptWord := by
  have hpkBound : PolynomiallyBounded (fun n => 6 * sizeBound n + 1) := by fun_prop
  refine (nonuniformINDCPA_blum hblum hsize
    hQR).nonuniformWordINDCPA_bitwiseEncrypt_of_publicKey_length_le hpkBound
    (fun n keys hkeys => ?_) isPPTOn_encrypt
  supp_cases hkeys [blumKeyGen] with ⟨d, hd, rfl⟩
  exact length_blumPublicKey_le (hupper n d hd).1 (hupper n d hd).2

/-! ### Textbook Goldwasser–Micali nonuniform IND-CPA -/

/-- Single-bit nonuniform IND-CPA security of textbook Goldwasser–Micali encryption
(`textbookKeyGen gen`, `encrypt`) from `NonuniformQuadraticResiduosityHard` when `gen` draws
distinct odd `n`-bit primes (no Blum restriction). -/
theorem nonuniformINDCPA_textbook
    {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Cslib.Crypto.NonuniformQuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.NonuniformINDCPA (textbookKeyGen gen) encrypt := by
  intro advice hadvice adversary hA
  let D : (ℕ × List Bool) × (ℕ × ℕ) → ProbComp Bool := fun ⟨⟨n, a⟩, Ny⟩ =>
    qrDistinguisher (adversary.withAdvice fun _ => a) n Ny
  have hD : IsPPTOn (encProd (encProd encUnary encBits) (encProd encNat encNat)) encBool D := by
    have hc := hA.choose
    have _ := hA.guess
    unfold encAdvisedInput encAdvisedInputWith at hc
    dsimp only [D]
    realize_ppt [qrDistinguisher, Encryption.keyDistinguisher, Encryption.keyDistinguisherOn,
      AdvisedAdversaryOf.withAdvice]
  have hneg := hQR.negligible_advised hadvice hD
  negligible using fun n =>
    advantage_textbookGame_le_qr (hsize n) (adversary.withAdvice advice)

/-- Length-bounded bitwise `NonuniformINDCPAOn` for `(textbookKeyGen gen, encryptWord)` for any
`PolynomiallyBounded` length cap `maxLen` (computable or not), from
`NonuniformQuadraticResiduosityHard` with factor-`2` QR reduction loss and no Blum restriction or
prime-size upper bound. -/
theorem nonuniformINDCPAOn_validBoundedWords_textbook
    {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Cslib.Crypto.NonuniformQuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    {maxLen : ℕ → ℕ} (hmax : PolynomiallyBounded maxLen) :
    Encryption.NonuniformINDCPAOn (Encryption.validBoundedWords maxLen) encBits
      (textbookKeyGen gen) encryptWord := by
  intro advice hadvice adversary hA
  let packed (n : ℕ) : List Bool := encProd encUnary encBits (maxLen n, advice n)
  have hpacked : PolynomiallyBounded (fun n => (packed n).length) := by
    refine (((PolynomiallyBounded.const 2).mul hmax).add (.const 1)).add hadvice
      |>.mono_of_le fun n => ?_
    dsimp only [packed]
    enc_len
  let D : (ℕ × List Bool) × (ℕ × ℕ) → ProbComp Bool := fun ⟨⟨n, rawAdv⟩, Ny⟩ =>
    qrWordDistinguisher (fun _ => (undelimit rawAdv).length)
      (adversary.withAdvice fun _ => dropDelimited rawAdv) n Ny
  have hD : IsPPTOn (encProd (encProd encUnary encBits) (encProd encNat encNat)) encBool D := by
    have hc := hA.choose
    have _ := hA.guess
    have _ := isPPTOn_encryptWord
    unfold encAdvisedInput encAdvisedInputWith at hc
    dsimp only [D]
    realize_ppt [qrWordDistinguisher, Encryption.keyDistinguisherOn, validBoundedWords,
      AdvisedAdversaryOf.withAdvice]
  have hDeq (n : ℕ) (Ny : ℕ × ℕ) :
      D ((n, packed n), Ny) = qrWordDistinguisher maxLen (adversary.withAdvice advice) n Ny := by
    simp only [D, packed, qrWordDistinguisher, Encryption.keyDistinguisherOn, validBoundedWords,
      AdvisedAdversaryOf.withAdvice, undelimit_encProd, dropDelimited_encProd, encUnary_apply,
      List.length_replicate, encBits_apply]
    rfl
  have hneg : Negligible (fun n => Game.advantage
      (qrRealGame (fun k => ProbComp.eval (gen k))
        (qrWordDistinguisher maxLen (adversary.withAdvice advice)) n)
      (qrIdealGame (fun k => ProbComp.eval (gen k))
        (qrWordDistinguisher maxLen (adversary.withAdvice advice)) n)) := by
    have hraw := hQR.negligible_advised hpacked hD
    exact hraw.congr fun n => by
      have hfun : (fun k Ny => D ((k, packed k), Ny)) =
          qrWordDistinguisher maxLen (adversary.withAdvice advice) := funext₂ hDeq
      rw [hfun]
  have htail : Negligible (fun n => (10 * maxLen n + 2 : ℝ≥0) / 2 ^ n) := by
    have hnum : PolynomiallyBounded (fun n => 10 * maxLen n + 2) := by fun_prop
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hnum.negligible_div_two_pow
  negligible using fun n =>
    advantage_textbookWordGame_le_qr maxLen (hsize n) (adversary.withAdvice advice)

/-- Multi-bit `NonuniformWordINDCPA` for textbook bitwise Goldwasser–Micali encryption
(`textbookKeyGen gen`, `encryptWord`) from `NonuniformQuadraticResiduosityHard` when generated
distinct odd primes have bit-length between `n` and a `PolynomiallyBounded` cap `sizeBound n`. -/
theorem nonuniformWordINDCPA_textbook
    {gen : ℕ → ProbComp ModulusDesc} {sizeBound : ℕ → ℕ}
    (hbound : PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : Cslib.Crypto.NonuniformQuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.NonuniformWordINDCPA (textbookKeyGen gen) encryptWord := by
  have hpkBound : PolynomiallyBounded (fun n => 6 * sizeBound n + 1) := by fun_prop
  exact Encryption.nonuniformWordINDCPA_of_nonuniformINDCPAOn_validBoundedWords hpkBound
    (fun n keys hkeys => by
      obtain ⟨d, hd, z_p, z_q, rfl⟩ := exists_of_mem_support_textbookKeyGen hkeys
      exact length_textbookPublicKey_le d.prime_p.pos d.prime_q.pos
        (hupper n d hd).1 (hupper n d hd).2 z_p z_q)
    fun _ hmax =>
      nonuniformINDCPAOn_validBoundedWords_textbook hsize hQR
        (PolyBounded.polynomiallyBounded (by simpa [encUnary_apply] using hmax.polyBounded_length :
          PolyBounded (fun n : ℕ => n) _))

end NonuniformQuadraticResiduosityHard

end Cslib.Crypto.GoldwasserMicali
