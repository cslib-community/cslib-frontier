/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Jacobi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete security for textbook Goldwasser–Micali key generation

Resource-indexed concrete counterparts of
`CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen`, using
`Cslib.Crypto.Game.SuccWithin` and `Cslib.Crypto.Game.IndistinguishableWithin` over arbitrary
caller-supplied resource predicates:

* concrete rejection-sampling and statistical decryption-error bounds (`qnrSampleFailGame`,
  `textbookDecryptErrorGame`, `textbookWordDecryptErrorGame`) with `(1 / 2) ^ (n + 1)` and
  `(1 / 2) ^ n` failure guarantees for any plaintext-choosing program `chooseMsg`/`chooseWord`;
* concrete single-bit and bounded-word IND-CPA reductions from quadratic residuosity
  (`2 * ε_QR + 12 / 2 ^ n` and `2 * ε_QR + (10 * maxLen n + 2) / 2 ^ n`), together with
  concrete-to-asymptotic recoveries of `Encryption.INDCPA` and `Encryption.WordINDCPA`;
* exact `= 1` attacks on invalid parameters (`alwaysTrueMsg` breaking decryption whenever `z` is a
  quadratic residue, `jacobiAttackAdversary` and `wordJacobiAttackAdversary` breaking single-bit and
  multi-bit IND-CPA when `z ∈ jacobiNegSet p q`, and `modEulerQRDistinguisher` breaking QR on a
  fixed modulus).

## Main definitions

* `Cslib.Crypto.GoldwasserMicali.qnrSampleFailGame`,
  `Cslib.Crypto.GoldwasserMicali.IsValidTextbookKeyPair`: nonresidue sampling failure game and
  valid key-pair support predicate.
* `Cslib.Crypto.GoldwasserMicali.textbookDecryptErrorGame`,
  `Cslib.Crypto.GoldwasserMicali.textbookWordDecryptErrorGame`,
  `Cslib.Crypto.GoldwasserMicali.fixedKeyDecryptErrorGame`: concrete single-bit and bitwise
  word decryption-error games.
* `Cslib.Crypto.GoldwasserMicali.alwaysTrueMsg`,
  `Cslib.Crypto.GoldwasserMicali.wordJacobiAttackAdversary`,
  `Cslib.Crypto.GoldwasserMicali.modEulerQRDistinguisher`: certified PPT plaintext chooser,
  multi-bit Jacobi IND-CPA adversary, and known-modulus QR distinguisher.

## Main results

* `Cslib.Crypto.GoldwasserMicali.succProbability_qnrSampleFailGame_le`,
  `Cslib.Crypto.GoldwasserMicali.succWithin_textbookDecryptErrorGame`,
  `Cslib.Crypto.GoldwasserMicali.succWithin_textbookWordDecryptErrorGame`: concrete statistical
  key-generation and decryption-correctness bounds ([KatzLindell2020], §15.4.4).
* `Cslib.Crypto.GoldwasserMicali.indistinguishableWithin_textbookGame_of_qr`,
  `Cslib.Crypto.GoldwasserMicali.indistinguishableWithin_textbookWordGame_of_qr`,
  `Cslib.Crypto.GoldwasserMicali.indcpa_textbookGoldwasserMicali_of_qrWithin`,
  `Cslib.Crypto.GoldwasserMicali.wordINDCPA_textbookGoldwasserMicali_of_qrWithin`: concrete QR
  reductions and asymptotic IND-CPA / `WordINDCPA` recoveries ([KatzLindell2020], Theorem 15.29).
* `Cslib.Crypto.GoldwasserMicali.not_succWithin_fixedKeyDecryptErrorGame_of_isSquare`,
  `Cslib.Crypto.GoldwasserMicali.not_indistinguishableWithin_jacobiNeg_single`,
  `Cslib.Crypto.GoldwasserMicali.not_indistinguishableWithin_jacobiNeg_word`,
  `Cslib.Crypto.GoldwasserMicali.not_indistinguishableWithin_qr_fixedModulus`: exact `= 1`
  concrete separations against quadratic-residue, Jacobi-negative, and fixed-modulus keys.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 15.4.4 (Construction 15.28 and Theorem 15.29; locator not verified).
-/

public section

namespace Cslib.Crypto.GoldwasserMicali

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal

/-! ### Concrete failure and decryption-correctness bounds -/

/-- Event game that outputs `true` iff `sampleNonresidueModPrime n p` returns a value failing
`isNonresidueModPrime p`. -/
@[expose] noncomputable def qnrSampleFailGame (p n : ℕ) : Game :=
  (ProbComp.eval (sampleNonresidueModPrime n p)).map fun a => !isNonresidueModPrime p a

/-- For any odd prime `p > 2`, `sampleNonresidueModPrime n p` fails `isNonresidueModPrime p` with
probability at most `1 / 2 ^ (n + 1)`. -/
theorem succProbability_qnrSampleFailGame_le {p : ℕ} [Fact p.Prime] (hp : 2 < p) (n : ℕ) :
    Game.succProbability (qnrSampleFailGame p n) ≤ (1 : ℝ≥0) / 2 ^ (n + 1) := by
  have houter := toOuterMeasure_not_isNonresidueModPrime_le hp n
  have heq :
      (qnrSampleFailGame p n) true =
        (ProbComp.eval (sampleNonresidueModPrime n p)).toOuterMeasure
          {a | isNonresidueModPrime p a = false} := by
    rw [qnrSampleFailGame, PMF.map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun a => ?_
    cases h : isNonresidueModPrime p a <;>
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Bool.not_false, Bool.not_true,
        Bool.true_eq_false, ↓reduceIte, h]
  rw [Game.succProbability, heq]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top houter).trans_eq (ENNReal.toNNReal_coe _)

/-- Predicate asserting that `(pk, sk)` is the encoded key pair of some valid `KeyDesc`. -/
@[expose] def IsValidTextbookKeyPair (keys : List Bool × List Bool) : Prop :=
  ∃ k : KeyDesc,
    keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q))

/-- Concrete single-bit decryption-error game for `textbookKeyGen gen`: run a plaintext-choosing
program `chooseMsg n pk` to select `m`, encrypt `m`, and accept iff `decrypt sk ct ≠ m`. -/
@[expose] noncomputable def textbookDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc)
    (chooseMsg : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let keys ← textbookKeyGen gen n
    let m ← chooseMsg n keys.1
    let ct ← encrypt n keys.1 m
    return decrypt keys.2 ct != m

/-- Concrete multi-bit decryption-error game for `textbookKeyGen gen`: run a word-choosing program
`chooseWord n pk` to select `bits`, encrypt via `encryptWord`, and accept iff
`decryptWord sk ct ≠ bits`. -/
@[expose] noncomputable def textbookWordDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc)
    (chooseWord : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  ProbComp.eval do
    let keys ← textbookKeyGen gen n
    let bits ← chooseWord n keys.1
    let ct ← encryptWord n keys.1 bits
    return decide (decryptWord keys.2 ct ≠ bits)

private theorem bind_apply_true_eq_zero_of_support {α : Type*} (μ : PMF α) (g : α → Game)
    (hg : ∀ a ∈ μ.support, g a true = 0) :
    (μ.bind g) true = 0 := by
  rw [PMF.bind_apply, tsum_eq_zero_iff]
  intro a
  by_cases ha : μ a = 0
  · simp only [ha, zero_mul]
  · simp only [hg a ha, mul_zero]

private theorem succProbability_bind_le_toOuterMeasure {α : Type*} (μ : PMF α) (S : Set α)
    {r : ℝ≥0} (houter : μ.toOuterMeasure S ≤ (r : ℝ≥0∞)) (g : α → Game)
    (hg : ∀ a, a ∉ S → g a true = 0) :
    Game.succProbability (μ.bind g) ≤ r := by
  have hle : (μ.bind g) true ≤ ∑' a, S.indicator μ a := by
    rw [PMF.bind_apply]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem ha]
      exact mul_le_of_le_one_right bot_le (PMF.coe_le_one (g a) true)
    · rw [Set.indicator_of_notMem ha, hg a ha, mul_zero]
  rw [← PMF.toOuterMeasure_apply] at hle
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top (hle.trans houter)).trans_eq
    (ENNReal.toNNReal_coe _)

private theorem decrypt_error_eq_zero_of_valid (n : ℕ)
    (chooseMsg : ℕ → List Bool → ProbComp Bool) {keys : List Bool × List Bool}
    (hk : IsValidTextbookKeyPair keys) :
    ((ProbComp.eval (chooseMsg n keys.1)).bind fun m =>
      (ProbComp.eval (encrypt n keys.1 m)).bind fun ct =>
        PMF.pure (decrypt keys.2 ct != m)) true = 0 := by
  obtain ⟨k, rfl⟩ := hk
  refine bind_apply_true_eq_zero_of_support _ _ fun m _ =>
    bind_apply_true_eq_zero_of_support _ _ fun ct hct => ?_
  dsimp only at hct ⊢
  rw [k.decrypt_encrypt m hct, bne_self_eq_false]
  simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]

private theorem wordDecrypt_error_eq_zero_of_valid (n : ℕ)
    (chooseWord : ℕ → List Bool → ProbComp (List Bool)) {keys : List Bool × List Bool}
    (hk : IsValidTextbookKeyPair keys) :
    ((ProbComp.eval (chooseWord n keys.1)).bind fun bits =>
      (ProbComp.eval (encryptWord n keys.1 bits)).bind fun ct =>
        PMF.pure (decide (decryptWord keys.2 ct ≠ bits))) true = 0 := by
  obtain ⟨k, rfl⟩ := hk
  refine bind_apply_true_eq_zero_of_support _ _ fun bits _ =>
    bind_apply_true_eq_zero_of_support _ _ fun ct hct => ?_
  dsimp only at hct ⊢
  have hdec :
      decryptWord (encProd encNat encNat (k.p, k.q)) ct = bits :=
    Encryption.bitwiseDecrypt_bitwiseEncrypt (fun b _ h => k.decrypt_encrypt b h) bits hct
  simp only [hdec, ne_eq, not_true_eq_false, decide_false, PMF.pure_apply, Bool.true_eq_false,
    ↓reduceIte]

/-- Concrete single-bit decryption-error bound for `textbookKeyGen gen`: for any resource
predicate `Within` and any plaintext-choosing program `chooseMsg`, decryption error is at most
`1 / 2 ^ n`. -/
theorem succWithin_textbookDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc) {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop) :
    Game.SuccWithin (textbookDecryptErrorGame gen) Within (fun n _ => (1 : ℝ≥0) / 2 ^ n) := by
  intro n _ chooseMsg _
  rw [textbookDecryptErrorGame]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine succProbability_bind_le_toOuterMeasure (ProbComp.eval (textbookKeyGen gen n))
    {keys | ¬ IsValidTextbookKeyPair keys}
    (toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le gen n) _ fun keys hvalid => ?_
  rw [Set.mem_ofPred_eq, not_not] at hvalid
  exact decrypt_error_eq_zero_of_valid n chooseMsg hvalid

/-- Concrete bitwise multi-bit decryption-error bound for `textbookKeyGen gen`: for any resource
predicate `Within` and any word-choosing program `chooseWord`, decryption error is at most
`1 / 2 ^ n`. -/
theorem succWithin_textbookWordDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → List Bool → ProbComp (List Bool)) → Prop) :
    Game.SuccWithin (textbookWordDecryptErrorGame gen) Within
      (fun n _ => (1 : ℝ≥0) / 2 ^ n) := by
  intro n _ chooseWord _
  rw [textbookWordDecryptErrorGame]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine succProbability_bind_le_toOuterMeasure (ProbComp.eval (textbookKeyGen gen n))
    {keys | ¬ IsValidTextbookKeyPair keys}
    (toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le gen n) _ fun keys hvalid => ?_
  rw [Set.mem_ofPred_eq, not_not] at hvalid
  exact wordDecrypt_error_eq_zero_of_valid n chooseWord hvalid

/-! ### Concrete single-bit and multi-bit IND-CPA reductions and asymptotic recovery -/

/-- Concrete single-bit IND-CPA reduction for textbook Goldwasser–Micali ([KatzLindell2020],
Theorem 15.29): concrete `(SourceWithin, ε)` QR security relative to `gen` gives
`(TargetWithin, fun n r => 2 * ε n (mapRes n r) + 12 / 2 ^ n)` single-bit IND-CPA security for
`(textbookKeyGen gen, encrypt)` whenever `gen n` samples at least `n`-bit primes. -/
theorem indistinguishableWithin_textbookGame_of_qr {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → (ℕ → ℕ × ℕ → ProbComp Bool) → Prop}
    {TargetWithin : ℕ → TargetResource → Encryption.Adversary → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hqr : Game.IndistinguishableWithin
      (qrRealGame fun k => ProbComp.eval (gen k))
      (qrIdealGame fun k => ProbComp.eval (gen k))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hsub : ∀ n r adversary, TargetWithin n r adversary →
      SourceWithin n (mapRes n r) (qrDistinguisher adversary)) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (Encryption.game (textbookKeyGen gen) encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (Encryption.game (textbookKeyGen gen) encrypt adversary true n))
      TargetWithin
      (fun n r => 2 * ε n (mapRes n r) + 12 / 2 ^ n) :=
  Game.IndistinguishableWithin.of_reduction hqr qrDistinguisher mapRes
    (fun _ _ => 2) (fun n _ => 12 / 2 ^ n) hsub
    fun n _ adversary _ => advantage_textbookGame_le_qr (hsize n) adversary

/-- Concrete bounded-word IND-CPA reduction for textbook Goldwasser–Micali: concrete
`(SourceWithin, ε)` QR security gives
`(TargetWithin, fun n r => 2 * ε n (mapRes n r) + (10 * maxLen n + 2) / 2 ^ n)` IND-CPA security
on `Encryption.validBoundedWords maxLen`. -/
theorem indistinguishableWithin_textbookWordGame_of_qr (maxLen : ℕ → ℕ)
    {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → (ℕ → ℕ × ℕ → ProbComp Bool) → Prop}
    {TargetWithin : ℕ → TargetResource → Encryption.WordAdversary → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hqr : Game.IndistinguishableWithin
      (qrRealGame fun k => ProbComp.eval (gen k))
      (qrIdealGame fun k => ProbComp.eval (gen k))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hsub : ∀ n r adversary, TargetWithin n r adversary →
      SourceWithin n (mapRes n r) (qrWordDistinguisher maxLen adversary)) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval
        (Encryption.gameOn (Encryption.validBoundedWords maxLen) (textbookKeyGen gen)
          encryptWord adversary false n))
      (fun adversary n => ProbComp.eval
        (Encryption.gameOn (Encryption.validBoundedWords maxLen) (textbookKeyGen gen)
          encryptWord adversary true n))
      TargetWithin
      (fun n r => 2 * ε n (mapRes n r) + (10 * maxLen n + 2 : ℝ≥0) / 2 ^ n) :=
  Game.IndistinguishableWithin.of_reduction hqr (qrWordDistinguisher maxLen) mapRes
    (fun _ _ => 2) (fun n _ => (10 * maxLen n + 2 : ℝ≥0) / 2 ^ n) hsub
    fun n _ adversary _ => advantage_textbookWordGame_le_qr maxLen (hsize n) adversary

/-- Recover asymptotic single-bit `Encryption.INDCPA (textbookKeyGen gen) encrypt` from concrete
`(Within, ε)` single-bit IND-CPA security along polynomial resource schedules covering
`Encryption.Adversary.IsPPT`. -/
theorem indcpa_textbookGoldwasserMicali_of_indistinguishableWithin {gen : ℕ → ProbComp ModulusDesc}
    {Resource : Type*} {Within : ℕ → Resource → Encryption.Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (hsec : Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (Encryption.game (textbookKeyGen gen) encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (Encryption.game (textbookKeyGen gen) encrypt adversary true n))
      Within ε)
    (hsched : ∀ adversary : Encryption.Adversary, adversary.IsPPT →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    Encryption.INDCPA (textbookKeyGen gen) encrypt :=
  Game.IndistinguishableWithin.indistinguishable PolyResource hsec hsched hneg

/-- Recover asymptotic `Encryption.INDCPA (textbookKeyGen gen) encrypt` from concrete QR
`(Within, ε)` security along polynomial resource schedules covering `IsPPTOn encQRInput encBool`. -/
theorem indcpa_textbookGoldwasserMicali_of_qrWithin {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {Resource : Type*} {Within : ℕ → Resource → (ℕ → ℕ × ℕ → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (hqr : Game.IndistinguishableWithin
      (qrRealGame fun k => ProbComp.eval (gen k))
      (qrIdealGame fun k => ProbComp.eval (gen k))
      Within ε)
    (hsched : ∀ dist : ℕ → ℕ × ℕ → ProbComp Bool,
      IsPPTOn encQRInput encBool (fun input => dist input.1 input.2) →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) dist)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    Encryption.INDCPA (textbookKeyGen gen) encrypt := by
  refine indcpa_textbookGoldwasserMicali_of_indistinguishableWithin PolyResource
    (indistinguishableWithin_textbookGame_of_qr hsize hqr (fun _ r => r)
      fun _ _ _ hw => hw)
    (fun adversary hadv => hsched (qrDistinguisher adversary) (isPPTOn_qrDistinguisher hadv))
    fun r hr => ?_
  have h1 := hneg r hr
  simpa only [two_mul, Nat.cast_ofNat] using
    (h1.add_fun h1).add_fun (negligible_const_div_two_pow 12)

/-- Recover asymptotic `Encryption.WordINDCPA (textbookKeyGen gen) encryptWord` from concrete QR
`(Within, ε)` security along polynomial resource schedules covering `IsPPTOn encQRInput encBool`,
when `gen n` samples primes with `n ≤ size ≤ sizeBound n`. -/
theorem wordINDCPA_textbookGoldwasserMicali_of_qrWithin {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    {Resource : Type*} {Within : ℕ → Resource → (ℕ → ℕ × ℕ → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (hqr : Game.IndistinguishableWithin
      (qrRealGame fun k => ProbComp.eval (gen k))
      (qrIdealGame fun k => ProbComp.eval (gen k))
      Within ε)
    (hsched : ∀ dist : ℕ → ℕ × ℕ → ProbComp Bool,
      IsPPTOn encQRInput encBool (fun input => dist input.1 input.2) →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) dist)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    Encryption.WordINDCPA (textbookKeyGen gen) encryptWord := by
  have hpkBound : PolynomiallyBounded (fun n => 6 * sizeBound n + 1) := by fun_prop
  refine Encryption.wordINDCPA_of_indcpaOn_validBoundedWords hpkBound (fun n keys hkeys => ?_)
    fun maxLen hmax adversary hadv => ?_
  · obtain ⟨d, hd, z_p, z_q, rfl⟩ := exists_of_mem_support_textbookKeyGen hkeys
    exact length_textbookPublicKey_le (Nat.Prime.pos d.prime_p) (Nat.Prime.pos d.prime_q)
      (hupper n d hd).1 (hupper n d hd).2 z_p z_q
  · obtain ⟨r, hr, hwithin⟩ :=
      hsched (qrWordDistinguisher maxLen adversary) (isPPTOn_qrWordDistinguisher hmax hadv)
    have hconc := indistinguishableWithin_textbookWordGame_of_qr maxLen hsize hqr (fun _ s => s)
      (fun _ _ _ hw => hw)
    have hD := hneg r hr
    have htail : Negligible fun n => (10 * maxLen n + 2 : ℝ≥0) / 2 ^ n := by
      have hdiv : (fun n => (10 * maxLen n + 2 : ℝ≥0) / 2 ^ n) =
          fun n => (maxLen n : ℝ≥0) * (10 / 2 ^ n) + 2 / 2 ^ n := by
        funext n; ring
      rw [hdiv]
      exact ((negligible_const_div_two_pow 10).polynomiallyBounded_mul
        hmax.polynomiallyBounded).add_fun (negligible_const_div_two_pow 2)
    refine negligible_of_le ?_ fun n => hconc n (r n) adversary (hwithin n)
    simpa only [two_mul, Nat.cast_ofNat] using (hD.add_fun hD).add_fun htail

/-! ### Exact `= 1` attacks on invalid `QNR_N^{+1}` and fixed-modulus parameters -/

/-- Decryption-error game for a fixed key pair `(⟨p * q, z⟩, ⟨p, q⟩)` and plaintext chooser
`chooseMsg`. -/
@[expose] noncomputable def fixedKeyDecryptErrorGame (d : ModulusDesc) (z : ℕ)
    (chooseMsg : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let pk := encProd encNat encNat (d.p * d.q, z)
    let sk := encProd encNat encNat (d.p, d.q)
    let m ← chooseMsg n pk
    let ct ← encrypt n pk m
    return decrypt sk ct != m

/-- Plaintext chooser returning `true` deterministically. -/
@[expose] def alwaysTrueMsg : ℕ → List Bool → ProbComp Bool :=
  fun _ _ => pure true

/-- `alwaysTrueMsg` is a uniform strict-PPT plaintext chooser. -/
@[program_certificate]
theorem isPPT_alwaysTrueMsg : Probability.IsPPT encBool alwaysTrueMsg :=
  (ComputableInPolyTime.const true).isPPT

/-- If `z` is a quadratic residue modulo `N = d.p * d.q`, then encrypting `m` under
`⟨N, z⟩` always decrypts to `false` under `⟨d.p, d.q⟩`. -/
theorem decrypt_encrypt_eq_false_of_isSquare (d : ModulusDesc) {z : ℕ}
    (hz : z.Coprime (d.p * d.q)) (hsq : IsSquare (ZMod.unitOfCoprime z hz))
    {n : ℕ} (m : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encProd encNat encNat (d.p * d.q, z)) m)).support) :
    decrypt (encProd encNat encNat (d.p, d.q)) ct = false := by
  obtain ⟨r, hr, rfl⟩ := exists_of_mem_support_encrypt rfl hct
  rw [decrypt_encProd, ciphertext_eq_unit_val hz hr m, decryptNat_unit_eq]
  have hunitSq : IsSquare ((if m then ZMod.unitOfCoprime z hz else 1) *
      (ZMod.unitOfCoprime r hr) ^ 2) := by
    cases m
    · exact ⟨ZMod.unitOfCoprime r hr, by
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, pow_two]⟩
    · exact hsq.mul ⟨ZMod.unitOfCoprime r hr, pow_two _⟩
  simp only [hunitSq, not_true_eq_false, decide_false]

/-- Whenever `z` is a quadratic residue unit modulo `d.p * d.q`, `alwaysTrueMsg` triggers a
decryption failure in `fixedKeyDecryptErrorGame` with exact probability `1`. -/
theorem succProbability_fixedKeyDecryptErrorGame_of_isSquare (d : ModulusDesc) {z : ℕ}
    (hz : z.Coprime (d.p * d.q)) (hsq : IsSquare (ZMod.unitOfCoprime z hz)) (n : ℕ) :
    Game.succProbability (fixedKeyDecryptErrorGame d z alwaysTrueMsg n) = 1 := by
  have hge : (1 : ℝ≥0∞) ≤ (fixedKeyDecryptErrorGame d z alwaysTrueMsg n) true := by
    dsimp only [fixedKeyDecryptErrorGame, alwaysTrueMsg]
    simp only [pmf_norm]
    refine Cslib.Probability.PMF.le_bind_apply_on_support _ fun ct hct => ?_
    rw [decrypt_encrypt_eq_false_of_isSquare d hz hsq true hct]
    simp only [Bool.false_bne, PMF.pure_apply_self, le_rfl]
  have heq : (fixedKeyDecryptErrorGame d z alwaysTrueMsg n) true = 1 :=
    le_antisymm (PMF.coe_le_one _ true) hge
  rw [Game.succProbability, heq, ENNReal.toNNReal_one]

/-- Refute concrete `Game.SuccWithin` decryption correctness whenever a quadratic residue `z` is
used in the public key, for every resource predicate `Within` admitting `alwaysTrueMsg` and every
`ε n r < 1`. -/
theorem not_succWithin_fixedKeyDecryptErrorGame_of_isSquare (d : ModulusDesc) {z : ℕ}
    (hz : z.Coprime (d.p * d.q)) (hsq : IsSquare (ZMod.unitOfCoprime z hz))
    {Resource : Type*} {Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r alwaysTrueMsg) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fixedKeyDecryptErrorGame d z) Within ε := by
  intro hsec
  have hle := hsec n r alwaysTrueMsg hw
  rw [succProbability_fixedKeyDecryptErrorGame_of_isSquare d hz hsq n] at hle
  exact (not_le_of_gt hlt) hle

/-- If a coprime residue `z` passes `isQuadResidueNat d.p d.q z = true`, then
`ZMod.unitOfCoprime z hz` is a square modulo `d.p * d.q`. -/
theorem isSquare_unitOfCoprime_of_isQuadResidueNat (d : ModulusDesc) {z : ℕ}
    (hz : z.Coprime (d.p * d.q)) (hqr : isQuadResidueNat d.p d.q z = true) :
    IsSquare (ZMod.unitOfCoprime z hz) := by
  have : NeZero (d.p * d.q) := ⟨Nat.mul_ne_zero d.prime_p.ne_zero d.prime_q.ne_zero⟩
  have hval : (ZMod.unitOfCoprime z hz).val.val = z % (d.p * d.q) := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  have hmod (p : ℕ) (hp : p ≠ 0) (hdvd : p ∣ d.p * d.q) (e : ℕ) :
      powMod p (z % (d.p * d.q)) e = powMod p z e := by
    rw [powMod_of_ne_zero hp, powMod_of_ne_zero hp]
    exact ((Nat.mod_modEq z (d.p * d.q)).of_dvd hdvd).pow e
  have hcast :
      isQuadResidueNat d.p d.q (ZMod.unitOfCoprime z hz).val.val =
        isQuadResidueNat d.p d.q z := by
    rw [hval, isQuadResidueNat, isQuadResidueNat,
      hmod d.p d.prime_p.ne_zero (dvd_mul_right d.p d.q),
      hmod d.q d.prime_q.ne_zero (dvd_mul_left d.q d.p)]
  rw [isQuadResidueNat_unit_eq] at hcast
  exact of_decide_eq_true (hcast.trans hqr)

/-- If a coprime residue `z` fails `isNonresidueModPrime` modulo both `d.p` (`z % d.p`) and `d.q`
(`z % d.q`), then `ZMod.unitOfCoprime z hz` is a square modulo `d.p * d.q`. -/
theorem isSquare_unitOfCoprime_of_isNonresidueModPrime_false (d : ModulusDesc) {z : ℕ}
    (hz : z.Coprime (d.p * d.q))
    (hnp : isNonresidueModPrime d.p (z % d.p) = false)
    (hnq : isNonresidueModPrime d.q (z % d.q) = false) :
    IsSquare (ZMod.unitOfCoprime z hz) := by
  have : Fact d.p.Prime := ⟨d.prime_p⟩
  have : Fact d.q.Prime := ⟨d.prime_q⟩
  have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  have hsq (P : ℕ) [Fact P.Prime] (h2 : 2 < P)
      (hnr : isNonresidueModPrime P (z % P) = false) (u : (ZMod P)ˣ)
      (hu : u.val = (z : ZMod P)) : IsSquare u := by
    by_contra hnsq
    have hval : u.val.val = z % P := by
      rw [hu, ZMod.val_natCast]
    have htrue := (isNonresidueModPrime_eq_true_iff h2 (z % P)).mpr ⟨u, hnsq, hval⟩
    rw [hnr] at htrue
    cases htrue
  rw [ZMod.isSquare_iff_unitsChineseRemainder hcop]
  have hcast :
      ZMod.chineseRemainder hcop (ZMod.unitOfCoprime z hz).val =
        ((z : ZMod d.p), (z : ZMod d.q)) := by
    rw [ZMod.coe_unitOfCoprime, map_natCast]
    rfl
  refine ⟨hsq d.p d.two_lt_p hnp _ ?_, hsq d.q d.two_lt_q hnq _ ?_⟩
  · rw [ZMod.coe_unitsChineseRemainder_fst, hcast]
  · rw [ZMod.coe_unitsChineseRemainder_snd, hcast]

/-- Refute concrete single-bit `Game.IndistinguishableWithin` IND-CPA security for any key pair
`(N, z)` with `z ∈ jacobiNegSet d.p d.q` (`J_N(z) = -1`), whenever `Within` admits
`jacobiAttackAdversary` and `ε n r < 1`. -/
theorem not_indistinguishableWithin_jacobiNeg_single (d : ModulusDesc)
    (z : (ZMod (d.p * d.q))ˣ) (hz : z ∈ jacobiNegSet d.p d.q) (sk : List Bool)
    {Resource : Type*} {Within : ℕ → Resource → Encryption.Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r jacobiAttackAdversary) (hlt : ε n r < 1) :
    let pk := encProd encNat encNat (d.p * d.q, z.val.val)
    ¬ Game.IndistinguishableWithin
        (fun adversary k => ProbComp.eval
          (Encryption.game (fun _ => pure (pk, sk)) encrypt adversary false k))
        (fun adversary k => ProbComp.eval
          (Encryption.game (fun _ => pure (pk, sk)) encrypt adversary true k))
        Within ε := by
  intro pk hsec
  have hle := hsec n r jacobiAttackAdversary hw
  have hpub (bit : Bool) :
      ProbComp.eval (Encryption.game (fun _ => pure (pk, sk)) encrypt jacobiAttackAdversary bit n) =
        Encryption.publicKeyGame (PMF.pure pk) encrypt jacobiAttackAdversary bit n := by
    rw [Encryption.eval_game]
    simp only [Function.comp_def, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
      Encryption.publicKeyGame, Encryption.publicKeyGameOn, ↓reduceIte]
  have h1 := advantage_jacobiAttackAdversary_eq_one d z hz n
  dsimp only [pk] at hpub hle ⊢
  rw [hpub false, hpub true] at hle
  rw [h1] at hle
  exact (not_le_of_gt hlt) hle

/-- Bitwise multi-bit chosen-message adversary exploiting a public parameter `z ∈ jacobiNegSet`:
submits `([false], [true])` and checks `jacobiSym` on the first ciphertext frame. -/
@[expose] def wordJacobiAttackAdversary : Encryption.WordAdversary where
  choose _ pk := pure (([false], [true]), undelimit pk)
  guess _ state ct :=
    pure (decide (jacobiSym (ofBits ((frames ct).headD []) : ℤ) (ofBits state) = -1))

/-- `wordJacobiAttackAdversary` is a certified uniform strict-PPT `Encryption.WordAdversary`. -/
theorem isPPT_wordJacobiAttackAdversary : wordJacobiAttackAdversary.IsPPT where
  choose := ((ComputableInPolyTime.const (encIn := encProd encUnary encBits)
    ([false], [true])).prod
    (ComputableInPolyTime.undelimit.comp' (ComputableInPolyTime.snd encUnary encBits))).isPPTOn
  guess := by
    have hs := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
    have hfirst := (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp
      (computableInPolyTime_frames.comp hs.snd')
    exact ((ComputableInPolyTime.binary_jacobiSym'
      (ComputableInPolyTime.bitsToNat.comp' hfirst)
      (ComputableInPolyTime.bitsToNat.comp' hs.fst')).decide_eq'
      (ComputableInPolyTime.const (-1 : ℤ))).isPPTOn

/-- Whenever `1 ≤ maxLen n` and `z ∈ jacobiNegSet d.p d.q`, `wordJacobiAttackAdversary` achieves
exact multi-bit IND-CPA advantage `1` at parameter `n`. -/
theorem advantage_wordJacobiAttackAdversary_eq_one (maxLen : ℕ → ℕ) (d : ModulusDesc)
    (z : (ZMod (d.p * d.q))ˣ) (hz : z ∈ jacobiNegSet d.p d.q) (n : ℕ) (hlen : 1 ≤ maxLen n) :
    let pk := encProd encNat encNat (d.p * d.q, z.val.val)
    Game.advantage
      (ProbComp.eval (Encryption.gameOn (Encryption.validBoundedWords maxLen)
        (fun _ => pure (pk, ([] : List Bool))) encryptWord wordJacobiAttackAdversary false n))
      (ProbComp.eval (Encryption.gameOn (Encryption.validBoundedWords maxLen)
        (fun _ => pure (pk, ([] : List Bool))) encryptWord wordJacobiAttackAdversary true n)) =
      1 := by
  intro pk
  have h1 := advantage_jacobiAttackAdversary_eq_one d z hz n
  have hrel (bit : Bool) :
      ProbComp.eval (Encryption.gameOn (Encryption.validBoundedWords maxLen)
        (fun _ => pure (pk, ([] : List Bool))) encryptWord wordJacobiAttackAdversary bit n) =
      Encryption.publicKeyGame (PMF.pure pk) encrypt jacobiAttackAdversary bit n := by
    rw [Encryption.eval_gameOn, Encryption.publicKeyGame, Encryption.publicKeyGameOn]
    cases bit
    · simp only [pmf_norm, wordJacobiAttackAdversary, jacobiAttackAdversary,
        Encryption.ChoiceOut.msg₀, Encryption.ChoiceOut.msg₁, Encryption.ChoiceOut.state,
        Encryption.validBoundedWords, List.length_singleton, beq_self_eq_true,
        decide_eq_true hlen, Bool.true_and, Bool.false_eq_true, ↓reduceIte, encryptWord,
        encryptBits, List.mapM_cons, List.mapM_nil, frames_encList, List.map_cons, List.map_nil,
        List.headD_cons, encBits, Function.Embedding.refl_apply]
    · simp only [pmf_norm, wordJacobiAttackAdversary, jacobiAttackAdversary,
        Encryption.ChoiceOut.msg₀, Encryption.ChoiceOut.msg₁, Encryption.ChoiceOut.state,
        Encryption.validBoundedWords, List.length_singleton, beq_self_eq_true,
        decide_eq_true hlen, Bool.true_and, ↓reduceIte, encryptWord, encryptBits,
        List.mapM_cons, List.mapM_nil, frames_encList, List.map_cons, List.map_nil,
        List.headD_cons, encBits, Function.Embedding.refl_apply]
  rw [hrel false, hrel true]
  exact h1

/-- Refute concrete multi-bit `Game.IndistinguishableWithin` on `encryptWord` when
`1 ≤ maxLen n` and `z ∈ jacobiNegSet d.p d.q`. -/
theorem not_indistinguishableWithin_jacobiNeg_word (maxLen : ℕ → ℕ) (d : ModulusDesc)
    (z : (ZMod (d.p * d.q))ˣ) (hz : z ∈ jacobiNegSet d.p d.q)
    {Resource : Type*} {Within : ℕ → Resource → Encryption.WordAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource} (hlen : 1 ≤ maxLen n)
    (hw : Within n r wordJacobiAttackAdversary) (hlt : ε n r < 1) :
    let pk := encProd encNat encNat (d.p * d.q, z.val.val)
    ¬ Game.IndistinguishableWithin
        (fun adversary k => ProbComp.eval (Encryption.gameOn (Encryption.validBoundedWords maxLen)
          (fun _ => pure (pk, ([] : List Bool))) encryptWord adversary false k))
        (fun adversary k => ProbComp.eval (Encryption.gameOn (Encryption.validBoundedWords maxLen)
          (fun _ => pure (pk, ([] : List Bool))) encryptWord adversary true k))
        Within ε := by
  intro pk hsec
  have hle := hsec n r wordJacobiAttackAdversary hw
  rw [advantage_wordJacobiAttackAdversary_eq_one maxLen d z hz n hlen] at hle
  exact (not_le_of_gt hlt) hle

/-- Fixed-modulus QR distinguisher running Euler's criterion `isQuadResidueNat p q` against
`(p, q)`. -/
@[expose] def modEulerQRDistinguisher (p q : ℕ) : ℕ → ℕ × ℕ → ProbComp Bool :=
  fun _ input => pure (isQuadResidueNat p q input.2)

/-- `modEulerQRDistinguisher p q` is uniformly strict PPT on `encQRInput`. -/
theorem isPPTOn_modEulerQRDistinguisher (p q : ℕ) :
    IsPPTOn encQRInput encBool (fun input => modEulerQRDistinguisher p q input.1 input.2) := by
  have hy : ComputableInPolyTime (fun input : ℕ × ℕ × ℕ => input.2.2) encQRInput encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.snd encUnary (encProd encNat encNat))
  exact (computableInPolyTime_isQuadResidueNat (.const p) (.const q) hy).isPPTOn

/-- On a fixed modulus `d`, `modEulerQRDistinguisher d.p d.q` distinguishes `qrRealGame` from
`qrIdealGame` with exact advantage `1`. -/
theorem advantage_qrGame_modEulerQRDistinguisher_eq_one (d : ModulusDesc) (n : ℕ) :
    Game.advantage
      (qrRealGame (fun _ => PMF.pure d) (modEulerQRDistinguisher d.p d.q) n)
      (qrIdealGame (fun _ => PMF.pure d) (modEulerQRDistinguisher d.p d.q) n) = 1 := by
  have hreal :
      qrRealGame (fun _ => PMF.pure d) (modEulerQRDistinguisher d.p d.q) n = PMF.pure true := by
    simp only [qrRealGame, modEulerQRDistinguisher, ProbComp.eval_pure, pmf_norm]
    have hpt : ∀ y : quadResidueSet d.p d.q,
        PMF.pure (isQuadResidueNat d.p d.q y.val.val.val) = PMF.pure true := fun y => by
      have hsq : IsSquare y.val := (Finset.mem_filter.mp y.property).2
      rw [isQuadResidueNat_unit_eq, decide_eq_true hsq]
    simp only [hpt, PMF.bind_const]
  have hideal :
      qrIdealGame (fun _ => PMF.pure d) (modEulerQRDistinguisher d.p d.q) n = PMF.pure false := by
    simp only [qrIdealGame, modEulerQRDistinguisher, ProbComp.eval_pure, pmf_norm]
    have hpt : ∀ z : positiveNonresidues d.p d.q,
        PMF.pure (isQuadResidueNat d.p d.q z.val.val.val) = PMF.pure false := fun z => by
      have hnsq : ¬ IsSquare z.val := (Finset.mem_filter.mp z.property).2.1
      rw [isQuadResidueNat_unit_eq, decide_eq_false hnsq]
    simp only [hpt, PMF.bind_const]
  rw [hreal, hideal]
  rw [Game.advantage, Game.succProbability, Game.succProbability, PMF.pure_apply_self]
  have h0 : (PMF.pure false) true = 0 := by
    simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
  rw [h0, ENNReal.toNNReal_one, ENNReal.toNNReal_zero]
  norm_num

/-- Refute concrete `Game.IndistinguishableWithin` quadratic-residuosity hardness for a fixed
modulus `PMF.pure d`, whenever `Within` admits `modEulerQRDistinguisher d.p d.q` and
`ε n r < 1`. -/
theorem not_indistinguishableWithin_qr_fixedModulus (d : ModulusDesc)
    {Resource : Type*} {Within : ℕ → Resource → (ℕ → ℕ × ℕ → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (modEulerQRDistinguisher d.p d.q)) (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (qrRealGame fun _ => PMF.pure d)
        (qrIdealGame fun _ => PMF.pure d) Within ε := by
  intro hsec
  have hle := hsec n r (modEulerQRDistinguisher d.p d.q) hw
  rw [advantage_qrGame_modEulerQRDistinguisher_eq_one d n] at hle
  exact (not_le_of_gt hlt) hle

end Cslib.Crypto.GoldwasserMicali
