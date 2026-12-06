/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Jacobi
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure

/-!
# Concrete bounds, conditional QR steps, and parameter attacks for textbook Goldwasser–Micali

Concrete counterparts to
`CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen` using
`Cslib.Crypto.Game.SuccWithin` and `Cslib.Crypto.Game.IndistinguishableWithin`:

* statistical nonresidue rejection failure and adaptive plaintext/word decryption-error games
  (`qnrSampleFailGame`, `textbookDecryptErrorGame`, `textbookWordDecryptErrorGame`) bounded by
  `1 / 2 ^ (n + 1)` and `1 / 2 ^ n` over arbitrary resource predicates `Within`;
* conditional single-bit and bounded-word algebraic QR-to-IND-CPA reduction steps
  (`indistinguishableWithin_textbookGame_of_reduction_within`,
  `indistinguishableWithin_textbookWordGame_of_reduction_within`), parameterized by a
  caller-supplied prime-pair generator `gen` (#5293 §3) and reduction-admissibility premise `hsub`
  (not complete formalizations of [KatzLindell2020], Theorem 15.29 or Exercise 15.12);
* exact `= 1` attacks when key generation uses a quadratic residue `z` (`alwaysTrueMsg` in
  `fixedKeyDecryptErrorGame`) or a `jacobiNegSet` unit `z` (`wordJacobiAttackAdversary` on
  `Encryption.publicKeyGameOn` with `Encryption.validBoundedWords maxLen`).

## Main definitions

* `Cslib.Crypto.GoldwasserMicali.qnrSampleFailGame`: rejection-failure game for
  `sampleNonresidueModPrime`.
* `Cslib.Crypto.GoldwasserMicali.textbookDecryptErrorGame`,
  `Cslib.Crypto.GoldwasserMicali.textbookWordDecryptErrorGame`,
  `Cslib.Crypto.GoldwasserMicali.fixedKeyDecryptErrorGame`: concrete single-bit and bitwise
  word decryption-error games.
* `Cslib.Crypto.GoldwasserMicali.alwaysTrueMsg`: constant `true` plaintext chooser for invalid-key
  decryption breaks.
* `Cslib.Crypto.GoldwasserMicali.wordJacobiAttackAdversary`: uniform strict-PPT multi-bit Jacobi
  IND-CPA adversary.

## Main results

* `Cslib.Crypto.GoldwasserMicali.succProbability_qnrSampleFailGame_le`,
  `Cslib.Crypto.GoldwasserMicali.succWithin_textbookDecryptErrorGame`,
  `Cslib.Crypto.GoldwasserMicali.succWithin_textbookWordDecryptErrorGame`: concrete statistical
  key-generation and adaptive decryption-correctness bounds (after [KatzLindell2020], Section
  15.4.4, Construction 15.28; locator not verified, #5578).
* `Cslib.Crypto.GoldwasserMicali.indistinguishableWithin_textbookGame_of_reduction_within`,
  `Cslib.Crypto.GoldwasserMicali.indistinguishableWithin_textbookWordGame_of_reduction_within`:
  conditional algebraic steps (not [KatzLindell2020] Theorem 15.29 itself; after
  [KatzLindell2020], Section 15.4.4, Theorem 15.29 and Exercise 15.12, locator not verified,
  #5578), assuming caller-supplied `gen` (#5293 §3) and reduction admissibility `hsub` (for
  computational security under pointwise `IndistinguishableWithin`, #5285 requires `Within` to
  bound machine description size).
* `Cslib.Crypto.GoldwasserMicali.succProbability_fixedKeyDecryptErrorGame_of_isSquare`,
  `Cslib.Crypto.GoldwasserMicali.advantage_wordJacobiAttackAdversary_eq_one`: exact `= 1`
  concrete attacks on quadratic-residue and Jacobi-negative public parameters.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 15.4.4 (Construction 15.28, Theorem 15.29, and Exercise 15.12; locator not verified,
  #5578).
-/

public section

namespace Cslib.Crypto.GoldwasserMicali

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal

/-! ### Concrete failure and adaptive decryption-correctness bounds -/

/-- Event game that outputs `true` iff `sampleNonresidueModPrime n p` returns a value failing
`isNonresidueModPrime p`. -/
noncomputable def qnrSampleFailGame (p n : ℕ) : Game :=
  (ProbComp.eval (sampleNonresidueModPrime n p)).map fun a => !isNonresidueModPrime p a

/-- For any odd prime `p > 2`, `sampleNonresidueModPrime n p` fails `isNonresidueModPrime p` with
probability at most `1 / 2 ^ (n + 1)`. -/
theorem succProbability_qnrSampleFailGame_le {p : ℕ} [Fact p.Prime] (hp : 2 < p) (n : ℕ) :
    Game.succProbability (qnrSampleFailGame p n) ≤ (1 : ℝ≥0) / 2 ^ (n + 1) := by
  have heq :
      (qnrSampleFailGame p n) true =
        (ProbComp.eval (sampleNonresidueModPrime n p)).toOuterMeasure
          {a | isNonresidueModPrime p a = false} := by
    rw [← PMF.toOuterMeasure_apply_singleton, qnrSampleFailGame, PMF.toOuterMeasure_map_apply]
    simp only [Set.preimage, Set.mem_singleton_iff, Bool.not_eq_true']
  rw [Game.succProbability, heq]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top (toOuterMeasure_not_isNonresidueModPrime_le hp n)
    ).trans_eq (ENNReal.toNNReal_coe _)

/-- Concrete single-bit decryption-error game for `textbookKeyGen gen`: run a plaintext-choosing
program `chooseMsg n pk` to select `m`, encrypt `m`, and accept iff `decrypt sk ct ≠ m`. -/
noncomputable def textbookDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc)
    (chooseMsg : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let keys ← textbookKeyGen gen n
    let m ← chooseMsg n keys.1
    let ct ← encrypt n keys.1 m
    return decrypt keys.2 ct != m

/-- Concrete multi-bit decryption-error game for `textbookKeyGen gen`: run a word-choosing program
`chooseWord n pk` to select `bits`, encrypt via `encryptWord`, and accept iff
`decryptWord sk ct ≠ bits`. -/
noncomputable def textbookWordDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc)
    (chooseWord : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  ProbComp.eval do
    let keys ← textbookKeyGen gen n
    let bits ← chooseWord n keys.1
    let ct ← encryptWord n keys.1 bits
    return decide (decryptWord keys.2 ct ≠ bits)

private theorem succWithin_roundTripErrorGame {Msg : Type} [DecidableEq Msg]
    (encProg : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decFn : List Bool → List Bool → Msg)
    (gen : ℕ → ProbComp ModulusDesc)
    (hcorrect : ∀ {n : ℕ} (k : KeyDesc) (m : Msg) {ct : List Bool},
      ct ∈ (ProbComp.eval (encProg n (encProd encNat encNat (k.modulus, k.z)) m)).support →
      decFn (encProd encNat encNat (k.p, k.q)) ct = m)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Msg) → Prop) :
    Game.SuccWithin
      (fun chooseMsg n =>
        ProbComp.eval do
          let keys ← textbookKeyGen gen n
          let msg ← chooseMsg n keys.1
          let ct ← encProg n keys.1 msg
          return decide (decFn keys.2 ct ≠ msg))
      Within (fun n _ => (1 : ℝ≥0) / 2 ^ n) := by
  intro n _ chooseMsg _
  rw [Game.succProbability, ← PMF.toOuterMeasure_apply_singleton]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  have hbind :
      ((ProbComp.eval (textbookKeyGen gen n)).bind fun keys =>
        (ProbComp.eval (chooseMsg n keys.1)).bind fun msg =>
          (ProbComp.eval (encProg n keys.1 msg)).bind fun ct =>
            PMF.pure (decide (decFn keys.2 ct ≠ msg))).toOuterMeasure {true} ≤
        ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add
      (ProbComp.eval (textbookKeyGen gen n)) _
      {keys | ¬ ∃ k : KeyDesc,
        keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q))}
      {true} 0 fun keys _ hvalid => ?_).trans
      (by simpa only [add_zero] using toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le gen n)
    rw [Set.mem_ofPred_eq, not_not] at hvalid
    obtain ⟨k, rfl⟩ := hvalid
    rw [PMF.toOuterMeasure_apply_singleton]
    refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun msg _ =>
      Cslib.Probability.PMF.bind_apply_le_on_support _ fun ct hct => ?_
    dsimp only at hct ⊢
    rw [hcorrect k msg hct]
    simp only [ne_eq, not_true_eq_false, decide_false,
      PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, le_rfl]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hbind).trans_eq (ENNReal.toNNReal_coe _)

/-- Concrete single-bit adaptive decryption-error bound for `textbookKeyGen gen`: for any resource
predicate `Within` and any plaintext-choosing program `chooseMsg`, decryption error is at most
`1 / 2 ^ n`. -/
theorem succWithin_textbookDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc) {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop) :
    Game.SuccWithin (textbookDecryptErrorGame gen) Within (fun n _ => (1 : ℝ≥0) / 2 ^ n) := by
  intro n r chooseMsg hw
  have hbne : ∀ a b : Bool, (a != b) = decide (a ≠ b) := by decide
  simpa only [textbookDecryptErrorGame, hbne] using
    succWithin_roundTripErrorGame encrypt decrypt gen
      (fun k m _ hct => k.decrypt_encrypt m hct) Within n r chooseMsg hw

/-- Concrete bitwise multi-bit adaptive decryption-error bound for `textbookKeyGen gen`: for any
resource predicate `Within` and any word-choosing program `chooseWord`, decryption error is at
most `1 / 2 ^ n`. -/
theorem succWithin_textbookWordDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → List Bool → ProbComp (List Bool)) → Prop) :
    Game.SuccWithin (textbookWordDecryptErrorGame gen) Within
      (fun n _ => (1 : ℝ≥0) / 2 ^ n) :=
  succWithin_roundTripErrorGame encryptWord decryptWord gen
    (fun k bits _ hct =>
      Encryption.bitwiseDecrypt_bitwiseEncrypt (fun b _ h => k.decrypt_encrypt b h) bits hct)
    Within

/-! ### Conditional concrete IND-CPA reduction steps from QR -/

/-- Conditional algebraic step (helper only, not [KatzLindell2020] Theorem 15.29 itself; after
[KatzLindell2020], Section 15.4.4, Construction 15.28 and Theorem 15.29, locator not verified,
#5578). Reduces concrete single-bit IND-CPA of `(textbookKeyGen gen, encrypt)` to
`(SourceWithin, ε)` QR security relative to caller-supplied `gen` (#5293 §3), assuming a concrete
resource map `mapRes` and the reduction-admissibility hypothesis `hsub` on
`qrDistinguisher adversary`. For computational security under pointwise
`Game.IndistinguishableWithin` (#5285), `Within` must bound machine description size (bare
halting time collapses on fixed inputs because `qrRealGame` and `qrIdealGame` have disjoint
supports). -/
theorem indistinguishableWithin_textbookGame_of_reduction_within
    {gen : ℕ → ProbComp ModulusDesc}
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

/-- Conditional algebraic step (helper only, not [KatzLindell2020] Theorem 15.29 itself; after
[KatzLindell2020], Section 15.4.4, Exercise 15.12, locator not verified, #5578, with factor-2
lossy reduction). Reduces concrete bounded-word IND-CPA of `(textbookKeyGen gen, encryptWord)` on
`Encryption.validBoundedWords maxLen` to `(SourceWithin, ε)` QR security relative to
caller-supplied `gen` (#5293 §3), assuming `mapRes` and reduction admissibility `hsub` on
`qrWordDistinguisher maxLen adversary`. For computational security under pointwise
`Game.IndistinguishableWithin` (#5285), `Within` must bound machine description size. -/
theorem indistinguishableWithin_textbookWordGame_of_reduction_within (maxLen : ℕ → ℕ)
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

/-! ### Exact `= 1` attacks on quadratic-residue and `QNR_N^{-1}` public parameters -/

/-- Decryption-error game for a fixed key pair `(⟨p * q, z⟩, ⟨p, q⟩)` and plaintext chooser
`chooseMsg`. -/
noncomputable def fixedKeyDecryptErrorGame (d : ModulusDesc) (z : ℕ)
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
exact multi-bit IND-CPA advantage `1` at parameter `n` under `Encryption.publicKeyGameOn` on the
pure public key `⟨d.p * d.q, z⟩`. -/
theorem advantage_wordJacobiAttackAdversary_eq_one (maxLen : ℕ → ℕ) (d : ModulusDesc)
    (z : (ZMod (d.p * d.q))ˣ) (hz : z ∈ jacobiNegSet d.p d.q) (n : ℕ) (hlen : 1 ≤ maxLen n) :
    let pk := encProd encNat encNat (d.p * d.q, z.val.val)
    Game.advantage
      (Encryption.publicKeyGameOn (Encryption.validBoundedWords maxLen)
        (PMF.pure pk) encryptWord wordJacobiAttackAdversary false n)
      (Encryption.publicKeyGameOn (Encryption.validBoundedWords maxLen)
        (PMF.pure pk) encryptWord wordJacobiAttackAdversary true n) =
      1 := by
  intro pk
  have hrel (bit : Bool) :
      Encryption.publicKeyGameOn (Encryption.validBoundedWords maxLen)
        (PMF.pure pk) encryptWord wordJacobiAttackAdversary bit n =
      Encryption.publicKeyGame (PMF.pure pk) encrypt jacobiAttackAdversary bit n := by
    rw [Encryption.publicKeyGameOn, Encryption.publicKeyGame, Encryption.publicKeyGameOn]
    cases bit <;>
      simp only [pmf_norm, wordJacobiAttackAdversary, jacobiAttackAdversary,
        Encryption.ChoiceOut.msg₀, Encryption.ChoiceOut.msg₁, Encryption.ChoiceOut.state,
        Encryption.validBoundedWords, List.length_singleton, beq_self_eq_true,
        decide_eq_true hlen, Bool.true_and, Bool.false_eq_true, ↓reduceIte, encryptWord,
        encryptBits, List.mapM_cons, List.mapM_nil, frames_encList, List.map_cons, List.map_nil,
        List.headD_cons, encBits, Function.Embedding.refl_apply]
  rw [hrel false, hrel true]
  exact advantage_jacobiAttackAdversary_eq_one d z hz n

end Cslib.Crypto.GoldwasserMicali
