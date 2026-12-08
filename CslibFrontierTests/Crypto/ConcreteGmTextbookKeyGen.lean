/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module

import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen.Concrete
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for textbook Goldwasser–Micali key generation

Finite instantiations of QNR rejection failure, adaptive single-bit and multi-bit decryption-error
bounds, `= 1` square-parameter decryption breaks, `= 1` single-bit and bounded-word Jacobi attacks
for arbitrary secret keys `sk` (plus the `maxLen = 0` boundary), fixed-modulus `factorToQR` breaks,
and external unfolding of exposed attacker definitions in
`CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen.Concrete`.
All declarations are `private` with zero exported test definitions or refutable hypotheses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteGmTextbookKeyGen

open Cslib Cslib.Crypto Cslib.Crypto.GoldwasserMicali Cslib.Probability
open scoped NNReal

/-- Concrete singleton resource class admitting a fixed program/adversary `target` at every
parameter, without instantiating pointwise `Within` with uniform `IsPPT` (#5285). -/
private def singletonWithin {α : Type*} (target : α) : ℕ → Unit → α → Prop :=
  fun _ _ x => x = target

/-- External `module` check confirming exposed adversary definitions can be unfolded directly. -/
private example (n : ℕ) (pk ct state : List Bool) :
    alwaysTrueMsg n pk = pure true ∧
      wordJacobiAttackAdversary.choose n pk =
        pure (([false], [true]), Turing.MultiTapeTM.undelimit pk) ∧
      wordJacobiAttackAdversary.guess n state ct =
        pure (decide (jacobiSym
          (Turing.MultiTapeTM.ofBits ((Turing.MultiTapeTM.frames ct).headD []) : ℤ)
          (Turing.MultiTapeTM.ofBits state) = -1)) :=
  ⟨rfl, rfl, rfl⟩

/-- Concrete QNR sampling failure bound (`p = 5`, `n = 1`) and unconstrained statistical adaptive
decryption-error bounds (single-bit and multi-bit) on modulus `65 = 5 * 13`. -/
private theorem test_qnr_and_textbookDecryptError_d65 :
    let d : ModulusDesc := ⟨5, 13, by decide, by decide, by decide, by decide, by decide⟩
    Game.succProbability (qnrSampleFailGame 5 1) ≤ (1 : ℝ≥0) / 2 ^ (1 + 1) ∧
      Game.SuccWithin (textbookDecryptErrorGame fun _ => pure d)
        (fun _ (_ : Unit) _ => True) (fun n _ => (1 : ℝ≥0) / 2 ^ n) ∧
      Game.SuccWithin (textbookWordDecryptErrorGame fun _ => pure d)
        (fun _ (_ : Unit) _ => True) (fun n _ => (1 : ℝ≥0) / 2 ^ n) := by
  intro d
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨succProbability_qnrSampleFailGame_le (p := 5) (by decide) 1,
    succWithin_textbookDecryptErrorGame (fun _ => pure d) _,
    succWithin_textbookWordDecryptErrorGame (fun _ => pure d) _⟩

/-- Exact `= 1` decryption failure when a quadratic residue `z = 4` is used in `65 = 5 * 13`,
refuting concrete `Game.SuccWithin` over `singletonWithin alwaysTrueMsg`, alongside a separate
uniform strict-PPT check (`isPPT_alwaysTrueMsg`). -/
private theorem test_fixedKeyDecryptError_square4 :
    let d : ModulusDesc := ⟨5, 13, by decide, by decide, by decide, by decide, by decide⟩
    Probability.IsPPT Turing.MultiTapeTM.encBool alwaysTrueMsg ∧
      Game.succProbability (fixedKeyDecryptErrorGame d 4 alwaysTrueMsg 2) = 1 ∧
      ¬ Game.SuccWithin (fixedKeyDecryptErrorGame d 4)
        (singletonWithin alwaysTrueMsg) (fun _ _ => 1 / 2) := by
  intro d
  have h4 : Nat.Coprime 4 (d.p * d.q) := by decide
  have h2 : Nat.Coprime 2 (d.p * d.q) := by decide
  have hsq : IsSquare (ZMod.unitOfCoprime 4 h4) := by
    refine ⟨ZMod.unitOfCoprime 2 h2, ?_⟩
    apply Units.ext
    simp only [Units.val_mul, ZMod.coe_unitOfCoprime]
    decide
  refine ⟨isPPT_alwaysTrueMsg, succProbability_fixedKeyDecryptErrorGame_of_isSquare d h4 hsq 2,
    fun hsec => ?_⟩
  have hle := hsec 2 () alwaysTrueMsg rfl
  rw [succProbability_fixedKeyDecryptErrorGame_of_isSquare d h4 hsq 2] at hle
  exact not_le_of_gt (by norm_num : (1 / 2 : ℝ≥0) < 1) hle

/-- Constant factor-pair extractor for fixed-modulus QR refutation via `factorToQR`. -/
private def constFactors (p q : ℕ) : ℕ → ℕ → ProbComp (ℕ × ℕ) :=
  fun _ _ => pure (p, q)

/-- Concrete `= 1` single-bit and bounded-word IND-CPA refutations on `21 = 3 * 7` (`z = 2`,
arbitrary `sk : List Bool`, plus `maxLen = 0` boundary), alongside fixed-modulus `factorToQR` break
on `65 = 5 * 13` and separate uniform PPT checks. -/
private theorem test_jacobiNeg_d21_and_fixedModulusQR_d65 (sk : List Bool) :
    let pk := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat
      (21, 2)
    let d : ModulusDesc := ⟨5, 13, by decide, by decide, by decide, by decide, by decide⟩
    let qrDist := factorToQR (constFactors d.p d.q)
    jacobiAttackAdversary.IsPPT ∧
      wordJacobiAttackAdversary.IsPPT ∧
      IsPPTOn encQRInput Turing.MultiTapeTM.encBool (fun input => qrDist input.1 input.2) ∧
      ¬ Game.IndistinguishableWithin
          (fun adv k => ProbComp.eval
            (Encryption.game (fun _ => pure (pk, sk)) encrypt adv false k))
          (fun adv k => ProbComp.eval
            (Encryption.game (fun _ => pure (pk, sk)) encrypt adv true k))
          (singletonWithin jacobiAttackAdversary) (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin
          (fun adv k => ProbComp.eval (Encryption.gameOn (Encryption.validBoundedWords (fun _ => 1))
            (fun _ => pure (pk, sk)) encryptWord adv false k))
          (fun adv k => ProbComp.eval (Encryption.gameOn (Encryption.validBoundedWords (fun _ => 1))
            (fun _ => pure (pk, sk)) encryptWord adv true k))
          (singletonWithin wordJacobiAttackAdversary) (fun _ _ => 1 / 2) ∧
      Game.advantage
          (Encryption.publicKeyGameOn (Encryption.validBoundedWords (fun _ => 0))
            (PMF.pure pk) encryptWord wordJacobiAttackAdversary false 1)
          (Encryption.publicKeyGameOn (Encryption.validBoundedWords (fun _ => 0))
            (PMF.pure pk) encryptWord wordJacobiAttackAdversary true 1) = 0 ∧
      ¬ Game.IndistinguishableWithin
          (qrRealGame fun _ => PMF.pure d)
          (qrIdealGame fun _ => PMF.pure d)
          (singletonWithin qrDist) (fun _ _ => 1 / 2) := by
  intro pk d qrDist
  let d21 : ModulusDesc := ⟨3, 7, by decide, by decide, by decide, by decide, by decide⟩
  have : Fact (Nat.Prime d21.p) := ⟨d21.prime_p⟩
  have : Fact (Nat.Prime d21.q) := ⟨d21.prime_q⟩
  let badZ21 : (ZMod (d21.p * d21.q))ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hu2 : badZ21 ∈ jacobiNegSet d21.p d21.q := by
    simp only [jacobiNegSet, Finset.mem_filter, Finset.mem_univ, true_and]
    decide +revert
  have hpk :
      pk = Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat
        (d21.p * d21.q, badZ21.val.val) := by
    have hval : badZ21.val.val = 2 := by
      dsimp only [badZ21]
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
      decide
    have hm : d21.p * d21.q = 21 := by decide
    rw [hval, hm]
  have hF_ppt : IsPPTOn (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encNat)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
      (fun input => constFactors d.p d.q input.1 input.2) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.const (d.p, d.q)).isPPTOn
  refine ⟨jacobiAttackAdversary_isPPT, isPPT_wordJacobiAttackAdversary,
    isPPTOn_factorToQR hF_ppt, ?_, ?_, ?_, ?_⟩
  · intro hsec
    have hle := hsec 1 () jacobiAttackAdversary rfl
    dsimp only at hle
    rw [hpk, Encryption.eval_game_eq_publicKeyGame, Encryption.eval_game_eq_publicKeyGame] at hle
    simp only [ProbComp.eval_pure, PMF.pure_map] at hle
    rw [advantage_jacobiAttackAdversary_eq_one d21 badZ21 hu2 1] at hle
    exact not_le_of_gt (by norm_num : (1 / 2 : ℝ≥0) < 1) hle
  · intro hsec
    have hle := hsec 1 () wordJacobiAttackAdversary rfl
    dsimp only at hle
    rw [hpk, Encryption.eval_gameOn_eq_publicKeyGameOn,
      Encryption.eval_gameOn_eq_publicKeyGameOn] at hle
    simp only [ProbComp.eval_pure, PMF.pure_map] at hle
    have hadv := advantage_wordJacobiAttackAdversary_eq_one (fun _ => 1) d21 badZ21 hu2 1
      (by decide)
    dsimp only at hadv
    rw [hadv] at hle
    exact not_le_of_gt (by norm_num : (1 / 2 : ℝ≥0) < 1) hle
  · have hzero (bit : Bool) :
        Encryption.publicKeyGameOn (Encryption.validBoundedWords (fun _ => 0))
          (PMF.pure pk) encryptWord wordJacobiAttackAdversary bit 1 = PMF.pure false := by
      rw [Encryption.publicKeyGameOn]
      simp only [wordJacobiAttackAdversary, Encryption.validBoundedWords,
        Encryption.ChoiceOut.msg₀, Encryption.ChoiceOut.msg₁, ProbComp.eval_pure,
        PMF.monad_bind_eq_bind, PMF.pure_bind, List.length_singleton, beq_self_eq_true,
        Bool.true_and, decide_eq_false (by decide : ¬ 1 ≤ 0), Bool.false_eq_true, ↓reduceIte,
        PMF.bind_const, PMF.monad_pure_eq_pure]
    rw [hzero false, hzero true, Game.advantage_self]
  · intro hsec
    have hle := hsec 1 () qrDist rfl
    rw [advantage_qrGame_factorToQR] at hle
    have hev :
        modulusFactoringGame (fun k => (PMF.pure d).map ModulusDesc.modulus)
          (constFactors d.p d.q) 1 = PMF.pure true := by
      simp [modulusFactoringGame, constFactors, ModulusDesc.modulus, d.prime_p.one_lt,
        d.prime_q.one_lt]
    rw [hev] at hle
    have hsucc : Game.succProbability (PMF.pure true) = 1 := by
      simp [Game.succProbability]
    rw [hsucc] at hle
    exact not_le_of_gt (by norm_num : (1 / 2 : ℝ≥0) < 1) hle

end CslibFrontierTests.Crypto.ConcreteGmTextbookKeyGen
