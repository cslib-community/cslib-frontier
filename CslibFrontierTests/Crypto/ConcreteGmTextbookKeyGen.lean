/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for textbook Goldwasser–Micali key generation

Substantive finite instantiations of QNR rejection failure, adaptive decryption-error bounds,
`= 1` square-parameter decryption breaks, `= 1` single-bit and bounded-word Jacobi attacks,
and fixed-modulus Euler-criterion QR breaks from
`CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen.Concrete`.
All helper fixtures are `private` or theorem-local, and no test theorem assumes a refutable
hypothesis.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteGmTextbookKeyGen

open Cslib Cslib.Crypto Cslib.Crypto.GoldwasserMicali Cslib.Probability
open scoped NNReal

/-- Concrete QNR sampling failure bound (`p = 5`, `n = 1`) and textbook decryption-error bound on
modulus `65 = 5 * 13`. -/
theorem test_qnr_and_textbookDecryptError_d65 :
    let d : ModulusDesc := ⟨5, 13, by decide, by decide, by decide, by decide, by decide⟩
    Game.succProbability (qnrSampleFailGame 5 1) ≤ (1 : ℝ≥0) / 2 ^ (1 + 1) ∧
      Game.SuccWithin (textbookDecryptErrorGame fun _ => pure d)
        (fun _ (_ : Unit) chooseMsg => IsPPT Turing.MultiTapeTM.encBool chooseMsg)
        (fun n _ => (1 : ℝ≥0) / 2 ^ n) := by
  intro d
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨succProbability_qnrSampleFailGame_le (p := 5) (by decide) 1,
    succWithin_textbookDecryptErrorGame (fun _ => pure d) _⟩

/-- Exact `= 1` decryption failure when a quadratic residue `z = 4` is used in `65 = 5 * 13`,
refuting concrete `Game.SuccWithin`. -/
theorem test_fixedKeyDecryptError_square4 :
    let d : ModulusDesc := ⟨5, 13, by decide, by decide, by decide, by decide, by decide⟩
    Game.succProbability (fixedKeyDecryptErrorGame d 4 alwaysTrueMsg 2) = 1 ∧
      ¬ Game.SuccWithin (fixedKeyDecryptErrorGame d 4)
        (fun _ (_ : Unit) f => IsPPT Turing.MultiTapeTM.encBool f) (fun _ _ => 1 / 2) := by
  intro d
  have h4 : Nat.Coprime 4 (d.p * d.q) := by decide
  have h2 : Nat.Coprime 2 (d.p * d.q) := by decide
  have hsq : IsSquare (ZMod.unitOfCoprime 4 h4) := by
    refine ⟨ZMod.unitOfCoprime 2 h2, ?_⟩
    apply Units.ext
    simp only [Units.val_mul, ZMod.coe_unitOfCoprime]
    decide
  exact ⟨succProbability_fixedKeyDecryptErrorGame_of_isSquare d h4 hsq 2,
    not_succWithin_fixedKeyDecryptErrorGame_of_isSquare d h4 hsq (n := 2) (r := ())
      isPPT_alwaysTrueMsg (by norm_num)⟩

/-- Concrete `= 1` single-bit and bounded-word IND-CPA refutations on `21 = 3 * 7` for
`z = 2 ∈ jacobiNegSet 3 7`, plus exact `= 1` fixed-modulus QR break on `65 = 5 * 13`. -/
theorem test_jacobiNeg_d21_and_fixedModulusQR_d65 :
    let pk := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat
      (21, 2)
    let d : ModulusDesc := ⟨5, 13, by decide, by decide, by decide, by decide, by decide⟩
    ¬ Game.IndistinguishableWithin
        (fun adv k => ProbComp.eval
          (Encryption.game (fun _ => pure (pk, ([] : List Bool))) encrypt adv false k))
        (fun adv k => ProbComp.eval
          (Encryption.game (fun _ => pure (pk, ([] : List Bool))) encrypt adv true k))
        (fun _ (_ : Unit) adv => Encryption.Adversary.IsPPT adv) (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin
        (fun adv k => ProbComp.eval (Encryption.gameOn (Encryption.validBoundedWords (fun _ => 1))
          (fun _ => pure (pk, ([] : List Bool))) encryptWord adv false k))
        (fun adv k => ProbComp.eval (Encryption.gameOn (Encryption.validBoundedWords (fun _ => 1))
          (fun _ => pure (pk, ([] : List Bool))) encryptWord adv true k))
        (fun _ (_ : Unit) adv => Encryption.WordAdversary.IsPPT adv) (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin
        (qrRealGame fun _ => PMF.pure d)
        (qrIdealGame fun _ => PMF.pure d)
        (fun _ (_ : Unit) dist =>
          IsPPTOn encQRInput Turing.MultiTapeTM.encBool fun input => dist input.1 input.2)
        (fun _ _ => 1 / 2) := by
  intro pk d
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
  rw [hpk]
  refine ⟨?_, ?_, ?_⟩
  · exact not_indistinguishableWithin_jacobiNeg_single d21 badZ21
      hu2 [] (n := 1) (r := ()) jacobiAttackAdversary_isPPT (by norm_num)
  · exact not_indistinguishableWithin_jacobiNeg_word (fun _ => 1) d21 badZ21
      hu2 (n := 1) (r := ()) (by decide) isPPT_wordJacobiAttackAdversary
      (by norm_num)
  · exact not_indistinguishableWithin_qr_fixedModulus d (n := 1) (r := ())
      (isPPTOn_modEulerQRDistinguisher d.p d.q) (by norm_num)

end CslibFrontierTests.Crypto.ConcreteGmTextbookKeyGen
