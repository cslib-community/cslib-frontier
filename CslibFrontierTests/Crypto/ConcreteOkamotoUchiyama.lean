/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.OkamotoUchiyama.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Word-level Okamoto–Uchiyama CCA Malleability and Factoring Attacks

Private regression tests for `CslibFrontier/Crypto/Computational/OkamotoUchiyama/Concrete.lean`:

1. Explicit valid `Desc` instance `d175` (`p = 5`, `q = 7`, `n = 175`, `g = 2`,
   `h = 2 ^ 175 mod 175`), key bit-length checks, and executable `decryptNat` evaluation.
2. Admissibility boundary check (`validMessages` accepts `(0, 1)` and rejects `(0, 5)` for
   `pk175`).
3. Concrete word-level decryption, `+ 1 mod 5` ciphertext malleability, and finite Phase-1
   word-oracle checks exercising `decryptOpt`, `cca2Phase1Oracle`, and `ccaFactorAdversary` on
   `(pk175, sk175)` with the serialized oracle reply `true :: encNat 3`.
4. Concrete `constGen175` instantiations (`isPPTOn_keyGen`, `decrypt_encrypt`,
   `decrypt_maulCiphertext`, `advantage_cca2GameOn_incrementAdversary`, and
   `succProbability_ccaFactorGame_ccaFactorAdversary_eq_one`).
-/

-- Lean v4.37.0-rc2's private-module linter rejects all-private test files lacking an exemption.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteOkamotoUchiyama

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.OkamotoUchiyama
open BalancedModulus Encryption Turing.MultiTapeTM

private theorem size_eq_three {m : ℕ} (h₁ : 2 ^ 2 ≤ m) (h₂ : m < 2 ^ 3) : m.size = 3 :=
  le_antisymm (Nat.size_le.mpr h₂) (Nat.lt_size.mpr h₁)

private def bp35 : BalancedModulus.Desc :=
  ⟨(5, 7), ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num,
    (size_eq_three (by norm_num) (by norm_num)).trans
      (size_eq_three (by norm_num) (by norm_num)).symm⟩⟩

private def d175 : OkamotoUchiyama.Desc :=
  ⟨⟨bp35, 2⟩, ⟨by decide, ⟨by decide, by decide⟩⟩⟩

private def pk175 : List Bool :=
  encProd encNat (encProd encNat encNat) (d175.modulus, d175.gVal, d175.publicH)

private def sk175 : List Bool :=
  encProd encNat encNat (d175.p, d175.gVal)

example : d175.modulus = 175 := rfl

example : (175).size = 8 := by decide

example : ((175 : ℕ).size + 2) / 3 = 3 := by decide

example : decryptNat 5 2 (powMod 175 2 3 * powMod 175 (d175.publicH) 4 % 175) = 3 := by decide

example : validMessages 0 pk175 0 1 = true := by
  simp only [validMessages, pk175, undelimit_encProd, ofBits_encNat]
  decide

example : validMessages 0 pk175 0 5 = false := by
  simp only [validMessages, pk175, undelimit_encProd, ofBits_encNat]
  decide

example :
    decryptOpt 0 sk175 (encNat (powMod 175 2 3)) = some (encNat 3) ∧
      decryptOpt 0 sk175 (maulCiphertext pk175 (encNat (powMod 175 2 3))) = some (encNat 4) := by
  decide

example :
    encSilentOption encBits (decryptOpt 0 sk175 (encNat (powMod 175 2 8))) = true :: encNat 3 ∧
      (encSilentOption encBits (decryptOpt 0 sk175 (encNat (powMod 175 2 8)))).length ≤
        pk175.length + 1 := by
  decide

example :
    ProbComp.eval ((cca2Phase1Oracle encBits decryptOpt 0 sk175
      ((), encNat (powMod 175 2 8))).run ()) =
      PMF.pure (true :: encNat 3, ()) := by
  simp only [cca2Phase1Oracle, StateT.run, ProbComp.eval_pure]
  congr 1

example :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase1Oracle encBits decryptOpt 0 sk175))
      (ccaFactorAdversary 0 pk175)).run ()) =
      PMF.pure ((5, 35), ()) := by
  simp only [ccaFactorAdversary, runWith_norm, pmf_norm, pk175, undelimit_encProd,
    dropDelimited_encProd, ofBits_encNat, cca2Phase1Oracle]
  congr 1

private def constGen175 : ℕ → ProbComp OkamotoUchiyama.Desc :=
  fun _ => pure d175

private theorem isPPTOn_constGen175 :
    IsPPTOn encUnary OkamotoUchiyama.encDesc constGen175 :=
  (ComputableInPolyTime.const _).isPPTOn

private theorem mem_support_keyGen_175 (n : ℕ) :
    (pk175, sk175) ∈ (ProbComp.eval (OkamotoUchiyama.keyGen constGen175 n)).support := by
  simp only [OkamotoUchiyama.keyGen, constGen175, pk175, sk175, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, PMF.support_pure, Set.mem_singleton_iff]

example : IsPPTOn encUnary (encProd encBits encBits) (OkamotoUchiyama.keyGen constGen175) :=
  OkamotoUchiyama.isPPTOn_keyGen isPPTOn_constGen175

example (n : ℕ) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (OkamotoUchiyama.encrypt n pk175 3)).support) :
    OkamotoUchiyama.decrypt sk175 ct = encNat 3 ∧
      OkamotoUchiyama.decrypt sk175 (maulCiphertext pk175 ct) = encNat 4 := by
  have hm : 2 * 3 ^ 3 < ofBits (undelimit pk175) := by
    rw [pk175, undelimit_encProd, ofBits_encNat]
    decide
  have hdec := OkamotoUchiyama.decrypt_encrypt (mem_support_keyGen_175 n) hm hct
  have hmaul := OkamotoUchiyama.decrypt_maulCiphertext (mem_support_keyGen_175 n) hct
  dsimp only [pk175, sk175] at hdec hmaul
  simp only [undelimit_encProd, ofBits_encNat,
    show (3 + 1) % d175.p = 4 from by decide] at hmaul
  exact ⟨hdec, hmaul⟩

example (n : ℕ) :
    Game.advantage
        (ProbComp.eval (cca2GameOn validMessages encBits (OkamotoUchiyama.keyGen constGen175)
          OkamotoUchiyama.encrypt decryptOpt incrementAdversary false n))
        (ProbComp.eval (cca2GameOn validMessages encBits (OkamotoUchiyama.keyGen constGen175)
          OkamotoUchiyama.encrypt decryptOpt incrementAdversary true n)) = 1 ∧
      Game.succProbability (ccaFactorGame constGen175 ccaFactorAdversary n) = 1 :=
  ⟨advantage_cca2GameOn_incrementAdversary constGen175 n,
    succProbability_ccaFactorGame_ccaFactorAdversary_eq_one constGen175 n⟩

end CslibFrontierTests.Crypto.ConcreteOkamotoUchiyama
