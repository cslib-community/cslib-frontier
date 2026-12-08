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
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Word-level Okamoto–Uchiyama CCA Malleability and Factoring Attacks

Private regression tests for `CslibFrontier/Crypto/Computational/OkamotoUchiyama/Concrete.lean`:

1. Explicit `Desc` instance `d175` (`p = 5`, `q = 7`, `n = 175`, `g = 2`, `h = 2 ^ 175 mod 175`),
   balanced-modulus bit-length checks, and executable `decryptNat` / `ccaFactor` checks by `decide`.
2. Admissibility boundary check (`validMessages` accepts `(0, 1)` and rejects `(0, 5)` for
   `n = 175`).
3. Uniform strict PPT certificates (`isPPTOn_keyGen`, `isPPTOn_encrypt`,
   `computableInPolyTime_decrypt`, `computableInPolyTime_maulCiphertext`,
   `isPPT_incrementAdversary`, `isOraclePPT_ccaFactorAdversary`,
   `isQueryBounded_ccaFactorAdversary`) on concrete generator `constGen175`.
4. Positive correctness (`decrypt_encrypt`), `+ 1 mod 5` malleability (`decrypt_maulCiphertext`),
   exact 1CCA advantage `1` (`advantage_cca2GameOn_incrementAdversary`), `INDCCA2On` and
   `INDCCA2InterleavedOn` refutations, and exact probability-`1` key-generating `1`-query CCA
   factoring recovery (`succProbability_ccaFactorGame_ccaFactorAdversary_eq_one`).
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
  ⟨bp35, 2, by decide, ⟨by decide, by decide⟩⟩

example : d175.modulus = 175 := rfl

example : (175).size = 8 := by decide

example : ((175 : ℕ).size + 2) / 3 = 3 := by decide

example : ccaFactor 5 7 2 (2 ^ 3) = 5 := by
  have : Fact d175.bp.p.Prime := ⟨d175.bp.prop.prime_fst⟩
  have : Fact d175.bp.q.Prime := ⟨d175.bp.prop.prime_snd⟩
  exact ccaFactor_eq_left d175.validKey (by decide) (by decide)

example : decryptNat 5 2 (powMod 175 2 3 * powMod 175 (d175.publicH) 4 % 175) = 3 := by decide

example : validMessages 0 (encProd encNat (encProd encNat encNat)
    (d175.modulus, d175.gVal, d175.publicH)) 0 1 = true := by
  simp only [validMessages, undelimit_encProd, ofBits_encNat]
  decide

example : validMessages 0 (encProd encNat (encProd encNat encNat)
    (d175.modulus, d175.gVal, d175.publicH)) 0 5 = false := by
  simp only [validMessages, undelimit_encProd, ofBits_encNat]
  decide

private def constGen175 : ℕ → ProbComp OkamotoUchiyama.Desc :=
  fun _ => pure d175

private theorem isPPTOn_constGen175 :
    IsPPTOn encUnary OkamotoUchiyama.encDesc constGen175 :=
  (ComputableInPolyTime.const _).isPPTOn

private theorem mem_support_keyGen_175 (n : ℕ) :
    (encProd encNat (encProd encNat encNat) (d175.modulus, d175.gVal, d175.publicH),
      encProd encNat encNat (d175.p, d175.gVal)) ∈
      (ProbComp.eval (OkamotoUchiyama.keyGen constGen175 n)).support := by
  simp only [OkamotoUchiyama.keyGen, constGen175, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind, PMF.support_pure, Set.mem_singleton_iff]

private theorem ou_scheme_and_cca_checks (n : ℕ) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (OkamotoUchiyama.encrypt n
      (encProd encNat (encProd encNat encNat)
        (d175.modulus, d175.gVal, d175.publicH)) 3)).support) :
    IsPPTOn encUnary (encProd encBits encBits) (OkamotoUchiyama.keyGen constGen175) ∧
      OkamotoUchiyama.decrypt (encProd encNat encNat (d175.p, d175.gVal)) ct = encNat 3 ∧
      OkamotoUchiyama.decrypt (encProd encNat encNat (d175.p, d175.gVal))
        (maulCiphertext
          (encProd encNat (encProd encNat encNat) (d175.modulus, d175.gVal, d175.publicH)) ct) =
        encNat 4 ∧
      Game.advantage
        (ProbComp.eval (cca2GameOn validMessages encBits (OkamotoUchiyama.keyGen constGen175)
          OkamotoUchiyama.encrypt decryptOpt incrementAdversary false n))
        (ProbComp.eval (cca2GameOn validMessages encBits (OkamotoUchiyama.keyGen constGen175)
          OkamotoUchiyama.encrypt decryptOpt incrementAdversary true n)) = 1 ∧
      ¬ INDCCA2On validMessages encNat encBits (OkamotoUchiyama.keyGen constGen175)
          OkamotoUchiyama.encrypt decryptOpt ∧
      ¬ INDCCA2InterleavedOn validMessages encNat encBits (OkamotoUchiyama.keyGen constGen175)
          OkamotoUchiyama.encrypt decryptOpt ∧
      Game.succProbability (ccaFactorGame constGen175 ccaFactorAdversary n) = 1 ∧
      (ccaFactorAdversary n
        (encProd encNat (encProd encNat encNat)
          (d175.modulus, d175.gVal, d175.publicH))).IsQueryBounded 1 ∧
      IsOraclePPT (Operation := Unit) (encProd encNat encNat) ccaFactorAdversary ∧
      IsPPTOn (encKeyedInput encNat) encBits (fun (k, pk, m) => OkamotoUchiyama.encrypt k pk m) ∧
      ComputableInPolyTime (fun x : List Bool × List Bool => OkamotoUchiyama.decrypt x.1 x.2)
        (encProd encBits encBits) encBits ∧
      ComputableInPolyTime (fun (pk, ct) => maulCiphertext pk ct)
        (encProd encBits encBits) encBits ∧
      incrementAdversary.IsPPT encNat := by
  have hm : 2 * 3 ^ 3 < ofBits (undelimit
      (encProd encNat (encProd encNat encNat) (d175.modulus, d175.gVal, d175.publicH))) := by
    rw [undelimit_encProd, ofBits_encNat]
    decide
  have hdec := OkamotoUchiyama.decrypt_encrypt (mem_support_keyGen_175 n) hm hct
  have hmaul := OkamotoUchiyama.decrypt_maulCiphertext (mem_support_keyGen_175 n) hct
  dsimp only at hdec hmaul
  simp only [undelimit_encProd, ofBits_encNat, show (3 + 1) % d175.p = 4 from by decide] at hmaul
  exact ⟨OkamotoUchiyama.isPPTOn_keyGen isPPTOn_constGen175, hdec, hmaul,
    advantage_cca2GameOn_incrementAdversary constGen175 n,
    not_indcca2On_okamotoUchiyama constGen175,
    not_indcca2InterleavedOn_okamotoUchiyama constGen175,
    succProbability_ccaFactorGame_ccaFactorAdversary_eq_one constGen175 n,
    isQueryBounded_ccaFactorAdversary n _, isOraclePPT_ccaFactorAdversary,
    isPPTOn_encrypt, computableInPolyTime_decrypt, computableInPolyTime_maulCiphertext,
    isPPT_incrementAdversary⟩

end CslibFrontierTests.Crypto.ConcreteOkamotoUchiyama
