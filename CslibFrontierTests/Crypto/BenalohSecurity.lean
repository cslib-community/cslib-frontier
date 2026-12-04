/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.Benaloh.KeyGen
public import CslibFrontier.Crypto.Computational.Benaloh.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Security and Nonvacuity Tests for Benaloh Encryption

Tests for `CslibFrontier.Crypto.Computational.Benaloh.KeyGen` and
`CslibFrontier.Crypto.Computational.Benaloh.Security`:

* Concrete `PrimeResiduosityDesc` witnesses `desc21` (`p = 7`, `q = 3`, `r = 3`, exercising the
  `q = 3` boundary) and `desc35` (`p = 7`, `q = 5`, `r = 3`), with `decide` checks on residuosity,
  message admissibility, bounded decryption, and ciphertext multiplication.
* Client instantiations of `isPPTOn_keyGen`, `isPPTOn_encryptMsg`,
  `closeTo_decrypt_encryptMsg_keyGen`, `decrypt_mulCiphertexts`, `isPPTOn_hrDistinguisher`, and
  `advantage_benalohGameOn_le_higherResiduosity`.
* Nonvacuity theorem `not_higherResiduosityHard_const`: `HigherResiduosityHard` fails for every
  fixed `PrimeResiduosityDesc` via `HigherResiduosityHard.modulusFactoringHard`.
* Axiom-footprint verification via `#guard_msgs` / `#print axioms`.
-/

namespace CslibFrontierTests.Crypto.BenalohSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Benaloh
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete PrimeResiduosityDesc witnesses (`q = 3` boundary and `N = 35`) -/

/-- Minimal valid Benaloh descriptor `N = 7 * 3 = 21`, `r = 3`, exercising the `q = 3`
boundary of `2 < q`. -/
public def desc21 : PrimeResiduosityDesc where
  p := 7
  q := 3
  r := 3
  prime_p := by norm_num
  prime_q := by norm_num
  p_ne_q := by decide
  two_lt_q := by decide
  prime_r := by norm_num
  r_dvd_p_sub_one := ⟨2, by decide⟩
  coprime_r_p_div := by decide
  coprime_r_q_sub_one := by decide

/-- Small Benaloh descriptor `N = 7 * 5 = 35`, `r = 3`, `decExp = 8`. -/
public def desc35 : PrimeResiduosityDesc where
  p := 7
  q := 5
  r := 3
  prime_p := by norm_num
  prime_q := by norm_num
  p_ne_q := by decide
  two_lt_q := by decide
  prime_r := by norm_num
  r_dvd_p_sub_one := ⟨2, by decide⟩
  coprime_r_p_div := by decide
  coprime_r_q_sub_one := by decide

example : desc21.modulus = 21 := rfl
example : desc21.decExp = 4 := rfl
example : desc35.modulus = 35 := rfl
example : desc35.decExp = 8 := rfl

example : isNonRthResidue 21 4 2 = true := by decide
example : isNonRthResidue 21 4 8 = false := by decide
example : isNonRthResidue 35 8 2 = true := by decide

example : validMessages 0 (publicKey 21 3 2) 1 2 = true := by decide
example : validMessages 0 (publicKey 21 3 2) 2 3 = false := by decide

example :
    decrypt (secretKey 21 3 4 2)
      (encNat (powMod 21 2 2 * powMod 21 5 3 % 21)) = some 2 := by
  decide

example :
    decrypt (secretKey 35 3 8 2)
      (mulCiphertexts (publicKey 35 3 2)
        (encNat (powMod 35 2 1 * powMod 35 4 3 % 35))
        (encNat (powMod 35 2 2 * powMod 35 11 3 % 35))) = some 0 := by
  decide

/-! ### Client instantiations of PPT, correctness, homomorphism, and IND-CPA bound -/

/-- Constant `PrimeResiduosityDesc` generator always returning `d`. -/
public noncomputable def constGen (d : PrimeResiduosityDesc) :
    ℕ → ProbComp PrimeResiduosityDesc :=
  fun _ => pure d

public theorem isPPTOn_constGen (d : PrimeResiduosityDesc) :
    IsPPTOn encUnary PrimeResiduosityDesc.encPrimeResiduosityDesc (constGen d) :=
  (ComputableInPolyTime.const (encIn := encUnary)
    (encOut := PrimeResiduosityDesc.encPrimeResiduosityDesc) d).isPPTOn

example (d : PrimeResiduosityDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen (constGen d)) :=
  isPPTOn_keyGen (isPPTOn_constGen d)

example :
    IsPPTOn (encKeyedInput encNat) encBits
      (fun ⟨n, pk, m⟩ => encryptMsg n pk m) :=
  isPPTOn_encryptMsg

example (n m : ℕ) (hm : m < 3) :
    CloseTo
      (ProbComp.eval (do
        let keys ← keyGen (constGen desc21) n
        let ct ← encryptMsg n keys.1 m
        return decrypt keys.2 ct))
      (PMF.pure (some m)) ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) :=
  closeTo_decrypt_encryptMsg_keyGen (constGen desc21) n m fun d hd => by
    simp only [constGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ hm

example :
    decrypt (secretKey 21 3 4 2)
      (mulCiphertexts (publicKey 21 3 2) (encNat 2) (encNat 4)) = some 0 :=
  decrypt_mulCiphertexts desc21 (y := 2) (ct₁ := encNat 2) (ct₂ := encNat 4) (m₁ := 1) (m₂ := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Trivial constant adversary outputting challenge pair `(0, 1)` and always guessing `false`. -/
public noncomputable def dummyAdversary : Encryption.AdversaryOf ℕ where
  choose _ _ := pure ((0, 1), [])
  guess _ _ _ := pure false

public theorem isPPT_dummyAdversary : dummyAdversary.IsPPT encNat where
  choose := (ComputableInPolyTime.const (encIn := encProd encUnary encBits)
    (encOut := Encryption.encChoiceOut encNat) ((0, 1), [])).isPPTOn
  guess := (ComputableInPolyTime.const (encIn := Encryption.encGuessInput)
    (encOut := encBool) false).isPPTOn

example :
    IsPPTOn encHRInput encBool (fun ⟨n, ch⟩ => hrDistinguisher dummyAdversary n ch) :=
  isPPTOn_hrDistinguisher isPPT_dummyAdversary

example (n : ℕ) (hn : n ≤ 2) :
    Encryption.advantage
        (Encryption.gameOn validMessages (keyGen (constGen desc21)) encryptMsg dummyAdversary) n ≤
      3 * Game.advantage
        (hrRealGame (fun k => ProbComp.eval (constGen desc21 k))
          (hrDistinguisher dummyAdversary) n)
        (hrIdealGame (fun k => ProbComp.eval (constGen desc21 k))
          (hrDistinguisher dummyAdversary) n) +
      17 / 2 ^ n :=
  advantage_benalohGameOn_le_higherResiduosity
    (gen := constGen desc21) (n := n)
    (fun d hd => by
      simp only [constGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
      rw [hd]
      have hp : 2 ≤ desc21.p.size := by decide
      have hq : 2 ≤ desc21.q.size := by decide
      exact ⟨by omega, by omega⟩)
    dummyAdversary

/-! ### Nonvacuity of HigherResiduosityHard -/

/-- Factoring algorithm that outputs the fixed prime factors `(d.p, d.q)` of `d`. -/
public noncomputable def constFactoringAlg (d : PrimeResiduosityDesc) :
    ℕ → ℕ → ProbComp (ℕ × ℕ) :=
  fun _ _ => pure (d.p, d.q)

public theorem isPPTOn_constFactoringAlg (d : PrimeResiduosityDesc) :
    IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun ⟨n, nMod⟩ => constFactoringAlg d n nMod) :=
  (ComputableInPolyTime.const (encIn := encProd encUnary encNat)
    (encOut := encProd encNat encNat) (d.p, d.q)).isPPTOn

/-- **Nonvacuity of `HigherResiduosityHard`**: no fixed descriptor law
`fun _ => PMF.pure d` can satisfy `HigherResiduosityHard`, because the trivial factoring
algorithm returning `(d.p, d.q)` wins `modulusFactoringGame` with probability `1`. -/
public theorem not_higherResiduosityHard_const (d : PrimeResiduosityDesc) :
    ¬ HigherResiduosityHard (fun _ => PMF.pure d) := by
  intro h
  have hneg := h.modulusFactoringHard (constFactoringAlg d) (isPPTOn_constFactoringAlg d)
  have hone (n : ℕ) :
      Game.succProbability
        (modulusFactoringGame (fun _ => (PMF.pure d).map PrimeResiduosityDesc.modulus)
          (constFactoringAlg d) n) = 1 := by
    simp only [modulusFactoringGame, constFactoringAlg, PMF.pure_map, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind, ProbComp.eval_pure, Game.succProbability,
      PMF.pure_apply]
    have hw : 1 < d.p ∧ 1 < d.q ∧ True := ⟨d.prime_p.one_lt, d.prime_q.one_lt, trivial⟩
    simp only [decide_eq_true hw, ↓reduceIte, ENNReal.toNNReal_one]
  simp only [hone] at hneg
  exact not_negligible_const one_ne_zero hneg

/-! ### Axiom checks -/

/--
info: 'Cslib.Crypto.Benaloh.isPPTOn_keyGen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.Benaloh.isPPTOn_keyGen

/--
info: 'Cslib.Crypto.Benaloh.isPPTOn_encryptMsg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.Benaloh.isPPTOn_encryptMsg

/--
info: 'Cslib.Crypto.Benaloh.closeTo_decrypt_encryptMsg_keyGen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.Benaloh.closeTo_decrypt_encryptMsg_keyGen

/--
info: 'Cslib.Crypto.Benaloh.decrypt_mulCiphertexts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.Benaloh.decrypt_mulCiphertexts

/--
info: 'Cslib.Crypto.Benaloh.isPPTOn_hrDistinguisher' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.Benaloh.isPPTOn_hrDistinguisher

/--
info: 'Cslib.Crypto.Benaloh.HigherResiduosityHard.modulusFactoringHard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.Benaloh.HigherResiduosityHard.modulusFactoringHard

/--
info: 'Cslib.Crypto.Benaloh.advantage_benalohGameOn_le_higherResiduosity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.Benaloh.advantage_benalohGameOn_le_higherResiduosity

/--
info: 'Cslib.Crypto.Benaloh.indcpaOn_benaloh_of_higherResiduosityHard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.Benaloh.indcpaOn_benaloh_of_higherResiduosityHard

/--
info: 'CslibFrontierTests.Crypto.BenalohSecurity.not_higherResiduosityHard_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CslibFrontierTests.Crypto.BenalohSecurity.not_higherResiduosityHard_const

end CslibFrontierTests.Crypto.BenalohSecurity
