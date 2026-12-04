/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: candidate

import CslibFrontier.Crypto.Computational.OkamotoUchiyama.Security
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Okamoto–Uchiyama Key Generation and Security

Concrete evaluation checks, bounded Bertrand witness satisfiability, positive PPT / correctness /
homomorphism / IND-CPA clients, non-vacuity (`not_pSubgroupHard_const`), and `#print axioms` guards
for `CslibFrontier.Crypto.Computational.OkamotoUchiyama.KeyGen` and
`CslibFrontier.Crypto.Computational.OkamotoUchiyama.Security`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OkamotoUchiyamaSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.OkamotoUchiyama
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete Modulus Instances and Executable Decision Checks -/

/-- Test modulus `N = 3 ^ 2 * 5 = 45`. -/
def d45 : ModulusDesc := ⟨3, 5, by norm_num, by norm_num, by decide, by decide, by decide⟩

/-- Test modulus `N = 5 ^ 2 * 7 = 175`. -/
def d175 : ModulusDesc := ⟨5, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩

example : modulus 3 5 = 45 ∧ modulus 5 7 = 175 := by decide

example :
    isValidBase 3 5 2 = true ∧
    isValidBase 3 5 17 = false ∧
    isValidBase 3 5 19 = false ∧
    isValidBase 5 7 2 = true := by decide

example :
    validMessages 0 (publicKeyOf 45 2 17) 0 44 = true ∧
    validMessages 0 (publicKeyOf 45 2 17) 45 0 = false := by decide

example :
    decrypt (secretKeyOf 3 2) (encNat (encryptNat 45 2 (powMod 45 2 45) 2 7)) = encNat 2 := by
  decide

example :
    decrypt (secretKeyOf 5 2)
      (mulCiphertexts (publicKeyOf 175 2 (powMod 175 2 175))
        (encNat (encryptNat 175 2 (powMod 175 2 175) 2 3))
        (encNat (encryptNat 175 2 (powMod 175 2 175) 1 5))) = encNat 3 := by
  decide

example :
    extractPrimeP 3 15 = 3 ∧
    extractPrimeP 15 3 = 3 ∧
    extractPrimeP 5 35 = 5 := by decide

example :
    extractPrimeP 9 5 = 3 ∧
    extractPrimeP 5 9 = 3 ∧
    extractPrimeP 25 7 = 5 ∧
    extractPrimeP 7 25 = 5 :=
  ⟨extractPrimeP_eq_p d45 (by decide) (by decide) (by decide),
   extractPrimeP_eq_p d45 (by decide) (by decide) (by decide),
   extractPrimeP_eq_p d175 (by decide) (by decide) (by decide),
   extractPrimeP_eq_p d175 (by decide) (by decide) (by decide)⟩

example :
    psEulerTest 45 17 3 15 = true ∧
    psEulerTest 45 17 3 14 = false := by decide

example :
    psEulerTest 45 19 9 5 = true ∧
    psEulerTest 45 2 9 5 = false := by
  have h95 : extractPrimeP 9 5 = 3 := extractPrimeP_eq_p d45 (by decide) (by decide) (by decide)
  simp only [psEulerTest, h95]
  decide

/-! ### Bounded Bertrand Prime Witness Satisfying `hsize` Unconditionally -/

/-- Unconditional Bertrand witness giving distinct odd primes `2 < p < q` with
`2 ^ n < p ≤ 2 ^ (n + 2)` and `q ≤ 2 ^ (n + 3)`, hence `n ≤ d.p.size`. -/
theorem exists_bounded_ouModulusDesc (n : ℕ) :
    ∃ d : ModulusDesc, n ≤ d.p.size ∧ d.p.size ≤ n + 3 ∧ d.q.size ≤ n + 4 := by
  let k := max 2 (2 ^ n)
  have hk_ne : k ≠ 0 := by omega
  obtain ⟨p, hp, hkp, hp2k⟩ := Nat.exists_prime_lt_and_le_two_mul k hk_ne
  obtain ⟨q, hq, hpq, hq2p⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hp2n : 2 ^ n < p := lt_of_le_of_lt (le_max_right 2 (2 ^ n)) hkp
  have hp_gt2 : 2 < p := lt_of_le_of_lt (le_max_left 2 (2 ^ n)) hkp
  have hq_gt2 : 2 < q := lt_trans hp_gt2 hpq
  have hk_le : k ≤ 2 * 2 ^ n := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  have hp_lt : p < 2 ^ (n + 3) := by
    calc p ≤ 2 * k := hp2k
      _ ≤ 2 * (2 * 2 ^ n) := Nat.mul_le_mul_left 2 hk_le
      _ = 2 ^ (n + 2) := by rw [pow_add]; ring
      _ < 2 ^ (n + 3) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hq_lt : q < 2 ^ (n + 4) := by
    calc q ≤ 2 * p := hq2p
      _ < 2 * 2 ^ (n + 3) := Nat.mul_lt_mul_of_pos_left hp_lt (by decide)
      _ = 2 ^ (n + 4) := by rw [pow_add]; ring
  refine ⟨⟨p, q, hp, hq, hpq.ne, hp_gt2, hq_gt2⟩, ?_, ?_, ?_⟩
  · exact (Nat.lt_size.mpr hp2n.le).le
  · exact Nat.size_le.mpr hp_lt
  · exact Nat.size_le.mpr hq_lt

/-- Noncomputable Bertrand modulus sampler witnessing joint satisfiability of `hsize`. -/
noncomputable def bertrandGen (n : ℕ) : ProbComp ModulusDesc :=
  pure (exists_bounded_ouModulusDesc n).choose

theorem size_bertrandGen (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (bertrandGen n)).support, n ≤ d.p.size := by
  intro d hd
  simp only [bertrandGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
  subst hd
  exact (exists_bounded_ouModulusDesc n).choose_spec.1

/-- At `bertrandGen`, `PSubgroupHard` is the sole premise of `PSubgroupHard.indcpaOn`. -/
theorem bertrand_indcpaOn (hPS : PSubgroupHard fun n => ProbComp.eval (bertrandGen n)) :
    Encryption.INDCPAOn validMessages encNat (keyGen bertrandGen) encryptMsg :=
  hPS.indcpaOn size_bertrandGen

/-! ### Positive PPT, Statistical Closeness, Correctness, and Client Instantiations -/

/-- Constant modulus generator returning `d45`. -/
noncomputable def constGen45 : ℕ → ProbComp ModulusDesc := fun _ => pure d45

/-- Constant modulus generator returning `d175`. -/
noncomputable def constGen175 : ℕ → ProbComp ModulusDesc := fun _ => pure d175

example : IsPPTOn encUnary (encProd encBits encBits) (keyGen constGen45) :=
  isPPTOn_keyGen (ComputableInPolyTime.const d45).isPPTOn

example :
    IsPPTOn (encProd encUnary (encProd encBits encNat)) encBits
      (fun p => encryptMsg p.1 p.2.1 p.2.2) :=
  isPPTOn_encryptMsg

example :
    ComputableInPolyTime (fun p : ℕ × List Bool × ℕ × ℕ => validMessages p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encBits (encProd encNat encNat))) encBool :=
  computableInPolyTime_validMessages

example :
    ComputableInPolyTime (fun p : List Bool × List Bool => decrypt p.1 p.2)
      (encProd encBits encBits) encBits :=
  computableInPolyTime_decrypt

example :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      mulCiphertexts p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) encBits :=
  computableInPolyTime_mulCiphertexts

example (n : ℕ) :
    CloseTo ((ProbComp.eval (keyGen constGen45 n)).map Prod.fst)
      (publicKeyLaw (fun k => ProbComp.eval (constGen45 k)) n)
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) :=
  closeTo_keyGen_publicKeyLaw constGen45 n

example (n : ℕ) {keys : List Bool × List Bool} {ct : List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen constGen45 n)).support)
    (hct : ct ∈ (ProbComp.eval (encryptMsg n keys.1 2)).support) :
    decrypt keys.2 ct = encNat 2 := by
  obtain ⟨d, hd, g, _, rfl⟩ := exists_of_mem_support_keyGen constGen45 n hkeys
  have hdeq : d = d45 := by simpa [constGen45] using hd
  subst hdeq
  exact decrypt_encryptMsg constGen45 n 2 hkeys hct (by simp [d45])

example (n : ℕ) :
    CloseTo
      (ProbComp.eval (do
        let keys ← keyGen constGen45 n
        let ct ← encryptMsg n keys.1 2
        return decrypt keys.2 ct))
      (PMF.pure (encNat 2)) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  refine closeTo_decrypt_encryptMsg_keyGen constGen45 n 2 fun d hd => ?_
  have hdeq : d = d45 := by simpa [constGen45] using hd
  subst hdeq
  decide

example (n : ℕ) {keys : List Bool × List Bool} {ct₁ ct₂ : List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen constGen175 n)).support)
    (hct₁ : ct₁ ∈ (ProbComp.eval (encryptMsg n keys.1 2)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encryptMsg n keys.1 1)).support) :
    decrypt keys.2 (mulCiphertexts keys.1 ct₁ ct₂) = encNat 3 := by
  obtain ⟨d, hd, g, _, rfl⟩ := exists_of_mem_support_keyGen constGen175 n hkeys
  have hdeq : d = d175 := by simpa [constGen175] using hd
  subst hdeq
  simpa [skPrimeP_secretKeyOf, d175] using
    decrypt_mulCiphertexts constGen175 n hkeys hct₁ hct₂

/-- Constant uniform strict-PPT IND-CPA adversary over natural number messages. -/
noncomputable def constNatAdversary : Encryption.AdversaryOf ℕ where
  choose _ _ := pure ((0, 1), [])
  guess _ _ _ := pure true

theorem constNatAdversary_isPPT : constNatAdversary.IsPPT encNat where
  choose := (ComputableInPolyTime.const (((0, 1), ([] : List Bool)))).isPPTOn
  guess := (ComputableInPolyTime.const true).isPPTOn

example (hPS : PSubgroupHard fun k => ProbComp.eval (bertrandGen k)) :
    Negligible fun n =>
      Encryption.advantage
        (Encryption.gameOn validMessages (keyGen bertrandGen) encryptMsg constNatAdversary) n :=
  bertrand_indcpaOn hPS constNatAdversary constNatAdversary_isPPT

example (n : ℕ) :
    Encryption.advantage
        (Encryption.gameOn validMessages (keyGen bertrandGen) encryptMsg constNatAdversary) n ≤
      Game.advantage
        (pSubgroupRealGame (fun k => ProbComp.eval (bertrandGen k))
          (ouDistinguisher constNatAdversary false) n)
        (pSubgroupIdealGame (fun k => ProbComp.eval (bertrandGen k))
          (ouDistinguisher constNatAdversary false) n) +
      Game.advantage
        (pSubgroupRealGame (fun k => ProbComp.eval (bertrandGen k))
          (ouDistinguisher constNatAdversary true) n)
        (pSubgroupIdealGame (fun k => ProbComp.eval (bertrandGen k))
          (ouDistinguisher constNatAdversary true) n) +
      7 / (2 : ℝ≥0) ^ n :=
  advantage_ouGameOn_le_pSubgroup (size_bertrandGen n) constNatAdversary

/-! ### Non-Vacuity: `PSubgroupHard` Fails on Constant Modulus Distributions -/

/-- `PSubgroupHard` is non-vacuous: any fixed modulus `d : ModulusDesc` fails `PSubgroupHard`
because `PSubgroupHard.modulusFactoringHard` would make factoring `modulus d.p d.q` hard. -/
theorem not_pSubgroupHard_const (d : ModulusDesc) : ¬ PSubgroupHard (fun _ => PMF.pure d) := by
  intro h
  have hfac := h.modulusFactoringHard
  have hneg := hfac (fun _ _ => pure (d.p, d.p * d.q))
    (ComputableInPolyTime.const (d.p, d.p * d.q)).isPPTOn
  have hp1 : 1 < d.p := d.prime_p.one_lt
  have hq1 : 1 < d.q := d.prime_q.one_lt
  have hpq1 : 1 < d.p * d.q := by nlinarith
  have hmul : d.p * (d.p * d.q) = modulus d.p d.q := by
    unfold modulus
    ring
  have heval (n : ℕ) :
      modulusFactoringGame (fun k => (PMF.pure d).map fun d' => modulus d'.p d'.q)
        (fun _ _ => pure (d.p, d.p * d.q)) n = PMF.pure true := by
    simp [modulusFactoringGame, hp1, hpq1, hmul]
  simp only [heval] at hneg
  exact not_negligible_const (by simp [Game.succProbability]) hneg

/-! ### Axiom Purity Guards -/

/--
info: 'Cslib.Crypto.OkamotoUchiyama.keyGen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.keyGen

/--
info: 'Cslib.Crypto.OkamotoUchiyama.encryptMsg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.encryptMsg

/--
info: 'Cslib.Crypto.OkamotoUchiyama.decrypt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.decrypt

/--
info: 'Cslib.Crypto.OkamotoUchiyama.mulCiphertexts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.mulCiphertexts

/--
info: 'Cslib.Crypto.OkamotoUchiyama.isPPTOn_keyGen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.isPPTOn_keyGen

/--
info: 'Cslib.Crypto.OkamotoUchiyama.isPPTOn_encryptMsg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.isPPTOn_encryptMsg

/--
info: 'Cslib.Crypto.OkamotoUchiyama.closeTo_keyGen_publicKeyLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.closeTo_keyGen_publicKeyLaw

/--
info: 'Cslib.Crypto.OkamotoUchiyama.decrypt_encryptMsg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.decrypt_encryptMsg

/--
info: 'Cslib.Crypto.OkamotoUchiyama.decrypt_mulCiphertexts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.decrypt_mulCiphertexts

/--
info: 'Cslib.Crypto.OkamotoUchiyama.PSubgroupHard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.PSubgroupHard

/--
info: 'Cslib.Crypto.OkamotoUchiyama.pSubgroupRealGame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.pSubgroupRealGame

/--
info: 'Cslib.Crypto.OkamotoUchiyama.pSubgroupIdealGame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.pSubgroupIdealGame

/--
info: 'Cslib.Crypto.OkamotoUchiyama.factorToPS' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.factorToPS

/--
info: 'Cslib.Crypto.OkamotoUchiyama.ouDistinguisher' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.ouDistinguisher

/--
info: 'Cslib.Crypto.OkamotoUchiyama.extractPrimeP_eq_p' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.extractPrimeP_eq_p

/--
info: 'Cslib.Crypto.OkamotoUchiyama.PSubgroupHard.modulusFactoringHard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.PSubgroupHard.modulusFactoringHard

/--
info: 'Cslib.Crypto.OkamotoUchiyama.advantage_ouGameOn_le_pSubgroup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.advantage_ouGameOn_le_pSubgroup

/--
info: 'Cslib.Crypto.OkamotoUchiyama.PSubgroupHard.indcpaOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.OkamotoUchiyama.PSubgroupHard.indcpaOn

end CslibFrontierTests.Crypto.OkamotoUchiyamaSecurity
