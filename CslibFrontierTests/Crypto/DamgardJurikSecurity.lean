/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.DamgardJurik.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for word-level Damgård–Jurik encryption and IND-CPA security

Concrete arithmetic checks for `s = 2` over the balanced modulus `N = 35 = 5 * 7` (`φ(35) = 24`,
`minFac 35 = 5 > 2`, plaintext space `ZMod 1225`, ciphertext space `ZMod 42875`), verifying
encryption, decryption, and additive homomorphism modulo `35 ^ 2` for plaintexts strictly larger
than `N = 35`. Nonvacuity checks verify that the efficiency, correctness, homomorphism, and
IND-CPA theorems apply to concrete generators and adversaries, and axiom guards confirm that all
headline results depend only on `[propext, Classical.choice, Quot.sound]`.
-/

public section

namespace CslibFrontierTests.Crypto.DamgardJurikSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DamgardJurik BalancedModulus
open Turing.MultiTapeTM

/-! ### Concrete arithmetic for `s = 2`, `N = 15 = 3 * 5` and `N = 35 = 5 * 7` -/

/-- Encrypting and decrypting `m = 17` (strictly above `N = 15`) under `s = 2`, by evaluation. -/
example : decryptNat 2 15 8 (ciphertext 2 15 17 2) = 17 := by decide

/-- Homomorphic addition without wraparound: `17 + 42 = 59 mod 225`, by evaluation. -/
example :
    decryptNat 2 15 8 (ciphertext 2 15 17 2 * ciphertext 2 15 42 7 % 15 ^ 3) = 59 := by
  decide

/-- Homomorphic addition with wraparound modulo `15 ^ 2 = 225`: `150 + 100 ≡ 25 (mod 225)`. -/
example :
    decryptNat 2 15 8 (ciphertext 2 15 150 2 * ciphertext 2 15 100 7 % 15 ^ 3) = 25 := by
  decide

/-- Concrete `N = 35 = 5 * 7`, `s = 2`, `m = 1000` (strictly above `35`): decryption recovers
`1000` via `decryptNat_eq`. -/
example : decryptNat 2 35 24 (ciphertext 2 35 1000 3) = 1000 := by
  have htot : (35 : ℕ).totient = 24 := by decide
  rw [← htot]
  exact (decryptNat_eq (s := 2) (N := 35) (m := 1000) (r := 3)
    (by norm_num) (by decide) (by norm_num) (by rw [htot]; decide) (by decide)
    (natCast_ciphertext (by decide) 2 1000 3)).trans (by decide)

/-! ### Valid balanced-modulus description and constant generator -/

private theorem size_eq_three {m : ℕ} (h₁ : 2 ^ 2 ≤ m) (h₂ : m < 2 ^ 3) : m.size = 3 :=
  le_antisymm (Nat.size_le.mpr h₂) (Nat.lt_size.mpr h₁)

/-- The balanced modulus `35 = 5 * 7` (both factors are 3-bit odd primes). -/
def d35 : Desc :=
  ⟨(5, 7), ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num,
    (size_eq_three (by norm_num) (by norm_num)).trans
      (size_eq_three (by norm_num) (by norm_num)).symm⟩⟩

example : d35.modulus = 35 := rfl

example : d35.totient = 24 := rfl

/-- The constant modulus generator outputting `d35`. -/
noncomputable def constGen : ℕ → ProbComp Desc := fun _ => pure d35

/-- The constant modulus generator is uniform strict PPT. -/
theorem isPPTOn_constGen : IsPPTOn encUnary encDesc constGen :=
  (ComputableInPolyTime.const _).isPPTOn

/-- Key generation, encryption, decryption, and homomorphic addition are certified efficient. -/
example : IsPPTOn encUnary (encProd encBits encBits) (keyGen constGen) :=
  isPPTOn_keyGen isPPTOn_constGen

example : IsPPTOn (encProd encUnary (encProd encBits encNat)) encBits
    (fun ⟨n, pk, m⟩ => encrypt 2 n pk m) :=
  isPPTOn_encrypt 2

example : ComputableInPolyTime (fun x : List Bool × List Bool => decrypt 2 x.1 x.2)
    (encProd encBits encBits) encBits :=
  computableInPolyTime_decrypt 2

example : ComputableInPolyTime (fun ⟨pk, ct₁, ct₂⟩ => addCiphertexts 2 pk ct₁ ct₂)
    (encProd encBits (encProd encBits encBits)) encBits :=
  computableInPolyTime_addCiphertexts 2

/-- The key pair `(35, ⟨35, 24⟩)` lies in the support of `keyGen constGen n`. -/
theorem mem_support_keyGen_constGen (n : ℕ) :
    (encNat 35, encProd encNat encNat (35, 24)) ∈
      (ProbComp.eval (keyGen constGen n)).support := by
  simp only [keyGen, constGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.support_pure, Set.mem_singleton_iff]
  rfl

/-- Every encryption of `1000` under `s = 2` and `N = 35` decrypts to `1000`. -/
example (n : ℕ) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt 2 n (encNat 35) 1000)).support) :
    decrypt 2 (encProd encNat encNat (35, 24)) ct = encNat 1000 :=
  decrypt_encrypt (gen := constGen) (s := 2) (by decide)
    (keys := (encNat 35, encProd encNat encNat (35, 24)))
    (mem_support_keyGen_constGen n)
    (by rw [ofBits_encNat]; norm_num)
    (by rw [ofBits_encNat]; decide) hct

/-- Combining encryptions of `800` and `600` under `s = 2`, `N = 35` decrypts to `175`. -/
example (n : ℕ) {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt 2 n (encNat 35) 800)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt 2 n (encNat 35) 600)).support) :
    decrypt 2 (encProd encNat encNat (35, 24)) (addCiphertexts 2 (encNat 35) ct₁ ct₂) =
      encNat 175 := by
  have h := decrypt_addCiphertexts (gen := constGen) (s := 2) (by decide)
    (keys := (encNat 35, encProd encNat encNat (35, 24)))
    (mem_support_keyGen_constGen n) (by rw [ofBits_encNat]; norm_num) hct₁ hct₂
  exact h.trans (by rw [ofBits_encNat]; rfl)

/-! ### Admissibility and IND-CPA reduction client -/

example : validMessages 2 0 (encNat 35) 500 1224 = true := by
  rw [validMessages, ofBits_encNat]
  decide

example : validMessages 2 0 (encNat 35) 500 1225 = false := by
  rw [validMessages, ofBits_encNat]
  decide

/-- Concrete PPT adversary challenging with `(0, 1000)` and guessing `true`. -/
noncomputable def constAdversary : Encryption.AdversaryOf ℕ where
  choose _ _ := pure ((0, 1000), [])
  guess _ _ _ := pure true

theorem constAdversary_isPPT : constAdversary.IsPPT encNat where
  choose := (ComputableInPolyTime.const _).isPPTOn
  guess := (ComputableInPolyTime.const true).isPPTOn

/-- Both hybrid DCR distinguishers (`k = 0, 1`) for `s = 2` are uniform strict PPT. -/
example (k : ℕ) (bit : Bool) :
    IsPPTOn encModulusChallengeInput encBool
      (fun input => dcrDistinguisher 2 k constAdversary bit input.1 input.2) :=
  isPPTOn_dcrDistinguisher 2 k constAdversary_isPPT bit

/-- Under standard `DCR`, `constAdversary` has negligible IND-CPA advantage for `s = 2`. -/
example {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    Negligible fun n => Game.advantage
      (ProbComp.eval
        (Encryption.gameOn (validMessages 2) (keyGen gen) (encrypt 2) constAdversary false n))
      (ProbComp.eval
        (Encryption.gameOn (validMessages 2) (keyGen gen) (encrypt 2) constAdversary true n)) :=
  DCR.indcpaOn_damgardJurik (s := 2) (by decide) hsize hDCR constAdversary constAdversary_isPPT

/-! ### Axiom guards for headline results -/

/--
info: 'Cslib.Crypto.DamgardJurik.unitsEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms unitsEquiv

/--
info: 'Cslib.Crypto.DamgardJurik.isPPTOn_keyGen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isPPTOn_keyGen

/--
info: 'Cslib.Crypto.DamgardJurik.isPPTOn_encrypt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isPPTOn_encrypt

/--
info: 'Cslib.Crypto.DamgardJurik.computableInPolyTime_decrypt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms computableInPolyTime_decrypt

/--
info: 'Cslib.Crypto.DamgardJurik.computableInPolyTime_addCiphertexts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms computableInPolyTime_addCiphertexts

/--
info: 'Cslib.Crypto.DamgardJurik.decrypt_encrypt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms decrypt_encrypt

/--
info: 'Cslib.Crypto.DamgardJurik.decrypt_addCiphertexts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms decrypt_addCiphertexts

/--
info: 'Cslib.Crypto.DamgardJurik.isPPTOn_dcrDistinguisher' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isPPTOn_dcrDistinguisher

/--
info: 'Cslib.Crypto.DamgardJurik.DCR.indcpaOn_damgardJurik' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DCR.indcpaOn_damgardJurik

end CslibFrontierTests.Crypto.DamgardJurikSecurity
