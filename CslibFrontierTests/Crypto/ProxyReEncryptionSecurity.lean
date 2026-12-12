/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.ProxyReEncryption.Security
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontierTests.Crypto.Pairing

/-!
# Proxy re-encryption concrete instances, word-level checks, and `InvDBDH` nonvacuity

An ordinary private `module` client of `CslibFrontier.Crypto.Computational.ProxyReEncryption` and
`CslibFrontier.Crypto.Computational.ProxyReEncryption.Security`:

1. **Algebraic concrete instances (`BBS` over `ZMod 7`, `AFGH` and `zeroPairing11` over
   `ZMod 11`):** executability, wrong-key/zero-key boundary witnesses, and degenerate zero-pairing
   check via `decide +kernel`.
2. **Word-level correctness and collusion checks over `ZMod 7`:** exercises `BBS` and `AFGH`
   re-keying, re-encryption, decryption, and delegatee-proxy weak-key recovery.
3. **Nonvacuity witness (`not_invDBDH_const`):** proves that `InvDBDH` fails on every constant
   fixed-group setup law `fun _ => PMF.pure d`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ProxyReEncryptionSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.ProxyReEncryption Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped ENNReal NNReal

/-! ### 1. Algebraic `BBS` (`ZMod 7`) and `AFGH` (`ZMod 11`) instances -/

private def pk7 (a : ZMod 7) : ZMod 7 := a • (3 : ZMod 7)

/-- Bidirectional `BBS` over `ZMod 7`: re-encryption round-trip, wrong-key mismatch, and zero-key
degeneracy (`a ≠ 0` cannot be dropped). -/
example :
    BBS.dec (q := 7) 5 (BBS.reEnc (BBS.rk (2 : ZMod 7) 5) (BBS.enc (q := 7) 3 (pk7 2) 4 6)) = 4 ∧
      BBS.dec (q := 7) 5 (BBS.enc (q := 7) 3 (pk7 2) 4 6) = 5 ∧
      pk7 0 = 0 ∧ (∀ m r : ZMod 7, (BBS.enc 3 (pk7 0) m r).fst = 0) ∧
      BBS.dec (q := 7) 0 (BBS.enc (q := 7) 3 (pk7 0) 4 6) = 1 ∧ BBS.rk (0 : ZMod 7) 5 = 0 := by
  decide +kernel

/-- `G = GT = ZMod 11` with multiplication as the pairing and generator `2`, so `Z = 4`. -/
private def afgh11 : AFGH.Params 11 (ZMod 11) (ZMod 11) where
  g := 2
  pair := LinearMap.mul (ZMod 11) (ZMod 11)

private def pk11 (a : ZMod 11) : ZMod 11 := a • afgh11.g

private def zeroPairing11 : AFGH.Params 11 (ZMod 11) (ZMod 11) :=
  { afgh11 with pair := 0 }

/-- Unidirectional `AFGH` over `ZMod 11`: target generator and re-key check, zero-key witness at
level 2, and degenerate zero-pairing check (correctness still holds while hiding fails). -/
example :
    afgh11.Z = 4 ∧ afgh11.rk 3 5 = 7 ∧ afgh11.dec2 0 (afgh11.enc2 (pk11 0) 5 2) = 2 ∧
      (∀ m r : ZMod 11, (zeroPairing11.enc2 (pk11 3) m r).snd = m) ∧
      ∀ m r : ZMod 11,
        BBS.dec (q := 11) 5 (zeroPairing11.reEnc (zeroPairing11.rk 3 5)
          (zeroPairing11.enc2 (pk11 3) m r)) = m := by
  decide +kernel

/-! ### 2. Concrete word-level PRE and collusion checks over `ZMod 7` -/

private abbrev d7Const : ℕ → PrimeDesc := fun _ => d7

private theorem primeSMul_bits (p : PrimeDesc) (a : ℕ) (x : ZMod p.val) :
    primeSMul (p, a, x.val.bits) = ((a : ZMod p.val) • x).val.bits :=
  primeFields.smul_encode p a x

private theorem primePairEncoded_bits (p : PrimeDesc) (x y : ZMod p.val) :
    primePairEncoded (p, x.val.bits, y.val.bits) = (primePairing.pair p x y).val.bits :=
  primePairing.pairEncoded_encode p x y

private theorem wordSub_primeFields_bits (p : PrimeDesc) (y x : ZMod p.val) :
    primeFields.wordSub p y.val.bits x.val.bits = (y - x).val.bits :=
  primeFields.wordSub_encode p y x

private theorem wordSub_primeSelf_bits (p : PrimeDesc) (y x : ZMod p.val) :
    primeFields.self.toFamily.wordSub p y.val.bits x.val.bits = (y - x).val.bits :=
  primePairing.GT.toFamily.wordSub_encode p y x

private theorem modInv_two_seven : BinaryGcd.modInv 2 7 = 4 := by
  rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
  decide +kernel

private theorem modInv_five_seven : BinaryGcd.modInv 5 7 = 3 := by
  rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
  decide +kernel

private theorem undelimit_encProd_bits (a b : List Bool) :
    undelimit (encProd encBits encBits (a, b)) = a := by
  simp only [encProd_apply, encBits_apply, undelimit_delimit_append]

private theorem dropDelimited_encProd_bits (a b : List Bool) :
    dropDelimited (encProd encBits encBits (a, b)) = b := by
  simp only [encProd_apply, encBits_apply, dropDelimited_delimit_append]

-- Concrete `BBS` re-keying, encoded re-encryption, and decryption over `ZMod 7` (`skA = 2`,
-- `skB = 5`, randomness `r = 2`, message `m = 4` -> `c₁ = 4`, `c₂ = 6`).
example :
    let skA := Nat.bits 2
    let skB := Nat.bits 5
    let rk := BBS.bbsReKeyGen primeFields d7Const 0 skA skB
    let ct := encProd encBits encBits ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits)
    rk = Nat.bits 6 ∧
      BBS.bbsDecryptEncoded primeFields d7Const 0 skA ct = Nat.bits 4 ∧
      BBS.bbsDecryptEncoded primeFields d7Const 0 skB
        (BBS.bbsReEncrypt primeFields d7Const 0 rk ct) = Nat.bits 4 := by
  have hrk : BBS.bbsReKeyGen primeFields d7Const 0 (Nat.bits 2) (Nat.bits 5) = Nat.bits 6 := by
    dsimp only [BBS.bbsReKeyGen, d7Const]
    rw [ofBits_bits, ofBits_bits, modInv_two_seven]
    decide
  refine ⟨hrk, ?_, ?_⟩
  · dsimp only [BBS.bbsDecryptEncoded, d7Const]
    rw [ofBits_bits, modInv_two_seven, undelimit_encProd_bits, dropDelimited_encProd_bits,
      primeSMul_bits, wordSub_primeFields_bits]
    rw [show ((6 : ZMod 7) - ((4 : ℕ) : ZMod 7) • (4 : ZMod 7)) = (4 : ZMod 7) by decide +kernel]
    decide
  · dsimp only [BBS.bbsDecryptEncoded, BBS.bbsReEncrypt, d7Const]
    rw [hrk, ofBits_bits, ofBits_bits, modInv_five_seven, undelimit_encProd_bits,
      dropDelimited_encProd_bits, undelimit_encProd_bits, dropDelimited_encProd_bits,
      primeSMul_bits, primeSMul_bits, wordSub_primeFields_bits,
      show ((6 : ZMod 7) - ((3 : ℕ) : ZMod 7) • ((6 : ℕ) : ZMod 7) • (4 : ZMod 7)) =
        (4 : ZMod 7) by decide +kernel]
    decide

-- Concrete `AFGH` level-2 decryption, level-2 -> level-1 re-encryption, and collusion weak-key
-- recovery over `primePairing` at `d7` (`skA = 2`, `skB = 5`, `r = 2`, `m = 3` -> `ct₂ = (4, 5)`).
example :
    let skA := Nat.bits 2
    let skB := Nat.bits 5
    let rk := AFGH.afghReKeyGen primePairing d7Const 0 skA skB
    let w := AFGH.afghColludeWeakKey primePairing d7Const 0 skB rk
    let ct₂ := encProd encBits encBits ((4 : ZMod 7).val.bits, (5 : ZMod 7).val.bits)
    rk = Nat.bits 6 ∧ w = Nat.bits 4 ∧
      AFGH.afghDecrypt₂Encoded primePairing d7Const 0 skA ct₂ = Nat.bits 3 ∧
      AFGH.afghDecrypt₁Encoded primePairing d7Const 0 skB
        (AFGH.afghReEncrypt primePairing d7Const 0 rk ct₂) = Nat.bits 3 ∧
      AFGH.afghDecrypt₂WeakEncoded primePairing d7Const 0 w ct₂ = Nat.bits 3 := by
  have hrk : AFGH.afghReKeyGen primePairing d7Const 0 (Nat.bits 2) (Nat.bits 5) = Nat.bits 6 := by
    dsimp only [AFGH.afghReKeyGen, d7Const]
    rw [ofBits_bits, ofBits_bits]
    change primeSMul (d7, BinaryGcd.modInv 2 7 * 5 % 7, (1 : ZMod 7).val.bits) = Nat.bits 6
    rw [modInv_two_seven, primeSMul_bits,
      show (((4 * 5 % 7 : ℕ) : ZMod 7) • (1 : ZMod 7)) = (6 : ZMod 7) by decide +kernel]
    decide
  have hw : AFGH.afghColludeWeakKey primePairing d7Const 0 (Nat.bits 5) (Nat.bits 6) =
      Nat.bits 4 := by
    dsimp only [AFGH.afghColludeWeakKey, d7Const]
    rw [ofBits_bits]
    change primeSMul (d7, BinaryGcd.modInv 5 7, (6 : ZMod 7).val.bits) = Nat.bits 4
    rw [modInv_five_seven, primeSMul_bits, show ((3 : ℕ) : ZMod 7) • (6 : ZMod 7) = (4 : ZMod 7) by
      decide +kernel]
    decide
  refine ⟨hrk, ?_, ?_, ?_, ?_⟩
  · rw [hrk]
    exact hw
  · dsimp only [AFGH.afghDecrypt₂Encoded, d7Const]
    rw [ofBits_bits]
    change primeFields.self.toFamily.wordSub d7 (dropDelimited _)
      (primeSMul (d7, BinaryGcd.modInv 2 7, primePairEncoded (d7, undelimit _,
        (1 : ZMod 7).val.bits))) = Nat.bits 3
    rw [modInv_two_seven, undelimit_encProd_bits, dropDelimited_encProd_bits, primePairEncoded_bits,
      primeSMul_bits, wordSub_primeSelf_bits, primePairing_pair_eq,
      show ((5 : ZMod 7) - ((4 : ℕ) : ZMod 7) • ((4 : ZMod 7) * 1)) = (3 : ZMod 7) by
        decide +kernel]
    decide
  · dsimp only [AFGH.afghDecrypt₁Encoded, BBS.bbsDecryptEncoded, AFGH.afghReEncrypt, d7Const]
    rw [hrk, ofBits_bits, undelimit_encProd_bits, dropDelimited_encProd_bits,
      undelimit_encProd_bits, dropDelimited_encProd_bits]
    change primeFields.self.toFamily.wordSub d7 (5 : ZMod 7).val.bits
      (primeSMul (d7, BinaryGcd.modInv 5 7, primePairEncoded (d7, (4 : ZMod 7).val.bits,
        (6 : ZMod 7).val.bits))) = Nat.bits 3
    rw [modInv_five_seven, primePairEncoded_bits, primeSMul_bits, wordSub_primeSelf_bits,
      primePairing_pair_eq,
      show ((5 : ZMod 7) - ((3 : ℕ) : ZMod 7) • ((4 : ZMod 7) * 6)) = (3 : ZMod 7) by
        decide +kernel]
    decide
  · dsimp only [AFGH.afghDecrypt₂WeakEncoded, d7Const]
    rw [hrk, hw, undelimit_encProd_bits, dropDelimited_encProd_bits]
    change primeFields.self.toFamily.wordSub d7 (5 : ZMod 7).val.bits
      (primePairEncoded (d7, (4 : ZMod 7).val.bits, (4 : ZMod 7).val.bits)) = Nat.bits 3
    rw [primePairEncoded_bits, wordSub_primeSelf_bits, primePairing_pair_eq,
      show ((5 : ZMod 7) - (4 : ZMod 7) * 4) = (3 : ZMod 7) by decide +kernel]
    decide

/-! ### 3. Nonvacuity witness for `InvDBDH` -/

/-- `InvDBDH` fails for every fixed pairing group `d` (`fun _ => PMF.pure d`), since `(order d)⁻¹`
is a positive constant and therefore not negligible. -/
private theorem not_invDBDH_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ InvDBDH P fun _ => PMF.pure d :=
  fun h => not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    h.negligible_inv_order

/-- External-`module` definitional unfolding witnesses confirming that all seven word-level `BBS`
and `AFGH` key-generation and encryption definitions in `ProxyReEncryption/Scheme.lean` are
`@[expose]`d to downstream modules. -/
example (F : PrimeOrderGroupFamily) (dF : ℕ → F.Desc)
    (P : PairingGroupFamily) (dP : ℕ → P.G₀.Desc) (n : ℕ) (pk m : List Bool) :
    (BBS.bbsKeyGen F dF n = do
        let a ← F.sampleNonzeroExp n (dF n)
        let pk' := encProd F.encDesc encBits
          (dF n, F.smul (dF n, a, F.encode (dF n) (F.generator (dF n))))
        return (pk', encNat a)) ∧
      (BBS.bbsEncryptEncoded F dF n pk m = do
        let r ← F.sampleExp n (dF n)
        let u := dropDelimited pk
        let c₁ := F.smul (dF n, r, u)
        let c₂ := F.add (dF n, m, F.smul (dF n, r, F.encode (dF n) (F.generator (dF n))))
        return encProd encBits encBits (c₁, c₂)) ∧
      (BBS.bbsPreKeyGen F dF n = do
        let keysA ← BBS.bbsKeyGen F dF n
        let keysB ← BBS.bbsKeyGen F dF n
        let rkAB := BBS.bbsReKeyGen F dF n keysA.2 keysB.2
        return (encPreTriple (keysA.1, keysB.1, rkAB),
          encProd encBits encBits (keysA.2, keysB.2))) ∧
      (AFGH.afghEncrypt₁Encoded P dP n pk m =
        BBS.bbsEncryptEncoded P.GT.toFamily dP n
          (encProd P.G₀.encDesc encBits
            (dP n, P.pairEncoded
              (dP n, dropDelimited pk, P.G₀.encode (dP n) (P.G₀.generator (dP n))))) m) ∧
      (AFGH.afghEncrypt₂Encoded P dP n pk m = do
        let r ← P.G₀.sampleExp n (dP n)
        let c₁ := P.G₀.smul (dP n, r, dropDelimited pk)
        let c₂ := P.GT.toFamily.add
          (dP n, m, P.GT.toFamily.smul
            (dP n, r, P.GT.toFamily.encode (dP n) (P.GT.generator (dP n))))
        return encProd encBits encBits (c₁, c₂)) ∧
      (AFGH.afghLevel1PreKeyGen P dP n = do
        let keysB ← AFGH.afghKeyGen P dP n
        let keysC ← AFGH.afghKeyGen P dP n
        let rkCB := AFGH.afghReKeyGen P dP n keysC.2 keysB.2
        return (encPreQuad (keysB.1, keysC.2, keysC.1, rkCB), keysB.2)) ∧
      (AFGH.afghLevel2PreKeyGen P dP n = do
        let keysA ← AFGH.afghKeyGen P dP n
        let keysB ← AFGH.afghKeyGen P dP n
        let rkAB := AFGH.afghReKeyGen P dP n keysA.2 keysB.2
        return (encPreTriple (keysA.1, keysB.1, rkAB),
          encProd encBits encBits (keysA.2, keysB.2))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.ProxyReEncryptionSecurity
