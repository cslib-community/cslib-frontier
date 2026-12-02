/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.ShamirIBS

/-!
# Tests for Shamir Identity-Based Signatures

Concrete executable checks over `(ZMod 35)ˣ` (`N = 35 = 5 * 7`, `φ(35) = 24`, `e = d = 5`),
two-fork secret-key extraction, uniformity hypothesis non-vacuity, and negative boundary
witnesses for `Cslib.Crypto.Protocols.ShamirIBS`:

1. **Signing, verification, and two-fork extraction over `(ZMod 35)ˣ`:**
   valid `(idVal2, idVal2 ^ 5)` signing (`m = 4`), distinct-message two-fork extraction from
   shared commitment `t = r3 ^ 5` (`H35 1 t 1 = 1` vs `H35 1 t 3 = 3`) recovering `idVal2 ^ 5`,
   and `Signature` equality/inequality.
2. **Negative boundaries:**
   wrong identity key (`idVal3 ≠ idVal2`), wrong identity label (`2 ≠ 1`), tampered message and
   response, degenerate `idVal = 1` forgery (`⟨1, 1⟩`), non-coprime `e = 2` (`¬ Nat.Coprime 2 24`)
   commitment collision and non-unique responses (`⟨1, 1⟩` and `⟨1, -1⟩`), and repeated-exponent
   `c₁ = c₂` extraction failure (`m₁ = 1, m₂ = 8`).
3. **Uniformity hypothesis non-vacuity:** `Nat.Coprime 5 (Fintype.card (ZMod 35)ˣ)` and
   `Fintype.card (ZMod 35)ˣ = 24` for `map_sign_t_uniform`.
-/

namespace CslibFrontierTests.Crypto.ShamirIBS

open Cslib.Crypto.Protocols.ShamirIBS

public section

/-- Hash fixture `H35 id t m = (id + t.val.val + m) % 7 + 1` in `{1, ..., 7}`. -/
@[expose] def H35 (id : ℕ) (t : (ZMod 35)ˣ) (m : ℕ) : ℕ :=
  (id + t.val.val + m) % 7 + 1

/-- Identity unit `2` in `(ZMod 35)ˣ`. -/
@[expose] def idVal2 : (ZMod 35)ˣ :=
  ZMod.unitOfCoprime 2 (by decide)

/-- Distinct identity unit `3` in `(ZMod 35)ˣ`. -/
@[expose] def idVal3 : (ZMod 35)ˣ :=
  ZMod.unitOfCoprime 3 (by decide)

/-- Nonce unit `3` in `(ZMod 35)ˣ`. -/
@[expose] def r3 : (ZMod 35)ˣ :=
  ZMod.unitOfCoprime 3 (by decide)

/-- Executable completeness, `Signature` decidable equality, and two-fork extraction recovering
`idVal2 ^ 5` over `(ZMod 35)ˣ`. -/
theorem sign_verify_and_extract_zmod35 :
    Verify H35 5 1 idVal2 4 (sign H35 5 1 (idVal2 ^ 5) 4 r3) ∧
      sign H35 5 1 (idVal2 ^ 5) 1 r3 ≠ sign H35 5 1 (idVal2 ^ 5) 3 r3 ∧
      (sign H35 5 1 (idVal2 ^ 5) 1 r3).t = (sign H35 5 1 (idVal2 ^ 5) 3 r3).t ∧
      Verify H35 5 1 idVal2 1 (sign H35 5 1 (idVal2 ^ 5) 1 r3) ∧
      Verify H35 5 1 idVal2 3 (sign H35 5 1 (idVal2 ^ 5) 3 r3) ∧
      H35 1 (r3 ^ 5) 1 = 1 ∧
      H35 1 (r3 ^ 5) 3 = 3 ∧
      extractKey 5 1 3 (r3 ^ 5)
          (sign H35 5 1 (idVal2 ^ 5) 1 r3).s (sign H35 5 1 (idVal2 ^ 5) 3 r3).s =
        idVal2 ^ 5 ∧
      extractKey 5 1 3 (r3 ^ 5)
          (sign H35 5 1 (idVal2 ^ 5) 1 r3).s (sign H35 5 1 (idVal2 ^ 5) 3 r3).s ^ 5 =
        idVal2 := by
  have hA : Int.gcdA ((5 : ℕ) : ℤ) (((1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) = 1 := by
    simp only [Int.gcdA, Nat.gcdA, Nat.xgcd, Nat.xgcdAux.eq_def]
    rw [Nat.strongRec_eq]; norm_num [Nat.succ_eq_add_one]
    rw [Nat.strongRec_eq]; norm_num [Nat.succ_eq_add_one]
    rw [Nat.strongRec_eq]; norm_num [Nat.succ_eq_add_one]
    rw [Nat.strongRec_eq]
  have hB : Int.gcdB ((5 : ℕ) : ℤ) (((1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) = 2 := by
    have h := Int.gcd_eq_gcd_ab ((5 : ℕ) : ℤ) (((1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ))
    have hgcd : Int.gcd ((5 : ℕ) : ℤ) (((1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) = 1 := by decide
    rw [hgcd, hA] at h
    omega
  have hex : extractKey 5 1 3 (r3 ^ 5)
      (sign H35 5 1 (idVal2 ^ 5) 1 r3).s (sign H35 5 1 (idVal2 ^ 5) 3 r3).s = idVal2 ^ 5 := by
    rw [extractKey, hA, hB, zpow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
      pow_one, mul_inv_eq_iff_eq_mul, mul_pow, inv_pow, ← mul_assoc, ← mul_assoc,
      eq_mul_inv_iff_mul_eq]
    decide
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, hex,
    by rw [hex]; decide⟩

/-- Negative boundaries over `(ZMod 35)ˣ`: wrong key/identity/message/signature rejection,
degenerate `idVal = 1` trivial forgery `⟨1, 1⟩`, non-coprime `e = 2` commitment collision and
non-unique responses, and identical-hash `c₁ = c₂` extraction failure. -/
theorem negative_boundaries_zmod35 :
    ¬ Verify H35 5 1 idVal3 4 (sign H35 5 1 (idVal2 ^ 5) 4 r3) ∧
      ¬ Verify H35 5 2 idVal2 4 (sign H35 5 1 (idVal2 ^ 5) 4 r3) ∧
      ¬ Verify H35 5 1 idVal2 5 (sign H35 5 1 (idVal2 ^ 5) 4 r3) ∧
      ¬ Verify H35 5 1 idVal2 4
        ⟨(sign H35 5 1 (idVal2 ^ 5) 4 r3).t, (sign H35 5 1 (idVal2 ^ 5) 4 r3).s * idVal2⟩ ∧
      Verify H35 5 1 (1 : (ZMod 35)ˣ) 4 ⟨1, 1⟩ ∧
      ¬ Nat.Coprime 2 (35).totient ∧
      (1 : (ZMod 35)ˣ) ≠ (-1 : (ZMod 35)ˣ) ∧
      (sign H35 2 1 1 0 (1 : (ZMod 35)ˣ)).t = (sign H35 2 1 1 0 (-1 : (ZMod 35)ˣ)).t ∧
      Verify H35 2 1 (1 : (ZMod 35)ˣ) 0 ⟨1, 1⟩ ∧
      Verify H35 2 1 (1 : (ZMod 35)ˣ) 0 ⟨1, -1⟩ ∧
      H35 1 (r3 ^ 5) 1 = H35 1 (r3 ^ 5) 8 ∧
      extractKey 5 1 1 (r3 ^ 5)
          (sign H35 5 1 (idVal2 ^ 5) 1 r3).s (sign H35 5 1 (idVal2 ^ 5) 8 r3).s ^ 5 ≠
        idVal2 := by
  have hs : (sign H35 5 1 (idVal2 ^ 5) 1 r3).s = (sign H35 5 1 (idVal2 ^ 5) 8 r3).s := by
    decide
  have hA : Int.gcdA ((5 : ℕ) : ℤ) (((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = 1 := by
    have h := Int.gcd_eq_gcd_ab ((5 : ℕ) : ℤ) 0
    have hgcd : Int.gcd ((5 : ℕ) : ℤ) 0 = 5 := by decide
    rw [hgcd] at h
    rw [sub_self]
    omega
  have hfail : extractKey 5 1 1 (r3 ^ 5)
      (sign H35 5 1 (idVal2 ^ 5) 1 r3).s (sign H35 5 1 (idVal2 ^ 5) 8 r3).s ^ 5 ≠ idVal2 := by
    rw [extractKey, hA, hs, mul_inv_cancel, one_zpow, mul_one, zpow_one, pow_one, mul_pow,
      inv_pow, ne_eq, mul_inv_eq_iff_eq_mul]
    decide
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, hfail⟩

/-- Non-vacuity witness for `map_sign_t_uniform` on `(ZMod 35)ˣ` with `e = 5`. -/
example : Nat.Coprime 5 (Fintype.card (ZMod 35)ˣ) ∧ Fintype.card (ZMod 35)ˣ = 24 := by
  rw [ZMod.card_units_eq_totient]
  decide

end

end CslibFrontierTests.Crypto.ShamirIBS
