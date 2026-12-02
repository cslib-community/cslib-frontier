/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Protocols.Signcryption
public import Mathlib.Tactic.NormNum

/-!
# Tests for Algebraic Core of Zheng Signcryption (SDSS1 and SDSS2)

Executable `decide` checks, two-fork key extraction, exact `PMF` uniformity laws, and negative
boundary witnesses for `Cslib.Crypto.Protocols.Signcryption`:

1. **Completeness and `DecidableEq (Ciphertext _ _)` over `ZMod 7`:** `signcrypt1`/`unsigncrypt1`
   and `signcrypt2`/`unsigncrypt2` roundtrip (`some 4`) via both algebraic completeness theorems
   and `decide`, while distinguishing valid ciphertexts from tampered ones.
2. **Two-fork sender extraction over `ZMod 7`:** equal recovered keys on distinct messages `(4, 5)`
   recover the sender secret `xA = 3` via both `extractSK1` and `extractSK2` (`extractSK*_smul_eq`
   and `extractSK*_smul_eq_of_ne_r`).
3. **Marginal `PMF` uniformity (`ZMod 7` and `ZMod 6`):** `map_ephemeralKey_uniform` and
   `map_signcrypt1_ct_uniform` / `map_signcrypt2_ct_uniform` yield exact `(7 : ℝ≥0∞)⁻¹` masses over
   `ZMod 7` (independent of `m`), hold at `[NeZero 6]` for generator `yB = 1` over `ZMod 6`, and
   fail over `ZMod 6` for `yB = 2 ≠ 0` (collapsing `k • 2` away from `1`).
4. **Negative boundaries:** zero-denominator collapse (`m = 1` for `SDSS1`, `m = 6` for `SDSS2`),
   wrong recipient key (`xB' = 2 ≠ 5`), tampered `ct`/`r`/`s` rejection (`none`), and `g = 0` key
   degeneracy.
-/

namespace CslibFrontierTests.Crypto.Protocols.Signcryption

open Cslib.Crypto.Protocols.Signcryption
open Cslib.Probability
open scoped ENNReal

public section

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Toy hash function `H7 K m = 2 * K + m + 1` over `ZMod 7`. -/
@[expose] def hash7 (K m : ZMod 7) : ZMod 7 :=
  2 * K + m + 1

/-- Toy KDF `kdf7 K = 3 * K` over `ZMod 7`. -/
@[expose] def kdf7 (K : ZMod 7) : ZMod 7 :=
  3 * K

/-- Sample `SDSS1` ciphertext over `ZMod 7` (`g = 2`, `xA = 3`, `xB = 5`, `k = 5`, `m = 4`). -/
@[expose] def ct1Sample : Ciphertext (ZMod 7) 7 :=
  signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 4

/-- Sample `SDSS2` ciphertext over `ZMod 7` (`g = 2`, `xA = 3`, `xB = 5`, `k = 5`, `m = 4`). -/
@[expose] def ct2Sample : Ciphertext (ZMod 7) 7 :=
  signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 4

private theorem ct1Sample_eq : ct1Sample = ⟨0, 0, 4⟩ := by
  have hinv3 : (3 : ZMod 7)⁻¹ = 5 := inv_eq_of_mul_eq_one_right (by decide)
  dsimp only [ct1Sample, signcrypt1]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    show hash7 (5 * (5 * 2)) 4 = 0 by decide, zero_add, hinv3]
  decide

private theorem ct2Sample_eq : ct2Sample = ⟨0, 0, 5⟩ := by
  dsimp only [ct2Sample, signcrypt2]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    show hash7 (5 * (5 * 2)) 4 = 0 by decide, mul_zero, add_zero, inv_one]
  decide

/-- `SDSS1` and `SDSS2` completeness, recovered key check, and `Ciphertext` `DecidableEq` checks
over `ZMod 7`. -/
theorem sdss_completeness_and_decidable_eq :
    recoverKey1 (2 : ZMod 7) (3 • 2) 5 ct1Sample.r ct1Sample.s = (1 : ZMod 7) ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ct1Sample = some 4 ∧
      recoverKey2 (2 : ZMod 7) (3 • 2) 5 ct2Sample.r ct2Sample.s = (1 : ZMod 7) ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ct2Sample = some 4 ∧
      (ct1Sample = ⟨0, 0, 4⟩) ∧
      (ct1Sample ≠ ⟨0, 0, 5⟩) ∧
      (ct2Sample = ⟨0, 0, 5⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ct1Sample_eq, ?_, ct2Sample_eq⟩
  · exact (recoverKey1_signcrypt1 hash7 kdf7 (2 : ZMod 7) 3 5 5 4 (by decide)).trans (by decide)
  · exact unsigncrypt1_signcrypt1 hash7 kdf7 (2 : ZMod 7) 3 5 5 4 (by decide)
  · exact (recoverKey2_signcrypt2 hash7 kdf7 (2 : ZMod 7) 3 5 5 4 (by decide)).trans (by decide)
  · exact unsigncrypt2_signcrypt2 hash7 kdf7 (2 : ZMod 7) 3 5 5 4 (by decide)
  · rw [ct1Sample_eq]
    decide

/-- Two-fork extraction recovers `xA = 3` (`3 • 2 = 6`) for both `SDSS1` and `SDSS2` over
`ZMod 7`. -/
theorem two_fork_sender_extraction :
    extractSK1 (q := 7) 0 4 1 3 = 3 ∧
      extractSK1 (q := 7) 0 4 1 3 • (2 : ZMod 7) = 3 • 2 ∧
      extractSK2 (q := 7) 0 5 1 3 = 3 ∧
      extractSK2 (q := 7) 0 5 1 3 • (2 : ZMod 7) = 3 • 2 := by
  have hk1 : extractSK1 (q := 7) 0 4 1 3 = 3 := by
    rw [extractSK1, show (4 - 3 : ZMod 7) = 1 by decide, inv_one]
    decide
  have hk2 : extractSK2 (q := 7) 0 5 1 3 = 3 := by
    have hinv4 : (4 : ZMod 7)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
    rw [extractSK2, show (5 : ZMod 7) * 0 - 3 * 1 = 4 by decide, hinv4]
    decide
  refine ⟨hk1, ?_, hk2, ?_⟩
  · have h1 :
        recoverKey1 (q := 7) (2 : ZMod 7) (3 • 2) 5 0 4 =
          recoverKey1 (q := 7) 2 (3 • 2) 5 1 3 := by
      decide
    have hx := extractSK1_smul_eq (q := 7) (g := (2 : ZMod 7)) (yA := 3 • 2) (xB := 5)
      (r₁ := 0) (s₁ := 4) (r₂ := 1) (s₂ := 3) (by decide) (by decide) h1
    have hx' := extractSK1_smul_eq_of_ne_r (q := 7) (g := (2 : ZMod 7)) (yA := 3 • 2) (xB := 5)
      (r₁ := 0) (s₁ := 4) (r₂ := 1) (s₂ := 3) (by decide) (by decide) (by decide) (by decide) h1
    exact hx'.trans hx.symm |>.trans hx
  · have h2 :
        recoverKey2 (q := 7) (2 : ZMod 7) (3 • 2) 5 0 5 =
          recoverKey2 (q := 7) 2 (3 • 2) 5 1 3 := by
      decide
    have hx := extractSK2_smul_eq (q := 7) (g := (2 : ZMod 7)) (yA := 3 • 2) (xB := 5)
      (r₁ := 0) (s₁ := 5) (r₂ := 1) (s₂ := 3) (by decide) (by decide) h2
    have hx' := extractSK2_smul_eq_of_ne_r (q := 7) (g := (2 : ZMod 7)) (yA := 3 • 2) (xB := 5)
      (r₁ := 0) (s₁ := 5) (r₂ := 1) (s₂ := 3) (by decide) (by decide) (by decide) (by decide) h2
    exact hx'.trans hx.symm |>.trans hx

/-- Marginal `PMF` uniformity of `k • yB` and ciphertext payload `.ct` over prime `ZMod 7`,
alongside `[NeZero 6]` success (`yB = 1`) and composite-modulus failure (`yB = 2 ≠ 0`) over
`ZMod 6`. -/
theorem pmf_uniformity_and_zmod6_boundary :
    ((PMF.uniformOfFintype (ZMod 7)).map (· • (3 : ZMod 7))) 2 = (7 : ℝ≥0∞)⁻¹ ∧
      ((PMF.uniformOfFintype (ZMod 7)).map
        (fun k => (signcrypt1 hash7 kdf7 (3 : ZMod 7) 3 k 4).ct)) =
          ((PMF.uniformOfFintype (ZMod 7)).map
            (fun k => (signcrypt2 hash7 kdf7 (3 : ZMod 7) 3 k 5).ct)) ∧
      ((PMF.uniformOfFintype (ZMod 7)).map
        (fun k => (signcrypt1 hash7 kdf7 (3 : ZMod 7) 3 k 4).ct)) 0 = (7 : ℝ≥0∞)⁻¹ ∧
      ((PMF.uniformOfFintype (ZMod 6)).map
        (fun k => (signcrypt1 (fun _ _ => (0 : ZMod 6)) id (1 : ZMod 6) 1 k 4).ct)) 5 =
          (6 : ℝ≥0∞)⁻¹ ∧
      ((PMF.uniformOfFintype (ZMod 6)).map (· • (2 : ZMod 6))) 1 ≠
        PMF.uniformOfFintype (ZMod 6) 1 := by
  have heph7 : (PMF.uniformOfFintype (ZMod 7)).map (· • (3 : ZMod 7)) =
      PMF.uniformOfFintype (ZMod 7) :=
    map_ephemeralKey_uniform (q := 7) (G := ZMod 7) (ZMod.card 7) (by decide)
  have hkdf7 : (PMF.uniformOfFintype (ZMod 7)).map (fun k => kdf7 (k • (3 : ZMod 7))) =
      PMF.uniformOfFintype (ZMod 7) := by
    have hbij : Function.Bijective kdf7 :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b hab => by
          have hfin : ∀ x y : ZMod 7, kdf7 x = kdf7 y → x = y := by decide
          exact hfin a b hab, rfl⟩
    rw [show (fun k : ZMod 7 => kdf7 (k • (3 : ZMod 7))) = kdf7 ∘ (· • (3 : ZMod 7)) from rfl,
      ← PMF.map_comp, heph7]
    exact PMF.uniformOfFintype_map_addHom
      ⟨⟨kdf7, by decide⟩, fun a b => by simp only [kdf7, mul_add]⟩ hbij.surjective
  have hct1 := map_signcrypt1_ct_uniform hash7 kdf7 (3 : ZMod 7) 3 4 hkdf7
  have hct2 := map_signcrypt2_ct_uniform hash7 kdf7 (3 : ZMod 7) 3 5 hkdf7
  have hkdf6 : (PMF.uniformOfFintype (ZMod 6)).map (fun k => id (k • (1 : ZMod 6))) =
      PMF.uniformOfFintype (ZMod 6) := by
    simp only [smul_eq_mul, mul_one, id_eq]
    exact PMF.map_id _
  have hct6 := map_signcrypt1_ct_uniform (fun (_ _ : ZMod 6) => (0 : ZMod 6)) id
    (1 : ZMod 6) 1 4 hkdf6
  have hne6 : ((PMF.uniformOfFintype (ZMod 6)).map (· • (2 : ZMod 6))) 1 = 0 := by
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : k • (2 : ZMod 6) ≠ 1 := by
      have hfin : ∀ x : ZMod 6, x • (2 : ZMod 6) ≠ 1 := by decide
      exact hfin k
    simp only [hne.symm, ↓reduceIte]
  refine ⟨?_, hct1.trans hct2.symm, ?_, ?_, ?_⟩
  · rw [heph7, PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat]
  · rw [hct1, PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat]
  · rw [hct6, PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat]
  · rw [hne6, PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat]
    exact Ne.symm (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)

/-- Sharp negative boundaries: zero-denominator collapses (`m = 1` for `SDSS1`, `m = 6` for
`SDSS2`), wrong recipient key (`xB' = 2 ≠ 5`), tampered `ct`/`r`/`s`, and `g = 0` degeneracy. -/
theorem negative_boundaries :
    (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1).s = 0 ∧
      recoverKey1 (2 : ZMod 7) (3 • 2) 5
          (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1).r
          (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1).s = 0 ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1) = none ∧
      (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6).s = 0 ∧
      recoverKey2 (2 : ZMod 7) (3 • 2) 5
          (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6).r
          (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6).s = 0 ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6) = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 2 ct1Sample = none ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 2 ct2Sample = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨ct1Sample.ct + 1, ct1Sample.r, ct1Sample.s⟩ = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨ct1Sample.ct, ct1Sample.r + 1, ct1Sample.s⟩ = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨ct1Sample.ct, ct1Sample.r, ct1Sample.s + 1⟩ = none ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ⟨ct2Sample.ct + 1, ct2Sample.r, ct2Sample.s⟩ = none ∧
      ((3 : ZMod 7) • (0 : ZMod 7) = (5 : ZMod 7) • (0 : ZMod 7)) ∧
      recoverKey1 (0 : ZMod 7) (3 • 0) 5 ct1Sample.r ct1Sample.s = 0 := by
  have hz1 := recoverKey1_signcrypt1_of_den_eq_zero hash7 kdf7 (2 : ZMod 7) (3 • 2)
    (5 • (2 : ZMod 7)) 3 5 5 1 (by decide)
  have hz2 := recoverKey2_signcrypt2_of_den_eq_zero hash7 kdf7 (2 : ZMod 7) (3 • 2)
    (5 • (2 : ZMod 7)) 3 5 5 6 (by decide)
  refine ⟨hz1.left, hz1.right, ?_, hz2.left, hz2.right, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by decide, by rw [ct1Sample_eq]; decide⟩
  · rw [unsigncrypt1, hz1.right]
    dsimp only [signcrypt1]
    decide
  · rw [unsigncrypt2, hz2.right]
    dsimp only [signcrypt2]
    decide
  · rw [ct1Sample_eq]; decide
  · rw [ct2Sample_eq]; decide
  · rw [ct1Sample_eq]; decide
  · rw [ct1Sample_eq]; decide
  · rw [ct1Sample_eq]; decide
  · rw [ct2Sample_eq]; decide

end

end CslibFrontierTests.Crypto.Protocols.Signcryption
