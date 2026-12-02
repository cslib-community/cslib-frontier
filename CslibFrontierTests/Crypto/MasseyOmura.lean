/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Protocols.MasseyOmura

/-!
# Tests for `Cslib.Crypto.Protocols.MasseyOmura`

Concrete checked witnesses and negative boundary tests for
`CslibFrontier.Crypto.Protocols.MasseyOmura`:

1. Exhaustive `(ZMod 11)ˣ` round-trip and non-trivial `DecidableEq` transcript checks.
2. Passive `IsSquare` (quadratic residuosity) and subgroup-membership leakage on pass 1.
3. Non-coprime exponent boundary (`e = 2` in `(ZMod 11)ˣ`), failing `ValidKey` and
   breaking `PMF` uniformity, contrasted with the uniform law for `e = 3`.
4. Unconditional passive key-cancellation recovery on `Fin 2 → ZMod 2` for the
   additive/XOR-OTP three-pass protocol, together with a non-trivial pass-1 mask witness.
-/

public section

namespace CslibFrontierTests.Crypto.MasseyOmura

open Cslib.Crypto.Protocols.MasseyOmura
open Cslib.Probability.PMF

/-- Quadratic-residue sample plaintext `3 ∈ (ZMod 11)ˣ` (`5^2 = 3`). -/
@[expose] def msgQR : (ZMod 11)ˣ := ⟨3, 4, by decide, by decide⟩

/-- Quadratic-nonresidue sample plaintext `2 ∈ (ZMod 11)ˣ`. -/
@[expose] def msgNQR : (ZMod 11)ˣ := ⟨2, 6, by decide, by decide⟩

/-- Order-5 generator `4 ∈ (ZMod 11)ˣ` spanning the subgroup of squares. -/
@[expose] def genOrder5 : (ZMod 11)ˣ := ⟨4, 3, by decide, by decide⟩

private theorem validKey_3_7 : ValidKey (ZMod 11)ˣ 3 7 :=
  validKey_zmodUnits (by decide)

theorem transcript_nontrivial_3_9 :
    (run 3 9 7 msgQR).pass1 ≠ msgQR ∧
      run 3 9 7 msgQR ≠ run 3 9 7 msgNQR := by
  decide

theorem roundTrip_all_zmod11 :
    ∀ m : (ZMod 11)ˣ, decrypt 9 (run 3 9 7 m) = m := by
  decide

private theorem not_isSquare_msgNQR : ¬ IsSquare msgNQR := by
  rintro ⟨r, hr⟩
  revert r
  decide

theorem pass1_qr_vs_nqr :
    IsSquare (run 3 9 7 msgQR).pass1 ∧ ¬ IsSquare (run 3 9 7 msgNQR).pass1 := by
  refine ⟨⟨genOrder5, by decide⟩, ?_⟩
  exact fun h => not_isSquare_msgNQR ((isSquare_pow_iff validKey_3_7 msgNQR).mp h)

theorem pass1_subgroup_boundary :
    (run 3 9 7 msgQR).pass1 ∈ Subgroup.zpowers genOrder5 ∧
      (run 3 9 7 msgNQR).pass1 ∉ Subgroup.zpowers genOrder5 := by
  have hQR : msgQR ∈ Subgroup.zpowers genOrder5 := ⟨(4 : ℤ), by decide⟩
  have hNQR : msgNQR ∉ Subgroup.zpowers genOrder5 := by
    rintro ⟨k, hk⟩
    dsimp only at hk
    rw [← zpow_mod_card, ZMod.card_units_eq_totient,
      Nat.totient_prime (by decide : Nat.Prime 11)] at hk
    change genOrder5 ^ (k % (10 : ℤ)) = msgNQR at hk
    have hFin : ∀ r : Fin 10, genOrder5 ^ r.val ≠ msgNQR := by decide
    have hnn : 0 ≤ k % 10 := Int.emod_nonneg k (by decide)
    have hlt : k % 10 < 10 := Int.emod_lt_of_pos k (by decide)
    exact hFin ⟨(k % 10).toNat, by omega⟩ <| by
      rw [← zpow_natCast, Fin.val_mk, Int.toNat_of_nonneg hnn]
      exact hk
  exact ⟨(mem_subgroup_pow_iff (Subgroup.zpowers genOrder5) validKey_3_7 msgQR).mpr hQR,
    fun h => hNQR ((mem_subgroup_pow_iff (Subgroup.zpowers genOrder5) validKey_3_7 msgNQR).mp h)⟩

theorem noncoprime_two_not_validKey : ¬ ∃ d : ℕ, ValidKey (ZMod 11)ˣ 2 d := by
  rintro ⟨d, hd⟩
  have hsq : (-1 : (ZMod 11)ˣ) ^ 2 = (1 : (ZMod 11)ˣ) ^ 2 := by decide
  have hneg : (-1 : (ZMod 11)ˣ) = (1 : (ZMod 11)ˣ) := by
    calc
      (-1 : (ZMod 11)ˣ) = ((-1 : (ZMod 11)ˣ) ^ 2) ^ d := (hd (-1)).symm
      _ = ((1 : (ZMod 11)ˣ) ^ 2) ^ d := congrArg (· ^ d) hsq
      _ = (1 : (ZMod 11)ˣ) := hd 1
  exact (by decide : (-1 : (ZMod 11)ˣ) ≠ 1) hneg

theorem pmf_uniform_vs_noncoprime_two :
    ((uniformOfFintype (ZMod 11)ˣ).map (· ^ 3)) msgNQR = (10 : ENNReal)⁻¹ ∧
      ((uniformOfFintype (ZMod 11)ˣ).map (· ^ 2)) msgNQR = 0 := by
  refine ⟨?_, ?_⟩
  · rw [map_pow_uniform validKey_3_7, uniformOfFintype_apply, ZMod.card_units_eq_totient,
      Nat.totient_prime (by decide : Nat.Prime 11)]
    change ((10 : ℕ) : ENNReal)⁻¹ = (10 : ENNReal)⁻¹
    rfl
  · rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨x, -, hx⟩
    exact not_isSquare_msgNQR ⟨x, by simpa only [pow_two] using hx.symm⟩

/-- Sample 2-bit plaintext in `Fin 2 → ZMod 2`. -/
@[expose] def xorMsg : Fin 2 → ZMod 2 := ![1, 0]

/-- Sample 2-bit Alice mask in `Fin 2 → ZMod 2`. -/
@[expose] def xorKeyA : Fin 2 → ZMod 2 := ![1, 1]

/-- Sample 2-bit Bob mask in `Fin 2 → ZMod 2`. -/
@[expose] def xorKeyB : Fin 2 → ZMod 2 := ![0, 1]

theorem xor_recovery_zmod2 :
    (addRun xorKeyA xorKeyB xorMsg).pass1 ≠ xorMsg ∧
      (∀ kA kB m : Fin 2 → ZMod 2,
        addDecrypt kB (addRun kA kB m) = m ∧
          addRecover (addRun kA kB m) = m ∧
          (addRun kA kB m).pass1 + (addRun kA kB m).pass2 + (addRun kA kB m).pass3 = m) := by
  decide

end CslibFrontierTests.Crypto.MasseyOmura
