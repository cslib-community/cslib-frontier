/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.ChaumBlindRSA

/-!
# Tests for Chaum RSA blind signatures

Executable `decide` tests and boundary/negative witnesses for
`CslibFrontier.Crypto.Protocols.ChaumBlindRSA`:

1. Exhaustive `(ZMod 15)ˣ` (`φ(15) = 8`, `e = 3`, `d = 3`) blinding, signing, unblinding, and
   verification checks via `decide`.
2. Concrete `(ZMod 77)ˣ` (`φ(77) = 60`, `e = 7`, `d = 43`) protocol runs and textbook
   multiplicative chosen-message combinations via `decide`.
3. Negative boundaries: non-coprime `e = 2` (`gcd(2, 8) ≠ 1`) collapsing `1` and `-1`, refuting
   bijectivity and uniform blindness `(blindDist 2 1 ≠ uniformOfFintype)`; wrong unblinding factor;
   and invalid exponent pair `(2, 4)` failing `ValidKey`.
4. Exact `0` distinguishing advantage in the 2-message blindness game against a concrete
   selective-aborting, stateful malicious signer on `(ZMod 15)ˣ` (exercising both honest `some`
   and selective-abort `none` branches), for every distinguisher that sees the signer's whole view.
-/

public section

namespace CslibFrontierTests.Crypto.ChaumBlindRSA

open Cslib.Crypto
open Cslib.Crypto.Protocols.ChaumBlindRSA
open Cslib.Probability

/-- Exhaustive executable verification of `(ZMod 15)ˣ` (`e = 3, d = 3`): every `(m, r)` unblinds
to `m ^ 3` and passes `verifyBool 3`. -/
theorem zmod15_exhaustive_protocol_decide :
    ∀ m r : (ZMod 15)ˣ,
      unblind (blindSign 3 (blind 3 m r)) r = m ^ 3 ∧
        verifyBool 3 m (unblind (blindSign 3 (blind 3 m r)) r) = true := by
  decide

/-- Concrete `ValidKey` theorem on `(ZMod 15)ˣ` derived from `validKey_zmodUnits_of_mul_primes`. -/
theorem zmod15_validKey_3_3 : ValidKey (G := (ZMod (3 * 5))ˣ) 3 3 :=
  validKey_zmodUnits_of_mul_primes (by decide) (by decide) (by decide) (by decide)

/-- The message `2` in `(ZMod 77)ˣ`. -/
@[expose] def n₁ : (ZMod 77)ˣ := ⟨2, 39, by decide, by decide⟩
/-- The message `3` in `(ZMod 77)ˣ`. -/
@[expose] def n₂ : (ZMod 77)ˣ := ⟨3, 26, by decide, by decide⟩
/-- The blinding factor `5` in `(ZMod 77)ˣ`. -/
@[expose] def q₁ : (ZMod 77)ˣ := ⟨5, 31, by decide, by decide⟩
/-- The blinding factor `6` in `(ZMod 77)ˣ`. -/
@[expose] def q₂ : (ZMod 77)ˣ := ⟨6, 13, by decide, by decide⟩

/-- Concrete `(ZMod 77)ˣ` (`e = 7, d = 43`) protocol checks together with multiplicative
chosen-message combinations via `decide`. -/
theorem zmod77_protocol_and_mul_forgery_decide :
    verifyBool 7 n₁ (unblind (blindSign 43 (blind 7 n₁ q₁)) q₁) = true ∧
      verifyBool 7 n₂ (unblind (blindSign 43 (blind 7 n₂ q₂)) q₂) = true ∧
      verifyBool 7 (n₁ * n₂) (unblind (blindSign 43 (blind 7 n₁ q₁)) q₁ *
        unblind (blindSign 43 (blind 7 n₂ q₂)) q₂) = true ∧
      unblind (blindSign 43 (blind 7 n₁ q₁ * blind 7 n₂ q₂)) (q₁ * q₂) =
        unblind (blindSign 43 (blind 7 n₁ q₁)) q₁ * unblind (blindSign 43 (blind 7 n₂ q₂)) q₂ := by
  decide

/-- Non-coprime exponent `e = 2` on `(ZMod 15)ˣ` (`gcd(2, 8) = 2 ≠ 1`): blinding collapses `1`
and `-1`, refutes bijectivity, assigns zero mass to `-1`, and fails uniform blindness. -/
theorem badExponent_not_bijective_and_nonuniform :
    blind (G := (ZMod 15)ˣ) 2 1 1 = blind (G := (ZMod 15)ˣ) 2 1 (-1) ∧
      ¬ Function.Bijective (fun r : (ZMod 15)ˣ => blind (G := (ZMod 15)ˣ) 2 1 r) ∧
      blindDist (G := (ZMod 15)ˣ) 2 1 ≠ PMF.uniformOfFintype (ZMod 15)ˣ := by
  have hcoll : blind (G := (ZMod 15)ˣ) 2 1 1 = blind (G := (ZMod 15)ˣ) 2 1 (-1) := by decide
  have hneq : (1 : (ZMod 15)ˣ) ≠ -1 := by decide
  have hnbij : ¬ Function.Bijective (fun r : (ZMod 15)ˣ => blind (G := (ZMod 15)ˣ) 2 1 r) :=
    fun h => hneq (h.injective hcoll)
  have hzero : (blindDist (G := (ZMod 15)ˣ) 2 1) (-1) = 0 := by
    rw [blindDist, PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
    intro r _
    have hr : (-1 : (ZMod 15)ˣ) ≠ blind 2 1 r := by
      revert r
      decide
    simp [hr]
  have hne : blindDist (G := (ZMod 15)ˣ) 2 1 ≠ PMF.uniformOfFintype (ZMod 15)ˣ := by
    intro heq
    have hpt := congrArg (fun μ : PMF (ZMod 15)ˣ => μ (-1)) heq
    rw [hzero, PMF.uniformOfFintype_apply] at hpt
    exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) hpt.symm
  exact ⟨hcoll, hnbij, hne⟩

/-- The message `2` in `(ZMod 15)ˣ`. -/
@[expose] def u₂ : (ZMod 15)ˣ := ⟨2, 8, by decide, by decide⟩
/-- The unit `4` in `(ZMod 15)ˣ`. -/
@[expose] def u₄ : (ZMod 15)ˣ := ⟨4, 4, by decide, by decide⟩
/-- The unit `7` in `(ZMod 15)ˣ`. -/
@[expose] def u₇ : (ZMod 15)ˣ := ⟨7, 13, by decide, by decide⟩

/-- Negative boundary checks: wrong unblinding factor fails verification, and non-invertible
exponent pair `(2, 4)` fails `ValidKey` on `(ZMod 15)ˣ`. -/
theorem negative_wrong_unblind_and_invalid_key :
    verifyBool 3 u₂ (unblind (blindSign 3 (blind 3 u₂ u₄)) u₇) = false ∧
      ¬ ValidKey (G := (ZMod 15)ˣ) 2 4 := by
  refine ⟨by decide, fun h => ?_⟩
  have h2 := h u₂
  revert h2
  decide

/-- A selective-aborting, stateful malicious signer on `(ZMod 15)ˣ`: it signs `q₀` honestly,
answers `q₁` with `1` (invalid whenever `q₁ ≠ 1`) when `q₀ = 1`, and records this in its state. -/
@[expose] noncomputable def maliciousSigner :
    (ZMod 15)ˣ × (ZMod 15)ˣ → PMF (Bool × (ZMod 15)ˣ × (ZMod 15)ˣ) :=
  fun (q₀, q₁) => if q₀ = 1 then PMF.pure (true, q₀ ^ 3, 1) else PMF.pure (false, q₀ ^ 3, q₁ ^ 3)

/-- Concrete selective-abort guard witnesses (`some` honest branch and `none` abort branch) and
exact `0` advantage in the 2-message blindness game against `maliciousSigner` on `(ZMod 15)ˣ`. -/
theorem zmod15_blindness_and_selective_abort_advantage_zero
    (distinguisher : BlindnessView Bool (ZMod 15)ˣ → PMF Bool) :
    (∃ v ∈ (blindnessView 3 maliciousSigner u₂ u₇ false).support,
        v.out = some (u₂ ^ 3, u₇ ^ 3)) ∧
      (∃ v ∈ (blindnessView 3 maliciousSigner u₂ u₇ false).support, v.out = none) ∧
      Game.advantage ((blindnessView 3 maliciousSigner u₂ u₇ false).bind distinguisher)
        ((blindnessView 3 maliciousSigner u₂ u₇ true).bind distinguisher) = 0 := by
  have hed : 3 * 3 ≡ 1 [MOD (15 : ℕ).totient] := by decide
  have h2_ne : blind (G := (ZMod 15)ˣ) 3 u₂ 1 ≠ 1 := by decide
  have h2_eq : blind (G := (ZMod 15)ˣ) 3 u₂ u₂ = 1 := by decide
  have hsome : ∃ v ∈ (blindnessView 3 maliciousSigner u₂ u₇ false).support,
      v.out = some (u₂ ^ 3, u₇ ^ 3) := by
    refine ⟨_, (PMF.mem_support_bind_iff _ _ _).mpr ⟨1, PMF.mem_support_uniformOfFintype 1,
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨1, PMF.mem_support_uniformOfFintype 1,
        (PMF.mem_support_map_iff _ _ _).mpr
          ⟨(false, (blind 3 u₂ 1) ^ 3, (blind 3 u₇ 1) ^ 3), ?_, rfl⟩⟩⟩, ?_⟩
    · simp [maliciousSigner, h2_ne]
    · decide
  have hnone : ∃ v ∈ (blindnessView 3 maliciousSigner u₂ u₇ false).support, v.out = none := by
    refine ⟨_, (PMF.mem_support_bind_iff _ _ _).mpr ⟨u₂, PMF.mem_support_uniformOfFintype u₂,
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨1, PMF.mem_support_uniformOfFintype 1,
        (PMF.mem_support_map_iff _ _ _).mpr
          ⟨(true, (blind 3 u₂ u₂) ^ 3, 1), ?_, rfl⟩⟩⟩, ?_⟩
    · simp [maliciousSigner, h2_eq]
    · decide
  exact ⟨hsome, hnone, blindnessAdvantage_eq_zero (validKey_zmodUnits hed) _ _ _ distinguisher⟩

end CslibFrontierTests.Crypto.ChaumBlindRSA
