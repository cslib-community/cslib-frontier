/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.RLWE.BFV

import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-Control Concrete Security and Noise Regimes for BFV RLWE Encryption

Complements `CslibFrontier.Crypto.Computational.RLWE.BFV` (Brakerski–Fan–Vercauteren scale-invariant
Ring-LWE encryption over `Negacyclic (ZMod q) d`) with:

1. **Normalized decryption noise-margin ratios and `< 1` regime criteria** (`bfvDecryptRatio`,
   `bfvAddNoiseBound`, `bfvMulNoiseBound`, `bfvMulDecryptRatio`, `bfvAutomorphNoiseBound`,
   `bfvAutomorphDecryptRatio`): exact `< 1` equivalences, `delta` margin sufficiency
   (`bfvDecryptRatio_lt_one_of_delta_lt`), `t ∣ q` simplifications, and bridges directly to
   `decrypt_encrypt`, `decrypt_add`, `decrypt_mul`, and `decrypt_automorphKeySwitch`.
2. **Concrete error surfaces and finite-control predicates** (`bfvConcreteError`,
   `bfvFourHopConcreteError`, `WithinModuleLWEControl`, `prepareSteps`, `prepareControlProfile`):
   explicit `< 1` distinguishing-advantage regimes and deterministic polynomial-time preparation
   bounds lifting `ControlProfile` without constructed-reduction premises.
3. **Explicit finite-control `(t, ε)` security transfers and asymptotic recovery**
   (`exists_withinDistinguisherControl_bfvOneTime`, `exists_withinModuleLWEControl_bfvOneTime`,
   `oneTime_controlWithin_of_moduleLWEWord`, `oneTime_controlWithin_of_moduleLWEWith`,
   `oneTime_controlWithin_of_moduleLWE`, `exists_withinDistinguisherControl_bfvRelin`,
   `relin_controlWithin_of_circularControlWithin`, `advantage_relinEncodedEnsemble_le`,
   `decisionModuleLWEWith_of_controlWithin`, `decisionModuleLWE_of_controlWithin`,
   `oneTime_indistinguishable_of_controlWithin`, `circularSecure_of_controlWithin`,
   `relin_oneTime_indistinguishable_of_circularControlWithin`): single-ciphertext and joint
   `(rlk, ct)` concrete security reductions against `WithinDistinguisherControl` and
   `WithinModuleLWEControl`, recovering uniform strict-PPT asymptotic security.
4. **Sharpness, scaling-degeneracy, and unconditional concrete break witnesses**:
   - strict `<` sharpness at `q = 2 * t * B_v` (`decrypt_encrypt_fails_at_half_modulus`);
   - `+ q % t` addition wrap-around necessity even at zero fresh noise
     (`decrypt_add_fails_without_rem_margin`);
   - `q < t` (`delta = 0`) trivial zero-advantage collapse vs decryption collision;
   - `bfvBodyEqDistinguisher`: strict-PPT `advantage = 1` attack on zero-secret noiseless BFV;
   - `bfvZeroMaskPlainDistinguisher`: strict-PPT `advantage = 1 / q ^ d` attack on arbitrary-secret
     noiseless BFV;
   - `bfvRelinSampleZeroDistinguisher` and `bfvRelinBodyEqDistinguisher`: strict-PPT joint
     `(rlk, ct)` and `CircularSecure` breaks (`advantage = 1 - 1 / q ^ d` and `advantage = 1`).

## Scope

Matches `CslibFrontier.Crypto.Computational.RLWE.BFV`: homomorphic noise bounds are deterministic
worst-case `ℓ_∞` guarantees, and security statements cover single-ciphertext and joint `(rlk, ct)`
fixed-two-message symmetric eavesdropping against uniform distinguishers without public-key
IND-CPA or chosen-plaintext encryption oracles. Primary paper PDFs were not locally inspected for
internal theorem or section locators.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvDecryptRatio`, `Cslib.Crypto.RLWE.BFV.bfvAddNoiseBound`,
  `Cslib.Crypto.RLWE.BFV.bfvMulNoiseBound`, `Cslib.Crypto.RLWE.BFV.bfvMulDecryptRatio`,
  `Cslib.Crypto.RLWE.BFV.bfvAutomorphNoiseBound`, `Cslib.Crypto.RLWE.BFV.bfvAutomorphDecryptRatio`:
  normalized BFV decryption noise ratios (`< 1` iff decryption holds).
* `Cslib.Crypto.RLWE.BFV.bfvConcreteError`, `Cslib.Crypto.RLWE.BFV.bfvFourHopConcreteError`:
  concrete single-ciphertext and four-hop `(rlk, ct)` distinguishing-advantage surfaces.
* `Cslib.Crypto.RLWE.BFV.WithinModuleLWEControl`: finite-control `ControlProfile` admissibility for
  typed `ModuleLWE.Distinguisher`.
* `Cslib.Crypto.RLWE.BFV.prepareSteps`, `Cslib.Crypto.RLWE.BFV.prepareControlProfile`: deterministic
  polynomial-time preparation step schedule and lifted `ControlProfile`.
* `Cslib.Crypto.RLWE.BFV.bfvOneTimeWordDistinguisher`,
  `Cslib.Crypto.RLWE.BFV.bfvOneTimeLWEDistinguisher`,
  `Cslib.Crypto.RLWE.BFV.bfvRelinWordDistinguisher`: explicit BFV-to-Module-LWE and circular-key
  reduction distinguishers.
* `Cslib.Crypto.RLWE.BFV.bfvBodyEqDistinguisher`,
  `Cslib.Crypto.RLWE.BFV.bfvZeroMaskPlainDistinguisher`,
  `Cslib.Crypto.RLWE.BFV.bfvRelinSampleZeroDistinguisher`,
  `Cslib.Crypto.RLWE.BFV.bfvRelinBodyEqDistinguisher`: strict-PPT concrete break distinguishers.

## Main results

* `Cslib.Crypto.RLWE.BFV.bfvDecryptRatio_lt_one_iff`,
  `Cslib.Crypto.RLWE.BFV.bfvDecryptRatio_lt_one_of_delta_lt`,
  `Cslib.Crypto.RLWE.BFV.decrypt_encrypt_of_ratio_lt_one`,
  `Cslib.Crypto.RLWE.BFV.decrypt_add_of_ratio_lt_one`,
  `Cslib.Crypto.RLWE.BFV.decrypt_mul_of_ratio_lt_one`,
  `Cslib.Crypto.RLWE.BFV.decrypt_automorphKeySwitch_of_ratio_lt_one`: `< 1` noise-ratio criteria
  and decryption bridges.
* `Cslib.Crypto.RLWE.BFV.exists_withinDistinguisherControl_bfvOneTime`,
  `Cslib.Crypto.RLWE.BFV.exists_withinModuleLWEControl_bfvOneTime`,
  `Cslib.Crypto.RLWE.BFV.oneTime_controlWithin_of_moduleLWEWord`,
  `Cslib.Crypto.RLWE.BFV.oneTime_controlWithin_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.BFV.oneTime_controlWithin_of_moduleLWE`: finite-control concrete BFV
  single-ciphertext transfers.
* `Cslib.Crypto.RLWE.BFV.exists_withinDistinguisherControl_bfvRelin`,
  `Cslib.Crypto.RLWE.BFV.relin_controlWithin_of_circularControlWithin`,
  `Cslib.Crypto.RLWE.BFV.advantage_relinEncodedEnsemble_le`: finite-control circular-key transfer
  and concrete four-hop advantage split.
* `Cslib.Crypto.RLWE.BFV.decisionModuleLWEWith_of_controlWithin`,
  `Cslib.Crypto.RLWE.BFV.oneTime_indistinguishable_of_controlWithin`,
  `Cslib.Crypto.RLWE.BFV.circularSecure_of_controlWithin`,
  `Cslib.Crypto.RLWE.BFV.relin_oneTime_indistinguishable_of_circularControlWithin`: asymptotic
  recovery from finite-control concrete bounds.
* `Cslib.Crypto.RLWE.BFV.decrypt_encrypt_fails_at_half_modulus`,
  `Cslib.Crypto.RLWE.BFV.decrypt_add_fails_without_rem_margin`,
  `Cslib.Crypto.RLWE.BFV.ciphertextLaw_eq_of_lt`,
  `Cslib.Crypto.RLWE.BFV.advantage_bfvBodyEq_zeroSecretZeroNoise_eq_one`,
  `Cslib.Crypto.RLWE.BFV.advantage_bfvZeroMaskPlain_zeroNoise_eq_inv`,
  `Cslib.Crypto.RLWE.BFV.not_oneTimeControlWithin_zeroNoise_of_lt_inv`,
  `Cslib.Crypto.RLWE.BFV.advantage_bfvRelinSampleZero_eq_one_sub_inv`,
  `Cslib.Crypto.RLWE.BFV.advantage_bfvRelinBodyEq_zeroSecretZeroNoise_eq_one`: sharpness and
  unconditional parameter-necessity breaks.

## References

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 3.11 (concrete game-based framework).
-/

@[expose] public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability Probability.ControlTime Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Normalized Decryption Noise Ratios and `< 1` Regime Criteria -/

/-- Normalized BFV decryption noise ratio `2 * (t * B_v + (q % t) * (t - 1)) / q` over `ℚ`;
decryption succeeds exactly when this ratio is strictly below `1` (for `0 < q`). -/
def bfvDecryptRatio (q t B_v : ℕ) : ℚ :=
  (2 * ((t : ℚ) * (B_v : ℚ) + ((q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ))) / (q : ℚ)

/-- Exact `< 1` characterization of the natural-number BFV decryption guard for `0 < q`. -/
theorem bfvDecryptRatio_lt_one_iff {q t B_v : ℕ} (hq : 0 < q) :
    bfvDecryptRatio q t B_v < 1 ↔ 2 * (t * B_v + (q % t) * (t - 1)) < q := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  rw [bfvDecryptRatio, div_lt_one hq_pos]
  norm_cast

/-- When `t ∣ q`, the remainder wrap penalty vanishes and `bfvDecryptRatio` simplifies to
`(2 * t * B_v) / q`. -/
theorem bfvDecryptRatio_dvd {q t B_v : ℕ} (hdvd : t ∣ q) :
    bfvDecryptRatio q t B_v = (2 * (t : ℚ) * (B_v : ℚ)) / (q : ℚ) := by
  simp only [bfvDecryptRatio, Nat.dvd_iff_mod_eq_zero.mp hdvd, Nat.cast_zero, zero_mul, add_zero,
    mul_assoc]

/-- Simple scaling-margin criterion (`2 * (B_v + (t - 1)) < Δ`) guaranteeing `bfvDecryptRatio < 1`
for arbitrary `[NeZero t]` (no divisibility `t ∣ q` required). -/
theorem bfvDecryptRatio_lt_one_of_delta_lt {q t B_v : ℕ} (ht : 0 < t)
    (hmarg : 2 * (B_v + (t - 1)) < delta q t) :
    bfvDecryptRatio q t B_v < 1 := by
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0
    simp [delta] at hmarg
  refine (bfvDecryptRatio_lt_one_iff hq_pos).mpr ?_
  have hrem : q % t < t := Nat.mod_lt q ht
  have hrem_mul : (q % t) * (t - 1) ≤ t * (t - 1) := Nat.mul_le_mul_right _ hrem.le
  have hdiv : t * delta q t ≤ q := Nat.mul_div_le q t
  have hmul : 2 * (t * (B_v + (t - 1))) < t * delta q t := by
    have : 2 * (t * (B_v + (t - 1))) = t * (2 * (B_v + (t - 1))) := by ring
    rw [this]
    exact Nat.mul_lt_mul_of_pos_left hmarg ht
  nlinarith

/-- Normalized-ratio form of `decrypt_encrypt`: fresh BFV encryption decrypts cleanly whenever
`bfvDecryptRatio q t B_v < 1`. -/
theorem decrypt_encrypt_of_ratio_lt_one {d t q B_v : ℕ} [NeZero t] (hq : 0 < q)
    (s a : Negacyclic (ZMod q) d) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v) (hratio : bfvDecryptRatio q t B_v < 1) :
    decrypt t s (encrypt t s a v m) = m :=
  decrypt_encrypt s a v m hv ((bfvDecryptRatio_lt_one_iff hq).mp hratio)

/-- Worst-case `ℓ_∞` invariant noise bound after BFV homomorphic addition (`B₁ + B₂ + q % t`). -/
def bfvAddNoiseBound (q t B₁ B₂ : ℕ) : ℕ :=
  B₁ + B₂ + q % t

/-- When `t ∣ q`, BFV homomorphic addition incurs no wrap-around remainder penalty. -/
theorem bfvAddNoiseBound_dvd {q t B₁ B₂ : ℕ} (hdvd : t ∣ q) :
    bfvAddNoiseBound q t B₁ B₂ = B₁ + B₂ := by
  simp [bfvAddNoiseBound, Nat.dvd_iff_mod_eq_zero.mp hdvd]

/-- Normalized-ratio form of `decrypt_add`: `ct₁ + ct₂` decrypts to `m₁ + m₂` whenever
`bfvDecryptRatio q t (bfvAddNoiseBound q t B₁ B₂) < 1`. -/
theorem decrypt_add_of_ratio_lt_one {d t q B₁ B₂ : ℕ} [NeZero t] (hq : 0 < q)
    (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : Ciphertext d q)
    (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase s = castPoly ((delta q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ct₂.phase s = castPoly ((delta q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hratio : bfvDecryptRatio q t (bfvAddNoiseBound q t B₁ B₂) < 1) :
    decrypt t s (ct₁ + ct₂) = m₁ + m₂ :=
  decrypt_add s ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂
    ((bfvDecryptRatio_lt_one_iff hq).mp hratio)

/-- Closed-form worst-case `ℓ_∞` noise bound (over `ℚ`) after BFV homomorphic multiplication and
base-`2^b` unscaled relinearization. -/
def bfvMulNoiseBound (d t q b ℓ B_ksk B_s B₁ B₂ : ℕ) : ℚ :=
  tensorNoiseBound d t q B_s B₁ B₂ + ((ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) : ℚ)

/-- Normalized BFV multiplication decryption noise ratio over `ℚ`. -/
def bfvMulDecryptRatio (d t q b ℓ B_ksk B_s B₁ B₂ : ℕ) : ℚ :=
  (2 * ((t : ℚ) * bfvMulNoiseBound d t q b ℓ B_ksk B_s B₁ B₂ +
    ((q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ))) / (q : ℚ)

/-- Exact `< 1` characterization of the BFV multiplication decryption guard for `0 < q`. -/
theorem bfvMulDecryptRatio_lt_one_iff (d t q b ℓ B_ksk B_s B₁ B₂ : ℕ) (hq : 0 < q) :
    bfvMulDecryptRatio d t q b ℓ B_ksk B_s B₁ B₂ < 1 ↔
      2 * ((t : ℚ) * (tensorNoiseBound d t q B_s B₁ B₂ +
          ((ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) : ℚ)) +
        ((q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) < (q : ℚ) := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  rw [bfvMulDecryptRatio, bfvMulNoiseBound, div_lt_one hq_pos]

/-- Normalized-ratio form of `decrypt_mul`. -/
theorem decrypt_mul_of_ratio_lt_one {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_s B₁ B₂ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : Ciphertext d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ct₂.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hratio : bfvMulDecryptRatio d t q b ℓ B_ksk B_s B₁ B₂ < 1) :
    decrypt t (castPoly s) (mul t b ℓ rlk ct₁ ct₂) = m₁ * m₂ :=
  decrypt_mul b ℓ B_ksk B_s B₁ B₂ hq s hs rlk e_int hrlk he ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂
    ((bfvMulDecryptRatio_lt_one_iff d t q b ℓ B_ksk B_s B₁ B₂ (NeZero.pos q)).mp hratio)

/-- Worst-case `ℓ_∞` noise bound after BFV Galois automorphism key-switching. -/
def bfvAutomorphNoiseBound (d t q b ℓ B_ksk B_v : ℕ) : ℕ :=
  B_v + ℓ * d * (2 ^ b - 1) * B_ksk + q % t

/-- Normalized BFV Galois automorphism decryption noise ratio. -/
def bfvAutomorphDecryptRatio (d t q b ℓ B_ksk B_v : ℕ) : ℚ :=
  bfvDecryptRatio q t (bfvAutomorphNoiseBound d t q b ℓ B_ksk B_v)

/-- Normalized-ratio form of `decrypt_automorphKeySwitch`. -/
theorem decrypt_automorphKeySwitch_of_ratio_lt_one {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_v : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d)
    (s : Negacyclic (ZMod q) d) (autk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hautk : IsKSK b s (galoisAutomorph k hk s) autk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : ct.phase s = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v)
    (hratio : bfvAutomorphDecryptRatio d t q b ℓ B_ksk B_v < 1) :
    decrypt t s (automorphKeySwitch b ℓ k hk autk ct) = galoisAutomorph k hk m :=
  decrypt_automorphKeySwitch b ℓ B_ksk B_v hq k hk hcop s autk e_int hautk he ct m v hph hv
    ((bfvDecryptRatio_lt_one_iff (NeZero.pos q)).mp hratio)

/-! ### Concrete Error Surfaces and Finite-Control Predicates -/

/-- Concrete single-ciphertext symmetric distinguishing advantage bound `2 * ε` for BFV from a
rank-1 `ModuleLWE` or circular-key advantage bound `ε`. -/
def bfvConcreteError (ε : ℝ≥0) : ℝ≥0 :=
  2 * ε

/-- Non-trivial `< 1` regime characterization for `bfvConcreteError`. -/
theorem bfvConcreteError_lt_one_iff {ε : ℝ≥0} :
    bfvConcreteError ε < 1 ↔ ε < 2⁻¹ := by
  rw [bfvConcreteError, mul_comm, ← lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2), one_div]

/-- Concrete four-hop advantage bound `2 * εCirc + 2 * εLWE` separating BFV circular-key decoupling
from rank-1 Module-LWE distinguishing advantage (`relin_oneTime_advantage_le`). -/
def bfvFourHopConcreteError (εCirc εLWE : ℝ≥0) : ℝ≥0 :=
  2 * εCirc + 2 * εLWE

/-- Non-trivial `< 1` regime characterization for `bfvFourHopConcreteError`. -/
theorem bfvFourHopConcreteError_lt_one_iff {εCirc εLWE : ℝ≥0} :
    bfvFourHopConcreteError εCirc εLWE < 1 ↔ εCirc + εLWE < 2⁻¹ := by
  have hmul : bfvFourHopConcreteError εCirc εLWE = 2 * (εCirc + εLWE) := by
    simp only [bfvFourHopConcreteError, mul_add]
  rw [hmul, mul_comm, ← lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2), one_div]

/-- A typed decision `ModuleLWE` distinguisher runs within finite-control profile `B` on encoded
inputs `ModuleLWE.encInput m d n q x`. -/
abbrev WithinModuleLWEControl (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ)
    (B : ControlProfile) (D : ModuleLWE.Distinguisher m d n q) : Prop :=
  WithinControlProfile (ModuleLWE.encInput m d n q) encBool κ B fun x =>
    D x.secParam x.matrix x.target

/-- Any word-level finite-control distinguisher `W` yields a typed
`ModuleLWE.Distinguisher.ofWords W` within the exact same finite-control profile `B`. -/
theorem withinModuleLWEControl_ofWords {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {κ : ℕ} {B : ControlProfile} {W : Crypto.Distinguisher}
    (hW : WithinDistinguisherControl κ B W) :
    WithinModuleLWEControl m d n q κ B (ModuleLWE.Distinguisher.ofWords W) := by
  rcases hW with ⟨k, State, hfin, machine, hk, hs, hrun⟩
  exact ⟨k, State, hfin, machine, hk, hs, fun x => hrun (ModuleLWE.Input.words x)⟩

/-- Step schedule achieved by deterministic polynomial-time input preparation (`c`, `d`) ahead
of a subroutine with step schedule `t`. -/
def prepareSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  fun len => 2 * gluePoly c d len + stepEnvelope t (gluePoly c d len) + 4

/-- Finite-control `ControlProfile` lifted across deterministic polynomial-time preparation with
overheads `(kGlue, sGlue, c, d)`. -/
def prepareControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) : ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := prepareSteps c d B.profile

/-- Polynomial closure of `prepareSteps`. -/
theorem polynomiallyBounded_prepareSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (prepareSteps c d t) :=
  (((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c d)).add
    ((polynomiallyBounded_stepEnvelope ht).comp (polynomiallyBounded_gluePoly c d))).add
    (.const 4)

/-- Deterministic polynomial-time word preparation `(κ, word) ↦ (κ, prep κ word)` lifts
`WithinDistinguisherControl` with fixed machine-dimension overheads `(kGlue, sGlue, c, d)`
independent of `W`, `B`, and `κ`. -/
theorem exists_withinDistinguisherControl_prepare {prep : ℕ → List Bool → List Bool}
    (hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, prep p.1 p.2))
      (encProd encUnary encBits) (encProd encUnary encBits)) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (κ : ℕ) (B : ControlProfile) (W : Crypto.Distinguisher),
        WithinDistinguisherControl κ B W →
        WithinDistinguisherControl κ (prepareControlProfile kGlue sGlue c d B)
          (fun k word => W k (prep k word)) := by
  obtain ⟨t₀, s₀, c, d, hc, hd, hP⟩ := exists_prepare_controlTime hprep
  refine ⟨t₀ + 2, s₀ + compOverheadStates, c, d, hc, hd, fun κ B W hW => ?_⟩
  refine ((hP hW).mono ?_ ?_ fun _ => le_rfl).congr fun _ => rfl
  · dsimp only [prepareControlProfile]; omega
  · dsimp only [prepareControlProfile]; omega

/-! ### Explicit Finite-Control Reductions and Asymptotic Recovery -/

/-- Word-level BFV-to-Module-LWE reduction distinguisher: shifts a rank-1 sample word by
`scalePlain (q := q κ) (m κ)` and runs `W κ`. -/
def bfvOneTimeWordDistinguisher (d q t : ℕ → ℕ)
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (W : Crypto.Distinguisher) :
    Crypto.Distinguisher :=
  fun κ word => W κ (shiftWord (q κ) (coeffResidues (scalePlain (q := q κ) (m κ))) word)

/-- Typed rank-1 BFV-to-Module-LWE reduction distinguisher running `bfvOneTimeWordDistinguisher` on
encoded samples. -/
def bfvOneTimeLWEDistinguisher (d q t : ℕ → ℕ)
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (W : Crypto.Distinguisher) :
    ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d q :=
  ModuleLWE.Distinguisher.ofWords (bfvOneTimeWordDistinguisher d q t m W)

private theorem exists_withinDistinguisherControl_prepareProd {f : ℕ × List Bool → List Bool}
    (hf : ComputableInPolyTime f (encProd encUnary encBits) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (κ : ℕ) (B : ControlProfile) (W : Crypto.Distinguisher),
        WithinDistinguisherControl κ B W →
        WithinDistinguisherControl κ (prepareControlProfile kGlue sGlue c d B)
          (fun k word => W k (f (k, word))) := by
  have hp : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, (fun k w => f (k, w)) p.1 p.2))
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    change ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, f p)) _ _
    polytime
  exact exists_withinDistinguisherControl_prepare (prep := fun k w => f (k, w)) hp

private theorem exists_withinDistinguisherControl_prepareTwo
    {f₀ f₁ : ℕ × List Bool → List Bool}
    (hf₀ : ComputableInPolyTime f₀ (encProd encUnary encBits) encBits)
    (hf₁ : ComputableInPolyTime f₁ (encProd encUnary encBits) encBits) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : ControlProfile) (W : Crypto.Distinguisher) (bit : Bool),
        WithinDistinguisherControl κ B W →
        WithinDistinguisherControl κ (prepareControlProfile kGlue sGlue c dGlue B)
          (fun k word => W k (bif bit then f₁ (k, word) else f₀ (k, word))) := by
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, h₀⟩ := exists_withinDistinguisherControl_prepareProd hf₀
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h₁⟩ := exists_withinDistinguisherControl_prepareProd hf₁
  refine ⟨max k₀ k₁, max s₀ s₁, max c₀ c₁, max d₀ d₁,
    le_trans hc₀ (le_max_left _ _), le_trans hd₀ (le_max_left _ _),
    fun κ B W bit hW => ?_⟩
  have monoProf {k s c d : ℕ} (hk : k ≤ max k₀ k₁) (hs : s ≤ max s₀ s₁)
      (hc : c ≤ max c₀ c₁) (hd : d ≤ max d₀ d₁) (f : ℕ × List Bool → List Bool)
      (h : WithinDistinguisherControl κ (prepareControlProfile k s c d B)
        (fun k word => W k (f (k, word)))) :
      WithinDistinguisherControl κ
        (prepareControlProfile (max k₀ k₁) (max s₀ s₁) (max c₀ c₁) (max d₀ d₁) B)
        (fun k word => W k (f (k, word))) := by
    refine h.mono (by dsimp only [prepareControlProfile]; omega)
      (by dsimp only [prepareControlProfile]; omega) fun x => ?_
    dsimp only [prepareControlProfile, prepareSteps]
    have hg := gluePoly_mono hc hd (le_refl (encProd encUnary encBits x).length)
    have he := stepEnvelope_mono B.profile hg
    omega
  cases bit
  · exact monoProf (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      f₀ (h₀ κ B W hW)
  · exact monoProf (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      f₁ (h₁ κ B W hW)

/-- Explicit finite-control bound for `bfvOneTimeWordDistinguisher` across both challenge bits
`false`/`true` (`m₀`/`m₁`), independent of `W`, `B`, and `κ`. -/
theorem exists_withinDistinguisherControl_bfvOneTime (d q t : ℕ → ℕ)
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : ControlProfile) (W : Crypto.Distinguisher) (bit : Bool),
        WithinDistinguisherControl κ B W →
        WithinDistinguisherControl κ (prepareControlProfile kGlue sGlue c dGlue B)
          (bfvOneTimeWordDistinguisher d q t (bif bit then m₁ else m₀) W) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, h⟩ := exists_withinDistinguisherControl_prepareTwo
    (computableInPolyTime_shiftWord hq hm₀) (computableInPolyTime_shiftWord hq hm₁)
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W bit hW => ?_⟩
  cases bit
  · have h₀ : bfvOneTimeWordDistinguisher d q t (bif false then m₁ else m₀) W =
        fun k word => W k (bif false then shiftWord (q k)
          (coeffResidues (scalePlain (q := q k) (m₁ k))) word else shiftWord (q k)
          (coeffResidues (scalePlain (q := q k) (m₀ k))) word) := rfl
    rw [h₀]
    exact h κ B W false hW
  · have h₁ : bfvOneTimeWordDistinguisher d q t (bif true then m₁ else m₀) W =
        fun k word => W k (bif true then shiftWord (q k)
          (coeffResidues (scalePlain (q := q k) (m₁ k))) word else shiftWord (q k)
          (coeffResidues (scalePlain (q := q k) (m₀ k))) word) := rfl
    rw [h₁]
    exact h κ B W true hW

/-- Explicit finite-control bound for typed `bfvOneTimeLWEDistinguisher` across both challenge
messages `m₀`/`m₁`, lifting `WithinDistinguisherControl` into `WithinModuleLWEControl`. -/
theorem exists_withinModuleLWEControl_bfvOneTime (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : ControlProfile) (W : Crypto.Distinguisher) (bit : Bool),
        WithinDistinguisherControl κ B W →
        WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q κ
          (prepareControlProfile kGlue sGlue c dGlue B)
          (bfvOneTimeLWEDistinguisher d q t (bif bit then m₁ else m₀) W) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, h⟩ :=
    exists_withinDistinguisherControl_bfvOneTime d q t m₀ m₁ hq hm₀ hm₁
  exact ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W bit hW =>
    withinModuleLWEControl_ofWords (h κ B W bit hW)⟩

private theorem distinguishingGame_encodedEnsemble_eq_lweWord {d q t : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (W : Crypto.Distinguisher) (κ : ℕ) :
    distinguishingGame
        (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m κ)
        (W κ) =
      distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ)
        (bfvOneTimeWordDistinguisher d q t m W κ) := by
  simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw,
    shiftCtLaw_eq_moduleLWE_map, ModuleLWE.realEnsemble, bfvOneTimeWordDistinguisher, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  rw [shiftWord_encodeSample]
  rfl

private theorem distinguishingGame_uniformEnsemble_bfvOneTime {d q t : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (W : Crypto.Distinguisher) (κ : ℕ) :
    distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ)
        (bfvOneTimeWordDistinguisher d q t m W κ) =
      distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ) := by
  rw [distinguishingGame_eq_bind, distinguishingGame_eq_bind, ModuleLWE.uniformEnsemble]
  simp only [pmf_norm]
  conv_rhs => rw [← uniform_map_shiftSample (scalePlain (q := q κ) (m κ))]
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  simp only [bfvOneTimeWordDistinguisher, shiftWord_encodeSample]

/-- **Finite-control concrete BFV single-ciphertext transfer from word-level Module-LWE.**
Lifts concrete rank-1 `DecisionModuleLWEWith` bounds against `WithinDistinguisherControl` to
concrete BFV single-ciphertext indistinguishability without constructed-reduction premises. -/
theorem oneTime_controlWithin_of_moduleLWEWord (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀ κ)
          (W κ))
        (fun W κ => distinguishingGame
          (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁ κ)
          (W κ))
        WithinDistinguisherControl
        fun κ B => bfvConcreteError (ε κ (prepareControlProfile kGlue sGlue c dGlue B)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hctrl⟩ :=
    exists_withinDistinguisherControl_bfvOneTime d q t m₀ m₁ hq hm₀ hm₁
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW => ?_⟩
  have hhop (bit : Bool) :
      Game.advantage
        (distinguishingGame
          (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ)
          (bfvOneTimeWordDistinguisher d q t (bif bit then m₁ else m₀) W κ))
        (distinguishingGame
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ)) ≤
        ε κ (prepareControlProfile kGlue sGlue c dGlue B) := by
    rw [← distinguishingGame_uniformEnsemble_bfvOneTime (bif bit then m₁ else m₀) W κ]
    exact hLWE κ _ _ (hctrl κ B W bit hW)
  dsimp only
  rw [distinguishingGame_encodedEnsemble_eq_lweWord secret error m₀ W κ,
    distinguishingGame_encodedEnsemble_eq_lweWord secret error m₁ W κ, bfvConcreteError, two_mul]
  game_trans [distinguishingGame
    (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ)]
    using [by simpa using hhop false, by simpa using hhop true]

/-- **Finite-control concrete BFV single-ciphertext transfer from typed rank-1 Module-LWE.** -/
theorem oneTime_controlWithin_of_moduleLWEWith (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀ κ)
          (W κ))
        (fun W κ => distinguishingGame
          (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁ κ)
          (W κ))
        WithinDistinguisherControl
        fun κ B => bfvConcreteError (ε κ (prepareControlProfile kGlue sGlue c dGlue B)) := by
  refine oneTime_controlWithin_of_moduleLWEWord d q t m₀ m₁ hq hm₀ hm₁ fun κ B W hW => ?_
  dsimp only
  rw [ModuleLWE.distinguishingGame_realEnsemble, ModuleLWE.distinguishingGame_uniformEnsemble]
  exact hLWE κ B (ModuleLWE.Distinguisher.ofWords W) (withinModuleLWEControl_ofWords hW)

/-- **Finite-control concrete BFV single-ciphertext transfer from uniform-secret rank-1
Module-LWE.** -/
theorem oneTime_controlWithin_of_moduleLWE (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {noise : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame
        (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ)))
        (PMF.pi fun _ : Fin 1 => noise κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble d q t
            (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
            (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₀ κ) (W κ))
        (fun W κ => distinguishingGame
          (encodedEnsemble d q t
            (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
            (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₁ κ) (W κ))
        WithinDistinguisherControl
        fun κ B => bfvConcreteError (ε κ (prepareControlProfile kGlue sGlue c dGlue B)) :=
  oneTime_controlWithin_of_moduleLWEWith d q t m₀ m₁ hq hm₀ hm₁ hLWE

/-- Word-level reduction distinguisher from joint `(rlk, ct)` BFV ciphertexts to `CircularSecure`
samples `(rlk, sampleWord)`. -/
def bfvRelinWordDistinguisher (d q t : ℕ → ℕ)
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (W : Crypto.Distinguisher) :
    Crypto.Distinguisher :=
  fun κ word =>
    let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
    W κ (encProd encBits encBits
      (pair.1, shiftWord (q κ) (coeffResidues (scalePlain (q := q κ) (m κ))) pair.2))

private def bfvRelinPost (d q t : ℕ → ℕ)
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) (word : List Bool) : List Bool :=
  let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
  encProd encBits encBits
    (pair.1, shiftWord (q κ) (coeffResidues (scalePlain (q := q κ) (m κ))) pair.2)

private theorem bfvRelinPost_apply {d q t ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ)
    (rlk : KeySwitchKey (d κ) (q κ) (ℓ κ))
    (p : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ))) :
    bfvRelinPost d q t m κ (encodeRelinAndSample rlk (ModuleLWE.encodeSample p)) =
      encodeRelinAndSample rlk (ModuleLWE.encodeSample
        (shiftSample (scalePlain (q := q κ) (m κ)) p)) := by
  simp only [bfvRelinPost, encodeRelinAndSample, Decoder.decode_enc, shiftWord_encodeSample]

private theorem distinguishingGame_circularReal_relin {d q t b ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (W : Crypto.Distinguisher) (κ : ℕ) :
    distinguishingGame (relinEncodedEnsemble d q t b ℓ secret error m κ) (W κ) =
      distinguishingGame (circularRealEnsemble d q b ℓ secret error κ)
        (bfvRelinWordDistinguisher d q t m W κ) := by
  have hmap : (circularRealEnsemble d q b ℓ secret error κ).map (bfvRelinPost d q t m κ) =
      relinEncodedEnsemble d q t b ℓ secret error m κ := by
    unfold circularRealEnsemble relinEncodedEnsemble withRelinKeyLaw
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun rlk => ?_))
    rw [← uniform_map_ofCoeffs_mat, PMF.bind_map]
    dsimp only [Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun A =>
      congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
    rw [bfvRelinPost_apply]
    refine congrArg (encodeRelinAndSample rlk)
      (congrArg ModuleLWE.encodeSample (congrArg (pairToCtEquiv (d κ) (q κ)).symm ?_))
    simp only [shiftCt, pairToCtEquiv_apply, ofCoeffs_sample_one]
  simp only [← hmap, distinguishingGame_eq_bind, pmf_norm]
  rfl

private theorem distinguishingGame_circularIdeal_relin {d q t ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (W : Crypto.Distinguisher) (κ : ℕ) :
    distinguishingGame (circularIdealEnsemble d q ℓ κ)
        (bfvRelinWordDistinguisher d q t m W κ) =
      distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ) := by
  have hmap : (circularIdealEnsemble d q ℓ κ).map (bfvRelinPost d q t m κ) =
      circularIdealEnsemble d q ℓ κ := by
    unfold circularIdealEnsemble
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun rlk => ?_)
    conv_rhs => rw [← uniform_map_shiftSample (scalePlain (q := q κ) (m κ))]
    simp only [pmf_norm]
    exact congrArg (PMF.bind _) (funext fun p => congrArg PMF.pure (bfvRelinPost_apply m κ rlk p))
  conv_rhs => rw [← hmap]
  simp only [distinguishingGame_eq_bind, pmf_norm]
  rfl

private theorem computableInPolyTime_bfvRelinPost {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        let pair := (Decoder.pair Decoder.bits Decoder.bits).decode p.2
        encProd encBits encBits (pair.1, shiftWord (q p.1) (mCoeffs p.1) pair.2))
      (encProd encUnary encBits) encBits := by
  have hsw := computableInPolyTime_shiftWord hq hm
  polytime

/-- Explicit finite-control bound for `bfvRelinWordDistinguisher` across both challenge bits
`false`/`true` (`m₀`/`m₁`), independent of `W`, `B`, and `κ`. -/
theorem exists_withinDistinguisherControl_bfvRelin (d q t : ℕ → ℕ)
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : ControlProfile) (W : Crypto.Distinguisher) (bit : Bool),
        WithinDistinguisherControl κ B W →
        WithinDistinguisherControl κ (prepareControlProfile kGlue sGlue c dGlue B)
          (bfvRelinWordDistinguisher d q t (bif bit then m₁ else m₀) W) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, h⟩ := exists_withinDistinguisherControl_prepareTwo
    (computableInPolyTime_bfvRelinPost hq hm₀) (computableInPolyTime_bfvRelinPost hq hm₁)
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W bit hW => ?_⟩
  cases bit
  · have h₀ : bfvRelinWordDistinguisher d q t (bif false then m₁ else m₀) W =
        fun k word => W k (bif false then
          (let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
           encProd encBits encBits
             (pair.1, shiftWord (q k) (coeffResidues (scalePlain (q := q k) (m₁ k))) pair.2))
          else
          (let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
           encProd encBits encBits
             (pair.1,
               shiftWord (q k) (coeffResidues (scalePlain (q := q k) (m₀ k))) pair.2))) := rfl
    rw [h₀]
    exact h κ B W false hW
  · have h₁ : bfvRelinWordDistinguisher d q t (bif true then m₁ else m₀) W =
        fun k word => W k (bif true then
          (let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
           encProd encBits encBits
             (pair.1, shiftWord (q k) (coeffResidues (scalePlain (q := q k) (m₁ k))) pair.2))
          else
          (let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
           encProd encBits encBits
             (pair.1,
               shiftWord (q k) (coeffResidues (scalePlain (q := q k) (m₀ k))) pair.2))) := rfl
    rw [h₁]
    exact h κ B W true hW

/-- **Finite-control concrete BFV relinearization transfer.** Lifts concrete finite-control
circular-security bounds (`circularRealEnsemble` vs `circularIdealEnsemble`) to concrete
single-ciphertext `(rlk, ct)` indistinguishability for `relinEncodedEnsemble`. -/
theorem relin_controlWithin_of_circularControlWithin (d q t b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q b ℓ secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame (relinEncodedEnsemble d q t b ℓ secret error m₀ κ) (W κ))
        (fun W κ => distinguishingGame (relinEncodedEnsemble d q t b ℓ secret error m₁ κ) (W κ))
        WithinDistinguisherControl
        fun κ B => bfvConcreteError (ε κ (prepareControlProfile kGlue sGlue c dGlue B)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hctrl⟩ :=
    exists_withinDistinguisherControl_bfvRelin d q t m₀ m₁ hq hm₀ hm₁
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW => ?_⟩
  have hhop (bit : Bool) :
      Game.advantage
        (distinguishingGame (circularRealEnsemble d q b ℓ secret error κ)
          (bfvRelinWordDistinguisher d q t (bif bit then m₁ else m₀) W κ))
        (distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ)) ≤
        ε κ (prepareControlProfile kGlue sGlue c dGlue B) := by
    rw [← distinguishingGame_circularIdeal_relin (bif bit then m₁ else m₀) W κ]
    exact hcirc κ _ _ (hctrl κ B W bit hW)
  dsimp only
  rw [distinguishingGame_circularReal_relin secret error m₀ W κ,
    distinguishingGame_circularReal_relin secret error m₁ W κ, bfvConcreteError, two_mul]
  game_trans [distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ)]
    using [by simpa using hhop false, by simpa using hhop true]

/-- Pointwise four-hop word-level concrete advantage decomposition for `relinEncodedEnsemble`,
separating circular-key decoupling (`withRelinKeyLaw` vs `withUniformRelinKeyLaw`) from rank-1
`ModuleLWE.advantage`. -/
theorem advantage_relinEncodedEnsemble_le (d q t b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (W : Crypto.Distinguisher) (κ : ℕ) :
    let evalD (p : PMF (KeySwitchKey (d κ) (q κ) (ℓ κ) × Ciphertext (d κ) (q κ))) : Game :=
      p.bind fun x => ProbComp.eval (W κ (encodeRelinAndSample x.1 (encodeCiphertext x.2)))
    let realG m :=
      evalD (withRelinKeyLaw (ℓ κ) (b κ) (polyLaw (secret κ)) (polyLaw (error κ)) m)
    let unifG m :=
      evalD (withUniformRelinKeyLaw (ℓ κ) (polyLaw (secret κ)) (polyLaw (error κ)) m)
    let D_lwe m A b_vec := do
      let raw ← ProbComp.uniform
        (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ) × Negacyclic (ZMod (q κ)) (d κ))
      W κ (encodeRelinAndSample ⟨fun j => ⟨(raw j).1, (raw j).2⟩⟩
        (encodeCiphertext (shiftCt (scalePlain (q := q κ) m)
          (pairToCtEquiv (d κ) (q κ) (A, b_vec)))))
    Game.advantage
        (distinguishingGame (relinEncodedEnsemble d q t b ℓ secret error m₀ κ) (W κ))
        (distinguishingGame (relinEncodedEnsemble d q t b ℓ secret error m₁ κ) (W κ)) ≤
      Game.advantage (realG (m₀ κ)) (unifG (m₀ κ)) +
      Game.advantage (realG (m₁ κ)) (unifG (m₁ κ)) +
      (ModuleLWE.advantage (secret κ) (error κ) (D_lwe (m₀ κ)) +
       ModuleLWE.advantage (secret κ) (error κ) (D_lwe (m₁ κ))) := by
  have hrel (m : Negacyclic (ZMod (t κ)) (d κ)) :
      distinguishingGame ((withRelinKeyLaw (ℓ κ) (b κ) (polyLaw (secret κ))
        (polyLaw (error κ)) m).map fun x => encodeRelinAndSample x.1 (encodeCiphertext x.2))
        (W κ) =
      (withRelinKeyLaw (ℓ κ) (b κ) (polyLaw (secret κ)) (polyLaw (error κ)) m).bind fun x =>
        ProbComp.eval (W κ (encodeRelinAndSample x.1 (encodeCiphertext x.2))) := by
    simp only [distinguishingGame_eq_bind, pmf_norm]
  dsimp only [relinEncodedEnsemble]
  rw [hrel (m₀ κ), hrel (m₁ κ)]
  exact relin_oneTime_advantage_le (b κ) (secret κ) (error κ) (m₀ κ) (m₁ κ)
    fun x => W κ (encodeRelinAndSample x.1 (encodeCiphertext x.2))

/-- Recover asymptotic `DecisionModuleLWEWith` from finite-control `WithinModuleLWEControl`
bounds whose error surface is negligible along every polynomially bounded `ControlProfile`. -/
theorem decisionModuleLWEWith_of_controlWithin {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
    {error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl m d n q) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    DecisionModuleLWEWith m d n q secret error := by
  intro D hD
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg B hB) fun κ => hLWE κ B D (hw κ)

/-- Recover asymptotic `DecisionModuleLWE` from finite-control `WithinModuleLWEControl`
bounds whose error surface is negligible along every polynomially bounded `ControlProfile`. -/
theorem decisionModuleLWE_of_controlWithin {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame
        (PMF.uniformOfFintype (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
        (PMF.pi fun _ : Fin (m κ) => noise κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl m d n q) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    DecisionModuleLWE m d n q noise :=
  decisionModuleLWEWith_of_controlWithin hLWE hneg

/-- Recover asymptotic BFV single-ciphertext symmetric indistinguishability directly from
finite-control rank-1 `WithinModuleLWEControl` concrete bounds. -/
theorem oneTime_indistinguishable_of_controlWithin (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀)
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁) := by
  obtain ⟨kGlue, sGlue, c, dGlue, -, -, hconc⟩ :=
    oneTime_controlWithin_of_moduleLWEWith d q t m₀ m₁ hq hm₀ hm₁ hLWE
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  have hpol : PolynomiallyBounded (prepareControlProfile kGlue sGlue c dGlue B).profile :=
    polynomiallyBounded_prepareSteps hB
  exact (hneg _ hpol).const_mul 2

/-- Recover asymptotic `CircularSecure` from finite-control `WithinDistinguisherControl` bounds
that are negligible along every polynomially bounded `ControlProfile`. -/
theorem circularSecure_of_controlWithin {d q b ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q b ℓ secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    CircularSecure d q b ℓ secret error :=
  indistinguishable_of_controlWithin hcirc hneg

/-- Recover asymptotic joint `(rlk, ct)` BFV single-ciphertext symmetric indistinguishability
directly from finite-control `WithinDistinguisherControl` circular security. -/
theorem relin_oneTime_indistinguishable_of_circularControlWithin (d q t b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q b ℓ secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable
      (relinEncodedEnsemble d q t b ℓ secret error m₀)
      (relinEncodedEnsemble d q t b ℓ secret error m₁) := by
  obtain ⟨kGlue, sGlue, c, dGlue, -, -, hconc⟩ :=
    relin_controlWithin_of_circularControlWithin d q t b ℓ m₀ m₁ hq hm₀ hm₁ hcirc
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  have hpol : PolynomiallyBounded (prepareControlProfile kGlue sGlue c dGlue B).profile :=
    polynomiallyBounded_prepareSteps hB
  exact (hneg _ hpol).const_mul 2

/-! ### Sharpness, Parameter Degeneracy, and Unconditional Concrete Breaks -/

/-- **Fresh decryption guard strictness:** the strict inequality
`2 * (t * B_v + (q % t) * (t - 1)) < q` cannot be weakened to `≤`. At `d = 1, t = 2, q = 4`,
`B_v = 1`, `bfvDecryptRatio 4 2 1 = 1`, yet encrypting `0` with `v = 1` decrypts incorrectly. -/
theorem decrypt_encrypt_fails_at_half_modulus :
    bfvDecryptRatio 4 2 1 = 1 ∧
      decrypt 2 (0 : Negacyclic (ZMod 4) 1)
        (encrypt 2 (0 : Negacyclic (ZMod 4) 1) 0 (Negacyclic.ofCoeffs ![1]) 0) ≠ 0 := by
  refine ⟨by norm_num [bfvDecryptRatio], ?_⟩
  simp only [decrypt, ZMod.modulusSwitch, ZMod.round_scale_eq_div (by decide : 0 < 4)]
  decide

/-- **Homomorphic addition wrap-around sharpness:** when `q % t ≠ 0` (`d = 1, t = 3, q = 7`, where
`q % t = 1` and `bfvDecryptRatio 7 3 0 = 4 / 7 < 1` so both fresh ciphertexts decrypt with zero
noise), adding encryptions of `2` and `2` fails decryption because modular carry contributes
`q % t = 1` (`bfvDecryptRatio 7 3 1 = 10 / 7 ≥ 1`). -/
theorem decrypt_add_fails_without_rem_margin :
    bfvDecryptRatio 7 3 0 < 1 ∧ 1 ≤ bfvDecryptRatio 7 3 (bfvAddNoiseBound 7 3 0 0) ∧
      let s : Negacyclic (ZMod 7) 1 := 0
      let m : Negacyclic (ZMod 3) 1 := Negacyclic.ofCoeffs ![2]
      let ct := encrypt 3 s 0 0 m
      decrypt 3 s ct = m ∧ decrypt 3 s (ct + ct) ≠ m + m := by
  refine ⟨by norm_num [bfvDecryptRatio], by norm_num [bfvDecryptRatio, bfvAddNoiseBound], ?_⟩
  simp only [decrypt, ZMod.modulusSwitch, ZMod.round_scale_eq_div (by decide : 0 < 7)]
  decide

/-- When `q < t`, `BFV.delta q t = 0`, so `scalePlain` vanishes identically on all plaintexts. -/
theorem scalePlain_eq_zero_of_lt {d q t : ℕ} (hqt : q < t) (m : Negacyclic (ZMod t) d) :
    scalePlain (q := q) m = 0 := by
  simp [scalePlain, delta, Nat.div_eq_of_lt hqt]

/-- Degenerate `q < t` scaling makes `ciphertextLaw` independent of the plaintext (`advantage = 0`),
while simultaneously collapsing noiseless decryption on `0 ≠ 1`. -/
theorem ciphertextLaw_eq_of_lt {d q t : ℕ} [NeZero q] (hqt : q < t)
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d)) (m₀ m₁ : Negacyclic (ZMod t) d) :
    ciphertextLaw secretLaw errorLaw m₀ = ciphertextLaw secretLaw errorLaw m₁ := by
  simp [ciphertextLaw, scalePlain_eq_zero_of_lt hqt]

/-- When `q < t` (`1 ≤ d`, `2 ≤ t`), encryptions of distinct plaintexts `0 ≠ 1` collide upon
decryption even with zero noise. -/
theorem decrypt_encrypt_collides_of_lt {d q t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t) (hqt : q < t)
    (s a : Negacyclic (ZMod q) d) :
    (0 : Negacyclic (ZMod t) d) ≠ 1 ∧
      decrypt t s (encrypt t s a 0 (0 : Negacyclic (ZMod t) d)) =
        decrypt t s (encrypt t s a 0 1) := by
  have : NeZero t := ⟨by omega⟩
  refine ⟨fun h => ?_, ?_⟩
  · have h0 := congrArg (fun p : Negacyclic (ZMod t) d => (p.coeffs ⟨0, hd⟩).val) h
    have ht1 : 1 < t := by omega
    simp only [Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero, Negacyclic.coeffs_one,
      ↓reduceIte, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt ht1] at h0
    omega
  · have hΔ : delta q t = 0 := Nat.div_eq_of_lt hqt
    simp only [decrypt, Ciphertext.phase, encrypt, hΔ, Nat.cast_zero, zero_smul, zero_add]

/-- Strict-PPT word distinguisher checking whether the decoded sample body vector equals
`target κ`. -/
def bfvBodyEqDistinguisher (target : ℕ → List ℕ) : Crypto.Distinguisher :=
  fun κ word =>
    pure (((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word).2 == target κ)

/-- `bfvBodyEqDistinguisher target` is uniform strict PPT whenever `target` is computable in
polynomial time. -/
theorem isPPT_bfvBodyEqDistinguisher {target : ℕ → List ℕ}
    (ht : ComputableInPolyTime target encUnary (encList encNat)) :
    IsPPT encBool (bfvBodyEqDistinguisher target) := by
  unfold bfvBodyEqDistinguisher
  realize_ppt

private theorem coeffResidues_scalePlain_one_ne_zero {d q t : ℕ} (hd : 1 ≤ d)
    (ht : 2 ≤ t) (htq : t ≤ q) :
    coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d)) ≠
      coeffResidues (scalePlain (q := q) (0 : Negacyclic (ZMod t) d)) := by
  have : NeZero t := ⟨by omega⟩
  intro h
  have hc := congrArg (fun l : List ℕ => l.getD 0 0) h
  have h1d : 0 < 1 * d := by omega
  have h0eq : (finProdFinEquiv.symm ⟨0, h1d⟩) = (0, ⟨0, hd⟩) := by
    apply finProdFinEquiv.symm_apply_eq.mpr
    ext; rfl
  have hΔ_pos : 0 < delta q t := Nat.div_pos htq (by omega)
  have hΔ_lt : delta q t < q := Nat.div_lt_self (by omega) (by omega)
  simp only [coeffResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left h1d,
    Option.getD_some, flattenPolyVec, Function.comp_apply, Function.uncurry, h0eq] at hc
  simp only [scalePlain, Negacyclic.coeffs_smul, coeffs_mapPoly, Int.coe_castRingHom,
    Pi.smul_apply, coeffs_plainLift, Negacyclic.coeffs_one, Negacyclic.coeffs_zero, Pi.zero_apply,
    ↓reduceIte, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < t), ZMod.val_zero,
    Nat.cast_one, Nat.cast_zero, Int.cast_one, Int.cast_zero, smul_eq_mul, mul_one, mul_zero,
    ZMod.val_natCast, Nat.mod_eq_of_lt hΔ_lt] at hc
  omega

/-- **Unconditional zero-secret noiseless ciphertext break (`advantage = 1`).** With `secret = 0`
and `error = 0`, `bfvBodyEqDistinguisher` achieves exact advantage `1` whenever `1 ≤ d κ`,
`2 ≤ t κ`, and `t κ ≤ q κ`. -/
theorem advantage_bfvBodyEq_zeroSecretZeroNoise_eq_one (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, 1 ≤ d κ) (ht : ∀ κ, 2 ≤ t κ) (htq : ∀ κ, t κ ≤ q κ) (κ : ℕ) :
    let target := fun k => coeffResidues (scalePlain (q := q k) (1 : Negacyclic (ZMod (t k)) (d k)))
    Game.advantage
      (distinguishingGame (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 0) κ) (bfvBodyEqDistinguisher target κ))
      (distinguishingGame (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 1) κ) (bfvBodyEqDistinguisher target κ)) = 1 := by
  intro target
  have heval (m : (k : ℕ) → Negacyclic (ZMod (t k)) (d k)) :
      distinguishingGame (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) m κ)
        (bfvBodyEqDistinguisher target κ) =
        PMF.pure (coeffResidues (scalePlain (q := q κ) (m κ)) == target κ) := by
    simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, shiftCtLaw,
      bfvBodyEqDistinguisher, encodeCiphertext, ModuleLWE.encodeSample, pmf_norm, mul_zero,
      zero_add, ProbComp.eval_pure]
    have hconst (a : Negacyclic (ZMod (q κ)) (d κ)) :
        (pairToCtEquiv (d κ) (q κ)).symm ⟨a, scalePlain (q := q κ) (m κ)⟩ =
          (Matrix.of fun _ _ => a.coeffs, fun _ => (scalePlain (q := q κ) (m κ)).coeffs) := rfl
    have hbind : ((PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ))).bind fun a =>
        PMF.pure (((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
          (encProd encBits (encList encNat)
            (ModuleSIS.encodeMatrix ((pairToCtEquiv (d κ) (q κ)).symm
              ⟨a, scalePlain (q := q κ) (m κ)⟩).1,
              List.ofFn fun c : Fin (1 * d κ) =>
                (flattenPolyVec ((pairToCtEquiv (d κ) (q κ)).symm
                  ⟨a, scalePlain (q := q κ) (m κ)⟩).2 c).val))).2 == target κ)) =
        PMF.pure (coeffResidues (scalePlain (q := q κ) (m κ)) == target κ) := by
      have harg (a : Negacyclic (ZMod (q κ)) (d κ)) :
          (((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
            (encProd encBits (encList encNat)
              (ModuleSIS.encodeMatrix ((pairToCtEquiv (d κ) (q κ)).symm
                ⟨a, scalePlain (q := q κ) (m κ)⟩).1,
                List.ofFn fun c : Fin (1 * d κ) =>
                  (flattenPolyVec ((pairToCtEquiv (d κ) (q κ)).symm
                    ⟨a, scalePlain (q := q κ) (m κ)⟩).2 c).val))).2 == target κ) =
            (coeffResidues (scalePlain (q := q κ) (m κ)) == target κ) := by
        rw [Decoder.decode_enc]
        rfl
      simp only [harg, PMF.bind_const]
    exact hbind
  rw [heval _, heval _]
  have hne : (coeffResidues (scalePlain (q := q κ) (1 : Negacyclic (ZMod (t κ)) (d κ))) ==
      target κ) = true := by simp [target]
  have h0 : (coeffResidues (scalePlain (q := q κ) (0 : Negacyclic (ZMod (t κ)) (d κ))) ==
      target κ) = false := by
    simp [target, (coeffResidues_scalePlain_one_ne_zero (hd κ) (ht κ) (htq κ)).symm]
  rw [hne, h0, Game.advantage_pure_false_left, Game.succProbability]
  simp

/-- For any uniform strict-PPT `target` schedule computing `scalePlain 1`, every concrete
control bound `ε` satisfied by zero-secret noiseless BFV admits a `PolynomiallyBounded` control
profile `B` with `∀ κ, 1 ≤ ε κ B`. -/
theorem exists_controlProfile_one_le_zeroSecretZeroNoise (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, 1 ≤ d κ) (ht : ∀ κ, 2 ≤ t κ) (htq : ∀ κ, t κ ≤ q κ)
    (htarg : ComputableInPolyTime
      (fun k => coeffResidues (scalePlain (q := q k) (1 : Negacyclic (ZMod (t k)) (d k))))
      encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ)
        (W κ))
      (fun W κ => distinguishingGame
        (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) κ)
        (W κ))
      WithinDistinguisherControl ε) :
    ∃ B, PolynomiallyBounded B.profile ∧ ∀ κ, 1 ≤ ε κ B := by
  let target := fun k => coeffResidues (scalePlain (q := q k) (1 : Negacyclic (ZMod (t k)) (d k)))
  obtain ⟨B, hpol, hW⟩ :=
    ControlTime.exists_withinControlProfile_of_isPPTOn (isPPT_bfvBodyEqDistinguisher htarg)
  refine ⟨B, hpol, fun κ => ?_⟩
  have hle := h κ B (bfvBodyEqDistinguisher target) (hW κ)
  rwa [advantage_bfvBodyEq_zeroSecretZeroNoise_eq_one d q t hd ht htq κ] at hle

/-- No finite-control bound `ε` strictly below `1` on polynomially bounded profiles can hold for
zero-secret noiseless BFV whenever `scalePlain 1` is poly-time computable and
`1 ≤ d κ, 2 ≤ t κ ≤ q κ`. -/
theorem not_oneTimeControlWithin_zeroSecretZeroNoise_of_lt_one (d q t : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hd : ∀ κ, 1 ≤ d κ) (ht : ∀ κ, 2 ≤ t κ) (htq : ∀ κ, t κ ≤ q κ)
    (htarg : ComputableInPolyTime
      (fun k => coeffResidues (scalePlain (q := q k) (1 : Negacyclic (ZMod (t k)) (d k))))
      encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0} (hε : ∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ)
        (W κ))
      (fun W κ => distinguishingGame
        (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) κ)
        (W κ))
      WithinDistinguisherControl ε := by
  intro h
  obtain ⟨B, hpol, hge⟩ := exists_controlProfile_one_le_zeroSecretZeroNoise d q t hd ht htq htarg h
  obtain ⟨κ, hlt⟩ := hε B hpol
  exact (not_le_of_gt hlt) (hge κ)

/-- Zero-secret noiseless BFV is never `ComputationallyIndistinguishable` when `scalePlain 1` is
poly-time computable and `1 ≤ d κ`, `2 ≤ t κ ≤ q κ`. -/
theorem not_oneTime_indistinguishable_zeroSecretZeroNoise (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, 1 ≤ d κ) (ht : ∀ κ, 2 ≤ t κ) (htq : ∀ κ, t κ ≤ q κ)
    (htarg : ComputableInPolyTime
      (fun k => coeffResidues (scalePlain (q := q k) (1 : Negacyclic (ZMod (t k)) (d k))))
      encUnary (encList encNat)) :
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0))
      (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1)) := by
  let target := fun k => coeffResidues (scalePlain (q := q k) (1 : Negacyclic (ZMod (t k)) (d k)))
  intro h
  have hneg := h (bfvBodyEqDistinguisher target) (isPPT_bfvBodyEqDistinguisher htarg)
  have hadv : ∀ κ, Game.advantage
      (distinguishingGame
        (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ)
        (bfvBodyEqDistinguisher target κ))
      (distinguishingGame
        (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) κ)
        (bfvBodyEqDistinguisher target κ)) = 1 :=
    advantage_bfvBodyEq_zeroSecretZeroNoise_eq_one d q t hd ht htq
  exact not_negligible_const one_ne_zero (hneg.congr hadv)

/-- Strict-PPT word distinguisher testing `mat = matTarget κ ∧ b = plainTarget κ` for an arbitrary
secret distribution when encryption noise vanishes (`A = 0` reveals `Δ • m` unconditionally). -/
def bfvZeroMaskPlainDistinguisher (matTarget : ℕ → List Bool) (plainTarget : ℕ → List ℕ) :
    Crypto.Distinguisher :=
  fun κ word =>
    let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
    pure (p.1 == matTarget κ && p.2 == plainTarget κ)

/-- `bfvZeroMaskPlainDistinguisher` is uniform strict PPT whenever both target functions are
computable in polynomial time. -/
theorem isPPT_bfvZeroMaskPlainDistinguisher {matTarget : ℕ → List Bool} {plainTarget : ℕ → List ℕ}
    (hm : ComputableInPolyTime matTarget encUnary encBits)
    (hp : ComputableInPolyTime plainTarget encUnary (encList encNat)) :
    IsPPT encBool (bfvZeroMaskPlainDistinguisher matTarget plainTarget) := by
  unfold bfvZeroMaskPlainDistinguisher
  realize_ppt

private theorem card_negacyclic_zmod {d q : ℕ} [NeZero q] :
    Fintype.card (Negacyclic (ZMod q) d) = q ^ d := by
  rw [Fintype.card_congr Negacyclic.coeffsEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **Arbitrary-secret noiseless concrete break (`advantage = 1 / q ^ d`).** For ANY secret
distribution `secret`, zero encryption error `error = 0` at fixed `(d, q, t)` (`1 ≤ d`, `2 ≤ t`,
`t ≤ q`) yields exact concrete advantage `(q ^ d : ℝ≥0)⁻¹` via `bfvZeroMaskPlainDistinguisher`. -/
theorem advantage_bfvZeroMaskPlain_zeroNoise_eq_inv {d q t : ℕ} [NeZero q]
    (hd : 1 ≤ d) (ht : 2 ≤ t) (htq : t ≤ q)
    (secret : ℕ → PMF (Negacyclic (ZMod q) d)) (κ : ℕ) :
    let zeroMat : List Bool := ModuleSIS.encodeMatrix (0 : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))
    let target : List ℕ := coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d))
    let W := bfvZeroMaskPlainDistinguisher (fun _ => zeroMat) (fun _ => target)
    Game.advantage
      (distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        secret (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        secret (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ)) = (q ^ d : ℝ≥0)⁻¹ := by
  intro zeroMat target W
  have heval (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d) :
      (W κ (encodeCiphertext ⟨a, a * s + 0 + scalePlain (q := q) m⟩) : ProbComp Bool) =
        pure (decide (a = 0) && decide (coeffResidues (scalePlain (q := q) m) = target)) := by
    simp only [W, bfvZeroMaskPlainDistinguisher, encodeCiphertext, ModuleLWE.encodeSample,
      Decoder.decode_enc]
    have hmat : (((pairToCtEquiv d q).symm ⟨a, a * s + 0 + scalePlain (q := q) m⟩).1) =
        (Matrix.of fun _ _ => a.coeffs) := rfl
    have hmat_eq : (ModuleSIS.encodeMatrix
        ((pairToCtEquiv d q).symm ⟨a, a * s + 0 + scalePlain (q := q) m⟩).1 == zeroMat) =
        decide (a = 0) := by
      rw [hmat]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq, zeroMat, ModuleSIS.encodeMatrix_injective.eq_iff]
      constructor
      · intro hA
        ext i
        exact congrFun (congrFun (congrFun hA 0) 0) i
      · intro ha
        subst ha
        rfl
    rw [hmat_eq]
    by_cases ha : a = 0
    · subst ha
      simp only [decide_true, Bool.true_and, zero_mul, zero_add]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      rfl
    · simp [ha]
  have h0 : distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
      secret (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ) = PMF.pure false := by
    simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, shiftCtLaw, pmf_norm,
      heval, ProbComp.eval_pure]
    have hne : decide (coeffResidues (scalePlain (q := q) (0 : Negacyclic (ZMod t) d)) = target) =
        false := by
      simpa [target] using (coeffResidues_scalePlain_one_ne_zero hd ht htq).symm
    simp [hne]
  have h1_succ : (distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
      secret (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ)) true = (q ^ d : ENNReal)⁻¹ := by
    have h1_eq : distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        secret (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ) =
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          PMF.pure (decide (a = 0)) := by
      simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, shiftCtLaw, pmf_norm,
        heval, ProbComp.eval_pure]
      have htarg : decide (coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d)) =
          target) = true := by
        simp [target]
      simp [htarg]
    rw [h1_eq, PMF.bind_apply, tsum_eq_single (0 : Negacyclic (ZMod q) d)]
    · simp [PMF.uniformOfFintype_apply, card_negacyclic_zmod]
    · intro a ha
      simp [ha]
  rw [h0, Game.advantage_pure_false_left, Game.succProbability, h1_succ]
  simp

private noncomputable def bfvZeroMaskPlainConstW (d q t : ℕ) : Crypto.Distinguisher :=
  let zeroMat : List Bool := ModuleSIS.encodeMatrix (0 : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))
  let target : List ℕ := coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d))
  bfvZeroMaskPlainDistinguisher (fun _ => zeroMat) (fun _ => target)

private theorem isPPT_bfvZeroMaskPlainConstW (d q t : ℕ) :
    IsPPT encBool (bfvZeroMaskPlainConstW d q t) :=
  isPPT_bfvZeroMaskPlainDistinguisher (ComputableInPolyTime.const _)
    (ComputableInPolyTime.const _)

/-- At fixed parameters `(d, q, t)` (`1 ≤ d`, `2 ≤ t ≤ q`) and ANY secret distribution `secret`,
no finite-control bound `ε` strictly below `(q ^ d)⁻¹` on polynomially bounded profiles can hold
with zero encryption noise. -/
theorem not_oneTimeControlWithin_zeroNoise_of_lt_inv {d q t : ℕ} [NeZero q]
    (hd : 1 ≤ d) (ht : 2 ≤ t) (htq : t ≤ q)
    (secret : ℕ → PMF (Negacyclic (ZMod q) d))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hε : ∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < (q ^ d : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        secret (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        secret (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl ε := by
  intro h
  obtain ⟨B, hpol, hW⟩ :=
    ControlTime.exists_withinControlProfile_of_isPPTOn (isPPT_bfvZeroMaskPlainConstW d q t)
  obtain ⟨κ, hlt⟩ := hε B hpol
  have hle := h κ B (bfvZeroMaskPlainConstW d q t) (hW κ)
  dsimp only [bfvZeroMaskPlainConstW] at hle
  rw [advantage_bfvZeroMaskPlain_zeroNoise_eq_inv hd ht htq secret κ] at hle
  exact (not_le_of_gt hlt) hle

/-- Fixed-parameter noiseless BFV (`error = 0`) fails `ComputationallyIndistinguishable` for ANY
secret distribution `secret` whenever `1 ≤ d` and `2 ≤ t ≤ q`. -/
theorem not_oneTime_indistinguishable_zeroNoise_fixedParams {d q t : ℕ} [NeZero q]
    (hd : 1 ≤ d) (ht : 2 ≤ t) (htq : t ≤ q)
    (secret : ℕ → PMF (Negacyclic (ZMod q) d)) :
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t) secret (fun _ => PMF.pure 0)
        (fun _ => 0))
      (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t) secret (fun _ => PMF.pure 0)
        (fun _ => 1)) := by
  intro h
  have hneg := h (bfvZeroMaskPlainConstW d q t) (isPPT_bfvZeroMaskPlainConstW d q t)
  dsimp only [bfvZeroMaskPlainConstW] at hneg
  have hc : (q ^ d : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero d (by exact_mod_cast NeZero.ne q))
  exact not_negligible_const hc
    (hneg.congr (advantage_bfvZeroMaskPlain_zeroNoise_eq_inv hd ht htq secret))

/-- Strict-PPT word distinguisher for joint `(rlk, sampleWord)` circular-security inputs checking
whether the sample body list equals `zeroTarget κ`. -/
def bfvRelinSampleZeroDistinguisher (zeroTarget : ℕ → List ℕ) : Crypto.Distinguisher :=
  fun κ word =>
    let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
    let sample := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode pair.2
    pure (sample.2 == zeroTarget κ)

/-- `bfvRelinSampleZeroDistinguisher zeroTarget` is uniform strict PPT whenever `zeroTarget` is
computable in polynomial time. -/
theorem isPPT_bfvRelinSampleZeroDistinguisher {zeroTarget : ℕ → List ℕ}
    (hz : ComputableInPolyTime zeroTarget encUnary (encList encNat)) :
    IsPPT encBool (bfvRelinSampleZeroDistinguisher zeroTarget) := by
  unfold bfvRelinSampleZeroDistinguisher
  realize_ppt

/-- **Zero-secret noiseless `CircularSecure` concrete break (`advantage = 1 - 1 / q ^ d`).** For
any `d, q, b, ℓ`, zero secret and zero error yield exact advantage `1 - (q κ ^ d κ : ℝ≥0)⁻¹`
between `circularRealEnsemble` and `circularIdealEnsemble`. -/
theorem advantage_bfvRelinSampleZero_eq_one_sub_inv (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    let zeroVec : ℕ → List ℕ := fun k => List.replicate (d k) 0
    let W := bfvRelinSampleZeroDistinguisher zeroVec
    Game.advantage
      (distinguishingGame (circularRealEnsemble d q b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) κ) (W κ))
      (distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ)) =
      1 - (q κ ^ d κ : ℝ≥0)⁻¹ := by
  intro zeroVec W
  have henc (rlk : KeySwitchKey (d κ) (q κ) (ℓ κ))
      (p : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ))) :
      W κ (encodeRelinAndSample rlk (ModuleLWE.encodeSample p)) =
        pure (decide (p.2 = 0)) := by
    simp only [W, bfvRelinSampleZeroDistinguisher, encodeRelinAndSample, ModuleLWE.encodeSample,
      Decoder.decode_enc]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, zeroVec]
    constructor
    · intro hl
      ext i j
      rw [Fin.eq_zero i]
      have hj : j.val < 1 * d κ := by omega
      have hget := congrArg (fun l : List ℕ => l.getD j.val 0) hl
      have h0eq : (finProdFinEquiv.symm ⟨j.val, hj⟩) = (0, j) := by
        apply finProdFinEquiv.symm_apply_eq.mpr
        ext; simp
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hj,
        Option.getD_some, List.getElem?_replicate, j.isLt, ↓reduceIte, flattenPolyVec,
        Function.comp_apply, Function.uncurry, h0eq] at hget
      exact ZMod.val_injective (q κ) (hget.trans ZMod.val_zero.symm)
    · intro hp
      refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
      simp [flattenPolyVec, hp]
  have hs0 (A : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ))) :
      ModuleLWE.sample A 0 0 = 0 := by
    simp [ModuleLWE.sample]
  have hreal : distinguishingGame (circularRealEnsemble d q b ℓ
      (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) κ) (W κ) = PMF.pure true := by
    simp only [distinguishingGame_eq_bind, circularRealEnsemble, pmf_norm, henc,
      ProbComp.eval_pure, hs0, decide_true, PMF.bind_const]
  have hideal_succ : (distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ)) true =
      (q κ ^ d κ : ENNReal)⁻¹ := by
    have hinner (rlk : KeySwitchKey (d κ) (q κ) (ℓ κ)) :
        ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) ×
            (Fin 1 → Fin (d κ) → ZMod (q κ)))).bind fun p =>
          ProbComp.eval (W κ (encodeRelinAndSample rlk (ModuleLWE.encodeSample p)))) true =
          (q κ ^ d κ : ENNReal)⁻¹ := by
      simp only [henc, ProbComp.eval_pure, PMF.bind_apply, PMF.uniformOfFintype_apply,
        tsum_fintype, Fintype.sum_prod_type, PMF.pure_apply]
      have hcard_mat_ne : (Fintype.card (Matrix (Fin 1) (Fin 1)
          (Fin (d κ) → ZMod (q κ))) : ENNReal) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [Fintype.card_prod, ZMod.card, Finset.sum_ite_eq',
        ENNReal.mul_inv (Or.inl hcard_mat_ne) (Or.inl (ENNReal.natCast_ne_top _)),
        ← mul_assoc, ENNReal.mul_inv_cancel hcard_mat_ne (ENNReal.natCast_ne_top _)]
    simp only [distinguishingGame_eq_bind, circularIdealEnsemble, pmf_norm, PMF.bind_apply, hinner,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hreal, Game.advantage_comm, Game.advantage_pure_true, Game.failProbability_eq,
    Game.succProbability, hideal_succ]
  simp

/-- Refute any finite-control circular-security bound `ε` strictly below `1 - (q κ ^ d κ)⁻¹`
under zero secret and zero noise whenever `fun k => List.replicate (d k) 0` is poly-time
computable. -/
theorem not_circularControlWithin_zeroSecretZeroNoise_of_lt (d q b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (hz : ComputableInPolyTime (fun k => List.replicate (d k) 0) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hε : ∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1 - (q κ ^ d κ : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε := by
  let zeroVec : ℕ → List ℕ := fun k => List.replicate (d k) 0
  let W := bfvRelinSampleZeroDistinguisher zeroVec
  intro h
  obtain ⟨B, hpol, hW⟩ :=
    ControlTime.exists_withinControlProfile_of_isPPTOn (isPPT_bfvRelinSampleZeroDistinguisher hz)
  obtain ⟨κ, hlt⟩ := hε B hpol
  have hle := h κ B W (hW κ)
  rw [advantage_bfvRelinSampleZero_eq_one_sub_inv d q b ℓ κ] at hle
  exact (not_le_of_gt hlt) hle

/-- Strict-PPT word distinguisher for joint `(rlk, ct)` ciphertexts extracting the ciphertext word
and applying `bfvBodyEqDistinguisher target`. -/
def bfvRelinBodyEqDistinguisher (target : ℕ → List ℕ) : Crypto.Distinguisher :=
  fun κ word =>
    bfvBodyEqDistinguisher target κ ((Decoder.pair Decoder.bits Decoder.bits).decode word).2

/-- `bfvRelinBodyEqDistinguisher target` is uniform strict PPT whenever `target` is computable in
polynomial time. -/
theorem isPPT_bfvRelinBodyEqDistinguisher {target : ℕ → List ℕ}
    (ht : ComputableInPolyTime target encUnary (encList encNat)) :
    IsPPT encBool (bfvRelinBodyEqDistinguisher target) := by
  unfold bfvRelinBodyEqDistinguisher bfvBodyEqDistinguisher
  realize_ppt

/-- **Unconditional joint `(rlk, ct)` zero-secret noiseless break (`advantage = 1`).** Even with an
unscaled relinearization key present, zero secret and zero error distinguish `0` from `1` with
advantage `1` whenever `1 ≤ d κ` and `2 ≤ t κ ≤ q κ`. -/
theorem advantage_bfvRelinBodyEq_zeroSecretZeroNoise_eq_one (d q t b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hd : ∀ κ, 1 ≤ d κ) (ht : ∀ κ, 2 ≤ t κ) (htq : ∀ κ, t κ ≤ q κ) (κ : ℕ) :
    let target := fun k => coeffResidues (scalePlain (q := q k) (1 : Negacyclic (ZMod (t k)) (d k)))
    Game.advantage
      (distinguishingGame (relinEncodedEnsemble d q t b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ)
        (bfvRelinBodyEqDistinguisher target κ))
      (distinguishingGame (relinEncodedEnsemble d q t b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) κ)
        (bfvRelinBodyEqDistinguisher target κ)) = 1 := by
  intro target
  have hrelin (m : (k : ℕ) → Negacyclic (ZMod (t k)) (d k)) :
      distinguishingGame (relinEncodedEnsemble d q t b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) m κ)
        (bfvRelinBodyEqDistinguisher target κ) =
        distinguishingGame (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) m κ)
          (bfvBodyEqDistinguisher target κ) := by
    have hof0 : Negacyclic.ofCoeffs (0 : Fin (d κ) → ZMod (q κ)) = 0 := by ext; rfl
    simp only [distinguishingGame_eq_bind, relinEncodedEnsemble, withRelinKeyLaw, encodedEnsemble,
      ciphertextLaw, shiftCtLaw, polyLaw, pmf_norm, bfvRelinBodyEqDistinguisher,
      encodeRelinAndSample, Decoder.decode_enc, Pi.zero_apply, hof0,
      bfvBodyEqDistinguisher, ProbComp.eval_pure, PMF.bind_const]
  rw [hrelin _, hrelin _]
  exact advantage_bfvBodyEq_zeroSecretZeroNoise_eq_one d q t hd ht htq κ

/-- No finite-control bound `ε` strictly below `1` on polynomially bounded profiles can hold for
joint `(rlk, ct)` zero-secret noiseless BFV whenever `scalePlain 1` is poly-time computable and
`1 ≤ d κ, 2 ≤ t κ ≤ q κ`. -/
theorem not_relinOneTimeControlWithin_zeroSecretZeroNoise_of_lt_one (d q t b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hd : ∀ κ, 1 ≤ d κ) (ht : ∀ κ, 2 ≤ t κ) (htq : ∀ κ, t κ ≤ q κ)
    (htarg : ComputableInPolyTime
      (fun k => coeffResidues (scalePlain (q := q k) (1 : Negacyclic (ZMod (t k)) (d k))))
      encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0} (hε : ∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (relinEncodedEnsemble d q t b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame (relinEncodedEnsemble d q t b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl ε := by
  let target := fun k => coeffResidues (scalePlain (q := q k) (1 : Negacyclic (ZMod (t k)) (d k)))
  intro h
  obtain ⟨B, hpol, hW⟩ :=
    ControlTime.exists_withinControlProfile_of_isPPTOn (isPPT_bfvRelinBodyEqDistinguisher htarg)
  obtain ⟨κ, hlt⟩ := hε B hpol
  have hle := h κ B (bfvRelinBodyEqDistinguisher target) (hW κ)
  rw [advantage_bfvRelinBodyEq_zeroSecretZeroNoise_eq_one d q t b ℓ hd ht htq κ] at hle
  exact (not_le_of_gt hlt) hle

/-- Joint `(rlk, ct)` zero-secret noiseless BFV is never `ComputationallyIndistinguishable` when
`scalePlain 1` is poly-time computable and `1 ≤ d κ`, `2 ≤ t κ ≤ q κ`. -/
theorem not_relinOneTime_indistinguishable_zeroSecretZeroNoise (d q t b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hd : ∀ κ, 1 ≤ d κ) (ht : ∀ κ, 2 ≤ t κ) (htq : ∀ κ, t κ ≤ q κ)
    (htarg : ComputableInPolyTime
      (fun k => coeffResidues (scalePlain (q := q k) (1 : Negacyclic (ZMod (t k)) (d k))))
      encUnary (encList encNat)) :
    ¬ ComputationallyIndistinguishable
      (relinEncodedEnsemble d q t b ℓ (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 0))
      (relinEncodedEnsemble d q t b ℓ (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 1)) := by
  let target := fun k => coeffResidues (scalePlain (q := q k) (1 : Negacyclic (ZMod (t k)) (d k)))
  intro h
  have hneg := h (bfvRelinBodyEqDistinguisher target) (isPPT_bfvRelinBodyEqDistinguisher htarg)
  exact not_negligible_const one_ne_zero
    (hneg.congr (advantage_bfvRelinBodyEq_zeroSecretZeroNoise_eq_one d q t b ℓ hd ht htq))

end Cslib.Crypto.RLWE.BFV
