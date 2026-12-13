/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.ThresholdRSA.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete bounds and refutations for static-corruption threshold RSA

This module provides finite-control concrete `(t, q, ε)` transfers, `< 1` regime criteria,
asymptotic recovery, and concrete refutation witnesses for Shoup's `2Δ`-scaled unverified-share
threshold RSA core EUF-CMA step (`CslibFrontier/Crypto/Computational/ThresholdRSA/Security.lean`)
and the underlying unit-preimage RSA inversion game
(`CslibFrontier/Crypto/Computational/RSAUnitInversion.lean`).

## Scope and limitations (matching `ThresholdRSA/Security.lean`, `#5293`)

* Covers the **static-corruption, unverified-share, per-message-freshness ROM core step**
  (`staticUnverifiedThreshRSAEufCmaGame`, `StaticUnverifiedThreshRSAEUFCMA`) for fixed `(parties,
  threshold)` and stateless `corrupt → forge`; robustness/verification keys `VK_i`, Chaum–Pedersen
  NIZK proofs, and threshold-quota freshness remain out of scope under `#5293`.
* `WithinRSAUnitControl` specializes `ControlTime.WithinControlProfile` to `RSAInverter` (`#5285`,
  `#11120`) and recovers `RSAUnitOneWay` (`rsaUnitOneWay_of_controlWithin`).
* `WithinThreshRSAControl` pairs query-polynomial parameters `(qC, qD)` on `ThresholdForger.forge`
  with the finite-control `ControlProfile` `inv` of the simulator reduction
  `staticUnverifiedThreshRSAToUnitRSA`, enabling concrete `Game.SuccWithin` transfers from
  `WithinRSAUnitControl` and asymptotic recovery of `StaticUnverifiedThreshRSAEUFCMA`.

## Main definitions

* `Cslib.Crypto.ThresholdRSA.WithinRSAUnitControl`: finite-control `ControlProfile` admissibility
  predicate on `RSAInverter`.
* `Cslib.Crypto.ThresholdRSA.rsaUnitTrivialOneInverter`: constant `1`-returning uniform strict-PPT
  `RSAInverter`.
* `Cslib.Crypto.ThresholdRSA.threshForgeInputBound`,
  `Cslib.Crypto.ThresholdRSA.threshQueryMax`,
  `Cslib.Crypto.ThresholdRSA.threshConcreteError`: explicit encoded-input size bound, query-budget
  envelope `qMax`, and concrete threshold EUF-CMA error surface.
* `Cslib.Crypto.ThresholdRSA.ThreshRSAControlResources`,
  `Cslib.Crypto.ThresholdRSA.WithinThreshRSAControl`: concrete `(qC, qD, inv)` resource bundle
  and admissibility predicate on `ThresholdForger`.
* `Cslib.Crypto.ThresholdRSA.rsaTrapdoorForger`: explicit `1`-query uniform strict-PPT
  trapdoor-exponent `ThresholdForger`.

## Main results

* `Cslib.Crypto.ThresholdRSA.rsaUnitOneWay_of_controlWithin`: asymptotic recovery of `RSAUnitOneWay`
  from negligible finite-control `WithinRSAUnitControl` bounds.
* `Cslib.Crypto.ThresholdRSA.isPPT_rsaUnitTrivialOneInverter`,
  `Cslib.Crypto.ThresholdRSA.exists_withinRSAUnitControl_rsaUnitTrivialOneInverter`,
  `Cslib.Crypto.ThresholdRSA.succProbability_rsaUnitInversionGame_trivialOne`,
  `Cslib.Crypto.ThresholdRSA.succProbability_rsaUnitInversionGame_trivialOne_ge`,
  `Cslib.Crypto.ThresholdRSA.not_rsaUnitControlWithin_of_totient_le`: exact `φ(N)⁻¹` success
  probability and `(M : ℝ≥0)⁻¹` concrete `WithinRSAUnitControl` refutation.
* `Cslib.Crypto.ThresholdRSA.threshConcreteError_lt_one`: sufficient `< 1` regime criterion on
  `εRSA` and `2 ^ n`.
* `Cslib.Crypto.ThresholdRSA.exists_withinThreshRSAControl_of_isPPT`,
  `Cslib.Crypto.ThresholdRSA.staticUnverifiedThreshRSA_succWithin_of_rsaControl`,
  `Cslib.Crypto.ThresholdRSA.staticUnverifiedThreshRSA_eufCma_of_controlWithin`,
  `Cslib.Crypto.ThresholdRSA.staticUnverifiedThreshRSA_eufCma_of_rsaControlWithin`: concrete
  `Game.SuccWithin` transfer and asymptotic recovery of `StaticUnverifiedThreshRSAEUFCMA`.
* `Cslib.Crypto.ThresholdRSA.isPPT_rsaTrapdoorForger`,
  `Cslib.Crypto.ThresholdRSA.isQueryBounded_rsaTrapdoorForger`,
  `Cslib.Crypto.ThresholdRSA.exists_withinThreshRSAControl_rsaTrapdoorForger`,
  `Cslib.Crypto.ThresholdRSA.succProbability_rsaTrapdoorForger_ge`,
  `Cslib.Crypto.ThresholdRSA.succProbability_rsaTrapdoorForger_pure_eq_one`,
  `Cslib.Crypto.ThresholdRSA.not_threshRSASuccWithin_of_key_mass`,
  `Cslib.Crypto.ThresholdRSA.not_staticUnverifiedThreshRSA_eufCma_of_nonNegligible_key`:
  `1`-query trapdoor forgery lower bound, exact `= 1` fixed-key break, concrete `Game.SuccWithin`
  refutation, and asymptotic `StaticUnverifiedThreshRSAEUFCMA` refutation.

## References

* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold] (static-corruption core setting
  matching `ThresholdRSA/Security.lean`).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §10.6.2, p. 416 (`rsaUnitInversionGame`).
-/

public section

namespace Cslib.Crypto.ThresholdRSA

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Finite-control unit-RSA inversion and trivial guessing break -/

/-- An `RSAInverter` runs within the finite-control profile `B` (`B.tapes`, `B.states`,
`B.profile`) on `encRSAInput ⟨n, pk, y⟩`. -/
abbrev WithinRSAUnitControl (_n : ℕ) (B : ControlProfile) (inverter : RSAInverter) : Prop :=
  WithinControlProfile encRSAInput encNat _n B fun x =>
    Fin.val <$> inverter x.secParam x.publicKey x.challenge

/-- Recover uniform strict-PPT `RSAUnitOneWay` from finite-control `WithinRSAUnitControl` bounds
whose error surface is negligible for every polynomially bounded step profile. -/
theorem rsaUnitOneWay_of_controlWithin {gen : RSAGen}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin (rsaUnitInversionGame gen) WithinRSAUnitControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    RSAUnitOneWay gen := by
  intro inverter hinverter
  obtain ⟨B, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hinverter
  exact negligible_of_le (hneg B hb) fun n => hconc n B inverter (hw n)

/-- Trivial constant `1`-returning `RSAInverter` (falling back to `0` if `pk.N ≤ 1`): wins
`rsaUnitInversionGame` iff the unit preimage `x = 1`. -/
@[expose] def rsaUnitTrivialOneInverter : RSAInverter :=
  fun _ pk y => if h1 : 1 < pk.N then pure ⟨1, h1⟩ else pure ⟨0, y.pos⟩

/-- `rsaUnitTrivialOneInverter` is uniformly strict PPT. -/
theorem isPPT_rsaUnitTrivialOneInverter : rsaUnitTrivialOneInverter.IsPPT := by
  have hcond : IsPPTOn encRSAInput encNat (fun x : RSAInput =>
      if decide (1 < x.publicKey.N) then pure 1 else pure 0) :=
    IsPPTOn.cond (ComputableInPolyTime.binary_lt' (.const 1) (by realize_ppt))
      (ComputableInPolyTime.const 1).isPPTOn (ComputableInPolyTime.const 0).isPPTOn
  refine hcond.congr fun x => ?_
  by_cases h : 1 < x.publicKey.N <;> simp [rsaUnitTrivialOneInverter, h]

/-- `rsaUnitTrivialOneInverter` runs within a single polynomial-profile `ControlProfile` across all
security parameters `n`. -/
theorem exists_withinRSAUnitControl_rsaUnitTrivialOneInverter :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinRSAUnitControl n B rsaUnitTrivialOneInverter :=
  exists_withinControlProfile_of_isPPTOn isPPT_rsaUnitTrivialOneInverter

private theorem rsaUnitInversionGame_trivialOne_apply_true (gen : RSAGen) (n : ℕ) :
    rsaUnitInversionGame gen rsaUnitTrivialOneInverter n true =
      ∑' desc : RSADesc, gen n desc * (desc.totient : ℝ≥0∞)⁻¹ := by
  rw [rsaUnitInversionGame_eq]
  simp only [Bind.bind, PMF.monad_pure_eq_pure, PMF.bind_apply, PMF.pure_apply,
    eq_comm (a := true)]
  refine tsum_congr fun desc => ?_
  congr 1
  have hlt : 1 < desc.modulus := desc.modulus_gt_one
  have : Fact (1 < desc.modulus) := ⟨hlt⟩
  have heq (x : (ZMod desc.modulus)ˣ) :
      ((⟨1, hlt⟩ : Fin desc.modulus) = desc.unitResidue x) ↔ x = 1 := by
    refine ⟨fun h => Units.ext (ZMod.val_injective _ ?_), fun hx => ?_⟩
    · have hv := congrArg Fin.val h
      simpa [RSADesc.unitResidue, ZMod.val_one] using hv.symm
    · subst hx
      ext
      simp [RSADesc.unitResidue, ZMod.val_one]
  have htot : desc.modulus.totient = (desc.p - 1) * (desc.q - 1) := by
    rw [Nat.totient_mul ((Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq),
      Nat.totient_prime desc.hp, Nat.totient_prime desc.hq]
  simp only [rsaUnitTrivialOneInverter, dite_eq_left hlt, ProbComp.eval_pure, PMF.pure_apply,
    decide_eq_true_eq, tsum_fintype, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  simp [heq, PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient, RSADesc.totient, htot]

/-- Exact `φ(N)⁻¹`-weighted success probability of `rsaUnitTrivialOneInverter` in
`rsaUnitInversionGame`. -/
theorem succProbability_rsaUnitInversionGame_trivialOne (gen : RSAGen) (n : ℕ) :
    Game.succProbability (rsaUnitInversionGame gen rsaUnitTrivialOneInverter n) =
      (∑' desc : RSADesc, gen n desc * (desc.totient : ℝ≥0∞)⁻¹).toNNReal := by
  rw [Game.succProbability, rsaUnitInversionGame_trivialOne_apply_true]

/-- Whenever every supported modulus in `(gen n).support` has `desc.totient ≤ M`,
`rsaUnitTrivialOneInverter` succeeds with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem succProbability_rsaUnitInversionGame_trivialOne_ge (gen : RSAGen) (n M : ℕ)
    (hle : ∀ desc ∈ (gen n).support, desc.totient ≤ M) :
    (M : ℝ≥0)⁻¹ ≤
      Game.succProbability (rsaUnitInversionGame gen rsaUnitTrivialOneInverter n) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [rsaUnitInversionGame_trivialOne_apply_true, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hM),
    ENNReal.coe_natCast]
  exact Probability.PMF.le_tsum_mul_of_support (gen n) fun desc hdesc =>
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hle desc hdesc))

/-- **Concrete `WithinRSAUnitControl` refutation:** whenever every supported key in
`(gen n).support` has totient at most `M > 0`, `rsaUnitTrivialOneInverter` refutes any
`Game.SuccWithin` bound strictly below `(M : ℝ≥0)⁻¹` at `n`. -/
theorem not_rsaUnitControlWithin_of_totient_le (gen : RSAGen)
    {ε : ℕ → ControlProfile → ℝ≥0} (n M : ℕ) (_hM : 0 < M)
    (hle : ∀ desc ∈ (gen n).support, desc.totient ≤ M) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinRSAUnitControl m B rsaUnitTrivialOneInverter) ∧
      (ε n B < (M : ℝ≥0)⁻¹ →
        ¬ Game.SuccWithin (rsaUnitInversionGame gen) WithinRSAUnitControl ε) := by
  obtain ⟨B, hB, hw⟩ := exists_withinRSAUnitControl_rsaUnitTrivialOneInverter
  refine ⟨B, hB, hw, fun hε => Game.SuccWithin.not_of_lt n B _ (hw n) ?_⟩
  exact lt_of_lt_of_le hε (succProbability_rsaUnitInversionGame_trivialOne_ge gen n M hle)

/-! ### Concrete threshold RSA `(q, t, ε)` transfer, `< 1` regime, and asymptotic recovery -/

/-- Explicit upper bound on the encoded `(pk, corruptedShares)` input length for `ThresholdForger`
in terms of `parties`, `threshold`, and `keyBound`. -/
@[expose] def threshForgeInputBound (parties threshold keyBound : ℕ) : ℕ :=
  2 * (2 * keyBound + 2 * parties + threshold + 6) +
    threshold * (4 * parties + 2 * keyBound + 8) + 8

/-- Explicit query-budget envelope `qMax` entering
`succProbability_staticUnverifiedThreshRSAEufCmaGame_le`. -/
@[expose] def threshQueryMax (parties threshold keyBound qC qD n : ℕ) : ℕ :=
  qC * (n + threshForgeInputBound parties threshold keyBound + 2) ^ qD + 1

/-- Explicit concrete EUF-CMA error surface `(2 * (qMax + 1)) * εRSA + ((2 * (qMax + 1) * qMax * 5 +
(threshold - 1) * 3) / 2 ^ n)` for `staticUnverifiedThreshRSAEufCmaGame`. -/
@[expose] noncomputable def threshConcreteError (parties threshold keyBound qC qD n : ℕ)
    (εRSA : ℝ≥0) : ℝ≥0 :=
  let qMax := threshQueryMax parties threshold keyBound qC qD n
  (2 * (qMax + 1) : ℝ≥0) * εRSA +
    ((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0)

/-- Non-tautological `< 1` regime criterion for `threshConcreteError`: whenever the RSA-inversion
contribution is at most `1 / 2` and `2 ^ n` exceeds twice the statistical-loss numerator,
`threshConcreteError < 1`. -/
theorem threshConcreteError_lt_one (parties threshold keyBound qC qD n : ℕ) (εRSA : ℝ≥0)
    (hε : (2 * (threshQueryMax parties threshold keyBound qC qD n + 1) : ℝ≥0) * εRSA ≤ 1 / 2)
    (hpow : 2 * (2 * (threshQueryMax parties threshold keyBound qC qD n + 1) *
      threshQueryMax parties threshold keyBound qC qD n * 5 + (threshold - 1) * 3) < 2 ^ n) :
    threshConcreteError parties threshold keyBound qC qD n εRSA < 1 := by
  unfold threshConcreteError
  dsimp only
  set qMax := threshQueryMax parties threshold keyBound qC qD n
  set num := 2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3
  have hdiv : ((num : ℝ≥0) / (2 ^ n : ℝ≥0)) < 1 / 2 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_lt_div_iff₀ h2pos (by positivity)]
    have hpowR : (2 * num : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast hpow
    linarith
  have hsum : (2 * (qMax + 1) : ℝ≥0) * εRSA + (num : ℝ≥0) / (2 ^ n : ℝ≥0) < 1 / 2 + 1 / 2 :=
    add_lt_add_of_le_of_lt hε hdiv
  simpa only [add_halves] using hsum

/-- Concrete resource bundle `(qC, qD, inv)` for a `ThresholdForger`: polynomial query-bound
coefficients `(qC, qD)` for `forge` together with the finite-control `ControlProfile` `inv` of the
induced unit-RSA inverter `staticUnverifiedThreshRSAToUnitRSA`. -/
structure ThreshRSAControlResources where
  /-- Multiplicative query coefficient `qC`. -/
  qC : ℕ
  /-- Query polynomial degree `qD`. -/
  qD : ℕ
  /-- Finite-control profile for the simulator RSA inverter `staticUnverifiedThreshRSAToUnitRSA`. -/
  inv : ControlProfile

/-- Concrete admissibility predicate pairing `(r.qC, r.qD)` query-boundedness of `A.forge` with
finite-control `WithinRSAUnitControl n r.inv` of `staticUnverifiedThreshRSAToUnitRSA`. -/
@[expose] def WithinThreshRSAControl (parties threshold n : ℕ) (r : ThreshRSAControlResources)
    (A : ThresholdForger) : Prop :=
  (∀ input, (A.forge n input).IsQueryBounded (r.qC * (n + input.length + 2) ^ r.qD)) ∧
    WithinRSAUnitControl n r.inv (staticUnverifiedThreshRSAToUnitRSA parties threshold r.qC r.qD A)

/-- Any uniform strict-PPT `ThresholdForger` satisfies `WithinThreshRSAControl` at a single
parameter-independent `(qC, qD, inv)` bundle with polynomially bounded `inv.profile`. -/
theorem exists_withinThreshRSAControl_of_isPPT (parties threshold : ℕ)
    {A : ThresholdForger} (hA : A.IsPPT) :
    ∃ r : ThreshRSAControlResources, PolynomiallyBounded r.inv.profile ∧
      ∀ n, WithinThreshRSAControl parties threshold n r A := by
  obtain ⟨qC, qD, hq⟩ := IsOraclePPT.query_bounds hA.2
  have hR := isPPT_staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD hA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hR
  exact ⟨⟨qC, qD, B⟩, hB, fun n => ⟨fun input => (hq n input).1, hw n⟩⟩

/-- **Concrete `(q, t, ε)` EUF-CMA transfer** for `staticUnverifiedThreshRSAEufCmaGame` from
a finite-control `Game.SuccWithin` bound on `rsaUnitInversionGame` (`WithinRSAUnitControl`). -/
theorem staticUnverifiedThreshRSA_succWithin_of_rsaControl (gen : RSAGen)
    (parties threshold keyBound : ℕ) {εRSA : ℕ → ControlProfile → ℝ≥0}
    (hRSA : Game.SuccWithin (rsaUnitInversionGame gen) WithinRSAUnitControl εRSA)
    (hw : ∀ n, ∀ desc ∈ (gen n).support,
      ∃ w : SafePrimeRSAWitness parties threshold desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q')
    (hkey : ∀ n, ∀ desc ∈ (gen n).support, (encRSAPublicKey desc.publicKey).length ≤ keyBound) :
    Game.SuccWithin (staticUnverifiedThreshRSAEufCmaGame gen parties threshold)
      (WithinThreshRSAControl parties threshold)
      fun n r => threshConcreteError parties threshold keyBound r.qC r.qD n (εRSA n r.inv) := by
  intro n r A hA
  have hred := succProbability_staticUnverifiedThreshRSAEufCmaGame_le gen parties threshold
    r.qC r.qD A n keyBound (hw n) (hkey n) hA.1
  have hinv := hRSA n r.inv (staticUnverifiedThreshRSAToUnitRSA parties threshold r.qC r.qD A) hA.2
  refine hred.trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left hinv zero_le) le_rfl

/-- Recover asymptotic `StaticUnverifiedThreshRSAEUFCMA` from concrete `Game.SuccWithin` bounds
on `WithinThreshRSAControl` whose error surface is negligible whenever `r.inv.profile` is
polynomially bounded. -/
theorem staticUnverifiedThreshRSA_eufCma_of_controlWithin {gen : RSAGen}
    {parties threshold : ℕ} {ε : ℕ → ThreshRSAControlResources → ℝ≥0}
    (hconc : Game.SuccWithin (staticUnverifiedThreshRSAEufCmaGame gen parties threshold)
      (WithinThreshRSAControl parties threshold) ε)
    (hneg : ∀ r : ThreshRSAControlResources,
      PolynomiallyBounded r.inv.profile → Negligible fun n => ε n r) :
    StaticUnverifiedThreshRSAEUFCMA gen parties threshold := by
  intro A hA
  obtain ⟨r, hr, hw⟩ := exists_withinThreshRSAControl_of_isPPT parties threshold hA
  exact negligible_of_le (hneg r hr) fun n => hconc n r A (hw n)

/-- Recover asymptotic `StaticUnverifiedThreshRSAEUFCMA` directly from concrete finite-control
`WithinRSAUnitControl` bounds on `rsaUnitInversionGame` when `εRSA` is negligible on every
polynomially bounded step profile. -/
theorem staticUnverifiedThreshRSA_eufCma_of_rsaControlWithin {gen : RSAGen}
    {parties threshold : ℕ} {εRSA : ℕ → ControlProfile → ℝ≥0}
    (hRSA : Game.SuccWithin (rsaUnitInversionGame gen) WithinRSAUnitControl εRSA)
    (hneg : ∀ B : ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun n => εRSA n B)
    (hw : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      ∃ w : SafePrimeRSAWitness parties threshold desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q')
    (hkey : ∃ c d, ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ c * (n + 1) ^ d) :
    StaticUnverifiedThreshRSAEUFCMA gen parties threshold :=
  RSAUnitOneWay.staticUnverifiedThreshRSA_eufCma
    (rsaUnitOneWay_of_controlWithin hRSA hneg) hw hkey

/-! ### Explicit `1`-query trapdoor forgery witness and concrete refutations -/

/-- Explicit `1`-ROM-query trapdoor-exponent `ThresholdForger`: corrupts no party, queries the
random oracle on `[]` to read up to `digestBits` bits of the `(ZMod N)ˣ` challenge, and forges
`powMod N (Decoder.nat.decode bits) dPriv` on `[]`. -/
@[expose] noncomputable def rsaTrapdoorForger (N dPriv digestBits : ℕ) : ThresholdForger where
  corrupt _ _ := pure ⟨[]⟩
  forge _ _ := do
    let bits ← List.take digestBits <$> ProbOracleComp.query (true, ([] : List Bool))
    return ([], ⟨powMod N (Decoder.nat.decode bits) dPriv⟩)

/-- For all `(N, dPriv, digestBits)`, `rsaTrapdoorForger N dPriv digestBits` is uniformly strict
PPT. -/
theorem isPPT_rsaTrapdoorForger (N dPriv digestBits : ℕ) :
    (rsaTrapdoorForger N dPriv digestBits).IsPPT := by
  refine ⟨by realize_ppt [rsaTrapdoorForger], ?_⟩
  have hD := Decoder.nat.computableInPolyTime
  have hpow :
      ComputableInPolyTime
        (fun pair : (ℕ × List Bool) × List Bool => powMod N (Decoder.nat.decode pair.2) dPriv)
        (encProd (encProd encUnary encBits) encBits) encNat :=
    computableInPolyTime_powMod (.const N) (hD.comp (.snd _ _)) (.const dPriv)
  apply IsOraclePPTOn.isOraclePPT
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · exact IsOraclePPTOn.query_take true (ComputableInPolyTime.const ([] : List Bool))
      (ComputableInPolyTime.const digestBits)
  · exact ((ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod
      (encThresholdRSASig_mk_polyTime hpow)).isPPTOn.isOraclePPTOn

/-- `rsaTrapdoorForger N dPriv digestBits` always issues at most `1` oracle query. -/
theorem isQueryBounded_rsaTrapdoorForger (N dPriv digestBits n : ℕ) (input : List Bool) :
    ((rsaTrapdoorForger N dPriv digestBits).forge n input).IsQueryBounded 1 := by
  have hq :
      (List.take digestBits <$>
        ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
          (true, ([] : List Bool))).IsQueryBounded 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  exact (hq.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (Nat.add_zero 1).le

/-- `rsaTrapdoorForger N dPriv digestBits` runs within a single `ThreshRSAControlResources` bundle
with `qC = 1`, `qD = 0`, and polynomially bounded `inv.profile`. -/
theorem exists_withinThreshRSAControl_rsaTrapdoorForger (parties threshold N dPriv digestBits : ℕ) :
    ∃ r : ThreshRSAControlResources, PolynomiallyBounded r.inv.profile ∧
      r.qC = 1 ∧ r.qD = 0 ∧
      ∀ n, WithinThreshRSAControl parties threshold n r (rsaTrapdoorForger N dPriv digestBits) := by
  have hR := isPPT_staticUnverifiedThreshRSAToUnitRSA parties threshold 1 0
    (isPPT_rsaTrapdoorForger N dPriv digestBits)
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hR
  refine ⟨⟨1, 0, B⟩, hB, rfl, rfl, fun n => ⟨fun input => ?_, hw n⟩⟩
  simpa using isQueryBounded_rsaTrapdoorForger N dPriv digestBits n input

private theorem eval_staticUnverifiedThreshRSAEufCmaGame_pure_trapdoor
    (parties threshold digestBits n : ℕ) (desc : RSADesc)
    (hth : 0 < threshold) (hm0 : safePrimeM desc ≠ 0) (hbits : desc.modulus < 2 ^ digestBits) :
    staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure desc) parties threshold
      (rsaTrapdoorForger desc.modulus desc.d digestBits) n = PMF.pure true := by
  simp only [staticUnverifiedThreshRSAEufCmaGame, rsaTrapdoorForger, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, List.nodup_nil,
    List.all_nil, List.length_nil]
  rw [ite_eq_right (by simpa using hth.ne'), dite_eq_right hm0]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun coeffs _ => ?_).trans
    (PMF.bind_const _ _)
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, realThresholdOracle,
    realHashLookup, List.find?_nil, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_map, PMF.pure_bind, PMF.bind_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun d _ => ?_).trans
    (PMF.bind_const _ _)
  have hlen : (encNat (d : ZMod desc.modulus).val).length ≤ digestBits :=
    length_encNat_le_of_lt_two_pow ((ZMod.val_lt _).trans hbits)
  dsimp only [Function.comp_apply, Prod.map, id]
  rw [List.take_of_length_le hlen, Decoder.nat.decode_enc]
  simp only [PMF.pure_bind, List.find?_cons, beq_self_eq_true, List.contains_nil,
    Bool.not_false, Bool.and_true]
  refine congrArg PMF.pure ?_
  unfold thresholdVerifyWord rsaEval
  rw [decide_eq_true_eq]
  refine ⟨desc.modulus_pos,
    by rw [powMod_of_ne_zero desc.modulus_pos.ne']; exact Nat.mod_lt _ desc.modulus_pos, ?_⟩
  rw [powMod_of_ne_zero desc.modulus_pos.ne']
  change ((d : ZMod desc.modulus).val ^ desc.d % desc.modulus) ^ desc.e % desc.modulus =
    (d : ZMod desc.modulus).val % desc.modulus
  rw [← Nat.pow_mod, ← pow_mul, mul_comm desc.d desc.e]
  exact rsa_pow_mul_modEq desc (d : ZMod desc.modulus).val

/-- **Concrete `1`-query trapdoor forgery lower bound:** whenever `gen n` puts mass on a key
`desc` with `safePrimeM desc ≠ 0`, `0 < threshold`, and `desc.modulus < 2 ^ digestBits`,
`rsaTrapdoorForger desc.modulus desc.d digestBits` succeeds in
`staticUnverifiedThreshRSAEufCmaGame` with probability at least `(gen n desc).toNNReal`. -/
theorem succProbability_rsaTrapdoorForger_ge
    (gen : RSAGen) (parties threshold digestBits n : ℕ) (desc : RSADesc)
    (hth : 0 < threshold) (hm0 : safePrimeM desc ≠ 0) (hbits : desc.modulus < 2 ^ digestBits) :
    (gen n desc).toNNReal ≤
      Game.succProbability (staticUnverifiedThreshRSAEufCmaGame gen parties threshold
        (rsaTrapdoorForger desc.modulus desc.d digestBits) n) := by
  have heval := eval_staticUnverifiedThreshRSAEufCmaGame_pure_trapdoor parties threshold
    digestBits n desc hth hm0 hbits
  have hinner :
      (staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure desc) parties threshold
        (rsaTrapdoorForger desc.modulus desc.d digestBits) n) true = 1 := by
    simp [heval]
  have hbind :
      staticUnverifiedThreshRSAEufCmaGame gen parties threshold
          (rsaTrapdoorForger desc.modulus desc.d digestBits) n true =
        ∑' d0 : RSADesc, gen n d0 *
          staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure d0) parties threshold
            (rsaTrapdoorForger desc.modulus desc.d digestBits) n true := by
    refine tsum_congr fun d0 => ?_
    simp [staticUnverifiedThreshRSAEufCmaGame]
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [hbind, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  calc
    gen n desc = gen n desc *
        staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure desc) parties threshold
          (rsaTrapdoorForger desc.modulus desc.d digestBits) n true := by
      rw [hinner, mul_one]
    _ ≤ _ := le_tsum (fun d0 => gen n d0 *
        staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure d0) parties threshold
          (rsaTrapdoorForger desc.modulus desc.d digestBits) n true) desc

/-- For any fixed safe-prime key `desc`, `rsaTrapdoorForger` breaks
`staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure desc)` with exact probability `1`. -/
theorem succProbability_rsaTrapdoorForger_pure_eq_one
    (parties threshold digestBits n : ℕ) (desc : RSADesc)
    (hth : 0 < threshold) (hm0 : safePrimeM desc ≠ 0) (hbits : desc.modulus < 2 ^ digestBits) :
    Game.succProbability (staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure desc)
      parties threshold (rsaTrapdoorForger desc.modulus desc.d digestBits) n) = 1 := by
  have heval := eval_staticUnverifiedThreshRSAEufCmaGame_pure_trapdoor parties threshold
    digestBits n desc hth hm0 hbits
  simp [Game.succProbability, heval]

/-- **Concrete `WithinThreshRSAControl` refutation:** any `1`-query trapdoor witness on a key `desc`
with mass `(gen n desc).toNNReal` refutes every `Game.SuccWithin` bound strictly below
`(gen n desc).toNNReal` at `n`. -/
theorem not_threshRSASuccWithin_of_key_mass (gen : RSAGen) (parties threshold digestBits : ℕ)
    (desc : RSADesc) {ε : ℕ → ThreshRSAControlResources → ℝ≥0} (n : ℕ)
    (hth : 0 < threshold) (hm0 : safePrimeM desc ≠ 0) (hbits : desc.modulus < 2 ^ digestBits) :
    ∃ r : ThreshRSAControlResources, PolynomiallyBounded r.inv.profile ∧
      r.qC = 1 ∧ r.qD = 0 ∧
      (∀ m, WithinThreshRSAControl parties threshold m r
        (rsaTrapdoorForger desc.modulus desc.d digestBits)) ∧
      (ε n r < (gen n desc).toNNReal →
        ¬ Game.SuccWithin (staticUnverifiedThreshRSAEufCmaGame gen parties threshold)
          (WithinThreshRSAControl parties threshold) ε) := by
  obtain ⟨r, hr, hqC, hqD, hw⟩ :=
    exists_withinThreshRSAControl_rsaTrapdoorForger parties threshold desc.modulus desc.d digestBits
  refine ⟨r, hr, hqC, hqD, hw, fun hε => Game.SuccWithin.not_of_lt n r _ (hw n) ?_⟩
  exact lt_of_lt_of_le hε
    (succProbability_rsaTrapdoorForger_ge gen parties threshold
      digestBits n desc hth hm0 hbits)

/-- **Asymptotic `StaticUnverifiedThreshRSAEUFCMA` refutation:** if `gen` puts non-negligible mass
on a fixed key `desc` with `0 < threshold` and `safePrimeM desc ≠ 0` (in particular any
constant-key generator `fun _ => PMF.pure desc`), `StaticUnverifiedThreshRSAEUFCMA gen parties
threshold` fails. -/
theorem not_staticUnverifiedThreshRSA_eufCma_of_nonNegligible_key (gen : RSAGen)
    (parties threshold : ℕ) (desc : RSADesc) (hth : 0 < threshold) (hm0 : safePrimeM desc ≠ 0)
    (hnonneg : ¬ Negligible fun n => (gen n desc).toNNReal) :
    ¬ StaticUnverifiedThreshRSAEUFCMA gen parties threshold := by
  intro hsec
  have hneg := hsec _ (isPPT_rsaTrapdoorForger desc.modulus desc.d desc.modulus.size)
  exact hnonneg (negligible_of_le hneg fun n =>
    succProbability_rsaTrapdoorForger_ge gen parties threshold
      desc.modulus.size n desc hth hm0 (Nat.lt_size_self _))

end Cslib.Crypto.ThresholdRSA
