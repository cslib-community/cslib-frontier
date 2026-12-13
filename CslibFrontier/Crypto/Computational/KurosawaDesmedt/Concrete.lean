/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.KurosawaDesmedt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Finite-Control Security and Sharpness for Kurosawa–Desmedt KEM

This module equips `CslibFrontier.Crypto.Computational.KurosawaDesmedt` with finite-control
concrete `(tapes, states, profile, ε)` security transfers, concrete `< 1` regime criteria,
asymptotic recovery, and concrete refutation witnesses:

1. **Concrete predicates and non-triviality regimes:**
   Defines `WithinChallengeControl` and `WithinKDFControl` alongside
   `PrimeOrderGroupFamily.WithinDDHControl` and `WithinDistinguisherControl`, plus the statistical
   slack terms `kdRawSlack` (`(F.order (d n))⁻¹ + 13 / 2 ^ n`) and `kdKemSlack`
   (`(F.order (d n))⁻¹ + 16 / 2 ^ n`) with explicit `< 1` regime criteria (`kdRawSlack_lt_one` for
   `5 ≤ n`, `kdKemSlack_lt_one` for `6 ≤ n`).
2. **Finite-control reduction overheads (`samplePrepareControlProfile`):**
   Derives explicit fixed work-tape, control-state, and polynomial step-schedule overheads via
   `ControlTime.exists_withinControlProfile_samplePrepare` for `wordToChallengeAdv`, `kdCPAToDDH`,
   `kdCPAToDDHRand`, and `kdRandToKDF`.
3. **Concrete `Game.IndistinguishableWithin` transfers and asymptotic recovery:**
   Lifts concrete `WithinDDHControl` and `WithinKDFControl` bounds to `kdRawIdealGame`
   (`kdRaw_indistinguishableWithin_of_control`) and `Encryption.kemIdealGame`
   (`kdEncapsProb_indistinguishableWithin_of_control`), and recovers asymptotic `F.SecureKDF`, raw
   IND-CPA (`kdRawKEM_indcpa_of_controlWithin`), and `Encryption.KEMINDCPA`
   (`kemINDCPA_kdEncapsProb_of_controlWithin`) from polynomial-schedule negligible error surfaces.
4. **Concrete sharpness and failure witnesses:**
   * `kdZeroKeyDistinguisher`: distinguishes a degenerate constant key extractor `H` from uniform
     `k`-bit keys in `Encryption.kemRealGame` vs. `Encryption.kemIdealGame` with advantage at least
     `1 - 1 / 2 ^ k`, refuting `Game.IndistinguishableWithin` for any polynomially bounded error
     surface strictly below `1 - 1 / 2 ^ k`.
   * `kdZeroCiphertextAdv`: detects `u₁ = 0 ∧ key = 0` in `(kdKEM F d tagFn).cpaExperiment` with
     advantage at least `(F.order d)⁻¹ - (F.order d)⁻¹ * (F.order d)⁻¹` for every group order,
     witnessing that the `(F.order d)⁻¹` group-order loss in `advantage_kdKEM_cpaExperiment_le` is
     non-zero at finite prime orders.

## Main definitions

* `Cslib.Crypto.KurosawaDesmedt.WithinChallengeControl`,
  `Cslib.Crypto.KurosawaDesmedt.WithinKDFControl`: finite-control `ControlProfile` admissibility
  predicates for `ChallengeAdversary F` and `F.KDFDistinguisher`.
* `Cslib.Crypto.KurosawaDesmedt.kdRawSlack`, `Cslib.Crypto.KurosawaDesmedt.kdKemSlack`: concrete
  statistical loss surfaces of the raw and KDF-derived KEM reductions.
* `Cslib.Crypto.KurosawaDesmedt.kdZeroKeyDistinguisher`,
  `Cslib.Crypto.KurosawaDesmedt.kdZeroCiphertextAdv`: explicit PPT refutation and boundary-order
  adversaries.

## Main results

* `Cslib.Crypto.KurosawaDesmedt.kdRawSlack_lt_one`,
  `Cslib.Crypto.KurosawaDesmedt.kdKemSlack_lt_one`: explicit non-triviality thresholds.
* `Cslib.Crypto.KurosawaDesmedt.exists_withinControlProfile_wordToChallengeAdv`,
  `Cslib.Crypto.KurosawaDesmedt.exists_withinControlProfile_kdCPAToDDH`,
  `Cslib.Crypto.KurosawaDesmedt.exists_withinControlProfile_kdCPAToDDHRand`,
  `Cslib.Crypto.KurosawaDesmedt.exists_withinControlProfile_kdRandToKDF`: finite-control reduction
  overhead lifts.
* `Cslib.Crypto.KurosawaDesmedt.kdRaw_indistinguishableWithin_of_control`,
  `Cslib.Crypto.KurosawaDesmedt.kdEncapsProb_indistinguishableWithin_of_control`: concrete
  `WithinDistinguisherControl` IND-CPA security transfers.
* `Cslib.Crypto.KurosawaDesmedt.secureKDF_of_controlWithin`,
  `Cslib.Crypto.KurosawaDesmedt.kdRawKEM_indcpa_of_controlWithin`,
  `Cslib.Crypto.KurosawaDesmedt.kemINDCPA_kdEncapsProb_of_controlWithin`: asymptotic recovery from
  negligible finite-control bounds.
* `Cslib.Crypto.KurosawaDesmedt.not_kemEncapsProb_indistinguishableWithin_of_constExtract`,
  `Cslib.Crypto.KurosawaDesmedt.advantage_kdKEM_zeroCiphertext_ge`: concrete degenerate-extractor
  refutation and finite-order sharpness lower bound.

## References

* [K. Kurosawa, Y. Desmedt, *A New Paradigm of Hybrid Encryption Scheme*, CRYPTO 2004]
  [KurosawaDesmedt2004] (primary-source locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 12.5.2 (pp. 487–488).
-/

public section

namespace Cslib.Crypto.KurosawaDesmedt

open Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM
open scoped NNReal

/-! ### Finite-control predicates and concrete `< 1` slack bounds -/

/-- A `ChallengeAdversary F` runs within finite-control profile `B` on `encChallengeInput F`. -/
abbrev WithinChallengeControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : ChallengeAdversary F) : Prop :=
  WithinControlProfile (encChallengeInput F) encBool n B fun x =>
    adversary x.secParam x.groupParameters ⟨x.pk, x.ct, x.key⟩

/-- A `PrimeOrderGroupFamily.KDFDistinguisher` runs within finite-control profile `B` on
`F.encKDFInput`. -/
abbrev WithinKDFControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (distinguisher : F.KDFDistinguisher) : Prop :=
  WithinControlProfile F.encKDFInput encBool n B fun x =>
    distinguisher x.secParam x.groupParameters x.leftPublic x.rightPublic x.key

/-- Concrete statistical error `(F.order (d n))⁻¹ + 13 / 2 ^ n` of
`advantage_kdRawEncapsProb_le`. -/
@[expose] noncomputable def kdRawSlack (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ) :
    ℝ≥0 :=
  (F.order (d n) : ℝ≥0)⁻¹ + 13 / 2 ^ n

/-- Concrete statistical error `(F.order (d n))⁻¹ + 16 / 2 ^ n` of
`advantage_kemGame_kdEncapsProb_le`. -/
@[expose] noncomputable def kdKemSlack (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ) :
    ℝ≥0 :=
  (F.order (d n) : ℝ≥0)⁻¹ + 16 / 2 ^ n

private theorem inv_order_le_half (F : PrimeOrderGroupFamily) (d : F.Desc) :
    (F.order d : ℝ≥0)⁻¹ ≤ 1 / 2 := by
  have htwo : (2 : ℝ≥0) ≤ F.order d := by exact_mod_cast (F.prime_order d).two_le
  simpa only [one_div] using inv_anti₀ (by norm_num) htwo

private theorem inv_order_add_div_lt_one (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {c k n : ℕ} (hk : k ≤ n) (hlt : (1 : ℝ≥0) / 2 + (c : ℝ≥0) / 2 ^ k < 1) :
    (F.order (d n) : ℝ≥0)⁻¹ + (c : ℝ≥0) / 2 ^ n < 1 := by
  have hpow : (2 ^ k : ℝ≥0) ≤ 2 ^ n := by exact_mod_cast Nat.pow_le_pow_right (by omega) hk
  have hterm : (c : ℝ≥0) / 2 ^ n ≤ (c : ℝ≥0) / 2 ^ k :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  exact (add_le_add (inv_order_le_half F (d n)) hterm).trans_lt hlt

/-- For any `PrimeOrderGroupFamily` and precision `5 ≤ n`, the raw KEM statistical loss satisfies
`kdRawSlack F d n < 1` (at most `1 / 2 + 13 / 32 = 29 / 32`). -/
theorem kdRawSlack_lt_one (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {n : ℕ} (hn : 5 ≤ n) :
    kdRawSlack F d n < 1 :=
  inv_order_add_div_lt_one F d hn (by norm_num)

/-- For any `PrimeOrderGroupFamily` and precision `6 ≤ n`, the KDF-derived KEM statistical loss
satisfies `kdKemSlack F d n < 1` (at most `1 / 2 + 16 / 64 = 3 / 4`). -/
theorem kdKemSlack_lt_one (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {n : ℕ} (hn : 6 ≤ n) :
    kdKemSlack F d n < 1 :=
  inv_order_add_div_lt_one F d hn (by norm_num)

/-! ### Finite-control reduction runtime bounds -/

section ReductionControl

variable (F : PrimeOrderGroupFamily)

/-- Explicit finite-control bound for `wordToChallengeAdv F extract`: fixed overheads
`(kGlue, sGlue, c, d)` lift any `WithinDistinguisherControl` distinguisher `D` to
`WithinChallengeControl F` at `samplePrepareControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_wordToChallengeAdv
    {extract : F.Desc × List Bool → List Bool}
    (hextract : ComputableInPolyTime extract (encProd F.encDesc encBits) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl n B D →
        WithinChallengeControl F n (samplePrepareControlProfile kGlue sGlue c d B)
          (wordToChallengeAdv F extract D) := by
  have hsampPPT :
      IsPPTOn (encChallengeInput F) (encFinEnum Unit) fun _ => (pure () : ProbComp Unit) := by
    realize_ppt
  let prep : ChallengeInput F × Unit → ℕ × List Bool := fun z =>
    (z.1.secParam, Encryption.encKEMChallenge
      (encPublicKeyWords z.1.pk.toWords,
        (extract (z.1.groupParameters, F.encode z.1.groupParameters z.1.key),
          encCiphertextWords z.1.ct.toWords)))
  have hprep : ComputableInPolyTime prep
      (encProd (encChallengeInput F) (encFinEnum Unit)) (encProd encUnary encBits) := by
    realize_ppt [prep, Encryption.encKEMChallenge]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := exists_withinControlProfile_samplePrepare hsampPPT hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B D hD =>
    (h n B (fun p => D p.1 p.2) hD).congr fun x => by
      simp only [wordToChallengeAdv, prep, pmf_norm]⟩

/-- Explicit finite-control bound for `kdCPAToDDH F (tagOfNat F tagNat)`: fixed overheads
`(kGlue, sGlue, c, d)` lift any `WithinChallengeControl F` adversary `A` to `WithinDDHControl F`
at `samplePrepareControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_kdCPAToDDH
    {tagNat : F.Desc × List Bool × List Bool → ℕ}
    (htag : ComputableInPolyTime tagNat (encTagInput F) encNat) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ChallengeAdversary F),
        WithinChallengeControl F n B A →
        WithinDDHControl F n (samplePrepareControlProfile kGlue sGlue c d B)
          (kdCPAToDDH F (tagOfNat F tagNat) A) := by
  let samp : F.DDHInput → ProbComp SecretKeyNat :=
    fun x => sampleSecretKeyNatProb F x.secParam x.groupParameters
  let prep : F.DDHInput × SecretKeyNat → ChallengeInput F := fun p =>
    { secParam := p.1.secParam, groupParameters := p.1.groupParameters,
      pk := publicKey (p.2.toSecretKey p.1.groupParameters) p.1.leftPublic,
      ct := ⟨p.1.rightPublic, p.1.candidateShared⟩,
      key := decaps (tagOfNat F tagNat p.1.groupParameters)
        (p.2.toSecretKey p.1.groupParameters) ⟨p.1.rightPublic, p.1.candidateShared⟩ }
  have hx := ComputableInPolyTime.fst F.encDDHInput encSecretKeyNat
  have hsk := ComputableInPolyTime.snd F.encDDHInput encSecretKeyNat
  have hkey : ComputableInPolyTime
      (fun p : F.DDHInput × SecretKeyNat =>
        F.encode p.1.groupParameters (prep p).key)
      (encProd F.encDDHInput encSecretKeyNat) encBits :=
    (by realize_ppt [encodeDecaps] : ComputableInPolyTime
      (fun p : F.DDHInput × SecretKeyNat =>
        encodeDecaps F tagNat p.1.groupParameters p.2
          (F.encode p.1.groupParameters p.1.rightPublic)
          (F.encode p.1.groupParameters p.1.candidateShared))
      (encProd F.encDDHInput encSecretKeyNat) encBits).of_enc_eq fun p =>
        (encodeDecaps_eq_encode F tagNat _ _ _ _).symm
  have hprep : ComputableInPolyTime prep
      (encProd F.encDDHInput encSecretKeyNat) (encChallengeInput F) :=
    encChallengeInput_mk_polyTime F (by fun_prop) (by fun_prop)
      (computableInPolyTime_pk_of_ddh F hx hsk) (computableInPolyTime_ct_of_ddh F hx) hkey
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ :=
    exists_withinControlProfile_samplePrepare (isPPTOn_sampleSecretKeyNatProb_ddh F) hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA =>
    (h n B (fun c => A c.secParam c.groupParameters ⟨c.pk, c.ct, c.key⟩) hA).congr fun x => by
      simp only [kdCPAToDDH, sampleSecretKeyProb, prep, pmf_norm, Function.comp_def]⟩

/-- Explicit finite-control bound for `kdCPAToDDHRand F`: fixed overheads `(kGlue, sGlue, c, d)`
lift any `WithinChallengeControl F` adversary `A` to `WithinDDHControl F` at
`samplePrepareControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_kdCPAToDDHRand :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ChallengeAdversary F),
        WithinChallengeControl F n B A →
        WithinDDHControl F n (samplePrepareControlProfile kGlue sGlue c d B)
          (kdCPAToDDHRand F A) := by
  let samp : F.DDHInput → ProbComp (SecretKeyNat × ℕ) := fun x => do
    let sk ← sampleSecretKeyNatProb F x.secParam x.groupParameters
    let ζ ← F.sampleExp x.secParam x.groupParameters
    return (sk, ζ)
  have hsampPPT : IsPPTOn F.encDDHInput (encProd encSecretKeyNat encNat) samp := by
    realize_ppt [samp, sampleSecretKeyNatProb]
  let prep : F.DDHInput × (SecretKeyNat × ℕ) → ChallengeInput F := fun p =>
    { secParam := p.1.secParam, groupParameters := p.1.groupParameters,
      pk := publicKey (p.2.1.toSecretKey p.1.groupParameters) p.1.leftPublic,
      ct := ⟨p.1.rightPublic, p.1.candidateShared⟩,
      key := (p.2.2 : ZMod (F.order p.1.groupParameters)) • F.generator p.1.groupParameters }
  have hx := ComputableInPolyTime.fst F.encDDHInput (encProd encSecretKeyNat encNat)
  have hsk : ComputableInPolyTime (fun p : F.DDHInput × SecretKeyNat × ℕ => p.2.1)
      (encProd F.encDDHInput (encProd encSecretKeyNat encNat)) encSecretKeyNat := by
    fun_prop
  have hkey : ComputableInPolyTime
      (fun p : F.DDHInput × SecretKeyNat × ℕ => F.encode p.1.groupParameters (prep p).key)
      (encProd F.encDDHInput (encProd encSecretKeyNat encNat)) encBits :=
    (by realize_ppt : ComputableInPolyTime
      (fun p : F.DDHInput × SecretKeyNat × ℕ =>
        F.smul (p.1.groupParameters, p.2.2,
          F.encode p.1.groupParameters (F.generator p.1.groupParameters)))
      (encProd F.encDDHInput (encProd encSecretKeyNat encNat)) encBits).of_enc_eq fun p =>
      (F.smul_encode _ _ _).symm
  have hprep : ComputableInPolyTime prep
      (encProd F.encDDHInput (encProd encSecretKeyNat encNat)) (encChallengeInput F) :=
    encChallengeInput_mk_polyTime F (by fun_prop) (by fun_prop)
      (computableInPolyTime_pk_of_ddh F hx hsk) (computableInPolyTime_ct_of_ddh F hx) hkey
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := exists_withinControlProfile_samplePrepare hsampPPT hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA =>
    (h n B (fun c => A c.secParam c.groupParameters ⟨c.pk, c.ct, c.key⟩) hA).congr fun x => by
      simp only [kdCPAToDDHRand, samp, sampleSecretKeyProb, prep, pmf_norm, Function.comp_def]⟩

/-- Explicit finite-control bound for `kdRandToKDF F`: fixed overheads `(kGlue, sGlue, c, d)` lift
any `WithinDistinguisherControl` distinguisher `D` to `WithinKDFControl F` at
`samplePrepareControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_kdRandToKDF :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl n B D →
        WithinKDFControl F n (samplePrepareControlProfile kGlue sGlue c d B) (kdRandToKDF F D) := by
  let samp : F.KDFInput → ProbComp (SecretKeyNat × ℕ) := fun x => do
    let sk ← sampleSecretKeyNatProb F x.secParam x.groupParameters
    let r ← F.sampleExp x.secParam x.groupParameters
    return (sk, r)
  have hsampPPT : IsPPTOn F.encKDFInput (encProd encSecretKeyNat encNat) samp := by
    realize_ppt [samp, sampleSecretKeyNatProb]
  let prep : F.KDFInput × (SecretKeyNat × ℕ) → ℕ × List Bool := fun p =>
    let d := p.1.groupParameters
    let u := p.1.leftPublic
    let pk := encodePublicKey F d (F.encode d u) p.2.1
    let u₁ := F.smul (d, p.2.2, F.encode d (F.generator d))
    let u₂ := F.smul (d, p.2.2, F.encode d u)
    (p.1.secParam, Encryption.encKEMChallenge (pk, (p.1.key, encCiphertextWords ⟨u₁, u₂⟩)))
  have hprep : ComputableInPolyTime prep
      (encProd F.encKDFInput (encProd encSecretKeyNat encNat)) (encProd encUnary encBits) := by
    realize_ppt [prep, encodePublicKey, Encryption.encKEMChallenge]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := exists_withinControlProfile_samplePrepare hsampPPT hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B D hD =>
    (h n B (fun p => D p.1 p.2) hD).congr fun x => by
      simp only [kdRandToKDF, samp, prep, pmf_norm]⟩

end ReductionControl

/-! ### Concrete IND-CPA transfers and asymptotic recovery -/

/-- **Concrete finite-control raw IND-CPA transfer**: lifts concrete `WithinDDHControl F` security
`εDDH` to concrete `WithinDistinguisherControl` security between `Encryption.kemRealGame` and
`kdRawIdealGame`, preserving polynomial growth of step profiles and losing at most
`kdRawSlack F d n` beyond the two lifted DDH budgets. -/
theorem kdRaw_indistinguishableWithin_of_control {F : PrimeOrderGroupFamily}
    {tagNat : F.Desc × List Bool × List Bool → ℕ} {d : ℕ → F.Desc}
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (htag : ComputableInPolyTime tagNat (encTagInput F) encNat)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun m => PMF.pure (d m))
      (F.ddhRandomGame fun m => PMF.pure (d m)) (WithinDDHControl F) εDDH) :
    ∃ bDDH₁ bDDH₂ : ControlProfile → ControlProfile,
      (∀ B, PolynomiallyBounded B.profile →
        PolynomiallyBounded (bDDH₁ B).profile ∧ PolynomiallyBounded (bDDH₂ B).profile) ∧
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
          (kdEncapsProb F tagNat Prod.snd d) D n))
        (fun D n => ProbComp.eval (kdRawIdealGame F tagNat Prod.snd d D n))
        WithinDistinguisherControl
        (fun n B => εDDH n (bDDH₁ B) + εDDH n (bDDH₂ B) + kdRawSlack F d n) := by
  obtain ⟨kW, sW, cW, dW, -, -, hW⟩ := exists_withinControlProfile_wordToChallengeAdv F
    (ComputableInPolyTime.snd F.encDesc encBits)
  obtain ⟨k₁, s₁, c₁, d₁, -, -, h₁⟩ := exists_withinControlProfile_kdCPAToDDH F htag
  obtain ⟨k₂, s₂, c₂, d₂, -, -, h₂⟩ := exists_withinControlProfile_kdCPAToDDHRand F
  let liftW : ControlProfile → ControlProfile := samplePrepareControlProfile kW sW cW dW
  let bDDH₁ : ControlProfile → ControlProfile := fun B =>
    samplePrepareControlProfile k₁ s₁ c₁ d₁ (liftW B)
  let bDDH₂ : ControlProfile → ControlProfile := fun B =>
    samplePrepareControlProfile k₂ s₂ c₂ d₂ (liftW B)
  refine ⟨bDDH₁, bDDH₂, fun B hB => ?_, fun n B D hD => ?_⟩
  · have hBW := polynomiallyBounded_samplePrepareSteps (c := cW) (d := dW) hB
    exact ⟨polynomiallyBounded_samplePrepareSteps hBW, polynomiallyBounded_samplePrepareSteps hBW⟩
  · have hbound := advantage_kdRawEncapsProb_le F tagNat Prod.snd d D n
    have hddh₁ := hDDH n (bDDH₁ B) _ (h₁ n (liftW B) _ (hW n B D hD))
    have hddh₂ := hDDH n (bDDH₂ B) _ (h₂ n (liftW B) _ (hW n B D hD))
    calc Game.advantage _ _
        ≤ _ := hbound
      _ ≤ εDDH n (bDDH₁ B) + εDDH n (bDDH₂ B) + kdRawSlack F d n := by
          rw [add_assoc _ (F.order (d n) : ℝ≥0)⁻¹]
          exact add_le_add (add_le_add hddh₁ hddh₂) le_rfl

/-- **Concrete finite-control `KEMINDCPA` transfer**: lifts concrete `WithinDDHControl F` (`εDDH`)
and `WithinKDFControl F` (`εKDF`) bounds to concrete `WithinDistinguisherControl` security between
`Encryption.kemRealGame` and `Encryption.kemIdealGame`, preserving polynomial step-profile growth
and losing at most `kdKemSlack F d n`. -/
theorem kdEncapsProb_indistinguishableWithin_of_control {F : PrimeOrderGroupFamily}
    {keyLen : ℕ → ℕ} {tagNat : F.Desc × List Bool × List Bool → ℕ}
    {H : F.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    {εDDH εKDF : ℕ → ControlProfile → ℝ≥0}
    (htag : ComputableInPolyTime tagNat (encTagInput F) encNat)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun m => PMF.pure (d m))
      (F.ddhRandomGame fun m => PMF.pure (d m)) (WithinDDHControl F) εDDH)
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame (fun m => PMF.pure (d m)) H)
      (F.kdfIdealGame (fun m => PMF.pure (d m)) keyLen) (WithinKDFControl F) εKDF) :
    ∃ bDDH₁ bDDH₂ bKDF : ControlProfile → ControlProfile,
      (∀ B, PolynomiallyBounded B.profile →
        PolynomiallyBounded (bDDH₁ B).profile ∧
        PolynomiallyBounded (bDDH₂ B).profile ∧
        PolynomiallyBounded (bKDF B).profile) ∧
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
          (kdEncapsProb F tagNat H d) D n))
        (fun D n => ProbComp.eval (Encryption.kemIdealGame keyLen (kdKeyGenProb F d)
          (kdEncapsProb F tagNat H d) D n))
        WithinDistinguisherControl
        (fun n B => εDDH n (bDDH₁ B) + εDDH n (bDDH₂ B) + εKDF n (bKDF B) + kdKemSlack F d n) := by
  obtain ⟨kW, sW, cW, dW, -, -, hW⟩ := exists_withinControlProfile_wordToChallengeAdv F hH
  obtain ⟨k₁, s₁, c₁, d₁, -, -, h₁⟩ := exists_withinControlProfile_kdCPAToDDH F htag
  obtain ⟨k₂, s₂, c₂, d₂, -, -, h₂⟩ := exists_withinControlProfile_kdCPAToDDHRand F
  obtain ⟨k₃, s₃, c₃, d₃, -, -, h₃⟩ := exists_withinControlProfile_kdRandToKDF F
  let liftW : ControlProfile → ControlProfile := samplePrepareControlProfile kW sW cW dW
  let bDDH₁ : ControlProfile → ControlProfile := fun B =>
    samplePrepareControlProfile k₁ s₁ c₁ d₁ (liftW B)
  let bDDH₂ : ControlProfile → ControlProfile := fun B =>
    samplePrepareControlProfile k₂ s₂ c₂ d₂ (liftW B)
  let bKDF : ControlProfile → ControlProfile := samplePrepareControlProfile k₃ s₃ c₃ d₃
  refine ⟨bDDH₁, bDDH₂, bKDF, fun B hB => ?_, fun n B D hD => ?_⟩
  · have hBW := polynomiallyBounded_samplePrepareSteps (c := cW) (d := dW) hB
    exact ⟨polynomiallyBounded_samplePrepareSteps hBW, polynomiallyBounded_samplePrepareSteps hBW,
      polynomiallyBounded_samplePrepareSteps hB⟩
  · have hbound := advantage_kemGame_kdEncapsProb_le F keyLen tagNat H d D n
    have hddh₁ := hDDH n (bDDH₁ B) _ (h₁ n (liftW B) _ (hW n B D hD))
    have hddh₂ := hDDH n (bDDH₂ B) _ (h₂ n (liftW B) _ (hW n B D hD))
    have hkdf := hKDF n (bKDF B) _ (h₃ n B D hD)
    calc Game.advantage _ _
        ≤ _ := hbound
      _ ≤ εDDH n (bDDH₁ B) + εDDH n (bDDH₂ B) + εKDF n (bKDF B) + kdKemSlack F d n := by
          rw [add_assoc _ (F.order (d n) : ℝ≥0)⁻¹]
          exact add_le_add (add_le_add (add_le_add hddh₁ hddh₂) hkdf) le_rfl

/-- Recover asymptotic `PrimeOrderGroupFamily.SecureKDF` from finite-control `WithinKDFControl`
bounds whose error surface is negligible on every polynomially bounded step profile. -/
theorem secureKDF_of_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {H : F.Desc × List Bool → List Bool} {keyLen : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame setup H) (F.kdfIdealGame setup keyLen)
      (WithinKDFControl F) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    F.SecureKDF setup H keyLen := by
  intro D hD
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg b hb) fun n => hKDF n b D (hw n)

/-- Recover asymptotic raw-key Kurosawa–Desmedt IND-CPA security directly from concrete
`WithinDDHControl F` bounds with negligible polynomial-schedule error (combining
`kdRaw_indistinguishableWithin_of_control` and `ddh_of_controlWithin`). -/
theorem kdRawKEM_indcpa_of_controlWithin {F : PrimeOrderGroupFamily}
    {tagNat : F.Desc × List Bool × List Bool → ℕ} {d : ℕ → F.Desc}
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun m => PMF.pure (d m))
      (F.ddhRandomGame fun m => PMF.pure (d m)) (WithinDDHControl F) εDDH)
    (hnegDDH : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b)
    (htag : ComputableInPolyTime tagNat (encTagInput F) encNat) :
    ∀ D : Distinguisher, IsPPT encBool D →
      Negligible fun n =>
        Game.advantage
          (ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
            (kdEncapsProb F tagNat Prod.snd d) D n))
          (ProbComp.eval (kdRawIdealGame F tagNat Prod.snd d D n)) := by
  have hDDH' : F.DDH (fun n => PMF.pure (d n)) := ddh_of_controlWithin hDDH hnegDDH
  have hord : Negligible fun n => (F.order (d n) : ℝ≥0)⁻¹ :=
    PrimeOrderGroupFamily.DDH.negligible_inv_order hDDH'
  obtain ⟨b₁, b₂, hpoly, hconc⟩ := kdRaw_indistinguishableWithin_of_control htag hDDH
  intro D hD
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  obtain ⟨hb₁, hb₂⟩ := hpoly B hB
  have h1 := hnegDDH _ hb₁
  have h2 := hnegDDH _ hb₂
  have hpow : Negligible fun n => (13 : ℝ≥0) / 2 ^ n :=
    Negligible.polynomiallyBounded_div (.const 13) negligible_inv_two_pow
  have hslack : Negligible fun n => kdRawSlack F d n := hord.add hpow
  negligible using fun n => hconc n B D (hw n)

/-- Recover asymptotic `Encryption.KEMINDCPA` security of `(kdKeyGenProb F d,
kdEncapsProb F tagNat H d)` directly from concrete `WithinDDHControl F` and `WithinKDFControl F`
bounds with negligible polynomial-schedule error. -/
theorem kemINDCPA_kdEncapsProb_of_controlWithin {F : PrimeOrderGroupFamily} {keyLen : ℕ → ℕ}
    {tagNat : F.Desc × List Bool × List Bool → ℕ} {H : F.Desc × List Bool → List Bool}
    {d : ℕ → F.Desc} {εDDH εKDF : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun m => PMF.pure (d m))
      (F.ddhRandomGame fun m => PMF.pure (d m)) (WithinDDHControl F) εDDH)
    (hnegDDH : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b)
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame (fun m => PMF.pure (d m)) H)
      (F.kdfIdealGame (fun m => PMF.pure (d m)) keyLen) (WithinKDFControl F) εKDF)
    (hnegKDF : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εKDF n b)
    (htag : ComputableInPolyTime tagNat (encTagInput F) encNat)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits) :
    Encryption.KEMINDCPA keyLen (kdKeyGenProb F d) (kdEncapsProb F tagNat H d) := by
  have hDDH' : F.DDH (fun n => PMF.pure (d n)) := ddh_of_controlWithin hDDH hnegDDH
  have hord : Negligible fun n => (F.order (d n) : ℝ≥0)⁻¹ :=
    PrimeOrderGroupFamily.DDH.negligible_inv_order hDDH'
  obtain ⟨b₁, b₂, b₃, hpoly, hconc⟩ :=
    kdEncapsProb_indistinguishableWithin_of_control htag hH hDDH hKDF
  intro D hD
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  obtain ⟨hb₁, hb₂, hb₃⟩ := hpoly B hB
  have h1 := hnegDDH _ hb₁
  have h2 := hnegDDH _ hb₂
  have h3 := hnegKDF _ hb₃
  have hpow : Negligible fun n => (16 : ℝ≥0) / 2 ^ n :=
    Negligible.polynomiallyBounded_div (.const 16) negligible_inv_two_pow
  have hslack : Negligible fun n => kdKemSlack F d n := hord.add hpow
  negligible using fun n => hconc n B D (hw n)

/-! ### Concrete sharpness and degenerate-extractor witnesses -/

/-- Explicit uniform strict-PPT distinguisher testing whether the encapsulated key word in a KEM
challenge equals `List.replicate k false`. -/
@[expose] def kdZeroKeyDistinguisher (k : ℕ) : Distinguisher :=
  fun _ word =>
    let dec : Decoder Encryption.encKEMChallenge :=
      Decoder.bits.pair (Decoder.bits.pair Decoder.bits)
    let (_, keyWord, _) := dec.decode word
    pure (decide (keyWord = List.replicate k false))

/-- `kdZeroKeyDistinguisher k` is uniform strict PPT. -/
theorem isPPT_kdZeroKeyDistinguisher (k : ℕ) : IsPPT encBool (kdZeroKeyDistinguisher k) := by
  let dec : Decoder Encryption.encKEMChallenge := Decoder.bits.pair (Decoder.bits.pair Decoder.bits)
  have _ := dec.computableInPolyTime
  realize_ppt [kdZeroKeyDistinguisher]

/-- Concrete advantage lower bound for `kdZeroKeyDistinguisher k` against a constant
all-`false` key extractor `H _ = List.replicate k false`: `real` outputs `true` with probability
`1`, `ideal` with probability at most `1 / 2 ^ k`, giving advantage at least `1 - 1 / 2 ^ k`. -/
theorem advantage_kemGame_constExtract_ge (F : PrimeOrderGroupFamily) (k : ℕ)
    (tagNat : F.Desc × List Bool × List Bool → ℕ) (d : ℕ → F.Desc) (n : ℕ) :
    1 - (1 : ℝ≥0) / 2 ^ k ≤
      Game.advantage
        (ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
          (kdEncapsProb F tagNat (fun _ => List.replicate k false) d)
          (kdZeroKeyDistinguisher k) n))
        (ProbComp.eval (Encryption.kemIdealGame (fun _ => k) (kdKeyGenProb F d)
          (kdEncapsProb F tagNat (fun _ => List.replicate k false) d)
          (kdZeroKeyDistinguisher k) n)) := by
  have hreal :
      ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
        (kdEncapsProb F tagNat (fun _ => List.replicate k false) d)
        (kdZeroKeyDistinguisher k) n) = PMF.pure true := by
    simp only [Encryption.kemRealGame, Encryption.kemRealGameWith, kdZeroKeyDistinguisher,
      kdEncapsProb, Decoder.decode_enc, pmf_norm, PMF.bind_const]
    simp only [decide_true]
  have hideal :
      ProbComp.eval (Encryption.kemIdealGame (fun _ => k) (kdKeyGenProb F d)
        (kdEncapsProb F tagNat (fun _ => List.replicate k false) d)
        (kdZeroKeyDistinguisher k) n) =
        (BitString.uniformList k).map (fun w => decide (w = List.replicate k false)) := by
    simp only [Encryption.kemIdealGame, Encryption.kemIdealGameWith, Encryption.kemRealGameWith,
      kdZeroKeyDistinguisher, Decoder.decode_enc, BitString.eval_sampleList, pmf_norm,
      PMF.bind_const]
    rfl
  rw [hreal, hideal]
  have h1 : (1 : ℝ≥0) ≤ Game.succProbability (PMF.pure true) := by
    simp [Game.succProbability]
  have hideal_le :
      ((BitString.uniformList k).map (fun w => decide (w = List.replicate k false))) true ≤
        (1 : ENNReal) / 2 ^ k := by
    rw [PMF.map_apply]
    refine ((tsum_congr fun a => ?_).trans
      (tsum_ite_eq (List.replicate k false) (BitString.uniformList k))).trans_le
      (BitString.uniformList_apply_le k _)
    by_cases ha : a = List.replicate k false <;> simp [ha]
  have h2 :
      Game.succProbability
          ((BitString.uniformList k).map (fun w => decide (w = List.replicate k false))) ≤
        (1 : ℝ≥0) / 2 ^ k := by
    rw [Game.succProbability, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    refine hideal_le.trans_eq ?_
    simp
  exact Game.tsub_le_advantage_of_le h1 h2

/-- **Degenerate-extractor refutation**: when `kdEncapsProb` uses a constant `k`-bit extractor
`fun _ => List.replicate k false`, no `WithinDistinguisherControl` bound with error strictly below
`1 - 1 / 2 ^ k` on polynomial step profiles can hold (even if `F` satisfies DDH). -/
theorem not_kemEncapsProb_indistinguishableWithin_of_constExtract
    (F : PrimeOrderGroupFamily) (k : ℕ) (tagNat : F.Desc × List Bool × List Bool → ℕ)
    (d : ℕ → F.Desc) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ)
    (hε : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ε n B < 1 - (1 : ℝ≥0) / 2 ^ k) :
    ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
          (kdEncapsProb F tagNat (fun _ => List.replicate k false) d) D m))
        (fun D m => ProbComp.eval (Encryption.kemIdealGame (fun _ => k) (kdKeyGenProb F d)
          (kdEncapsProb F tagNat (fun _ => List.replicate k false) d) D m))
        WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn (isPPT_kdZeroKeyDistinguisher k)
  exact Game.IndistinguishableWithin.not_of_lt n B (kdZeroKeyDistinguisher k) (hw n)
    ((hε B hB).trans_le (advantage_kemGame_constExtract_ge F k tagNat d n))

/-- Explicit uniform strict-PPT `ChallengeAdversary F` testing whether both `ct.u₁` and `key` equal
the group identity `0` (`u₁ = 0` happens on `r = 0` with probability `(F.order d)⁻¹`). -/
@[expose] def kdZeroCiphertextAdv (F : PrimeOrderGroupFamily) : ChallengeAdversary F :=
  fun _ d ch =>
    pure (decide (F.encode d ch.ct.u₁ = F.encode d 0 ∧ F.encode d ch.key = F.encode d 0))

/-- `kdZeroCiphertextAdv F` is uniform strict PPT. -/
theorem isPPT_kdZeroCiphertextAdv (F : PrimeOrderGroupFamily) :
    (kdZeroCiphertextAdv F).IsPPT := by
  have _ := decCiphertextWords.computableInPolyTime
  let prog : ChallengeInput F → ProbComp Bool := fun x =>
    let u₁Word := (decCiphertextWords.decode (encCiphertextWords x.ct.toWords)).u₁
    let zeroWord := F.smul (x.groupParameters, 0,
      F.encode x.groupParameters (F.generator x.groupParameters))
    pure (decide (u₁Word = zeroWord ∧ F.encode x.groupParameters x.key = zeroWord))
  have hprog : IsPPTOn (encChallengeInput F) encBool prog := by
    realize_ppt [prog]
  exact hprog.congr fun x => by
    have hzero : F.smul (x.groupParameters, 0,
        F.encode x.groupParameters (F.generator x.groupParameters)) =
        F.encode x.groupParameters 0 := by
      simpa only [Nat.cast_zero, zero_smul] using
        F.smul_encode x.groupParameters 0 (F.generator x.groupParameters)
    simp only [kdZeroCiphertextAdv, prog, decCiphertextWords.decode_enc, Ciphertext.toWords, hzero]

private theorem eval_uniform_decide_eq_zero (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).map (fun r => decide (r = 0))) true =
      ((F.order d : ENNReal))⁻¹ := by
  rw [PMF.map_apply]
  refine ((tsum_congr fun a => ?_).trans
    (tsum_ite_eq (0 : ZMod (F.order d)) (PMF.uniformOfFintype (ZMod (F.order d))))).trans
    (by simp [PMF.uniformOfFintype_apply, ZMod.card])
  by_cases ha : a = 0 <;> simp [ha]

/-- **Concrete finite-order sharpness lower bound** for `kdKEM.cpaExperiment`: testing
`u₁ = 0 ∧ key = 0` via `kdZeroCiphertextAdv F` achieves exact advantage
`(F.order d)⁻¹ - (F.order d)⁻¹ * (F.order d)⁻¹ > 0` for every prime-order group `d` (witnessing
why the `(F.order d)⁻¹` loss in `advantage_kdKEM_cpaExperiment_le` is unavoidable). -/
theorem advantage_kdKEM_zeroCiphertext_ge (F : PrimeOrderGroupFamily) (d : F.Desc)
    (tagFn : F.Carrier d → F.Carrier d → ZMod (F.order d)) :
    (F.order d : ℝ≥0)⁻¹ - (F.order d : ℝ≥0)⁻¹ * (F.order d : ℝ≥0)⁻¹ ≤
      Experiment.advantage
        ((kdKEM F d tagFn).cpaExperiment
          ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d)))
          (kdZeroCiphertextAdv F 0 d) false)
        ((kdKEM F d tagFn).cpaExperiment
          ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d)))
          (kdZeroCiphertextAdv F 0 d) true) := by
  have hsmul0 (r : ZMod (F.order d)) : r • F.generator d = 0 ↔ r = 0 :=
    ⟨fun hr => (F.smul_generator_bijective d).injective (hr.trans (zero_smul _ _).symm),
      fun hr => hr ▸ zero_smul _ _⟩
  have hpt (pk : PublicKey F d) (r : ZMod (F.order d)) :
      decide (r • F.generator d = 0 ∧ encapsKey tagFn pk r = 0) = decide (r = 0) := by
    by_cases hr : r = 0 <;> simp [hr, hsmul0, encapsKey, zero_smul]
  have hreal :
      ProbComp.eval ((kdKEM F d tagFn).cpaExperiment
        ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d)))
        (kdZeroCiphertextAdv F 0 d) false) =
        (PMF.uniformOfFintype (ZMod (F.order d))).map (fun r => decide (r = 0)) := by
    simp only [KEM.cpaExperiment, kdKEM, kdZeroCiphertextAdv, Bool.false_eq_true, ↓reduceIte,
      encapsCt, (F.encode_injective d).eq_iff, hpt, ProbComp.eval_uniform, pmf_norm,
      PMF.bind_const]
    rfl
  have hideal :
      ProbComp.eval ((kdKEM F d tagFn).cpaExperiment
        ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d)))
        (kdZeroCiphertextAdv F 0 d) true) =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
          (PMF.uniformOfFintype (ZMod (F.order d))).map fun ζ => decide (r = 0 ∧ ζ = 0) := by
    simp only [KEM.cpaExperiment, kdKEM, kdZeroCiphertextAdv, ↓reduceIte, encapsCt,
      (F.encode_injective d).eq_iff, hsmul0, ProbComp.eval_uniform, pmf_norm, PMF.bind_const]
    rfl
  have hideal_true :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun ζ => decide (r = 0 ∧ ζ = 0)) true =
        ((F.order d : ENNReal))⁻¹ * ((F.order d : ENNReal))⁻¹ := by
    rw [PMF.bind_apply]
    calc ∑' r : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) r *
          ((PMF.uniformOfFintype (ZMod (F.order d))).map (fun ζ => decide (r = 0 ∧ ζ = 0))) true
        = ∑' r : ZMod (F.order d), (if r = 0
            then ((F.order d : ENNReal))⁻¹ * ((F.order d : ENNReal))⁻¹ else (0 : ENNReal)) := by
          refine tsum_congr fun r => ?_
          by_cases hr : r = 0
          · subst hr
            simp [PMF.map_apply, PMF.uniformOfFintype_apply, ZMod.card]
          · simp [PMF.map_apply, hr]
      _ = ((F.order d : ENNReal))⁻¹ * ((F.order d : ENNReal))⁻¹ :=
          tsum_ite_eq (0 : ZMod (F.order d)) _
  rw [Experiment.advantage, hreal, hideal]
  refine Game.tsub_le_advantage_of_le ?_ ?_
  · rw [Game.succProbability, eval_uniform_decide_eq_zero]
    simp [ENNReal.toNNReal_inv]
  · rw [Game.succProbability, hideal_true]
    simp [ENNReal.toNNReal_inv]

end Cslib.Crypto.KurosawaDesmedt
