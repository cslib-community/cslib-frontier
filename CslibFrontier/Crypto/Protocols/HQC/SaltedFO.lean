/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.HQC.Concrete
public import CslibFrontier.Crypto.Primitives.HQC.RMRS
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Salted.Correctness
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight
import CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin.Correctness
import CslibFrontier.Crypto.Quantum.QROM.O2H
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HQC Salted-FO (`FO^⊥_salted`) Security Bridge

This module bridges the ideal expanded-value HQC-PKE core (`CslibFrontier.Crypto.Primitives.HQC`)
and its concatenated RMRS codec (`CslibFrontier.Crypto.Primitives.HQC.RMRS`) to:

1. **Concrete classical salted-FO `CORR` hop (`hqcSaltedCORRScheme`,
   `hqcSaltedCORR_advantage_le`)**:
   instantiates `FujisakiOkamoto.Salted.Scheme`
   (`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Salted.Correctness`) with
   `HQC.toExplicitCoinPKE P encode decode` and `HQC.pkeDeltaCorrect_fullNoiseFailureProbability`,
   bounding the post-seed-guessing real-to-keyless decapsulation hop by
   `(qRO + qD) * pkeFullNoiseFailureProbability P` (and `0` under `2 * ω * ωᵣ + ωₑ ≤ Δ`).
2. **Salted explicit-coin HQC-PKE and `FO^⊥_salted` QROM IND-CCA2 bound
   (`hqcSaltedPKE`, `hqcSaltedFOQromScheme`, `hqcSaltedFO_qrom_advantage_le_semiclassical`)**:
   carries a public salt `salt : Salt` alongside the PKE ciphertext (`Salted.Ciphertext`), proves
   exact preservation of `msgFailProb`, `keyPairMaxFailProb`, and `DeltaCorrect`, and applies
   `FujisakiOkamoto.QROM.advantage_foQrom_le_semiclassical` to obtain the tight semi-classical O2H
   bound with explicit `8 * q * √(pkeFullNoiseFailureProbability P)` correctness penalty.
3. **Same-salt IND-CPA and `2-DQCSD-P` / `3-DQCSD-PT` reduction bridge
   (`foQromFindProb_hqcSalted_le_dqcsd_of_approx`,
   `hqcSaltedFO_qrom_advantage_le_dqcsd_of_approx`)**:
   holds the public salt fixed across real and fake challenge plaintexts so that the plaintext
   message space `PKEMessage P` retains `4 * q / 2^(P.k)` fake-hitting probability, then composes
   with `HQC.cpaAdvantage_toExplicitCoinPKE_idealCore_le` to bound the salted-FO QROM IND-CCA2
   advantage directly in terms of `2-DQCSD-P`, `3-DQCSD-PT`, and `pkeFullNoiseFailureProbability P`.

## Scope and model notes

* **Intermediate concrete finite bridge step** (tracking `#5279`, `#5280`, `#5293`): every theorem
  here is an exact concrete finite inequality over the idealized expanded-value HQC-PKE core
  without seed/XOF expansion, biased production sampling, or PPT / native-quantum circuit resource
  certificates on `twoDQCSDDistinguisher`, `threeDQCSDDistinguisher`, or the `TwoStage` approximator
  `B`. It does not claim a full certified [HQC2026], Theorem 6.4 endpoint.

## Main definitions

* `Cslib.Crypto.Protocols.HQC.hqcSaltedPKE`: salted explicit-coin HQC-PKE over
  `PKEMessage P × Salt`.
* `Cslib.Crypto.Protocols.HQC.hqcSaltedCORRScheme`: `FujisakiOkamoto.Salted.Scheme` instantiation.
* `Cslib.Crypto.Protocols.HQC.hqcSaltedFOQromScheme`: implicit-rejection `FO-notbot` KEM over
  `hqcSaltedPKE`.

## Main results

* `Cslib.Crypto.Protocols.HQC.deltaCorrect_hqcSaltedPKE`: salted HQC-PKE is
  `pkeFullNoiseFailureProbability P`-correct.
* `Cslib.Crypto.Protocols.HQC.hqcSaltedCORR_advantage_le`: concrete salted-FO `CORR` hop with
  explicit `pkeFullNoiseFailureProbability P`.
* `Cslib.Crypto.Protocols.HQC.hqcSaltedFO_qrom_advantage_le_semiclassical`: salted-FO QROM
  IND-CCA2 bound with explicit `δ`-correctness term.
* `Cslib.Crypto.Protocols.HQC.foQromFindProb_hqcSalted_le_dqcsd_of_approx`,
  `Cslib.Crypto.Protocols.HQC.hqcSaltedFO_qrom_advantage_le_dqcsd_of_approx`: same-salt
  `2-DQCSD-P` / `3-DQCSD-PT` bridge steps.
* `Cslib.Crypto.Protocols.HQC.hqc128SaltedFO_qrom_advantage_le_semiclassical`,
  `Cslib.Crypto.Protocols.HQC.hqc128SaltedCORR_advantage_le`: `HQC-128` RMRS instantiations with
  128-bit salts.

## References

* After [HQC specification, version 5.1][HQC2026], §6.2.2–§6.3, Theorems 6.3–6.4, Equation (14).
* After [L. Glabush, K. Hövelmanns, D. Stebila, *Tight Multi-challenge Security Reductions for Key
  Encapsulation Mechanisms*][GlabushHoevelmannsStebila2025], Theorem 11, Figure 11.
* After [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], §§3.1–3.2.2.
* After [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019.
-/

public section

namespace Cslib.Crypto.Protocols.HQC

open Finset BitString Probability Quantum Cslib.Crypto Cslib.Crypto.HQC Cslib.Crypto.HQC.RMRS
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Crypto.Protocols.FujisakiOkamoto.QROM Cslib.Crypto.QROM
open scoped BigOperators NNReal Cslib.Crypto.HQC.FiniteInstances

/-! ### 1. Salted explicit-coin HQC-PKE and exact `δ`-correctness preservation -/

/-- Salted explicit-coin HQC-PKE: pairs each plaintext `m : PKEMessage P` with a public salt
`salt : Salt`, appends `salt` verbatim to the PKE ciphertext (`Salted.Ciphertext`), and preserves
`salt` through decryption. -/
@[expose] noncomputable def hqcSaltedPKE (P : PKEParams) (Salt : Type)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P) :
    ExplicitCoinPKE (PKEPublicKey P) (PKESecretKey P) (PKEMessage P × Salt) (PKECoins P)
      (Salted.Ciphertext (PKECiphertext P) Salt) where
  keyGen := pkeKeyGen P
  sampleCoins := pkeSampleCoins P
  encDet pk ms coins := ⟨pkeEncrypt P encode pk ms.1 coins, ms.2⟩
  dec sk ct := some (pkeDecrypt P decode sk ct.pke, ct.salt)

/-- Carrying an unencrypted public salt does not change the per-message decryption-failure
probability of ideal HQC-PKE. -/
@[simp, scoped grind =]
theorem msgFailProb_hqcSaltedPKE (P : PKEParams) (Salt : Type)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (pk : PKEPublicKey P) (sk : PKESecretKey P) (m : PKEMessage P) (salt : Salt) :
    (hqcSaltedPKE P Salt encode decode).msgFailProb pk sk (m, salt) =
      (toExplicitCoinPKE P encode decode).msgFailProb pk sk m := by
  simp only [ExplicitCoinPKE.msgFailProb, hqcSaltedPKE, toExplicitCoinPKE]
  congr 2
  ext coins
  simp only [Set.mem_ofPred_eq, ne_eq, Option.some.injEq, Prod.mk.injEq, and_true]

/-- Carrying an unencrypted public salt preserves the worst-message decryption-failure probability
for every key pair `(pk, sk)`. -/
@[simp, scoped grind =]
theorem keyPairMaxFailProb_hqcSaltedPKE (P : PKEParams) (Salt : Type) [Fintype Salt] [Nonempty Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (pk : PKEPublicKey P) (sk : PKESecretKey P) :
    (hqcSaltedPKE P Salt encode decode).keyPairMaxFailProb pk sk =
      (toExplicitCoinPKE P encode decode).keyPairMaxFailProb pk sk := by
  apply le_antisymm
  · refine ExplicitCoinPKE.keyPairMaxFailProb_le_of_msgFailProb_le _ pk sk _ fun ms => ?_
    rw [msgFailProb_hqcSaltedPKE]
    exact Finset.le_sup' (fun m => (toExplicitCoinPKE P encode decode).msgFailProb pk sk m)
      (Finset.mem_univ ms.1)
  · obtain ⟨s₀⟩ := ‹Nonempty Salt›
    refine ExplicitCoinPKE.keyPairMaxFailProb_le_of_msgFailProb_le _ pk sk _ fun m => ?_
    rw [← msgFailProb_hqcSaltedPKE P Salt encode decode pk sk m s₀]
    exact Finset.le_sup' (fun ms => (hqcSaltedPKE P Salt encode decode).msgFailProb pk sk ms)
      (Finset.mem_univ (m, s₀))

/-- **Salted HQC-PKE `δ`-correctness**: for any decoder satisfying `DecoderCorrects`,
`hqcSaltedPKE P Salt encode decode` is `pkeFullNoiseFailureProbability P`-correct. -/
theorem deltaCorrect_hqcSaltedPKE (P : PKEParams) (Salt : Type) [Fintype Salt] [Nonempty Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode) :
    (hqcSaltedPKE P Salt encode decode).DeltaCorrect (pkeFullNoiseFailureProbability P) := by
  have h := pkeDeltaCorrect_fullNoiseFailureProbability P encode decode hcorrect
  have hkg : (hqcSaltedPKE P Salt encode decode).keyGen =
      (toExplicitCoinPKE P encode decode).keyGen := rfl
  unfold ExplicitCoinPKE.DeltaCorrect at h ⊢
  simpa only [hkg, keyPairMaxFailProb_hqcSaltedPKE] using h

/-- **Zero-DFR (`δ = 0`) salted HQC-PKE correctness** whenever `2 * ω * ωᵣ + ωₑ ≤ Δ`. -/
theorem deltaCorrect_hqcSaltedPKE_zero (P : PKEParams) (Salt : Type) [Fintype Salt] [Nonempty Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    (hΔ : 2 * P.omega * P.omegaR + P.omegaE ≤ P.delta) :
    (hqcSaltedPKE P Salt encode decode).DeltaCorrect 0 := by
  have h := pkeDeltaCorrect_zero_of_weight_bound P encode decode hcorrect hΔ
  have hkg : (hqcSaltedPKE P Salt encode decode).keyGen =
      (toExplicitCoinPKE P encode decode).keyGen := rfl
  unfold ExplicitCoinPKE.DeltaCorrect at h ⊢
  simpa only [hkg, keyPairMaxFailProb_hqcSaltedPKE] using h

/-! ### 2. Classical salted-FO `CORR` hop via `FujisakiOkamoto.Salted.Correctness` -/

/-- `FujisakiOkamoto.Salted.Scheme` instantiated with the ideal expanded HQC-PKE core, uniform
session keys `K`, and explicit joint/rejection prefix and fallback-seed projections. -/
@[expose] noncomputable def hqcSaltedCORRScheme (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    {JointPrefix Salt RejectPrefix Sigma K : Type} [Fintype K] [Nonempty K]
    (jointPrefix : PKEPublicKey P → JointPrefix)
    (rejectionPrefix : PKEPublicKey P → RejectPrefix)
    (rejectionSecret : PKESecretKey P → Sigma) :
    Salted.Scheme (PKEPublicKey P) (PKESecretKey P) (PKEMessage P) (PKECoins P)
      (PKECiphertext P) JointPrefix Salt RejectPrefix Sigma K where
  pke := toExplicitCoinPKE P encode decode
  sampleKey := ProbComp.uniform K
  jointPrefix := jointPrefix
  rejectionPrefix := rejectionPrefix
  rejectionSecret := rejectionSecret

/-- **Concrete salted-FO `CORR` hop for HQC-KEM** (after [HQC2026], Theorem 6.4, and
[GlabushHoevelmannsStebila2025], Theorem 11; concrete post-seed-guessing hop): the real
decrypt/re-encrypt handler and the keyless patched-cache handler differ by at most
`(qRO + qD) * pkeFullNoiseFailureProbability P`. -/
theorem hqcSaltedCORR_advantage_le (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    {JointPrefix Salt RejectPrefix Sigma K : Type}
    [Finite JointPrefix] [Finite Salt] [Finite RejectPrefix] [Finite Sigma]
    [Fintype K] [Nonempty K]
    [DecidableEq JointPrefix] [DecidableEq Salt] [DecidableEq RejectPrefix] [DecidableEq Sigma]
    (jointPrefix : PKEPublicKey P → JointPrefix)
    (rejectionPrefix : PKEPublicKey P → RejectPrefix)
    (rejectionSecret : PKESecretKey P → Sigma)
    (challengeSetup : PKEPublicKey P → ProbComp (Salted.Ciphertext (PKECiphertext P) Salt × K))
    (A : Salted.RandomizedAdversary (PKEPublicKey P) JointPrefix (PKEMessage P) Salt
      RejectPrefix Sigma (PKECiphertext P) K (PKECoins P))
    {qRO qD : ℕ} (hbounds : A.QueryBounded qRO qD) :
    let S := hqcSaltedCORRScheme P encode decode jointPrefix rejectionPrefix rejectionSecret
    (Game.advantage
      (S.randomizedRealHandlerGame challengeSetup A)
      (S.randomizedSimHandlerGame challengeSetup A) : ℝ) ≤
      ((qRO + qD : ℕ) : ℝ) * pkeFullNoiseFailureProbability P :=
  Salted.Scheme.advantage_randomizedRealHandler_simHandler_le
    (hqcSaltedCORRScheme P encode decode jointPrefix rejectionPrefix rejectionSecret)
    challengeSetup A hbounds
    (pkeDeltaCorrect_fullNoiseFailureProbability P encode decode hcorrect)

/-- **Zero-DFR salted-FO `CORR` hop for HQC-KEM**: when `2 * ω * ωᵣ + ωₑ ≤ Δ`, the real and
keyless salted-FO handlers are identically distributed (`advantage = 0`). -/
theorem hqcSaltedCORR_advantage_eq_zero_of_weight_bound (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    (hΔ : 2 * P.omega * P.omegaR + P.omegaE ≤ P.delta)
    {JointPrefix Salt RejectPrefix Sigma K : Type}
    [Finite JointPrefix] [Finite Salt] [Finite RejectPrefix] [Finite Sigma]
    [Fintype K] [Nonempty K]
    [DecidableEq JointPrefix] [DecidableEq Salt] [DecidableEq RejectPrefix] [DecidableEq Sigma]
    (jointPrefix : PKEPublicKey P → JointPrefix)
    (rejectionPrefix : PKEPublicKey P → RejectPrefix)
    (rejectionSecret : PKESecretKey P → Sigma)
    (challengeSetup : PKEPublicKey P → ProbComp (Salted.Ciphertext (PKECiphertext P) Salt × K))
    (A : Salted.RandomizedAdversary (PKEPublicKey P) JointPrefix (PKEMessage P) Salt
      RejectPrefix Sigma (PKECiphertext P) K (PKECoins P))
    {qRO qD : ℕ} (hbounds : A.QueryBounded qRO qD) :
    let S := hqcSaltedCORRScheme P encode decode jointPrefix rejectionPrefix rejectionSecret
    Game.advantage
      (S.randomizedRealHandlerGame challengeSetup A)
      (S.randomizedSimHandlerGame challengeSetup A) = 0 := by
  intro S
  have hle : (Game.advantage
      (S.randomizedRealHandlerGame challengeSetup A)
      (S.randomizedSimHandlerGame challengeSetup A) : ℝ) ≤ 0 := by
    simpa only [mul_zero] using Salted.Scheme.advantage_randomizedRealHandler_simHandler_le
      S challengeSetup A hbounds (pkeDeltaCorrect_zero_of_weight_bound P encode decode hcorrect hΔ)
  exact NNReal.coe_eq_zero.mp (le_antisymm hle (NNReal.coe_nonneg _))

/-! ### 3. Salted-FO QROM IND-CCA2 bound and same-salt DQCSD reduction bridge -/

/-- Implicit-rejection salted-FO KEM (`FO^⊥_salted`) over `hqcSaltedPKE` with uniform
`(m, salt) ← PKEMessage P × Salt` and uniform shared keys `K`. -/
@[expose] noncomputable def hqcSaltedFOQromScheme (P : PKEParams) (Salt : Type)
    [Fintype Salt] [Nonempty Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (K : Type) [Fintype K] [Nonempty K] :
    FujisakiOkamoto.Scheme (PKEPublicKey P) (PKESecretKey P) (PKEMessage P × Salt)
      (PKECoins P) (Salted.Ciphertext (PKECiphertext P) Salt) K where
  pke := hqcSaltedPKE P Salt encode decode
  sampleMsg := ProbComp.uniform (PKEMessage P × Salt)
  sampleKey := ProbComp.uniform K

/-- **HQC Salted-FO QROM IND-CCA2 bound (semi-classical O2H + explicit `δ`-correctness)**:
for any decoder satisfying `DecoderCorrects P encode decode`, any `q`-query quantum IND-CCA2
adversary `A` against `hqcSaltedFOQromScheme P Salt encode decode K` has advantage at most
`4 * q / √(2^k * |Salt|) + 8 * q * √(pkeFullNoiseFailureProbability P) + 2 * √(q * findProb)`. -/
theorem hqcSaltedFO_qrom_advantage_le_semiclassical (P : PKEParams) (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P × Salt)
      (Salted.Ciphertext (PKECiphertext P) Salt) V W K) :
    let S := hqcSaltedFOQromScheme P Salt encode decode K
    (Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (((2 : ℝ) ^ P.k) * (Fintype.card Salt : ℝ)) +
        8 * (A.queryBound : ℝ) * Real.sqrt (pkeFullNoiseFailureProbability P) +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb S step A) := by
  intro S
  have hbound := advantage_foQrom_le_semiclassical S
    (by simp only [S, hqcSaltedFOQromScheme, ProbComp.eval_uniform])
    (deltaCorrect_hqcSaltedPKE P Salt encode decode hcorrect) step A
  simpa only [Fintype.card_prod, PKEMessage, BitString, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hbound

/-- **Zero-DFR salted-FO QROM IND-CCA2 bound** when `2 * ω * ωᵣ + ωₑ ≤ Δ`. -/
theorem hqcSaltedFO_qrom_advantage_le_semiclassical_zero_dfr (P : PKEParams) (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    (hΔ : 2 * P.omega * P.omegaR + P.omegaE ≤ P.delta)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P × Salt)
      (Salted.Ciphertext (PKECiphertext P) Salt) V W K) :
    let S := hqcSaltedFOQromScheme P Salt encode decode K
    (Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (((2 : ℝ) ^ P.k) * (Fintype.card Salt : ℝ)) +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb S step A) := by
  intro S
  have hbound := advantage_foQrom_le_semiclassical S
    (by simp only [S, hqcSaltedFOQromScheme, ProbComp.eval_uniform])
    (deltaCorrect_hqcSaltedPKE_zero P Salt encode decode hcorrect hΔ) step A
  simpa only [Fintype.card_prod, PKEMessage, BitString, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_zero, mul_zero,
    add_zero] using hbound

/-- Fixed-oracle semi-classical O2H marginal bound: holding the public salt `salt` and oracle
tables `(G, H, Hq, kRand)` fixed, averaging `semiClassicalFindProb` over an independent uniform
target plaintext `m ← PKEMessage P` is at most `4 * q / 2^(P.k)`. -/
theorem sum_uniform_msg_saltedSemiClassicalFindProb_le (P : PKEParams) (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P × Salt)
      (Salted.Ciphertext (PKECiphertext P) Salt) V W K)
    (pk : PKEPublicKey P) (cStar : Salted.Ciphertext (PKECiphertext P) Salt) (salt : Salt)
    (G : PKEMessage P × Salt → PKECoins P)
    (H : (PKEMessage P × Salt) × Salted.Ciphertext (PKECiphertext P) Salt → K)
    (Hq : Salted.Ciphertext (PKECiphertext P) Salt → K) (kRand : K) :
    let S := hqcSaltedFOQromScheme P Salt encode decode K
    ∑ m : PKEMessage P,
        ((Cslib.Probability.PMF.uniformOfFintype (PKEMessage P)) m).toReal *
          semiClassicalFindProb step (A.alg ⟨pk, cStar, kRand⟩)
            (foKeylessOracle S pk cStar G H Hq) (foTargetSet (m, salt)) ≤
      4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) := by
  intro S
  let ν := Cslib.Probability.PMF.uniformOfFintype (PKEMessage P)
  let ch : KEM.Challenge (PKEPublicKey P) (Salted.Ciphertext (PKECiphertext P) Salt) K :=
    ⟨pk, cStar, kRand⟩
  have hmarg (q : FOQromQuery (PKEMessage P × Salt) (Salted.Ciphertext (PKECiphertext P) Salt)) :
      (∑ m : PKEMessage P,
        if q ∈ foTargetSet (CT := Salted.Ciphertext (PKECiphertext P) Salt) (m, salt) then
          (ν m).toReal
        else 0) ≤ (Fintype.card (PKEMessage P) : ℝ)⁻¹ := by
    cases q with
    | decaps _ => simp
    | hashG ms | hashH ms _ =>
      rcases ms with ⟨m₀, s₀⟩
      by_cases hs : s₀ = salt
      · subst hs
        rw [sum_eq_single m₀
          (fun m _ hne => by simp [hne.symm])
          (fun h => absurd (mem_univ _) h)]
        simp [ν, Cslib.Probability.PMF.uniformOfFintype_apply]
      · have hzero : ∀ m : PKEMessage P, ¬ ((m₀, s₀) = (m, salt)) := fun m h =>
          hs (congrArg Prod.snd h)
        simp [hzero]
  have hex := expected_extractProb_le_of_marginal step (A.alg ch) (A.norm_init ch)
    (foKeylessOracle S pk cStar G H Hq) ν (fun m => foTargetSet (m, salt)) hmarg
  have hex0 : 0 ≤ ∑ m : PKEMessage P, (ν m).toReal *
      extractProb step (A.alg ch) (foKeylessOracle S pk cStar G H Hq) (foTargetSet (m, salt)) :=
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (extractProb_nonneg ..)
  have hq : ((A.alg ch).queries : ℝ) ≤ (A.queryBound : ℝ) := Nat.cast_le.mpr (A.queries_le ch)
  have hcard : (Fintype.card (PKEMessage P) : ℝ) = (2 : ℝ) ^ P.k := by
    simp only [PKEMessage, BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ ∑ m : PKEMessage P, (ν m).toReal * (4 * ((A.alg ch).queries : ℝ) *
          extractProb step (A.alg ch) (foKeylessOracle S pk cStar G H Hq)
            (foTargetSet (m, salt))) :=
        sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
          (semiClassicalFindProb_le_four_mul_extractProb ..) ENNReal.toReal_nonneg
    _ = 4 * ((A.alg ch).queries : ℝ) * ∑ m : PKEMessage P, (ν m).toReal *
          extractProb step (A.alg ch) (foKeylessOracle S pk cStar G H Hq)
            (foTargetSet (m, salt)) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ 4 * (A.queryBound : ℝ) * (Fintype.card (PKEMessage P) : ℝ)⁻¹ :=
        (mul_le_mul_of_nonneg_right (by linarith) hex0).trans
          (mul_le_mul_of_nonneg_left hex (by positivity))
    _ = 4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) := by
        rw [hcard, div_eq_mul_inv]

/-- Holding the public salt `salt` fixed, averaging `foQromKeylessFindProbAt` over an independent
uniform target plaintext `mTarget ← PKEMessage P` is at most `4 * q / 2^(P.k)`. -/
theorem sum_uniform_msg_saltedKeylessFindProbAt_le (P : PKEParams) (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P × Salt)
      (Salted.Ciphertext (PKECiphertext P) Salt) V W K)
    (pk : PKEPublicKey P) (cStar : Salted.Ciphertext (PKECiphertext P) Salt) (salt : Salt) :
    let S := hqcSaltedFOQromScheme P Salt encode decode K
    ∑ m : PKEMessage P,
        ((Cslib.Probability.PMF.uniformOfFintype (PKEMessage P)) m).toReal *
          foQromKeylessFindProbAt S step A pk (m, salt) cStar ≤
      4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) := by
  intro S
  let ν := Cslib.Probability.PMF.uniformOfFintype (PKEMessage P)
  have hswap :
      (∑ m : PKEMessage P, (ν m).toReal * foQromKeylessFindProbAt S step A pk (m, salt) cStar) =
        ∑ G : PKEMessage P × Salt → PKECoins P, (S.coinTable G).toReal *
          ∑ H : (PKEMessage P × Salt) × Salted.Ciphertext (PKECiphertext P) Salt → K,
            (S.keyTable _ H).toReal *
              ∑ Hq : Salted.Ciphertext (PKECiphertext P) Salt → K,
                (S.keyTable _ Hq).toReal *
                  ∑ kRand : K, (ProbComp.eval S.sampleKey kRand).toReal *
                    ∑ m : PKEMessage P, (ν m).toReal *
                      semiClassicalFindProb step (A.alg ⟨pk, cStar, kRand⟩)
                        (foKeylessOracle S pk cStar G H Hq) (foTargetSet (m, salt)) := by
    unfold foQromKeylessFindProbAt
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun G _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun H _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun Hq _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun kRand _ => sum_congr rfl fun m _ => by ring
  rw [hswap]
  exact Cslib.Probability.PMF.sum_mul_le S.coinTable _ _ fun G =>
    Cslib.Probability.PMF.sum_mul_le (S.keyTable _) _ _ fun H =>
      Cslib.Probability.PMF.sum_mul_le (S.keyTable _) _ _ fun Hq =>
        Cslib.Probability.PMF.sum_mul_le (ProbComp.eval S.sampleKey) _ _ fun kRand =>
          sum_uniform_msg_saltedSemiClassicalFindProb_le P Salt encode decode step A pk cStar
            salt G H Hq kRand

/-- Expectation expansion of `foQromFindProb` for salted HQC-KEM over keys, uniform message `m₁`,
uniform salt `salt`, and encryption coins. -/
theorem foQromFindProb_hqcSalted_eq_sum (P : PKEParams) (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P × Salt)
      (Salted.Ciphertext (PKECiphertext P) Salt) V W K) :
    let S := hqcSaltedFOQromScheme P Salt encode decode K
    foQromFindProb S step A =
      ∑ keys : PKEPublicKey P × PKESecretKey P, (ProbComp.eval (pkeKeyGen P) keys).toReal *
        ∑ m1 : PKEMessage P, (Cslib.Probability.PMF.uniformOfFintype (PKEMessage P) m1).toReal *
          ∑ salt : Salt, (Cslib.Probability.PMF.uniformOfFintype Salt salt).toReal *
            ∑ coins : PKECoins P, (ProbComp.eval (pkeSampleCoins P) coins).toReal *
              foQromKeylessFindProbAt S step A keys.1 (m1, salt)
                ⟨pkeEncrypt P encode keys.1 m1 coins, salt⟩ := by
  intro S
  unfold foQromFindProb
  refine sum_congr rfl fun keys _ => congrArg _ ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun m1 _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun salt _ => ?_
  have hprod :
      (ProbComp.eval S.sampleMsg (m1, salt)).toReal =
        (Cslib.Probability.PMF.uniformOfFintype (PKEMessage P) m1).toReal *
          (Cslib.Probability.PMF.uniformOfFintype Salt salt).toReal := by
    simp only [S, hqcSaltedFOQromScheme, ProbComp.eval_uniform,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
    ennreal_to_real
    rw [mul_inv]
  rw [hprod, mul_assoc]
  rfl

/-- Expectation expansion of the ideal HQC-PKE IND-CPA experiment for a same-salt two-stage
adversary `B` that samples `(m₀, m₁, salt)` uniformly in stage 1. -/
theorem eval_cpaExperiment_sameSalt (P : PKEParams) (Salt : Type)
    [Fintype Salt] [Nonempty Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (B : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P)) (PKECiphertext P) Bool
      (PKEPublicKey P × PKEMessage P × Salt))
    (hchoose : ∀ pk, B.choose pk = do
      let m0 ← ProbComp.uniform (PKEMessage P)
      let m1 ← ProbComp.uniform (PKEMessage P)
      let salt ← ProbComp.uniform Salt
      return (⟨m0, m1⟩, (pk, m1, salt)))
    (b : Bool) :
    Pr[(toExplicitCoinPKE P encode decode).toPKE.cpaExperiment (fun _ _ _ => true) B b] =
      ∑ keys : PKEPublicKey P × PKESecretKey P, (ProbComp.eval (pkeKeyGen P) keys).toReal *
        ∑ m0 : PKEMessage P, (Cslib.Probability.PMF.uniformOfFintype (PKEMessage P) m0).toReal *
          ∑ m1 : PKEMessage P, (Cslib.Probability.PMF.uniformOfFintype (PKEMessage P) m1).toReal *
            ∑ salt : Salt, (Cslib.Probability.PMF.uniformOfFintype Salt salt).toReal *
              ∑ coins : PKECoins P, (ProbComp.eval (pkeSampleCoins P) coins).toReal *
                Pr[B.guess (keys.1, m1, salt)
                  (pkeEncrypt P encode keys.1 (if b then m1 else m0) coins)] := by
  simp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
    toExplicitCoinPKE, hchoose, MessagePair.select, cond_eq_ite, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind, ↓reduceIte,
    Cslib.Probability.PMF.bind_apply_toReal]

/-- **Same-salt `TwoStage` IND-CPA bridge for salted-FO HQC**: any `TwoStage` adversary `B` against
plain `toExplicitCoinPKE P encode decode` that draws `(m₀, m₁, salt)` uniformly in stage 1 and
approximates `foQromKeylessFindProbAt` (with the shared `salt`) within `ε` in stage 2 upper-bounds
`foQromFindProb` by `Adv^{IND-CPA}(B) + 4 * q / 2^(P.k) + ε`. -/
theorem foQromFindProb_hqcSalted_le_cpaAdvantage_of_approx (P : PKEParams) (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P × Salt)
      (Salted.Ciphertext (PKECiphertext P) Salt) V W K)
    (B : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P)) (PKECiphertext P) Bool
      (PKEPublicKey P × PKEMessage P × Salt))
    (ε : ℝ)
    (hchoose : ∀ pk, B.choose pk = do
      let m0 ← ProbComp.uniform (PKEMessage P)
      let m1 ← ProbComp.uniform (PKEMessage P)
      let salt ← ProbComp.uniform Salt
      return (⟨m0, m1⟩, (pk, m1, salt)))
    (hlo : ∀ pk m1 salt cStar,
      foQromKeylessFindProbAt (hqcSaltedFOQromScheme P Salt encode decode K) step A pk (m1, salt)
        ⟨cStar, salt⟩ - ε ≤
        Pr[B.guess (pk, m1, salt) cStar])
    (hhi : ∀ pk m1 salt cStar,
      Pr[B.guess (pk, m1, salt) cStar] ≤
        foQromKeylessFindProbAt (hqcSaltedFOQromScheme P Salt encode decode K) step A pk (m1, salt)
          ⟨cStar, salt⟩) :
    foQromFindProb (hqcSaltedFOQromScheme P Salt encode decode K) step A ≤
      (Experiment.advantage
          ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment (fun _ _ _ => true) B false)
          ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment (fun _ _ _ => true) B true) :
            ℝ) +
        4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) + ε := by
  let S := hqcSaltedFOQromScheme P Salt encode decode K
  have hstep {α : Type} [Fintype α] (μ : PMF α) (f g : α → ℝ) (h : ∀ a, f a ≤ g a) :
      ∑ a, (μ a).toReal * f a ≤ ∑ a, (μ a).toReal * g a :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
  have htrue : foQromFindProb S step A - ε ≤
      ((ProbComp.eval ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment
        (fun _ _ _ => true) B true)) true).toReal := by
    rw [eval_cpaExperiment_sameSalt P Salt encode decode B hchoose true]
    refine (?_ : _ = _).trans_le (hstep _ _ _ fun keys => hstep _ _ _ fun _ =>
      hstep _ _ _ fun m1 => hstep _ _ _ fun salt => hstep _ _ _ fun coins => by
        simpa only [↓reduceIte] using
          hlo keys.1 m1 salt (pkeEncrypt P encode keys.1 m1 coins))
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    rw [foQromFindProb_hqcSalted_eq_sum]
  have hfalse :
      ((ProbComp.eval ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment
        (fun _ _ _ => true) B false)) true).toReal ≤
        4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) := by
    rw [eval_cpaExperiment_sameSalt P Salt encode decode B hchoose false]
    refine (hstep _ _ _ fun keys => hstep _ _ _ fun m0 => hstep _ _ _ fun m1 =>
      hstep _ _ _ fun salt => hstep _ _ _ fun coins => by
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hhi keys.1 m1 salt (pkeEncrypt P encode keys.1 m0 coins)).trans ?_
    refine Cslib.Probability.PMF.sum_mul_le _ _ _ fun keys =>
      Cslib.Probability.PMF.sum_mul_le _ _ _ fun m0 => ?_
    have hcomm :
        (∑ m1 : PKEMessage P, (Cslib.Probability.PMF.uniformOfFintype (PKEMessage P) m1).toReal *
          ∑ salt : Salt, (Cslib.Probability.PMF.uniformOfFintype Salt salt).toReal *
            ∑ coins : PKECoins P, (ProbComp.eval (pkeSampleCoins P) coins).toReal *
              foQromKeylessFindProbAt S step A keys.1 (m1, salt)
                ⟨pkeEncrypt P encode keys.1 m0 coins, salt⟩) =
        ∑ salt : Salt, (Cslib.Probability.PMF.uniformOfFintype Salt salt).toReal *
          ∑ coins : PKECoins P, (ProbComp.eval (pkeSampleCoins P) coins).toReal *
            ∑ m1 : PKEMessage P, (Cslib.Probability.PMF.uniformOfFintype (PKEMessage P) m1).toReal *
              foQromKeylessFindProbAt S step A keys.1 (m1, salt)
                ⟨pkeEncrypt P encode keys.1 m0 coins, salt⟩ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun salt _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun coins _ => sum_congr rfl fun m1 _ => by ring
    rw [hcomm]
    exact Cslib.Probability.PMF.sum_mul_le _ _ _ fun salt =>
      Cslib.Probability.PMF.sum_mul_le _ _ _ fun coins =>
        sum_uniform_msg_saltedKeylessFindProbAt_le P Salt encode decode step A keys.1
          ⟨pkeEncrypt P encode keys.1 m0 coins, salt⟩ salt
  have hadv :
      ((ProbComp.eval ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment
        (fun _ _ _ => true) B true)) true).toReal -
        ((ProbComp.eval ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment
          (fun _ _ _ => true) B false)) true).toReal ≤
        (Experiment.advantage
          ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment (fun _ _ _ => true) B false)
          ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment (fun _ _ _ => true) B true) :
            ℝ) := by
    rw [Experiment.advantage, Game.advantage_comm, Game.coe_advantage,
      Game.coe_succProbability, Game.coe_succProbability]
    exact le_abs_self _
  linarith

/-- **Same-salt `2-DQCSD-P` / `3-DQCSD-PT` bridge for `foQromFindProb`**: composes
`foQromFindProb_hqcSalted_le_cpaAdvantage_of_approx` with
`HQC.cpaAdvantage_toExplicitCoinPKE_idealCore_le` under `P.omegaE = P.omegaR`. -/
theorem foQromFindProb_hqcSalted_le_dqcsd_of_approx (P : PKEParams) [NeZero P.n] (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hweight : P.omegaE = P.omegaR)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P × Salt)
      (Salted.Ciphertext (PKECiphertext P) Salt) V W K)
    (B : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P)) (PKECiphertext P) Bool
      (PKEPublicKey P × PKEMessage P × Salt))
    (ε : ℝ)
    (hchoose : ∀ pk, B.choose pk = do
      let m0 ← ProbComp.uniform (PKEMessage P)
      let m1 ← ProbComp.uniform (PKEMessage P)
      let salt ← ProbComp.uniform Salt
      return (⟨m0, m1⟩, (pk, m1, salt)))
    (hlo : ∀ pk m1 salt cStar,
      foQromKeylessFindProbAt (hqcSaltedFOQromScheme P Salt encode decode K) step A pk (m1, salt)
        ⟨cStar, salt⟩ - ε ≤
        Pr[B.guess (pk, m1, salt) cStar])
    (hhi : ∀ pk m1 salt cStar,
      Pr[B.guess (pk, m1, salt) cStar] ≤
        foQromKeylessFindProbAt (hqcSaltedFOQromScheme P Salt encode decode K) step A pk (m1, salt)
          ⟨cStar, salt⟩) :
    foQromFindProb (hqcSaltedFOQromScheme P Salt encode decode K) step A ≤
      2 * ((Game.advantage (twoRealGame P encode B) (twoUniformGame P encode B) : ℝ) +
          (Game.advantage (threeRealGame P encode B) (threeUniformGame P encode B) : ℝ)) +
        4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) + ε := by
  have hcpa := foQromFindProb_hqcSalted_le_cpaAdvantage_of_approx P Salt encode decode step A B ε
    hchoose hlo hhi
  have hdqcsd :
      (Experiment.advantage
          ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment (fun _ _ _ => true) B false)
          ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment (fun _ _ _ => true) B true) :
            ℝ) ≤
        2 * ((Game.advantage (twoRealGame P encode B) (twoUniformGame P encode B) : ℝ) +
          (Game.advantage (threeRealGame P encode B) (threeUniformGame P encode B) : ℝ)) := by
    exact_mod_cast cpaAdvantage_toExplicitCoinPKE_idealCore_le P encode decode B hweight
  linarith

/-- **End-to-end HQC Salted-FO QROM IND-CCA2 bound reducing to `2-DQCSD-P` and `3-DQCSD-PT`**
with explicit `pkeFullNoiseFailureProbability P` correctness term (concrete finite algebraic /
query-complexity bridge step after [HQC2026], Theorems 6.3–6.4, tracking `#5279`, `#5280`,
`#5293`). -/
theorem hqcSaltedFO_qrom_advantage_le_dqcsd_of_approx (P : PKEParams) [NeZero P.n] (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode) (hweight : P.omegaE = P.omegaR)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P × Salt)
      (Salted.Ciphertext (PKECiphertext P) Salt) V W K)
    (B : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P)) (PKECiphertext P) Bool
      (PKEPublicKey P × PKEMessage P × Salt))
    (ε : ℝ)
    (hchoose : ∀ pk, B.choose pk = do
      let m0 ← ProbComp.uniform (PKEMessage P)
      let m1 ← ProbComp.uniform (PKEMessage P)
      let salt ← ProbComp.uniform Salt
      return (⟨m0, m1⟩, (pk, m1, salt)))
    (hlo : ∀ pk m1 salt cStar,
      foQromKeylessFindProbAt (hqcSaltedFOQromScheme P Salt encode decode K) step A pk (m1, salt)
        ⟨cStar, salt⟩ - ε ≤
        Pr[B.guess (pk, m1, salt) cStar])
    (hhi : ∀ pk m1 salt cStar,
      Pr[B.guess (pk, m1, salt) cStar] ≤
        foQromKeylessFindProbAt (hqcSaltedFOQromScheme P Salt encode decode K) step A pk (m1, salt)
          ⟨cStar, salt⟩) :
    let S := hqcSaltedFOQromScheme P Salt encode decode K
    (Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (((2 : ℝ) ^ P.k) * (Fintype.card Salt : ℝ)) +
        8 * (A.queryBound : ℝ) * Real.sqrt (pkeFullNoiseFailureProbability P) +
        2 * Real.sqrt ((A.queryBound : ℝ) * (
          2 * ((Game.advantage (twoRealGame P encode B) (twoUniformGame P encode B) : ℝ) +
            (Game.advantage (threeRealGame P encode B) (threeUniformGame P encode B) : ℝ)) +
          4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) + ε)) := by
  intro S
  have hfo := hqcSaltedFO_qrom_advantage_le_semiclassical P Salt encode decode hcorrect step A
  have hfind := foQromFindProb_hqcSalted_le_dqcsd_of_approx P Salt encode decode hweight step A B ε
    hchoose hlo hhi
  refine hfo.trans ?_
  gcongr

/-! ### 4. Concrete `HQC-128` RMRS salted-FO instantiations -/

/-- `HQC-128` salted-FO `CORR` hop instantiated with the real concatenated RMRS codec and 128-bit
salts (`BitString 128`). -/
theorem hqc128SaltedCORR_advantage_le
    {JointPrefix RejectPrefix Sigma K : Type}
    [Finite JointPrefix] [Finite RejectPrefix] [Finite Sigma]
    [Fintype K] [Nonempty K]
    [DecidableEq JointPrefix] [DecidableEq RejectPrefix] [DecidableEq Sigma]
    (jointPrefix : PKEPublicKey hqc128Params → JointPrefix)
    (rejectionPrefix : PKEPublicKey hqc128Params → RejectPrefix)
    (rejectionSecret : PKESecretKey hqc128Params → Sigma)
    (challengeSetup : PKEPublicKey hqc128Params →
      ProbComp (Salted.Ciphertext (PKECiphertext hqc128Params) (BitString 128) × K))
    (A : Salted.RandomizedAdversary (PKEPublicKey hqc128Params) JointPrefix
      (PKEMessage hqc128Params) (BitString 128) RejectPrefix Sigma
      (PKECiphertext hqc128Params) K (PKECoins hqc128Params))
    {qRO qD : ℕ} (hbounds : A.QueryBounded qRO qD) :
    let S := hqcSaltedCORRScheme hqc128Params (rmrsEncode .hqc1) (rmrsDecode .hqc1)
      jointPrefix rejectionPrefix rejectionSecret
    (Game.advantage
      (S.randomizedRealHandlerGame challengeSetup A)
      (S.randomizedSimHandlerGame challengeSetup A) : ℝ) ≤
      ((qRO + qD : ℕ) : ℝ) * pkeFullNoiseFailureProbability hqc128Params :=
  hqcSaltedCORR_advantage_le hqc128Params (rmrsEncode .hqc1) (rmrsDecode .hqc1)
    decoderCorrects_hqc128 jointPrefix rejectionPrefix rejectionSecret challengeSetup A hbounds

/-- `HQC-128` salted-FO QROM IND-CCA2 bound instantiated with the real concatenated RMRS codec
and 128-bit salts (`BitString 128`), giving denominator `√(2^128 * 2^128) = 2^128`. -/
theorem hqc128SaltedFO_qrom_advantage_le_semiclassical {K V W : Type} [Fintype K] [Nonempty K]
    [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins hqc128Params) K →
      (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey hqc128Params) (PKEMessage hqc128Params × BitString 128)
      (Salted.Ciphertext (PKECiphertext hqc128Params) (BitString 128)) V W K) :
    let S := hqcSaltedFOQromScheme hqc128Params (BitString 128)
      (rmrsEncode .hqc1) (rmrsDecode .hqc1) K
    (Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (((2 : ℝ) ^ (128 : ℕ)) * ((2 : ℝ) ^ (128 : ℕ))) +
        8 * (A.queryBound : ℝ) * Real.sqrt (pkeFullNoiseFailureProbability hqc128Params) +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb S step A) := by
  have h := hqcSaltedFO_qrom_advantage_le_semiclassical hqc128Params (BitString 128)
    (rmrsEncode .hqc1) (rmrsDecode .hqc1) decoderCorrects_hqc128 step A
  have hcard : (Fintype.card (BitString 128) : ℝ) = (2 : ℝ) ^ (128 : ℕ) := by
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ hqc128Params.k = (2 : ℝ) ^ (128 : ℕ) :=
    congrArg ((2 : ℝ) ^ ·) (rfl : hqc128Params.k = 128)
  refine h.trans_eq ?_
  rw [hpow, hcard]

/-! ### 5. Inline non-vacuity check in the nontrivial `< 1` regime -/

/-- Non-vacuity check: at concrete parameters `k = 128`, `128`-bit salt, and `q = 1` query, the
salted-FO QROM message-space overhead term `4 * 1 / √(2^128 * 2^128)` is strictly less than `1`. -/
private example :
    4 * (1 : ℝ) / Real.sqrt (((2 : ℝ) ^ (128 : ℕ)) * ((2 : ℝ) ^ (128 : ℕ))) < 1 := by
  have hsq : Real.sqrt (((2 : ℝ) ^ (128 : ℕ)) * ((2 : ℝ) ^ (128 : ℕ))) = (2 : ℝ) ^ (128 : ℕ) :=
    Real.sqrt_mul_self (by positivity)
  rw [hsq]
  norm_num

end Cslib.Crypto.Protocols.HQC
