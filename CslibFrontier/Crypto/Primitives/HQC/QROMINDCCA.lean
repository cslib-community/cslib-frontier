/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.HQC.Concrete
public import CslibFrontier.Crypto.Primitives.HQC.Correctness
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight
import Mathlib.Tactic.Linarith

/-!
# Concrete Algebraic FO-QROM IND-CCA Bridge Step for Ideal HQC-KEM

This module records a **concrete finite, uncertified algebraic bridge step** connecting the ideal
algebraic HQC-PKE core (`CslibFrontier.Crypto.Primitives.HQC.PKE`), its full-noise Equation-(14)
decryption-failure bound (`CslibFrontier.Crypto.Primitives.HQC.Correctness`), its concrete
two-stage `2-DQCSD-P` + `3-DQCSD-PT` IND-CPA bound
(`CslibFrontier.Crypto.Computational.HQC.INDCPA` and
`CslibFrontier.Crypto.Computational.HQC.Concrete`), and the semi-classical O2H `FO-notbot` QROM
IND-CCA bound (`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight`), after [HQC2026],
[HofheinzHoevelmannsKiltz2017], and [AHU2019].

## Scope and model notes

* **Intermediate uncertified bridge step**: This file is not a full certified [HQC2026] endpoint
  (tracking `#5293`, `#4987`, `#5280`, `#5281`, `#5290`). As documented in `HQC.PKE`,
  `HQC.Correctness`, `HQC.INDCPA`, and `HQC.Concrete`, the underlying PKE
  `HQC.toExplicitCoinPKE P encode decode` is the ideal expanded-value algebraic HQC core (without
  seed/XOF expansion, the biased production sampler, or byte-level serialization from [HQC2026]),
  wrapped as `hqcFOScheme P encode decode K`.
* **Adversary and reduction model**: `A : FOQromAdversary` makes at most `q = A.queryBound`
  coherent post-challenge queries to `(G, H, Decaps_≠c*)`. The intermediate IND-CPA distinguisher
  `B_cpa := foQromCpaAdversary d (hqcFOScheme P encode decode K) step A` is a **`noncomputable`,
  computationally unbounded** `TwoStage` (`ProbComp`) adversary evaluating
  `foQromKeylessFindProbAt` up to `2⁻ᵈ` via `dyadicBernoulli` — NOT an executable or
  quantum-circuit reduction — and the derived `2-DQCSD-P` and `3-DQCSD-PT` distinguishers carry no
  PPT or quantum-circuit complexity certificate.

## Main definitions

* `Cslib.Crypto.HQC.hqcFOScheme`: implicit-rejection `FO-notbot` KEM over
  `HQC.toExplicitCoinPKE P encode decode`.
* `Cslib.Crypto.HQC.hqcToyParams`, `Cslib.Crypto.HQC.hqcToyEncode`,
  `Cslib.Crypto.HQC.hqcToyDecode`: concrete small valid HQC parameters
  (`n = 7, k = 1, ω = ωᵣ = ωₑ = 1, Δ = 3`) with a checked `[7, 1, 7]` repetition decoder.

## Main results

* `Cslib.Crypto.HQC.hqc_foQrom_advantage_le_semiclassical`: concrete FO-QROM IND-CCA bridge in
  terms of `pkeFullNoiseFailureProbability P` and `foQromFindProb`.
* `Cslib.Crypto.HQC.hqc_foQrom_advantage_le`: concrete algebraic FO-QROM IND-CCA bridge step in
  canonical `Game.advantage` (`ℝ≥0`) spelling combining the `2-DQCSD-P` and `3-DQCSD-PT` game
  advantages on the unbounded `foQromCpaAdversary`, `pkeFullNoiseFailureProbability P`, and the
  semi-classical O2H bound.
* `Cslib.Crypto.HQC.pkeDeltaCorrect_zero_of_weight_bound`,
  `Cslib.Crypto.HQC.hqc_foQrom_advantage_le_zero_dfr`: zero-failure (`δ = 0`) specialization when
  `2 * P.omega * P.omegaR + P.omegaE ≤ P.delta`.

## References

* After [HQC specification, version 5.1][HQC2026], §3.6, §6.2–§6.3, Theorem 6.3, Equation (14).
* After [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], §§3.1–3.2.2.
* After [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019.
-/

public section

namespace Cslib.Crypto.HQC

open BitString Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Crypto.Protocols.FujisakiOkamoto.QROM Cslib.Probability
open scoped NNReal

/-! ### Finite instances for HQC-PKE data structures -/

/-- Equivalence between `PKEPublicKey P` and `RingWord P × RingWord P`. -/
@[expose] def pkePublicKeyEquiv (P : PKEParams) : PKEPublicKey P ≃ RingWord P × RingWord P where
  toFun pk := (pk.h, pk.s)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Scoped `Fintype` instance for `PKEPublicKey P` via `pkePublicKeyEquiv`. -/
scoped instance (P : PKEParams) : Fintype (PKEPublicKey P) :=
  Fintype.ofEquiv _ (pkePublicKeyEquiv P).symm

/-- Equivalence between `PKECoins P` and `RingWord P × RingWord P × RingWord P`. -/
@[expose] def pkeCoinsEquiv (P : PKEParams) :
    PKECoins P ≃ RingWord P × RingWord P × RingWord P where
  toFun c := (c.r2, c.e, c.r1)
  invFun
    | (r2, e, r1) => ⟨r2, e, r1⟩
  left_inv _ := rfl
  right_inv
    | (_, _, _) => rfl

/-- Scoped `Fintype` instance for `PKECoins P` via `pkeCoinsEquiv`. -/
scoped instance (P : PKEParams) : Fintype (PKECoins P) :=
  Fintype.ofEquiv _ (pkeCoinsEquiv P).symm

/-- Equivalence between `PKECiphertext P` and `RingWord P × Codeword P`. -/
@[expose] def pkeCiphertextEquiv (P : PKEParams) :
    PKECiphertext P ≃ RingWord P × Codeword P where
  toFun ct := (ct.u, ct.v)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Scoped `Fintype` instance for `PKECiphertext P` via `pkeCiphertextEquiv`. -/
scoped instance (P : PKEParams) : Fintype (PKECiphertext P) :=
  Fintype.ofEquiv _ (pkeCiphertextEquiv P).symm

/-! ### FO-QROM KEM Instantiation and Security Bridges -/

/-- Implicit-rejection `FO-notbot` KEM over `HQC.toExplicitCoinPKE P encode decode` with uniform
messages `PKEMessage P` and uniform shared keys `K`. -/
@[expose] noncomputable def hqcFOScheme (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (K : Type) [Fintype K] [Nonempty K] :
    FujisakiOkamoto.Scheme (PKEPublicKey P) (PKESecretKey P) (PKEMessage P)
      (PKECoins P) (PKECiphertext P) K where
  pke := toExplicitCoinPKE P encode decode
  sampleMsg := ProbComp.uniform (PKEMessage P)
  sampleKey := ProbComp.uniform K

/-- Exact cardinality of the HQC-PKE message space `PKEMessage P = BitString P.k`. -/
theorem card_hqcMsg (P : PKEParams) : (Fintype.card (PKEMessage P) : ℝ) = (2 : ℝ) ^ P.k := by
  simp [PKEMessage, BitString]

/-- **HQC FO-QROM IND-CCA bound (semi-classical O2H + HQC full-noise correctness)**:
for any decoder satisfying `DecoderCorrects P encode decode`, the `FO-notbot` QROM IND-CCA
advantage of any `q`-query quantum adversary `A` against `hqcFOScheme P encode decode K` is bounded
in terms of `pkeFullNoiseFailureProbability P` and `foQromFindProb`. -/
theorem hqc_foQrom_advantage_le_semiclassical (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P) (PKECiphertext P) V W K) :
    (Game.advantage
      (foQromRealGame (hqcFOScheme P encode decode K) step A)
      (foQromIdealGame (hqcFOScheme P encode decode K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.k) +
        8 * (A.queryBound : ℝ) * Real.sqrt (pkeFullNoiseFailureProbability P) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb (hqcFOScheme P encode decode K) step A) := by
  have hbound := advantage_foQrom_le_semiclassical (hqcFOScheme P encode decode K)
    (by simp [hqcFOScheme])
    (pkeDeltaCorrect_fullNoiseFailureProbability P encode decode hcorrect) step A
  simpa only [card_hqcMsg] using hbound

private theorem hqc_foQromFindProb_le (P : PKEParams) [NeZero P.n]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hweight : P.omegaE = P.omegaR)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (d : ℕ)
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P) (PKECiphertext P) V W K) :
    let B_cpa := foQromCpaAdversary d (hqcFOScheme P encode decode K) step A
    foQromFindProb (hqcFOScheme P encode decode K) step A ≤
      2 * ((Game.advantage (twoRealGame P encode B_cpa) (twoUniformGame P encode B_cpa) : ℝ) +
            (Game.advantage (threeRealGame P encode B_cpa)
              (threeUniformGame P encode B_cpa) : ℝ)) +
        4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) + (2 ^ d : ℝ)⁻¹ := by
  intro B_cpa
  have hcpa_find := foQromFindProb_le_cpaAdvantage_dyadic d (hqcFOScheme P encode decode K)
    (by simp [hqcFOScheme]) step A
  have hdqcsd :
      (Experiment.advantage
          ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment (fun _ _ _ => true) B_cpa false)
          ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment (fun _ _ _ => true) B_cpa true) :
          ℝ) ≤
      2 * ((Game.advantage (twoRealGame P encode B_cpa) (twoUniformGame P encode B_cpa) : ℝ) +
            (Game.advantage (threeRealGame P encode B_cpa)
              (threeUniformGame P encode B_cpa) : ℝ)) := by
    exact_mod_cast cpaAdvantage_toExplicitCoinPKE_idealCore_le P encode decode B_cpa hweight
  rw [card_hqcMsg] at hcpa_find
  change foQromFindProb (hqcFOScheme P encode decode K) step A ≤
    (Experiment.advantage
        ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment (fun _ _ _ => true) B_cpa false)
        ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment (fun _ _ _ => true) B_cpa true) :
        ℝ) +
      4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) + (2 ^ d : ℝ)⁻¹ at hcpa_find
  linarith

/-- **Concrete Algebraic HQC FO-QROM IND-CCA Bridge Step from `2-DQCSD-P` + `3-DQCSD-PT` +
Full-Noise Correctness** (after [HQC2026], [HofheinzHoevelmannsKiltz2017], [AHU2019]; uncertified
ideal-core step, tracking `#5293`, `#4987`, `#5280`, `#5281`, `#5290`): for any `[NeZero P.n]`,
`DecoderCorrects P encode decode`, `P.omegaE = P.omegaR`, dyadic precision `d : ℕ`, and `q`-query
quantum IND-CCA adversary `A` with coherent `(G, H, Decaps_≠c*)` access, bounds the canonical
`Game.advantage` between the real and ideal `FO-notbot` experiments over the ideal HQC-PKE core in
terms of fallback hiding, `pkeFullNoiseFailureProbability P`, and the semi-classical O2H bound
driven by the `2-DQCSD-P` (`twoRealGame`/`twoUniformGame`) and `3-DQCSD-PT`
(`threeRealGame`/`threeUniformGame`) advantages of the `noncomputable`, computationally unbounded
`B_cpa := foQromCpaAdversary d (hqcFOScheme P encode decode K) step A`. -/
theorem hqc_foQrom_advantage_le (P : PKEParams) [NeZero P.n]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode) (hweight : P.omegaE = P.omegaR)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (d : ℕ)
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P) (PKECiphertext P) V W K) :
    let B_cpa := foQromCpaAdversary d (hqcFOScheme P encode decode K) step A
    (Game.advantage
      (foQromRealGame (hqcFOScheme P encode decode K) step A)
      (foQromIdealGame (hqcFOScheme P encode decode K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.k) +
        8 * (A.queryBound : ℝ) * Real.sqrt (pkeFullNoiseFailureProbability P) +
        2 * Real.sqrt ((A.queryBound : ℝ) * (
          2 * ((Game.advantage (twoRealGame P encode B_cpa) (twoUniformGame P encode B_cpa) : ℝ) +
               (Game.advantage (threeRealGame P encode B_cpa)
                 (threeUniformGame P encode B_cpa) : ℝ)) +
          4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) + (2 ^ d : ℝ)⁻¹)) := by
  intro B_cpa
  have hfo := hqc_foQrom_advantage_le_semiclassical P encode decode hcorrect step A
  have hfind_le := hqc_foQromFindProb_le P encode decode hweight d step A
  refine hfo.trans ?_
  gcongr

/-- **Zero-failure (`δ = 0`) correctness of ideal HQC-PKE** whenever the worst-case decryption-noise
weight fits within the decoder radius: `2 * P.omega * P.omegaR + P.omegaE ≤ P.delta`. -/
theorem pkeDeltaCorrect_zero_of_weight_bound (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    (hΔ : 2 * P.omega * P.omegaR + P.omegaE ≤ P.delta) :
    (toExplicitCoinPKE P encode decode).DeltaCorrect 0 := by
  refine ExplicitCoinPKE.deltaCorrect_zero_of_perfect (toExplicitCoinPKE P encode decode)
    fun pk sk hkeys m coins hcoins => ?_
  obtain ⟨h, x, y, hx, hy, heq⟩ := pkeKeyGen_support P hkeys
  cases heq
  obtain ⟨hr2, he, hr1⟩ := pkeSampleCoins_support P hcoins
  have hwt : weight (truncate P (pkeDecryptionNoise P x sk coins)) ≤ P.delta := by
    have hfull := weight_pkeDecryptionNoise_le P x sk coins
    rw [hx, hy, hr2, he, hr1] at hfull
    have hmul : P.omega * P.omegaR + P.omegaR * P.omega = 2 * P.omega * P.omegaR := by ring
    exact (weight_truncate_le P _).trans (hfull.trans (by omega))
  exact congrArg some
    (pkeDecrypt_encrypt_eq_of_weight_le P encode decode hcorrect h x sk m coins hwt)

/-- **Concrete Zero-DFR (`δ = 0`) HQC FO-QROM IND-CCA Bridge Step** (uncertified ideal-core step
with unbounded `foQromCpaAdversary d`; tracking `#5293`): when
`2 * P.omega * P.omegaR + P.omegaE ≤ P.delta`, the decryption-failure penalty vanishes
identically. -/
theorem hqc_foQrom_advantage_le_zero_dfr (P : PKEParams) [NeZero P.n]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode) (hweight : P.omegaE = P.omegaR)
    (hΔ : 2 * P.omega * P.omegaR + P.omegaE ≤ P.delta)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (d : ℕ)
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P) (PKECiphertext P) V W K) :
    let B_cpa := foQromCpaAdversary d (hqcFOScheme P encode decode K) step A
    (Game.advantage
      (foQromRealGame (hqcFOScheme P encode decode K) step A)
      (foQromIdealGame (hqcFOScheme P encode decode K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.k) +
        2 * Real.sqrt ((A.queryBound : ℝ) * (
          2 * ((Game.advantage (twoRealGame P encode B_cpa) (twoUniformGame P encode B_cpa) : ℝ) +
               (Game.advantage (threeRealGame P encode B_cpa)
                 (threeUniformGame P encode B_cpa) : ℝ)) +
          4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) + (2 ^ d : ℝ)⁻¹)) := by
  intro B_cpa
  have hfo := advantage_foQrom_le_semiclassical (hqcFOScheme P encode decode K)
    (by simp [hqcFOScheme])
    (pkeDeltaCorrect_zero_of_weight_bound P encode decode hcorrect hΔ) step A
  simp only [card_hqcMsg, Real.sqrt_zero, mul_zero, add_zero] at hfo
  have hfind_le := hqc_foQromFindProb_le P encode decode hweight d step A
  refine hfo.trans ?_
  gcongr

/-! ### Concrete Non-Vacuous Instance: `n = 7, k = 1, ω = ωᵣ = ωₑ = 1, Δ = 3` -/

/-- Small valid HQC parameters (`n = 7, k = 1, ℓ = 0, ω = ωᵣ = ωₑ = 1, Δ = 3`) satisfying both
`P.omegaE = P.omegaR` and `2 * P.omega * P.omegaR + P.omegaE ≤ P.delta`. -/
@[expose] def hqcToyParams : PKEParams where
  n := 7
  k := 1
  ell := 0
  omega := 1
  omegaR := 1
  omegaE := 1
  delta := 3
  ell_le_n := by decide
  omega_le_n := by decide
  omegaR_le_n := by decide
  omegaE_le_n := by decide

instance : NeZero hqcToyParams.n := ⟨by decide⟩

/-- `[7, 1, 7]` repetition encoder for `hqcToyParams`. -/
@[expose] def hqcToyEncode (m : PKEMessage hqcToyParams) : Codeword hqcToyParams :=
  fun _ => m ⟨0, by decide⟩

/-- Majority-vote `[7, 1, 7]` repetition decoder for `hqcToyParams`. -/
@[expose] def hqcToyDecode (w : Codeword hqcToyParams) : PKEMessage hqcToyParams :=
  fun _ => decide (4 ≤ weight w)

/-- Checked `DecoderCorrects` witness for `hqcToyEncode` / `hqcToyDecode` up to weight `Δ = 3`. -/
theorem decoderCorrects_hqcToy : DecoderCorrects hqcToyParams hqcToyEncode hqcToyDecode := by
  intro m e he
  ext i
  fin_cases i
  unfold hqcToyDecode hqcToyEncode
  cases hm : m ⟨0, by decide⟩
  · have hzero : (fun _ : Fin hqcToyParams.codeLen => false) + e = e := by
      funext j
      change xor false (e j) = e j
      simp
    rw [hzero]
    have hlt : ¬ (4 ≤ weight e) := by
      have : weight e ≤ 3 := he
      omega
    simp [hlt]
  · have hcomp : weight ((fun _ : Fin hqcToyParams.codeLen => true) + e) + weight e = 7 := by
      have hcard := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin hqcToyParams.codeLen))) (p := fun j => e j = true)
      have h1 : weight ((fun _ : Fin hqcToyParams.codeLen => true) + e) =
          (Finset.univ.filter fun j : Fin hqcToyParams.codeLen => ¬ e j = true).card := by
        simp only [weight]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (xor true (e j) = true) ↔ ¬ e j = true
        cases e j <;> simp
      have h2 : weight e =
          (Finset.univ.filter fun j : Fin hqcToyParams.codeLen => e j = true).card := rfl
      rw [h1, h2, add_comm, hcard, Finset.card_univ, Fintype.card_fin]
      rfl
    have hge : 4 ≤ weight ((fun _ : Fin hqcToyParams.codeLen => true) + e) := by
      have : weight e ≤ 3 := he
      omega
    simp [hge]

end Cslib.Crypto.HQC
