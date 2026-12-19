/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Correctness
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Security
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight
import Mathlib.Tactic.Linarith

/-!
# End-to-End FO-QROM IND-CCA Security Bridge for ML-KEM

This module connects the ML-KEM K-PKE core (`CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE`),
its source-shaped core-noise decryption-failure bound
(`CslibFrontier.Crypto.Computational.SIS.MLKEM.Correctness`), its concrete two-stage Decision
Module-LWE IND-CPA bound (`CslibFrontier.Crypto.Computational.SIS.MLKEM.Security`), and the tight
semi-classical O2H `FO-notbot` QROM IND-CCA bound
(`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight`).

## Scope and model notes

* The underlying PKE is `MLKEM.toExplicitCoinPKE P`, wrapped as an implicit-rejection `FO-notbot`
  KEM `mlkemFOScheme P K` with uniform messages `Fin P.n → Bool` and uniform shared keys `K`.
* As documented in `MLKEM.Security` and `MLKEM.Correctness`, the underlying PKE uses an explicit
  uniform matrix `A` in the public key and ideal centered-binomial coin sampling (without seed
  expansion `XOF`/`PRF` or byte-level serialization from [NISTFIPS203]).
* The QROM adversary `A : FOQromAdversary` makes at most `q = A.queryBound` coherent post-challenge
  queries to `(G, H, Decaps_≠c*)`. The dyadic Bernoulli precision `d : ℕ` lets the `ProbComp`
  two-stage IND-CPA reduction approximate `foQromKeylessFindProbAt` to accuracy `2⁻ᵈ` for any
  caller-chosen `d`.
* No asymptotic running-time or quantum-circuit complexity certificate is claimed; the bound is an
  exact concrete finite inequality in canonical `Game.advantage` (`ℝ≥0`) spelling.

## Main definitions

* `Cslib.Crypto.MLKEM.mlkemFOScheme`: implicit-rejection `FO-notbot` KEM over `toExplicitCoinPKE P`.
* `Cslib.Crypto.MLKEM.mlkemToyParams`: concrete small valid parameter set (`n = 4, q = 3329, k = 2`)
  used for checked non-vacuity.

## Main results

* `Cslib.Crypto.MLKEM.mlkem_foQrom_advantage_le_semiclassical`: FO-QROM IND-CCA bound in terms of
  `coreNoiseFailureProbability P T` and `foQromFindProb`.
* `Cslib.Crypto.MLKEM.mlkem_foQrom_advantage_le`: end-to-end concrete FO-QROM IND-CCA bound in
  terms of the four Decision Module-LWE advantages of `mlweKeyReduction` / `mlweReduction` and
  `coreNoiseFailureProbability P T`.
* `Cslib.Crypto.MLKEM.mlkem512_foQrom_advantage_le`,
  `Cslib.Crypto.MLKEM.mlkemToyParams_foQrom_advantage_le`: concrete parameter instantiations
  verifying non-vacuity of the parameter and correctness hypotheses.

## References

* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*][NISTFIPS203], §§5–8.
* [R. Avanzi et al., *CRYSTALS-Kyber: Algorithm Specifications and Supporting Documentation
  (version 3.02)*][AvanziEtAl2021], §§4.3–4.4.
* [Almeida et al., *Formally Verifying Kyber, Episode V*][AlmeidaEtAl2024], §4.2, Fig. 3.
* [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], §§3.1–3.2.2.
* [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019.
-/

public section

namespace Cslib.Crypto.MLKEM

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Crypto.Protocols.FujisakiOkamoto.QROM Cslib.Probability
open scoped NNReal

/-- Implicit-rejection `FO-notbot` KEM obtained by applying the Fujisaki–Okamoto transform to
`MLKEM.toExplicitCoinPKE P` with uniform messages `Fin P.n → Bool` and uniform shared keys `K`. -/
@[expose] noncomputable def mlkemFOScheme (P : Params) [NeZero P.q] (K : Type)
    [Fintype K] [Nonempty K] :
    FujisakiOkamoto.Scheme (PublicKey P) (SecretKey P) (Fin P.n → Bool)
      (Coins P) (Ciphertext P) K where
  pke := toExplicitCoinPKE P
  sampleMsg := ProbComp.uniform (Fin P.n → Bool)
  sampleKey := ProbComp.uniform K

/-- Exact cardinality of the ML-KEM K-PKE message space `Fin P.n → Bool`. -/
theorem card_mlkemMsg (P : Params) : (Fintype.card (Fin P.n → Bool) : ℝ) = (2 : ℝ) ^ P.n := by
  simp

/-- **ML-KEM FO-QROM IND-CCA bound (semi-classical O2H + ML-KEM core-noise correctness)**:
for any valid noise budget `(T, B)` with `T + scalarCompressionAllowance P ≤ B` and
`4 * B + 2 < P.q`, the `FO-notbot` QROM IND-CCA advantage of any `q`-query quantum adversary `A`
against `mlkemFOScheme P K` is bounded in terms of `coreNoiseFailureProbability P T` and
`foQromFindProb`. -/
theorem mlkem_foQrom_advantage_le_semiclassical (P : Params) [NeZero P.q] {T B : ℕ}
    (hTB : T + scalarCompressionAllowance P ≤ B) (hB : 4 * B + 2 < P.q)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (step : FOQromResp (Coins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PublicKey P) (Fin P.n → Bool) (Ciphertext P) V W K) :
    (Game.advantage
      (foQromRealGame (mlkemFOScheme P K) step A)
      (foQromIdealGame (mlkemFOScheme P K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.n) +
        8 * (A.queryBound : ℝ) * Real.sqrt (coreNoiseFailureProbability P T) +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb (mlkemFOScheme P K) step A) := by
  have hbound := advantage_foQrom_le_semiclassical (mlkemFOScheme P K)
    (by simp [mlkemFOScheme])
    (deltaCorrect_coreNoiseFailureProbability P hTB hB) step A
  simpa only [card_mlkemMsg] using hbound

/-- **End-to-End ML-KEM FO-QROM IND-CCA Bridge from Decision Module-LWE**:
for any valid noise budget `(T, B)` (`T + scalarCompressionAllowance P ≤ B`, `4 * B + 2 < P.q`),
any dyadic Bernoulli precision `d : ℕ`, and any `q`-query quantum IND-CCA adversary `A` with
coherent `(G, H, Decaps_≠c*)` oracle access, the canonical `Game.advantage` between the real and
ideal `FO-notbot` ML-KEM experiments is bounded explicitly by the fallback-hiding term,
ML-KEM's `coreNoiseFailureProbability P T` correctness term, and the semi-classical O2H square-root
bound driven by the four Decision Module-LWE advantages of `mlweKeyReduction` and `mlweReduction`
evaluated on `B_cpa := foQromCpaAdversary d (mlkemFOScheme P K) step A`. -/
theorem mlkem_foQrom_advantage_le (P : Params) [NeZero P.q] {T B : ℕ}
    (hTB : T + scalarCompressionAllowance P ≤ B) (hB : 4 * B + 2 < P.q)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (d : ℕ)
    (step : FOQromResp (Coins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PublicKey P) (Fin P.n → Bool) (Ciphertext P) V W K) :
    let B_cpa : CpaAdversary P (PublicKey P × (Fin P.n → Bool)) :=
      foQromCpaAdversary d (mlkemFOScheme P K) step A
    (Game.advantage
      (foQromRealGame (mlkemFOScheme P K) step A)
      (foQromIdealGame (mlkemFOScheme P K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.n) +
        8 * (A.queryBound : ℝ) * Real.sqrt (coreNoiseFailureProbability P T) +
        2 * Real.sqrt ((A.queryBound : ℝ) * (
          ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (mlweKeyReduction P B_cpa false) : ℝ) +
            (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂))
              (mlweReduction P B_cpa false) : ℝ)) +
          ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (mlweKeyReduction P B_cpa true) : ℝ) +
            (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂))
              (mlweReduction P B_cpa true) : ℝ)) +
          4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.n) + (2 ^ d : ℝ)⁻¹)) := by
  intro B_cpa
  have hfo := mlkem_foQrom_advantage_le_semiclassical P hTB hB step A
  have hcpa_find := foQromFindProb_le_cpaAdvantage_of_approx (mlkemFOScheme P K)
    (by simp [mlkemFOScheme]) step A B_cpa ((2 ^ d : ℝ)⁻¹)
    (foQromCpaAdversary_choose d (mlkemFOScheme P K) step A)
    (fun pk m1 cStar =>
      (foQromCpaAdversary_guess_bounds d (mlkemFOScheme P K) step A pk m1 cStar).1)
    (fun pk m1 cStar =>
      (foQromCpaAdversary_guess_bounds d (mlkemFOScheme P K) step A pk m1 cStar).2)
  have hmlwe : ((toExplicitCoinPKE P).cpaAdvantage B_cpa : ℝ) ≤
      ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (mlweKeyReduction P B_cpa false) : ℝ) +
        (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂))
          (mlweReduction P B_cpa false) : ℝ)) +
      ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (mlweKeyReduction P B_cpa true) : ℝ) +
        (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂))
          (mlweReduction P B_cpa true) : ℝ)) := by
    exact_mod_cast cpaAdvantage_le P B_cpa
  have hfind_le : foQromFindProb (mlkemFOScheme P K) step A ≤
      ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (mlweKeyReduction P B_cpa false) : ℝ) +
        (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂))
          (mlweReduction P B_cpa false) : ℝ)) +
      ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (mlweKeyReduction P B_cpa true) : ℝ) +
        (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂))
          (mlweReduction P B_cpa true) : ℝ)) +
      4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.n) + (2 ^ d : ℝ)⁻¹ := by
    rw [card_mlkemMsg] at hcpa_find
    change foQromFindProb (mlkemFOScheme P K) step A ≤
      ((toExplicitCoinPKE P).cpaAdvantage B_cpa : ℝ) +
        4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.n) + (2 ^ d : ℝ)⁻¹ at hcpa_find
    linarith
  refine hfo.trans ?_
  gcongr

/-! ### Concrete Non-Vacuous Parameter Instantiations -/

/-- Small valid ML-KEM parameter set (`n = 4, q = 3329, k = 2, η₁ = 2, η₂ = 2, d_u = 10, d_v = 4`)
for concrete non-vacuity checks. -/
@[expose] def mlkemToyParams : Params where
  n := 4
  q := 3329
  k := 2
  η₁ := 2
  η₂ := 2
  du := 10
  dv := 4

instance : NeZero mlkemToyParams.q := ⟨by decide⟩

instance : NeZero mlkem512.q := ⟨by decide⟩

/-- `mlkemToyParams` satisfies the core-noise correctness arithmetic guards at
`T = 727, B = 831`. -/
theorem mlkemToyParams_correctness_guards :
    727 + scalarCompressionAllowance mlkemToyParams ≤ 831 ∧
      4 * 831 + 2 < mlkemToyParams.q := by
  decide

/-- FIPS 203 `mlkem512` satisfies the core-noise correctness arithmetic guards at
`T = 727, B = 831`. -/
theorem mlkem512_correctness_guards :
    727 + scalarCompressionAllowance mlkem512 ≤ 831 ∧
      4 * 831 + 2 < mlkem512.q := by
  decide

/-- Concrete non-vacuity instantiation of the end-to-end ML-KEM FO-QROM bridge on FIPS 203
`mlkem512` at noise budget `T = 727` (`B = 831`). -/
theorem mlkem512_foQrom_advantage_le
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (d : ℕ)
    (step : FOQromResp (Coins mlkem512) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PublicKey mlkem512) (Fin mlkem512.n → Bool)
      (Ciphertext mlkem512) V W K) :
    let P := mlkem512
    let B_cpa : CpaAdversary P (PublicKey P × (Fin P.n → Bool)) :=
      foQromCpaAdversary d (mlkemFOScheme P K) step A
    (Game.advantage
      (foQromRealGame (mlkemFOScheme P K) step A)
      (foQromIdealGame (mlkemFOScheme P K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.n) +
        8 * (A.queryBound : ℝ) * Real.sqrt (coreNoiseFailureProbability P 727) +
        2 * Real.sqrt ((A.queryBound : ℝ) * (
          ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (mlweKeyReduction P B_cpa false) : ℝ) +
            (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂))
              (mlweReduction P B_cpa false) : ℝ)) +
          ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (mlweKeyReduction P B_cpa true) : ℝ) +
            (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂))
              (mlweReduction P B_cpa true) : ℝ)) +
          4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.n) + (2 ^ d : ℝ)⁻¹)) :=
  mlkem_foQrom_advantage_le mlkem512
    mlkem512_correctness_guards.1 mlkem512_correctness_guards.2 d step A

/-- Concrete small-parameter instantiation of the ML-KEM FO-QROM bridge on `mlkemToyParams`
(`n = 4, q = 3329, k = 2`) at noise budget `T = 727` (`B = 831`). -/
theorem mlkemToyParams_foQrom_advantage_le
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (d : ℕ)
    (step : FOQromResp (Coins mlkemToyParams) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PublicKey mlkemToyParams) (Fin mlkemToyParams.n → Bool)
      (Ciphertext mlkemToyParams) V W K) :
    let P := mlkemToyParams
    let B_cpa : CpaAdversary P (PublicKey P × (Fin P.n → Bool)) :=
      foQromCpaAdversary d (mlkemFOScheme P K) step A
    (Game.advantage
      (foQromRealGame (mlkemFOScheme P K) step A)
      (foQromIdealGame (mlkemFOScheme P K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.n) +
        8 * (A.queryBound : ℝ) * Real.sqrt (coreNoiseFailureProbability P 727) +
        2 * Real.sqrt ((A.queryBound : ℝ) * (
          ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (mlweKeyReduction P B_cpa false) : ℝ) +
            (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂))
              (mlweReduction P B_cpa false) : ℝ)) +
          ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (mlweKeyReduction P B_cpa true) : ℝ) +
            (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂))
              (mlweReduction P B_cpa true) : ℝ)) +
          4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.n) + (2 ^ d : ℝ)⁻¹)) :=
  mlkem_foQrom_advantage_le mlkemToyParams
    mlkemToyParams_correctness_guards.1 mlkemToyParams_correctness_guards.2 d step A

end Cslib.Crypto.MLKEM
