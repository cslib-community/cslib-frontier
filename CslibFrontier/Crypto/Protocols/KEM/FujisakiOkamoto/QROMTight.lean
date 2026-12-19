/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight.Decoupling
public import CslibFrontier.Probability.PMF.Coin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight QROM IND-CCA Security Bound for Implicit-Rejection Fujisaki–Okamoto (`FO-notbot`)

This module proves an end-to-end Quantum Random Oracle Model (QROM) IND-CCA security bound in
canonical `Game.advantage` (`ℝ≥0`) spelling for the implicit-rejection Fujisaki–Okamoto transform
`FO-notbot = U-notbot ∘ T` (`Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme`) over finite
explicit-coin PKE schemes, combining:

1. **Fallback & secret-key decoupling (`QROMTight.Decoupling`)**: Hops 1–3 replace
   implicit-rejection keys `H(dk.fallback, c)` with `Hq(c)` (`2 · q / √|M|` per challenge bit),
   couple accepted ciphertexts identically, and decouple `sk` via `PMF.filter` + `PMF.coin`
   (`4 · q · √δ` per challenge bit for any `δ`-correct PKE).
2. **Tight semi-classical O2H challenge hop (`advantage_foQrom_keyless_real_ideal_le`)**:
   reprogramming `G(m*)` and `H(m*, c*)` simultaneously via `O2HCore.o2h_semiclassical_prob`
   gives `2 · √(q · foQromFindProb)` — avoiding the loose quadratic `q²` loss on the OW-CPA
   extraction probability.
3. **OW-CPA / IND-CPA bridges (`foQromFindProb_le_keylessCpaGame_advantage`,
   `foQromFindProb_le_cpaAdvantage_of_approx`, `foQromCpaAdversary`)**: reducing `foQromFindProb`
   to the underlying PKE's IND-CPA security with fake-message hitting probability `4 · q / |M|`
   via `semiClassicalFindProb_le_four_mul_extractProb` and
   `O2H.expected_extractProb_le_of_marginal`.
4. **Checked tightness / failure witnesses (`advantage_foQromBrokenConst_eq_one`,
   `advantage_foQrom_singletonMsg`)**: concrete `0`-query and `1`-query `FOQromAdversary`
   witnesses showing that omitting key-oracle hiding or collapsing the message space breaks
   indistinguishability maximally.

## Query model and scope

The adversary `A : FOQromAdversary PK M CT V W K` is a query-bounded sequential unitary quantum
algorithm (`Cslib.Crypto.QROM.QuantumOracleAlg`) making at most `q = A.queryBound` coherent
queries in total across the joint oracle `FOQromQuery M CT` comprising:
* `hashG m` (`G : M → R`),
* `hashH m c` (`H : M × CT → K`), and
* `decaps c` (punctured decapsulation returning `none` at `c = c*` and `some (decapsNotBot ...)`
  for `c ≠ c*`).

Thus decapsulation queries are explicitly modeled inside the quantum oracle (full post-challenge
QROM IND-CCA access), while pre-challenge queries prior to receiving `⟨pk, c*, k*⟩` are outside
the single-stage `FOQromAdversary` interface.

## Main results

* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.advantage_foQrom_le_semiclassical`:
  `Adv^{FO-QROM}(A) ≤ 4 · q / √|M| + 8 · q · √δ + 2 · √(q · foQromFindProb S step A)`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromFindProb_le_keylessCpaGame_advantage`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromFindProb_le_cpaAdvantage_of_approx`:
  IND-CPA upper bounds on `foQromFindProb`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.advantage_foQromBrokenConst_eq_one`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.advantage_foQrom_singletonMsg`:
  checked failure witnesses.

## References

* [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], TCC 2017 / ePrint 2017/604 (2 Nov 2021),
  §3.1–§3.2.2.
* [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019 (`ePrint 2018/904`).
-/

public section

namespace Cslib.Crypto.Protocols.FujisakiOkamoto.QROM

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.QROM Cslib.Probability
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Section 1: Hop 4 (Tight Semi-Classical O2H) and Full FO-QROM Theorem -/

section Hop4AndMain

variable {PK SK M R CT K V W : Type} [Fintype M] [Fintype CT] [Fintype V] [Fintype W]

private theorem foQromKeylessGame_eq_resampled [DecidableEq M] [DecidableEq CT]
    [DecidableEq V] [DecidableEq W] [Finite R] [Finite K]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) :
    foQromKeylessGame S step A b =
      (ProbComp.eval S.pke.keyGen).bind fun keys =>
        (ProbComp.eval S.sampleMsg).bind fun mStar =>
          (ProbComp.eval S.pke.sampleCoins).bind fun rStar =>
            S.coinTable.bind fun G => (S.keyTable (M × CT)).bind fun H =>
              (S.keyTable CT).bind fun Hq => (ProbComp.eval S.sampleKey).bind fun kRand =>
                let cStar := S.pke.encDet keys.1 mStar rStar
                let G' := Function.update G mStar rStar
                let H' := if b then H else Function.update H (mStar, cStar) kRand
                let ch : KEM.Challenge PK CT K := ⟨keys.1, cStar, kRand⟩
                quantumRunGame step (A.alg ch) (foKeylessOracle S keys.1 cStar G' H' Hq)
                  (A.acc ch) := by
  unfold foQromKeylessGame
  congr 1; funext ⟨pk, sk⟩; dsimp only
  rw [PMF.bind_comm S.coinTable (S.keyTable (M × CT))]
  conv_lhs =>
    enter [2, H]; rw [PMF.bind_comm S.coinTable (S.keyTable CT)]
    enter [2, Hq]; rw [PMF.bind_comm S.coinTable (ProbComp.eval S.sampleMsg)]
  rw [PMF.bind_comm (S.keyTable (M × CT)) (S.keyTable CT)]
  conv_lhs => enter [2, Hq]; rw [PMF.bind_comm (S.keyTable (M × CT)) (ProbComp.eval S.sampleMsg)]
  rw [PMF.bind_comm (S.keyTable CT) (ProbComp.eval S.sampleMsg)]
  congr 1; funext mStar
  rw [PMF.bind_comm (S.keyTable CT) (S.keyTable (M × CT))]
  conv_lhs =>
    enter [2, H, 2, Hq]
    simp only [encT]
    rw [bind_coinTable_update S mStar (fun G rStar =>
      (ProbComp.eval S.sampleKey).bind fun kRand =>
        let cStar := S.pke.encDet pk mStar rStar
        let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
        quantumRunGame step (A.alg ch) (foKeylessOracle S pk cStar G H Hq) (A.acc ch))]
  conv_lhs => enter [2, H]; rw [PMF.bind_comm (S.keyTable CT) (ProbComp.eval S.pke.sampleCoins)]
  rw [PMF.bind_comm (S.keyTable (M × CT)) (ProbComp.eval S.pke.sampleCoins)]
  congr 1; funext rStar
  conv_lhs => enter [2, H]; rw [PMF.bind_comm (S.keyTable CT) S.coinTable]
  rw [PMF.bind_comm (S.keyTable (M × CT)) S.coinTable]
  congr 1; funext G
  cases b
  · rw [PMF.bind_comm (S.keyTable (M × CT)) (S.keyTable CT)]
    conv_rhs => rw [PMF.bind_comm (S.keyTable (M × CT)) (S.keyTable CT)]
    congr 1; funext Hq
    have hsw := (bind_pi_const_update_swap (ProbComp.eval S.sampleKey)
      (mStar, S.pke.encDet pk mStar rStar) (fun H k =>
        let cStar := S.pke.encDet pk mStar rStar
        let G' := Function.update G mStar rStar
        let ch : KEM.Challenge PK CT K := ⟨pk, cStar, k⟩
        quantumRunGame step (A.alg ch)
          (foKeylessOracle S pk cStar G' (Function.update H (mStar, cStar) k) Hq) (A.acc ch))).symm
    simpa only [Scheme.keyTable, Bool.false_eq_true, ↓reduceIte, Function.update_idem,
      Function.update_eq_self] using hsw
  · rfl

private theorem foKeylessOracle_agree_compl_target [DecidableEq M] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (pk : PK) (mStar : M) (rStar : R)
    (G : M → R) (H : M × CT → K) (Hq : CT → K) (kRand : K) :
    let cStar := S.pke.encDet pk mStar rStar
    ∀ q ∉ foTargetSet (CT := CT) mStar,
      foKeylessOracle S pk cStar (Function.update G mStar rStar)
          (Function.update H (mStar, cStar) kRand) Hq q =
        foKeylessOracle S pk cStar (Function.update G mStar rStar) H Hq q ∧
      foKeylessOracle S pk cStar (Function.update G mStar rStar) H Hq q =
        foKeylessOracle S pk cStar G H Hq q := by
  intro cStar q hq
  cases q with
  | hashG m =>
    have hm : m ≠ mStar := fun h => hq (by simp [h])
    simp [foKeylessOracle, hm]
  | hashH m c =>
    have hm : m ≠ mStar := fun h => hq (by simp [h])
    have hpair : (m, c) ≠ (mStar, cStar) := fun h => hm (congrArg Prod.fst h)
    simp [foKeylessOracle, hm, hpair]
  | decaps c => simp [foKeylessOracle]

private theorem advantage_foQrom_keyless_pointwise [DecidableEq M] [DecidableEq CT]
    [DecidableEq V] [DecidableEq W]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K)
    (pk : PK) (mStar : M) (rStar : R) (G : M → R) (H : M × CT → K) (Hq : CT → K) (kRand : K) :
    let cStar := S.pke.encDet pk mStar rStar
    let G' := Function.update G mStar rStar
    let ch : KEM.Challenge PK CT K := ⟨pk, cStar, kRand⟩
    (Game.advantage
      (quantumRunGame step (A.alg ch)
        (foKeylessOracle S pk cStar G' (Function.update H (mStar, cStar) kRand) Hq) (A.acc ch))
      (quantumRunGame step (A.alg ch)
        (foKeylessOracle S pk cStar G' H Hq) (A.acc ch)) : ℝ) ≤
      2 * Real.sqrt ((A.queryBound : ℝ) *
        semiClassicalFindProb step (A.alg ch)
          (foKeylessOracle S pk cStar G H Hq) (foTargetSet mStar)) := by
  intro cStar G' ch
  have hsc := o2h_semiclassical_prob step (A.alg ch) (A.norm_init ch)
    (G := foKeylessOracle S pk cStar G' (Function.update H (mStar, cStar) kRand) Hq)
    (H := foKeylessOracle S pk cStar G' H Hq) (S := foTargetSet mStar)
    (fun q hq => (foKeylessOracle_agree_compl_target S pk mStar rStar G H Hq kRand q hq).1)
    (A.acc ch)
  have hfind_eq := semiClassicalFindProb_eq_of_agree_compl step (A.alg ch)
    (G := foKeylessOracle S pk cStar G' H Hq) (H := foKeylessOracle S pk cStar G H Hq)
    (S := foTargetSet mStar)
    (fun q hq => (foKeylessOracle_agree_compl_target S pk mStar rStar G H Hq kRand q hq).2)
  rw [Game.coe_advantage, coe_succProbability_quantumRunGame step (A.alg ch) (A.norm_init ch),
    coe_succProbability_quantumRunGame step (A.alg ch) (A.norm_init ch)]
  calc _ ≤ 2 * Real.sqrt (((A.alg ch).queries : ℝ) *
            semiClassicalFindProb step (A.alg ch)
              (foKeylessOracle S pk cStar G' H Hq) (foTargetSet mStar)) := hsc
    _ = 2 * Real.sqrt (((A.alg ch).queries : ℝ) *
            semiClassicalFindProb step (A.alg ch)
              (foKeylessOracle S pk cStar G H Hq) (foTargetSet mStar)) := by rw [hfind_eq]
    _ ≤ 2 * Real.sqrt ((A.queryBound : ℝ) *
            semiClassicalFindProb step (A.alg ch)
              (foKeylessOracle S pk cStar G H Hq) (foTargetSet mStar)) := by
          gcongr
          · exact semiClassicalFindProb_nonneg ..
          · exact Nat.cast_le.mpr (A.queries_le ch)

/-- **Hop 4 (`foQromKeylessGame false` ↔ `foQromKeylessGame true`)**: tight semi-classical O2H
reprogramming of `(G(m*), H(m*, c*))` yields `≤ 2 · √(q · foQromFindProb)`. -/
theorem advantage_foQrom_keyless_real_ideal_le [DecidableEq M] [DecidableEq CT]
    [DecidableEq V] [DecidableEq W] [Fintype PK] [Fintype SK] [Fintype R] [Fintype K]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) :
    (Game.advantage (foQromKeylessGame S step A false) (foQromKeylessGame S step A true) : ℝ) ≤
      2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb S step A) := by
  rw [foQromKeylessGame_eq_resampled S step A false, foQromKeylessGame_eq_resampled S step A true]
  have h0_at := foQromKeylessFindProbAt_nonneg S step A
  have h1_at := foQromKeylessFindProbAt_le_one S step A
  refine advantage_bind_le_two_sqrt _ _ _ _ A.queryBound
    (fun _ => sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
      sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (h0_at ..))
    (fun _ => sum_pmf_mul_le_const _ fun _ => sum_pmf_mul_le_const _ fun _ => h1_at ..)
    fun keys => advantage_bind_le_two_sqrt _ _ _ _ A.queryBound
      (fun _ => sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (h0_at ..))
      (fun _ => sum_pmf_mul_le_const _ fun _ => h1_at ..)
      fun mStar => advantage_bind_le_two_sqrt _ _ _ _ A.queryBound
        (fun _ => h0_at ..) (fun _ => h1_at ..) fun rStar =>
          advantage_bind_le_two_sqrt _ _ _ _ A.queryBound
            (fun _ => sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
              sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
                sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
                  (semiClassicalFindProb_nonneg ..))
            (fun _ => sum_pmf_mul_le_const _ fun _ => sum_pmf_mul_le_const _ fun _ =>
              sum_pmf_mul_le_const _ fun _ => semiClassicalFindProb_le_one _ _ (A.norm_init _) _ _)
            fun G => advantage_bind_le_two_sqrt _ _ _ _ A.queryBound
              (fun _ => sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
                sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
                  (semiClassicalFindProb_nonneg ..))
              (fun _ => sum_pmf_mul_le_const _ fun _ => sum_pmf_mul_le_const _ fun _ =>
                semiClassicalFindProb_le_one _ _ (A.norm_init _) _ _)
              fun H => advantage_bind_le_two_sqrt _ _ _ _ A.queryBound
                (fun _ => sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
                  (semiClassicalFindProb_nonneg ..))
                (fun _ => sum_pmf_mul_le_const _ fun _ =>
                  semiClassicalFindProb_le_one _ _ (A.norm_init _) _ _)
                fun Hq => advantage_bind_le_two_sqrt _ _ _ _ A.queryBound
                  (fun _ => semiClassicalFindProb_nonneg ..)
                  (fun _ => semiClassicalFindProb_le_one _ _ (A.norm_init _) _ _)
                  fun kRand => by
                    simpa only [Bool.false_eq_true, ↓reduceIte] using
                      advantage_foQrom_keyless_pointwise S step A keys.1 mStar rStar G H Hq kRand

/-- **Tight QROM IND-CCA Security Bound for `FO-notbot`**:
for any `δ`-correct finite `ExplicitCoinPKE` with uniform message space `M`, any `q`-query
quantum IND-CCA adversary `A` with coherent `(G, H, Decaps_≠c*)` oracle access satisfies
`Adv^{FO-QROM}(A) ≤ 4 · q / √|M| + 8 · q · √δ + 2 · √(q · foQromFindProb S step A)`. -/
theorem advantage_foQrom_le_semiclassical [DecidableEq M] [DecidableEq CT]
    [DecidableEq V] [DecidableEq W] [Fintype PK] [Fintype SK] [Fintype R] [Fintype K] [Nonempty M]
    (S : Scheme PK SK M R CT K)
    (hmsg : ProbComp.eval S.sampleMsg = Cslib.Probability.PMF.uniformOfFintype M)
    {δ : ℝ} (hδ : S.pke.DeltaCorrect δ)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) :
    (Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (Fintype.card M) +
        8 * (A.queryBound : ℝ) * Real.sqrt δ +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb S step A) := by
  have hbit (b : Bool) :
      (Game.advantage (foQromGame S step A b) (foQromKeylessGame S step A b) : ℝ) ≤
        2 * (A.queryBound : ℝ) / Real.sqrt (Fintype.card M) +
          4 * (A.queryBound : ℝ) * Real.sqrt δ := by
    have ht : Game.advantage (foQromGame S step A b) (foQromKeylessGame S step A b) ≤
        Game.advantage (foQromGame S step A b) (foQromFbGame S step A b) +
          Game.advantage (foQromFbGame S step A b) (foQromKeylessGame S step A b) :=
      Game.advantage_triangle ..
    have htr : (Game.advantage (foQromGame S step A b) (foQromKeylessGame S step A b) : ℝ) ≤
        (Game.advantage (foQromGame S step A b) (foQromFbGame S step A b) : ℝ) +
          (Game.advantage (foQromCoupledGame S step A b)
            (foQromKeylessGame S step A b) : ℝ) := by
      rw [← foQromFbGame_eq_coupled S step A b]; exact_mod_cast ht
    linarith [advantage_foQrom_real_fb_le S hmsg step A b,
      advantage_foQrom_coupled_keyless_le S hδ step A b]
  have hchain : Game.advantage (foQromGame S step A false) (foQromGame S step A true) ≤
      Game.advantage (foQromGame S step A false) (foQromKeylessGame S step A false) +
        (Game.advantage (foQromKeylessGame S step A false) (foQromKeylessGame S step A true) +
          Game.advantage (foQromKeylessGame S step A true) (foQromGame S step A true)) :=
    (Game.advantage_triangle ..).trans (add_le_add_right (Game.advantage_triangle ..) _)
  have hchainr : (Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤
      (Game.advantage (foQromGame S step A false) (foQromKeylessGame S step A false) : ℝ) +
        (Game.advantage (foQromKeylessGame S step A false) (foQromKeylessGame S step A true) : ℝ) +
        (Game.advantage (foQromGame S step A true) (foQromKeylessGame S step A true) : ℝ) := by
    have h1 : (Game.advantage (foQromGame S step A false) (foQromGame S step A true) : ℝ) ≤
        (Game.advantage (foQromGame S step A false) (foQromKeylessGame S step A false) : ℝ) +
          ((Game.advantage (foQromKeylessGame S step A false)
              (foQromKeylessGame S step A true) : ℝ) +
            (Game.advantage (foQromKeylessGame S step A true) (foQromGame S step A true) : ℝ)) := by
      exact_mod_cast hchain
    rw [Game.advantage_comm (foQromKeylessGame S step A true)] at h1
    simpa only [foQromRealGame, foQromIdealGame, add_assoc] using h1
  have hdiv : 2 * (A.queryBound : ℝ) / Real.sqrt (Fintype.card M) +
      2 * (A.queryBound : ℝ) / Real.sqrt (Fintype.card M) =
      4 * (A.queryBound : ℝ) / Real.sqrt (Fintype.card M) := by ring
  linarith [hbit false, hbit true, advantage_foQrom_keyless_real_ideal_le S step A]

end Hop4AndMain

/-! ### Section 2: Bridging `foQromFindProb` to Underlying PKE IND-CPA Security -/

section CPABridge

variable {PK SK M R CT K V W : Type} [Fintype M] [Fintype CT] [Fintype V] [Fintype W]

private theorem sum_uniform_semiClassicalFindProb_le [DecidableEq M] [DecidableEq CT] [Nonempty M]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (pk : PK) (cStar : CT)
    (G : M → R) (H : M × CT → K) (Hq : CT → K) (kRand : K) :
    ∑ m : M, ((Cslib.Probability.PMF.uniformOfFintype M) m).toReal *
        semiClassicalFindProb step (A.alg ⟨pk, cStar, kRand⟩)
          (foKeylessOracle S pk cStar G H Hq) (foTargetSet m) ≤
      4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) := by
  let ν := Cslib.Probability.PMF.uniformOfFintype M
  let ch : KEM.Challenge PK CT K := ⟨pk, cStar, kRand⟩
  have hmarg (q : FOQromQuery M CT) :
      (∑ m : M, if q ∈ foTargetSet (CT := CT) m then (ν m).toReal else 0) ≤
        (Fintype.card M : ℝ)⁻¹ := by
    cases q with
    | decaps c => simp
    | hashG m₀ =>
      rw [sum_eq_single m₀ (fun m _ hne => by simp [hne.symm]) (fun h => absurd (mem_univ _) h)]
      simp [ν, Cslib.Probability.PMF.uniformOfFintype_apply]
    | hashH m₀ c =>
      rw [sum_eq_single m₀ (fun m _ hne => by simp [hne.symm]) (fun h => absurd (mem_univ _) h)]
      simp [ν, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hex := expected_extractProb_le_of_marginal step (A.alg ch) (A.norm_init ch)
    (foKeylessOracle S pk cStar G H Hq) ν foTargetSet hmarg
  have hex0 : 0 ≤ ∑ m : M, (ν m).toReal *
      extractProb step (A.alg ch) (foKeylessOracle S pk cStar G H Hq) (foTargetSet m) :=
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (extractProb_nonneg ..)
  have hq : ((A.alg ch).queries : ℝ) ≤ (A.queryBound : ℝ) := Nat.cast_le.mpr (A.queries_le ch)
  calc _ ≤ ∑ m : M, (ν m).toReal * (4 * ((A.alg ch).queries : ℝ) *
            extractProb step (A.alg ch) (foKeylessOracle S pk cStar G H Hq) (foTargetSet m)) :=
          sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
            (semiClassicalFindProb_le_four_mul_extractProb ..) ENNReal.toReal_nonneg
    _ = 4 * ((A.alg ch).queries : ℝ) * ∑ m : M, (ν m).toReal *
          extractProb step (A.alg ch) (foKeylessOracle S pk cStar G H Hq) (foTargetSet m) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ 4 * (A.queryBound : ℝ) * (Fintype.card M : ℝ)⁻¹ :=
          (mul_le_mul_of_nonneg_right (by linarith) hex0).trans
            (mul_le_mul_of_nonneg_left hex (by positivity))
    _ = 4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) := by rw [div_eq_mul_inv]

/-- Pointwise average of `foQromKeylessFindProbAt` over an independent uniform target message
`mTarget ← uniformOfFintype M` is at most `4 · q / |M|`. -/
theorem sum_uniform_foQromKeylessFindProbAt_le [DecidableEq M] [DecidableEq CT]
    [Fintype R] [Fintype K] [Nonempty M]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (pk : PK) (cStar : CT) :
    ∑ mTarget : M, ((Cslib.Probability.PMF.uniformOfFintype M) mTarget).toReal *
        foQromKeylessFindProbAt S step A pk mTarget cStar ≤
      4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) := by
  let ν := Cslib.Probability.PMF.uniformOfFintype M
  have hswap :
      (∑ m : M, (ν m).toReal * foQromKeylessFindProbAt S step A pk m cStar) =
        ∑ G : M → R, (S.coinTable G).toReal *
          ∑ H : M × CT → K, (S.keyTable (M × CT) H).toReal *
            ∑ Hq : CT → K, (S.keyTable CT Hq).toReal *
              ∑ kRand : K, (ProbComp.eval S.sampleKey kRand).toReal *
                ∑ m : M, (ν m).toReal *
                  semiClassicalFindProb step (A.alg ⟨pk, cStar, kRand⟩)
                    (foKeylessOracle S pk cStar G H Hq) (foTargetSet m) := by
    unfold foQromKeylessFindProbAt
    simp_rw [mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun G _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun H _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun Hq _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun kRand _ => ?_
    refine sum_congr rfl fun m _ => by ring
  rw [hswap]
  exact sum_pmf_mul_le_const S.coinTable fun G =>
    sum_pmf_mul_le_const (S.keyTable (M × CT)) fun H =>
      sum_pmf_mul_le_const (S.keyTable CT) fun Hq =>
        sum_pmf_mul_le_const (ProbComp.eval S.sampleKey) fun kRand =>
          sum_uniform_semiClassicalFindProb_le S step A pk cStar G H Hq kRand

/-- Exact `PMF Bool` IND-CPA distinguishing game whose `true` branch has success probability
`foQromFindProb S step A` and whose `false` branch encrypts an independent random message `m₀`. -/
@[expose] noncomputable def foQromKeylessCpaGame [DecidableEq M] [DecidableEq CT]
    [Fintype R] [Fintype K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) : Game :=
  (ProbComp.eval S.pke.keyGen).bind fun keys =>
    (ProbComp.eval S.sampleMsg).bind fun m0 =>
      (ProbComp.eval S.sampleMsg).bind fun m1 =>
        (ProbComp.eval (S.pke.encrypt keys.1 (if b then m1 else m0))).bind fun cStar =>
          Cslib.Probability.PMF.coin
            ⟨foQromKeylessFindProbAt S step A keys.1 m1 cStar,
             foQromKeylessFindProbAt_nonneg .., foQromKeylessFindProbAt_le_one ..⟩

/-- Exact IND-CPA bridge for `foQromKeylessCpaGame` (zero discretization loss):
`foQromFindProb S step A` is bounded by `Adv(foQromKeylessCpaGame true, false) + 4q / |M|`. -/
theorem foQromFindProb_le_keylessCpaGame_advantage [DecidableEq M] [DecidableEq CT]
    [Fintype PK] [Fintype SK] [Fintype R] [Fintype K] [Nonempty M]
    (S : Scheme PK SK M R CT K)
    (hmsg : ProbComp.eval S.sampleMsg = Cslib.Probability.PMF.uniformOfFintype M)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) :
    foQromFindProb S step A ≤
      (Game.advantage (foQromKeylessCpaGame S step A true)
        (foQromKeylessCpaGame S step A false) : ℝ) +
      4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) := by
  have htrue : (Game.succProbability (foQromKeylessCpaGame S step A true) : ℝ) =
      foQromFindProb S step A := by
    simp only [foQromKeylessCpaGame, ExplicitCoinPKE.encrypt, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, ↓reduceIte, Game.coe_succProbability,
      Cslib.Probability.PMF.bind_apply_toReal, Cslib.Probability.PMF.coin_apply_toReal]
    unfold foQromFindProb
    refine sum_congr rfl fun keys _ => congrArg _ ?_
    rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have hfalse : (Game.succProbability (foQromKeylessCpaGame S step A false) : ℝ) ≤
      4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) := by
    simp only [foQromKeylessCpaGame, ExplicitCoinPKE.encrypt, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, Bool.false_eq_true, ↓reduceIte,
      Game.coe_succProbability, Cslib.Probability.PMF.bind_apply_toReal,
      Cslib.Probability.PMF.coin_apply_toReal]
    refine sum_pmf_mul_le_const _ fun keys => sum_pmf_mul_le_const _ fun m0 => ?_
    rw [hmsg]
    calc _ = ∑ rStar : R, (ProbComp.eval S.pke.sampleCoins rStar).toReal *
              ∑ m1 : M, (Cslib.Probability.PMF.uniformOfFintype M m1).toReal *
                foQromKeylessFindProbAt S step A keys.1 m1 (S.pke.encDet keys.1 m0 rStar) := by
            simp_rw [mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun rStar _ => sum_congr rfl fun _ _ => by ring
      _ ≤ 4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) :=
            sum_pmf_mul_le_const _ fun rStar =>
              sum_uniform_foQromKeylessFindProbAt_le S step A keys.1 _
  have hadv : (Game.succProbability (foQromKeylessCpaGame S step A true) : ℝ) -
      (Game.succProbability (foQromKeylessCpaGame S step A false) : ℝ) ≤
      (Game.advantage (foQromKeylessCpaGame S step A true)
        (foQromKeylessCpaGame S step A false) : ℝ) := by
    rw [Game.coe_advantage]; exact le_abs_self _
  linarith

/-- Generic `TwoStage` IND-CPA bridge: any `TwoStage` adversary `B` whose stage 1 draws
`(m₀, m₁) ← S.sampleMsg` and remembers `(pk, m₁)`, and whose stage 2 accepts with probability
in `[foQromKeylessFindProbAt - ε, foQromKeylessFindProbAt]`, upper-bounds `foQromFindProb S step A`
by `S.pke.cpaAdvantage B + 4 · q / |M| + ε`. -/
theorem foQromFindProb_le_cpaAdvantage_of_approx [DecidableEq M] [DecidableEq CT]
    [Fintype PK] [Fintype SK] [Fintype R] [Fintype K] [Nonempty M]
    (S : Scheme PK SK M R CT K)
    (hmsg : ProbComp.eval S.sampleMsg = Cslib.Probability.PMF.uniformOfFintype M)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K)
    (B : TwoStage PK (MessagePair M) CT Bool (PK × M)) (ε : ℝ)
    (hchoose : ∀ pk, B.choose pk = do
      let m0 ← S.sampleMsg; let m1 ← S.sampleMsg; return (⟨m0, m1⟩, (pk, m1)))
    (hlo : ∀ pk m1 cStar,
      foQromKeylessFindProbAt S step A pk m1 cStar - ε ≤
        ((ProbComp.eval (B.guess (pk, m1) cStar)) true).toReal)
    (hhi : ∀ pk m1 cStar,
      ((ProbComp.eval (B.guess (pk, m1) cStar)) true).toReal ≤
        foQromKeylessFindProbAt S step A pk m1 cStar) :
    foQromFindProb S step A ≤
      (S.pke.cpaAdvantage B : ℝ) + 4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) + ε := by
  have heval (b : Bool) :
      ((ProbComp.eval (S.pke.toPKE.cpaExperiment (fun _ _ _ => true) B b)) true).toReal =
        ∑ keys : PK × SK, (ProbComp.eval S.pke.keyGen keys).toReal *
          ∑ m0 : M, (ProbComp.eval S.sampleMsg m0).toReal *
            ∑ m1 : M, (ProbComp.eval S.sampleMsg m1).toReal *
              ∑ rStar : R, (ProbComp.eval S.pke.sampleCoins rStar).toReal *
                ((ProbComp.eval (B.guess (keys.1, m1)
                  (S.pke.encDet keys.1 (if b then m1 else m0) rStar))) true).toReal := by
    simp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
      hchoose, MessagePair.select, cond_eq_ite, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, ↓reduceIte]
    simp only [Cslib.Probability.PMF.bind_apply_toReal]
  have hstep {α : Type} [Fintype α] (μ : PMF α) (f g : α → ℝ) (h : ∀ a, f a ≤ g a) :
      ∑ a, (μ a).toReal * f a ≤ ∑ a, (μ a).toReal * g a :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
  have htrue : foQromFindProb S step A - ε ≤
      ((ProbComp.eval (S.pke.toPKE.cpaExperiment (fun _ _ _ => true) B true)) true).toReal := by
    rw [heval true]
    calc foQromFindProb S step A - ε
        = ∑ keys : PK × SK, (ProbComp.eval S.pke.keyGen keys).toReal *
            ∑ _m0 : M, (ProbComp.eval S.sampleMsg _m0).toReal *
              ∑ m1 : M, (ProbComp.eval S.sampleMsg m1).toReal *
                ∑ rStar : R, (ProbComp.eval S.pke.sampleCoins rStar).toReal *
                  (foQromKeylessFindProbAt S step A keys.1 m1
                    (S.pke.encDet keys.1 m1 rStar) - ε) := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
          rfl
      _ ≤ _ := hstep _ _ _ fun keys => hstep _ _ _ fun _ => hstep _ _ _ fun m1 =>
          hstep _ _ _ fun rStar => by
            simpa only [↓reduceIte] using hlo keys.1 m1 (S.pke.encDet keys.1 m1 rStar)
  have hfalse :
      ((ProbComp.eval (S.pke.toPKE.cpaExperiment (fun _ _ _ => true) B false)) true).toReal ≤
        4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) := by
    rw [heval false]
    refine sum_pmf_mul_le_const _ fun keys => sum_pmf_mul_le_const _ fun m0 => ?_
    rw [hmsg]
    calc _ ≤ ∑ m1 : M, (Cslib.Probability.PMF.uniformOfFintype M m1).toReal *
              ∑ rStar : R, (ProbComp.eval S.pke.sampleCoins rStar).toReal *
                foQromKeylessFindProbAt S step A keys.1 m1 (S.pke.encDet keys.1 m0 rStar) :=
          hstep _ _ _ fun m1 => hstep _ _ _ fun rStar => by
            simpa only [Bool.false_eq_true, ↓reduceIte] using
              hhi keys.1 m1 (S.pke.encDet keys.1 m0 rStar)
      _ = ∑ rStar : R, (ProbComp.eval S.pke.sampleCoins rStar).toReal *
            ∑ m1 : M, (Cslib.Probability.PMF.uniformOfFintype M m1).toReal *
              foQromKeylessFindProbAt S step A keys.1 m1 (S.pke.encDet keys.1 m0 rStar) := by
          simp_rw [mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ 4 * (A.queryBound : ℝ) / (Fintype.card M : ℝ) :=
          sum_pmf_mul_le_const _ fun rStar =>
            sum_uniform_foQromKeylessFindProbAt_le S step A keys.1 _
  have hadv :
      ((ProbComp.eval (S.pke.toPKE.cpaExperiment (fun _ _ _ => true) B true)) true).toReal -
        ((ProbComp.eval (S.pke.toPKE.cpaExperiment (fun _ _ _ => true) B false)) true).toReal ≤
        (S.pke.cpaAdvantage B : ℝ) := by
    rw [ExplicitCoinPKE.cpaAdvantage, Experiment.advantage, Game.advantage_comm,
      Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
    exact le_abs_self _
  linarith

/-- Dyadic Bernoulli sampler in `ProbComp Bool` with precision `2⁻ᵈ`: outputs `true` with
probability `⌊p · 2ᵈ⌋ / 2ᵈ ∈ [p - 2⁻ᵈ, p]` for any `p ∈ [0, 1]`. -/
@[expose] noncomputable def dyadicBernoulli (d : ℕ) (p : ℝ) : ProbComp Bool := do
  let u ← ProbComp.uniform (Fin (2 ^ d))
  return decide (u.val < Nat.floor (p * (2 ^ d : ℝ)))

/-- Real-valued acceptance probability bounds for `dyadicBernoulli d p` when `p ∈ [0, 1]`. -/
theorem dyadicBernoulli_bounds (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p - (2 ^ d : ℝ)⁻¹ ≤ ((ProbComp.eval (dyadicBernoulli d p)) true).toReal ∧
      ((ProbComp.eval (dyadicBernoulli d p)) true).toReal ≤ p := by
  have hNpos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  set k := Nat.floor (p * (2 ^ d : ℝ)) with hk_def
  have hk_le : k ≤ 2 ^ d :=
    Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right hp1 hNpos.le)
  have hcard : (univ.filter fun u : Fin (2 ^ d) => u.val < k).card = k := by
    have hbij : (univ.filter fun u : Fin (2 ^ d) => u.val < k).card = (Finset.range k).card :=
      Finset.card_bij (fun u _ => u.val)
        (fun u hu => Finset.mem_range.mpr (by simpa using hu))
        (fun _ _ _ _ h => Fin.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_range.mp hi).trans_le hk_le⟩,
          by simp [Finset.mem_range.mp hi], rfl⟩)
    simpa using hbij
  have heval : ((ProbComp.eval (dyadicBernoulli d p)) true).toReal = (k : ℝ) / (2 ^ d : ℝ) := by
    simp only [dyadicBernoulli, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_apply, PMF.pure_apply, tsum_fintype, ← hk_def]
    rw [ENNReal.toReal_sum (fun _ _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by split_ifs <;> simp))]
    have hterm (u : Fin (2 ^ d)) :
        ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ d)) u) *
          @ite ℝ≥0∞ (true = decide (u.val < k)) (Classical.propDecidable _) 1 0).toReal =
        if u.val < k then (2 ^ d : ℝ)⁻¹ else 0 := by
      by_cases hu : u.val < k <;> simp [hu, Cslib.Probability.PMF.uniformOfFintype_apply]
    calc _ = ∑ u : Fin (2 ^ d), if u.val < k then (2 ^ d : ℝ)⁻¹ else 0 :=
            Finset.sum_congr rfl fun u _ => hterm u
      _ = ∑ u ∈ univ.filter (fun u : Fin (2 ^ d) => u.val < k), ((2 ^ d : ℝ)⁻¹) := by
            rw [Finset.sum_filter]
      _ = (k : ℝ) / (2 ^ d : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv]
  rw [heval]
  have hfl1 : (k : ℝ) ≤ p * (2 ^ d : ℝ) := Nat.floor_le (mul_nonneg hp0 hNpos.le)
  have hfl2 : p * (2 ^ d : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · rw [sub_le_iff_le_add, div_eq_mul_inv, show (k : ℝ) * (2 ^ d : ℝ)⁻¹ + (2 ^ d : ℝ)⁻¹ =
      ((k : ℝ) + 1) / (2 ^ d : ℝ) by ring, le_div_iff₀ hNpos]
    linarith
  · rw [div_le_iff₀ hNpos]; exact hfl1

/-- Concrete dyadic-precision `TwoStage` IND-CPA adversary built from `FOQromAdversary A`:
samples `(m₀, m₁) ← S.sampleMsg` and simulates `foQromKeylessFindProbAt` to precision `2⁻ᵈ`. -/
@[expose] noncomputable def foQromCpaAdversary [DecidableEq M] [DecidableEq CT]
    [Fintype R] [Fintype K] (d : ℕ) (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) : TwoStage PK (MessagePair M) CT Bool (PK × M) where
  choose pk := do
    let m0 ← S.sampleMsg
    let m1 ← S.sampleMsg
    return (⟨m0, m1⟩, (pk, m1))
  guess st cStar := dyadicBernoulli d (foQromKeylessFindProbAt S step A st.1 st.2 cStar)

/-- `foQromCpaAdversary d` satisfies the stage-1 equation required by
`foQromFindProb_le_cpaAdvantage_of_approx`. -/
theorem foQromCpaAdversary_choose [DecidableEq M] [DecidableEq CT] [Fintype R] [Fintype K]
    (d : ℕ) (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (pk : PK) :
    (foQromCpaAdversary d S step A).choose pk = do
      let m0 ← S.sampleMsg; let m1 ← S.sampleMsg; return (⟨m0, m1⟩, (pk, m1)) :=
  rfl

/-- `foQromCpaAdversary d` approximates `foQromKeylessFindProbAt` within `[(·) - 2⁻ᵈ, (·)]`. -/
theorem foQromCpaAdversary_guess_bounds [DecidableEq M] [DecidableEq CT] [Fintype R] [Fintype K]
    (d : ℕ) (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (pk : PK) (m1 : M) (cStar : CT) :
    foQromKeylessFindProbAt S step A pk m1 cStar - (2 ^ d : ℝ)⁻¹ ≤
      ((ProbComp.eval ((foQromCpaAdversary d S step A).guess (pk, m1) cStar)) true).toReal ∧
    ((ProbComp.eval ((foQromCpaAdversary d S step A).guess (pk, m1) cStar)) true).toReal ≤
      foQromKeylessFindProbAt S step A pk m1 cStar :=
  dyadicBernoulli_bounds d (foQromKeylessFindProbAt_nonneg ..) (foQromKeylessFindProbAt_le_one ..)

end CPABridge

/-! ### Section 3: Checked Tightness & Failure Witnesses -/

section FailureWitnesses

variable {PK SK M R CT K V W : Type} [Fintype M] [Fintype CT] [Fintype V] [Fintype W]

/-- Broken constant-key FO experiment where the real world outputs a deterministic public key
`kConst` (ignoring `H`) while the ideal world outputs a distinct key `kIdeal ≠ kConst`. -/
@[expose] noncomputable def foQromBrokenConstGame [DecidableEq M] [DecidableEq CT] [DecidableEq V]
    [DecidableEq W] [Finite R] [Finite K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (kConst kIdeal : K) (b : Bool) : Game :=
  (ProbComp.eval S.keyGenNotBot).bind fun ⟨pk, dk⟩ =>
    S.coinTable.bind fun G => (S.keyTable (M × CT)).bind fun H =>
      (ProbComp.eval S.sampleMsg).bind fun mStar =>
        let cStar := encT S.pke G pk mStar
        let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kIdeal else kConst⟩
        quantumRunGame step (A.alg ch) (foRealOracle S dk cStar G H) (A.acc ch)

/-- A `0`-query quantum adversary that accepts if and only if the challenge key equals `kConst`. -/
@[expose] noncomputable def zeroQueryKeyCheckAdversary [DecidableEq M] [DecidableEq CT]
    [DecidableEq V] [DecidableEq W] [DecidableEq K]
    (q₀ : FOQromQuery M CT) (v₀ : V) (w₀ : W) (kConst : K) :
    FOQromAdversary PK M CT V W K where
  alg _ :=
    { queries := 0
      init := ket (q₀, v₀, w₀)
      unitary := fun _ => LinearIsometry.id }
  acc ch := if ch.key = kConst then univ else ∅
  queryBound := 0
  queries_le _ := le_rfl
  norm_init _ := norm_ket _

/-- **Checked Failure Witness 1**: if the KEM challenge key is deterministic (`kConst`) instead of
hiding via `H(m*, c*)` against an ideal key `kIdeal ≠ kConst`, a `0`-query quantum adversary
achieves `Game.advantage = 1`. -/
theorem advantage_foQromBrokenConst_eq_one [DecidableEq M] [DecidableEq CT] [DecidableEq V]
    [DecidableEq W] [DecidableEq K] [Finite PK] [Finite SK] [Finite R] [Finite K]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (q₀ : FOQromQuery M CT) (v₀ : V) (w₀ : W) {kConst kIdeal : K} (hne : kConst ≠ kIdeal) :
    Game.advantage
      (foQromBrokenConstGame S step
        (zeroQueryKeyCheckAdversary q₀ v₀ w₀ kConst) kConst kIdeal false)
      (foQromBrokenConstGame S step
        (zeroQueryKeyCheckAdversary q₀ v₀ w₀ kConst) kConst kIdeal true) =
      1 := by
  have : Fintype PK := Fintype.ofFinite PK
  have : Fintype SK := Fintype.ofFinite SK
  have : Fintype R := Fintype.ofFinite R
  have : Fintype K := Fintype.ofFinite K
  let A := zeroQueryKeyCheckAdversary (PK := PK) (CT := CT) q₀ v₀ w₀ kConst
  have h1 (pk : PK) (dk : ImplicitSK PK SK M) (cStar : CT) (G : M → R) (H : M × CT → K) :
      (quantumRunGame step (A.alg ⟨pk, cStar, kConst⟩) (foRealOracle S dk cStar G H)
        (A.acc ⟨pk, cStar, kConst⟩) true).toReal = 1 := by
    rw [← Game.coe_succProbability, coe_succProbability_quantumRunGame step _ (A.norm_init _)]
    have hacc : A.acc ⟨pk, cStar, kConst⟩ = univ := by simp [A, zeroQueryKeyCheckAdversary]
    rw [hacc, measureProb_univ, (A.alg _).norm_run, A.norm_init, one_pow]
  have h0 (pk : PK) (dk : ImplicitSK PK SK M) (cStar : CT) (G : M → R) (H : M × CT → K) :
      (quantumRunGame step (A.alg ⟨pk, cStar, kIdeal⟩) (foRealOracle S dk cStar G H)
        (A.acc ⟨pk, cStar, kIdeal⟩) true).toReal = 0 := by
    rw [← Game.coe_succProbability, coe_succProbability_quantumRunGame step _ (A.norm_init _)]
    have hacc : A.acc ⟨pk, cStar, kIdeal⟩ = ∅ := by simp [A, zeroQueryKeyCheckAdversary, hne.symm]
    rw [hacc]; simp [measureProb]
  have hfalse :
      (Game.succProbability (foQromBrokenConstGame S step A kConst kIdeal false) : ℝ) = 1 := by
    unfold foQromBrokenConstGame Scheme.keyGenNotBot
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, Game.coe_succProbability,
      Cslib.Probability.PMF.bind_apply_toReal]
    simp [h1, Cslib.Probability.PMF.sum_toReal]
  have htrue :
      (Game.succProbability (foQromBrokenConstGame S step A kConst kIdeal true) : ℝ) = 0 := by
    unfold foQromBrokenConstGame Scheme.keyGenNotBot
    simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      Game.coe_succProbability, Cslib.Probability.PMF.bind_apply_toReal]
    simp [h0]
  ext
  rw [Game.coe_advantage, hfalse, htrue]
  norm_num

/-- **Checked Failure Witness 2 (singleton message space `M = Unit`)**: with a `1`-query quantum
adversary querying `H((), c*)` via `addStep` on `V = FOQromResp R K`, the real `FO-notbot` game
accepts with probability `1` while the ideal game accepts with probability `|K|⁻¹`, giving
`Game.advantage = 1 - |K|⁻¹` (matching the `O(1 / √|M|)` barrier). -/
theorem advantage_foQrom_singletonMsg [DecidableEq CT] [Finite PK] [Finite SK] [Fintype R]
    [Fintype K] [DecidableEq R] [DecidableEq K] [AddGroup (FOQromResp R K)] [Nonempty K]
    (S : Scheme PK SK Unit R CT K)
    (hkey : ProbComp.eval S.sampleKey = Cslib.Probability.PMF.uniformOfFintype K) :
    let A : FOQromAdversary PK Unit CT (FOQromResp R K) Unit K :=
      { alg := fun ch =>
          { queries := 1
            init := ket (FOQromQuery.hashH () ch.ct, (0 : FOQromResp R K), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun ch => {(FOQromQuery.hashH () ch.ct, FOQromResp.respH ch.key, ())}
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    (Game.advantage (foQromRealGame S addStep A) (foQromIdealGame S addStep A) : ℝ) =
      1 - (Fintype.card K : ℝ)⁻¹ := by
  have : Fintype PK := Fintype.ofFinite PK
  have : Fintype SK := Fintype.ofFinite SK
  intro A
  have hstep_single (ch : KEM.Challenge PK CT K) (O : FOQromQuery Unit CT → FOQromResp R K) :
      measureProb ((A.alg ch).run addStep O) (A.acc ch) =
        if O (FOQromQuery.hashH () ch.ct) = FOQromResp.respH ch.key then 1 else 0 := by
    have hrun : (A.alg ch).run addStep O =
        ket (FOQromQuery.hashH () ch.ct, O (FOQromQuery.hashH () ch.ct), ()) := by
      simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue, A,
        LinearIsometry.id_apply, valueOracle_addStep_ket, zero_add]
    rw [hrun]
    simp only [measureProb, A, Finset.sum_singleton, ket_apply, Prod.mk.injEq, true_and, and_true,
      eq_comm]
    split_ifs <;> simp
  have hunit : (ProbComp.eval S.sampleMsg ()).toReal = 1 := by
    simpa using Cslib.Probability.PMF.sum_toReal (ProbComp.eval S.sampleMsg)
  have hreal : (Game.succProbability (foQromRealGame S addStep A) : ℝ) = 1 := by
    unfold foQromRealGame foQromGame Scheme.keyGenNotBot
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, Game.coe_succProbability,
      Cslib.Probability.PMF.bind_apply_toReal]
    have hpt (pk : PK) (dk : ImplicitSK PK SK Unit) (G : Unit → R) (H : Unit × CT → K)
        (mStar : Unit) :
        (quantumRunGame addStep
          (A.alg ⟨pk, encT S.pke G pk mStar, H (mStar, encT S.pke G pk mStar)⟩)
          (foRealOracle S dk (encT S.pke G pk mStar) G H)
          (A.acc ⟨pk, encT S.pke G pk mStar, H (mStar, encT S.pke G pk mStar)⟩)
          true).toReal = 1 := by
      rw [← Game.coe_succProbability, coe_succProbability_quantumRunGame addStep _ (A.norm_init _),
        hstep_single]
      cases mStar; simp [foRealOracle]
    simp [hpt, hunit, Cslib.Probability.PMF.sum_toReal]
  have hideal : (Game.succProbability (foQromIdealGame S addStep A) : ℝ) =
      (Fintype.card K : ℝ)⁻¹ := by
    unfold foQromIdealGame foQromGame Scheme.keyGenNotBot
    simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      Game.coe_succProbability, Cslib.Probability.PMF.bind_apply_toReal]
    have hinner (pk : PK) (dk : ImplicitSK PK SK Unit) (G : Unit → R) (H : Unit × CT → K)
        (mStar : Unit) :
        ∑ kRand : K, (ProbComp.eval S.sampleKey kRand).toReal *
          (quantumRunGame addStep (A.alg ⟨pk, encT S.pke G pk mStar, kRand⟩)
            (foRealOracle S dk (encT S.pke G pk mStar) G H)
            (A.acc ⟨pk, encT S.pke G pk mStar, kRand⟩) true).toReal =
          (Fintype.card K : ℝ)⁻¹ := by
      cases mStar; rw [hkey]
      rw [Finset.sum_eq_single (H ((), encT S.pke G pk ()))]
      · rw [← Game.coe_succProbability,
          coe_succProbability_quantumRunGame addStep _ (A.norm_init _), hstep_single]
        simp [foRealOracle, Cslib.Probability.PMF.uniformOfFintype_apply]
      · intro kRand _ hne
        rw [← Game.coe_succProbability,
          coe_succProbability_quantumRunGame addStep _ (A.norm_init _), hstep_single]
        simp [foRealOracle, Ne.symm hne]
      · intro h; exact absurd (mem_univ _) h
    simp [hinner, hunit, ← sum_mul, Cslib.Probability.PMF.sum_toReal]
  rw [Game.coe_advantage, hreal, hideal, abs_of_nonneg]
  have h1 : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  linarith [inv_le_one_of_one_le₀ h1]

end FailureWitnesses

end Cslib.Crypto.Protocols.FujisakiOkamoto.QROM
