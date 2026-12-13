/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.NaorReingold.PRF
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.Realization.OpenOracleSimulation
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Security and Overhead Bounds for the Naor–Reingold PRF

Quantitative `(t, q, ε)` DDH-to-Naor–Reingold PRF security bounds, native `MultiTapePTM`
overhead bounds on `ComputesOracleInTime` / `ComputesOracleInTimeOn`, finite-control
`Game.IndistinguishableWithin` reductions with asymptotic recovery, non-vacuous `< 1` parameter
regimes, and certified `IsOraclePPT` sharpness / necessity witnesses complementing
`CslibFrontier.Crypto.Computational.NaorReingold.Security` and
`CslibFrontier.Crypto.Computational.NaorReingold.PRF` ([NaorReingold2004], Section 4.1,
Theorems 4.1 & 4.3; [BonehShoup2023], Exercises 10.4 & 10.11).

## Concrete resource model and `#5285` scope

* Unpacked native reductions (`exists_naorReingoldFixedBudgetDDH_of_computesOracleInTime`,
  `exists_naorReingoldUniformDDH_of_computesOracleInTime`, and
  `exists_naorReingoldHashedUniformDDH_of_computesOracleInTime`) start from a fixed finite-control
  oracle machine (`ComputesOracleInTime`) and construct explicit concrete DDH distinguishers with
  parameter-independent runtime exponents `(C, D)` on `ComputesInTimeOn`, plus a uniform
  `n`-independent `WithinDDHControl` profile when a `ComputableInPolyTime` clock envelope is given.
* Parameterized `Game.IndistinguishableWithin` transfers that consume `WithinDDHControl`
  (`naorReingoldProbGame_indistinguishableWithin_of_control`,
  `naorReingoldHashedProbGame_indistinguishableWithin_of_control`, and
  `naorReingoldSeededPRF_indistinguishableWithin_of_control`) use caller-supplied
  `WithinNRGroupControlResources` / `WithinNRHashedControlResources` /
  `WithinNRSeededControlResources` bundles (`#5285`), because `Game.WithinTimeAndQueries` bounds
  only single-input step and query counts without fixing `(k, |State|)` uniformly across `n`.

## Main results

* **Concrete error surfaces and advantage bounds:** `nrGroupWordConcreteError`,
  `nrGroupProbConcreteError`, `nrHashedWordConcreteError`, `nrHashedProbConcreteError`,
  `nrSeededConcreteError`, `advantage_naorReingoldWordGame_concrete_le`,
  `advantage_naorReingoldProbGame_concrete_le`, `advantage_naorReingoldHashedWordGame_concrete_le`,
  `advantage_naorReingoldHashedProbGame_concrete_le`, and
  `advantage_naorReingoldSeededPRF_concrete_le`.
* **Native machine overhead and unpacked concrete reductions:**
  `exists_computesInTimeOn_naorReingoldClockedDDHRunner`,
  `exists_withinControlProfile_naorReingoldClockedDDHRunner`,
  `exists_naorReingoldFixedBudgetDDH_of_computesOracleInTime`,
  `exists_naorReingoldUniformDDH_of_computesOracleInTime`, and
  `exists_naorReingoldHashedUniformDDH_of_computesOracleInTime`.
* **`IndistinguishableWithin` transfer & asymptotic recovery:**
  `naorReingoldProbGame_indistinguishableWithin_of_control`,
  `naorReingoldHashedProbGame_indistinguishableWithin_of_control`,
  `naorReingoldSeededPRF_indistinguishableWithin_of_control`,
  `negligible_naorReingoldProbGame_of_controlWithin`,
  `negligible_naorReingoldHashedProbGame_of_controlWithin`, and
  `pseudorandomFunction_naorReingoldSeeded_of_concrete`.
* **Non-vacuity and sharpness/refutation witnesses:** `nrGroupProbConcreteError_lt_one_witness`,
  `nrHashedProbConcreteError_lt_one_witness`,
  `not_indistinguishableWithin_naorReingoldHashed_of_small_order`, and
  `not_indistinguishableWithin_naorReingoldWordGame_of_not_ddh`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Game _root_.Turing _root_.Turing.MultiTapeTM
open scoped NNReal ENNReal

attribute [local fun_prop] isPPTOn_naorReingoldFrontierOracle

variable (F : PrimeOrderGroupFamily)

/-! ### 1. Concrete Error Terms and Quantitative Advantage Bounds -/

section ConcreteErrors

/-- Dyadic rejection-sampling slack incurred when simulating `inLen` binary inputs and `Q`
oracle queries using descriptors of encoded length at least `descLen` at security parameter `n`. -/
@[expose] noncomputable def nrDDHSamplingTerm (inLen Q descLen n : ℕ) : ℝ≥0 :=
  ((inLen + 2 * Q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + descLen)

/-- Expected reciprocal group order `E_{d ← setup n}[(F.order d)⁻¹]`. -/
@[expose] noncomputable def nrGroupOrderRecip (setup : ℕ → PMF F.Desc) (n : ℕ) : ℝ≥0 :=
  (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal

/-- Concrete DDH-to-group-Naor–Reingold PRF error surface for exact uniform `ZMod (F.order d)`
exponents, making explicit the hybrid guess loss `dyadicSize inLen`. -/
@[expose] noncomputable def nrGroupWordConcreteError (inLen : ℕ)
    (εDDH εSample εOrder : ℝ≥0) : ℝ≥0 :=
  (dyadicSize inLen : ℝ≥0) * (εDDH + 2 * εSample + εOrder)

/-- Concrete DDH-to-group-Naor–Reingold PRF error surface for `sampleNaorReingoldExp`-sampled
exponents (`naorReingoldProbRealGame` vs. `naorReingoldWordIdealGame`). -/
@[expose] noncomputable def nrGroupProbConcreteError (inLen n : ℕ)
    (εDDH εSample εOrder : ℝ≥0) : ℝ≥0 :=
  nrGroupWordConcreteError inLen εDDH εSample εOrder + ((inLen + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n

/-- Leftover Hash Lemma error term for `Q` oracle queries of output length `outLen` in groups of
order at least `qMin`. -/
@[expose] noncomputable def nrHashedLHLTerm (Q outLen qMin : ℕ) : ℝ≥0 :=
  (Q : ℝ≥0) * (NNReal.sqrt ((2 : ℝ≥0) ^ outLen / (qMin : ℝ≥0)) / 2)

/-- Concrete DDH-to-hashed-Naor–Reingold PRF error surface for uniform exponents
(`naorReingoldHashedRealGame` vs. `naorReingoldHashedIdealGame`). -/
@[expose] noncomputable def nrHashedWordConcreteError (inLen outLen Q qMin : ℕ)
    (εDDH εSample : ℝ≥0) : ℝ≥0 :=
  nrGroupWordConcreteError inLen εDDH εSample (1 / (qMin : ℝ≥0)) + nrHashedLHLTerm Q outLen qMin

/-- Concrete DDH-to-hashed-Naor–Reingold PRF error surface for sampled exponents
(`naorReingoldHashedProbRealGame` vs. `naorReingoldHashedIdealGame`). -/
@[expose] noncomputable def nrHashedProbConcreteError (inLen outLen Q qMin n : ℕ)
    (εDDH εSample : ℝ≥0) : ℝ≥0 :=
  nrGroupProbConcreteError inLen n εDDH εSample (1 / (qMin : ℝ≥0)) +
    nrHashedLHLTerm Q outLen qMin

/-- Concrete `(PRG + DDH)` error surface for `naorReingoldSeededPRF` at input/output length `n`. -/
@[expose] noncomputable def nrSeededConcreteError (n Q qMin : ℕ)
    (εPRG εDDH εSample : ℝ≥0) : ℝ≥0 :=
  εPRG + ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n +
    nrHashedWordConcreteError n n Q qMin εDDH εSample

/-- If every descriptor in `(setup n).support` has group order at least `qMin > 0`, then
`nrGroupOrderRecip F setup n ≤ 1 / qMin`. -/
theorem nrGroupOrderRecip_le_of_le (setup : ℕ → PMF F.Desc) (n qMin : ℕ) (hq0 : 0 < qMin)
    (hq : ∀ d ∈ (setup n).support, qMin ≤ F.order d) :
    F.nrGroupOrderRecip setup n ≤ 1 / (qMin : ℝ≥0) := by
  unfold nrGroupOrderRecip
  have hle : (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹) ≤ (qMin : ℝ≥0∞)⁻¹ := by
    calc
      ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹
          ≤ ∑' d, setup n d * (qMin : ℝ≥0∞)⁻¹ := by
        refine tsum_le_tsum fun d => ?_
        by_cases hd : d ∈ (setup n).support
        · exact mul_le_mul_of_nonneg_left
            (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hq d hd))) (by positivity)
        · have hz : setup n d = 0 := not_not.mp (mt ((setup n).mem_support_iff d).mpr hd)
          simp [hz]
      _ = (∑' d, setup n d) * (qMin : ℝ≥0∞)⁻¹ := ENNReal.tsum_mul_right
      _ = (qMin : ℝ≥0∞)⁻¹ := by rw [(setup n).tsum_coe, one_mul]
  have hnn : (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹) ≤ ↑(1 / (qMin : ℝ≥0)) := by
    simpa [one_div, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hq0.ne')] using hle
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hnn).trans_eq (ENNReal.toNNReal_coe _)

/-- Query-bound monotonicity for `nrDDHSamplingTerm` against descriptor lengths `≥ descMin`. -/
theorem nrDDHSamplingTerm_le {inLen Q Q' descMin descLen n : ℕ}
    (hQ : Q ≤ Q') (hdesc : descMin ≤ descLen) :
    ((inLen + 2 * Q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + descLen) ≤
      nrDDHSamplingTerm inLen Q' descMin n := by
  unfold nrDDHSamplingTerm
  refine div_le_div₀ (by positivity)
    (by exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left 2 hQ) inLen)
    (pow_pos (by norm_num) _) (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hdesc n))

end ConcreteErrors

section ConcreteAdvantage

/-- **Concrete DDH-to-group-Naor–Reingold PRF bound (uniform exponents).** -/
theorem advantage_naorReingoldWordGame_concrete_le (setup : ℕ → PMF F.Desc)
    (inLen : ℕ → ℕ) (adversary : OracleDistinguisher) (n Q descMin qMin : ℕ)
    (hq0 : 0 < qMin)
    (hq : ∀ d ∈ (setup n).support, qMin ≤ F.order d)
    (hdesc : ∀ d ∈ (setup n).support, descMin ≤ (F.encDesc d).length)
    (hQ : ∀ d ∈ (setup n).support, (adversary n (F.encDesc d)).IsQueryBounded Q) :
    Game.advantage
      (F.naorReingoldWordRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
      nrGroupWordConcreteError (inLen n)
        (Game.advantage
          (F.ddhRealGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n)
          (F.ddhRandomGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n))
        (nrDDHSamplingTerm (inLen n) Q descMin n)
        (1 / (qMin : ℝ≥0)) := by
  have hbase := F.advantage_naorReingoldWordGame_le setup inLen adversary n (fun _ => Q) hQ
    (fun d hd => nrDDHSamplingTerm_le le_rfl (hdesc d hd))
  refine hbase.trans ?_
  unfold nrGroupWordConcreteError
  have hord : (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤ 1 / (qMin : ℝ≥0) := by
    simpa [nrGroupOrderRecip] using F.nrGroupOrderRecip_le_of_le setup n qMin hq0 hq
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hord) (Nat.cast_nonneg _)

/-- **Concrete DDH-to-group-Naor–Reingold PRF bound (sampled exponents).** -/
theorem advantage_naorReingoldProbGame_concrete_le (setup : ℕ → PMF F.Desc)
    (inLen : ℕ → ℕ) (adversary : OracleDistinguisher) (n Q descMin qMin : ℕ)
    (hq0 : 0 < qMin)
    (hq : ∀ d ∈ (setup n).support, qMin ≤ F.order d)
    (hdesc : ∀ d ∈ (setup n).support, descMin ≤ (F.encDesc d).length)
    (hQ : ∀ d ∈ (setup n).support, (adversary n (F.encDesc d)).IsQueryBounded Q) :
    Game.advantage
      (F.naorReingoldProbRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
      nrGroupProbConcreteError (inLen n) n
        (Game.advantage
          (F.ddhRealGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n)
          (F.ddhRandomGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n))
        (nrDDHSamplingTerm (inLen n) Q descMin n)
        (1 / (qMin : ℝ≥0)) := by
  unfold nrGroupProbConcreteError
  game_trans using
    [F.advantage_naorReingoldProbRealGame_wordRealGame_le setup inLen adversary n,
      F.advantage_naorReingoldWordGame_concrete_le setup inLen adversary n Q descMin qMin hq0 hq
        hdesc hQ]

/-- Explicit single-challenge DDH distinguisher on `F` built from a hashed Naor–Reingold
adversary by sampling the linear-hash seed and running
`F.withSeed.naorReingoldDescToDDHDistinguisher` on `F.hashedAdvGroup`. -/
@[expose] noncomputable def naorReingoldHashedToDDHDistinguisher
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ)
    (adversary : OracleDistinguisher) : F.DDHDistinguisher :=
  F.seededDDHDistinguisher (F.linearHashSeedLen outLen bound)
    (F.withSeed.naorReingoldDescToDDHDistinguisher inLen
      (F.hashedAdvGroup inLen outLen bound adversary))

/-- Uniform strict PPT preservation for `naorReingoldHashedToDDHDistinguisher`. -/
theorem isPPT_naorReingoldHashedToDDHDistinguisher {inLen outLen : ℕ → ℕ}
    {bound : F.Desc → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hbound : ComputableInPolyTime bound F.encDesc encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary).IsPPT := by
  refine F.isPPT_seededDDHDistinguisher
    (F.computableInPolyTime_linearHashSeedLen houtLen hbound) ?_
  exact F.withSeed.isPPT_naorReingoldDescToDDHDistinguisher hinLen
    (F.isOraclePPTOn_hashedAdvGroup hinLen houtLen hbound hadversary)

/-- Query-bound preservation across `hashedAdvGroup`. -/
theorem isQueryBounded_hashedAdvGroup (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) (ds : F.withSeed.Desc) {Q : ℕ}
    (hQ : (adversary n (F.withSeed.encDesc ds)).IsQueryBounded Q) :
    (F.hashedAdvGroup inLen outLen bound adversary n ds).IsQueryBounded Q := by
  unfold hashedAdvGroup
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) hQ
  cases q with
  | inl r =>
    simp only [OracleComp.sumHandler]
    exact ProbOracleComp.IsQueryBounded.sample _
  | inr req =>
    dsimp only [OracleComp.sumHandler, Function.comp_apply]
    by_cases hlen : req.2.length = inLen n
    · simp only [hlen, ↓reduceIte, ProbOracleComp.query]
      rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
      exact OracleComp.IsCostBounded.query _
    · simp [hlen, OracleComp.IsCostBounded.pure]

private theorem withSeed_encDesc_length_ge (F : PrimeOrderGroupFamily) (d : F.Desc)
    (seed : List Bool) :
    (F.encDesc d).length ≤ (F.withSeed.encDesc (d, seed)).length := by
  change (F.encDesc d).length ≤ (encProd F.encDesc encBits (d, seed)).length
  enc_len

/-- **Concrete DDH-to-hashed-Naor–Reingold PRF bound (uniform exponents).** -/
theorem advantage_naorReingoldHashedWordGame_concrete_le (setup : ℕ → PMF F.Desc)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ) (adversary : OracleDistinguisher)
    (n Q descMin qMin : ℕ) (hq0 : 0 < qMin)
    (hbound : ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq : ∀ d ∈ (setup n).support, qMin ≤ F.order d)
    (hdesc : ∀ d ∈ (setup n).support, descMin ≤ (F.encDesc d).length)
    (hQ : ∀ d ∈ (setup n).support,
      ∀ seed : BitString (outLen n * (2 * bound d + 1)),
        (adversary n (F.withSeed.encDesc (d, List.ofFn seed))).IsQueryBounded Q) :
    Game.advantage
      (F.naorReingoldHashedRealGame setup inLen outLen bound adversary n)
      (F.naorReingoldHashedIdealGame setup inLen outLen bound adversary n) ≤
      nrHashedWordConcreteError (inLen n) (outLen n) Q qMin
        (Game.advantage
          (F.ddhRealGame setup
            (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary) n)
          (F.ddhRandomGame setup
            (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary) n))
        (nrDDHSamplingTerm (inLen n) Q descMin n) := by
  let sSetup := F.seededSetup setup (F.linearHashSeedLen outLen bound)
  have hQ' : ∀ ds ∈ (sSetup n).support,
      (F.hashedAdvGroup inLen outLen bound adversary n ds).IsQueryBounded Q := by
    intro ds hds
    simp only [sSetup, seededSetup, linearHashSeedLen, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hds
    obtain ⟨d, hd, seed, ⟨hseed_len, rfl⟩⟩ := hds
    have hseed_unif : seed.length = outLen n * (2 * bound d + 1) :=
      BitString.length_of_mem_support_uniformList hseed_len
    have hseed_eq :
        List.ofFn (fun i : Fin (outLen n * (2 * bound d + 1)) =>
          seed[i.val]'(i.isLt.trans_eq hseed_unif.symm)) = seed :=
      List.ext_getElem (by simp [hseed_unif]) (fun _ _ _ => by simp)
    have hq_d := hQ d hd (fun i : Fin (outLen n * (2 * bound d + 1)) =>
      seed[i.val]'(i.isLt.trans_eq hseed_unif.symm))
    rw [hseed_eq] at hq_d
    exact F.isQueryBounded_hashedAdvGroup inLen outLen bound adversary n (d, seed) hq_d
  have hdesc' : ∀ ds ∈ (sSetup n).support,
      ((inLen n + 2 * Q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + (F.withSeed.encDesc ds).length) ≤
        nrDDHSamplingTerm (inLen n) Q descMin n := by
    intro ds hds
    simp only [sSetup, seededSetup, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hds
    obtain ⟨d, hd, seed, _, rfl⟩ := hds
    exact nrDDHSamplingTerm_le le_rfl ((hdesc d hd).trans (withSeed_encDesc_length_ge F d _))
  have hgroup : Game.advantage
      (F.naorReingoldHashedRealGame setup inLen outLen bound adversary n)
      (F.naorReingoldHashedGroupIdealGame setup inLen outLen bound adversary n) ≤
      nrGroupWordConcreteError (inLen n)
        (Game.advantage
          (F.ddhRealGame setup
            (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary) n)
          (F.ddhRandomGame setup
            (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary) n))
        (nrDDHSamplingTerm (inLen n) Q descMin n)
        (1 / (qMin : ℝ≥0)) := by
    rw [F.advantage_naorReingoldHashedReal_groupIdeal_eq
      setup inLen outLen bound adversary n hbound]
    have hdesc_le := F.withSeed.advantage_naorReingoldDescGame_le sSetup inLen
      (F.hashedAdvGroup inLen outLen bound adversary) n (fun _ => Q) hQ' hdesc'
    have hord :
        (∑' ds, sSetup n ds * (F.withSeed.order ds : ℝ≥0∞)⁻¹).toNNReal ≤ 1 / (qMin : ℝ≥0) := by
      simpa [PrimeOrderGroupFamily.nrGroupOrderRecip] using
        F.withSeed.nrGroupOrderRecip_le_of_le sSetup n qMin hq0 fun ds hds => by
          simp only [sSetup, seededSetup, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hds
          obtain ⟨d, hd, _, _, rfl⟩ := hds
          exact hq d hd
    refine hdesc_le.trans ?_
    unfold nrGroupWordConcreteError naorReingoldHashedToDDHDistinguisher
    rw [F.ddhRealGame_seededDDHDistinguisher, F.ddhRandomGame_seededDDHDistinguisher]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hord) (Nat.cast_nonneg _)
  have hlhl := F.advantage_naorReingoldHashedIdeal_le setup inLen outLen bound adversary n Q qMin
    hq0 hbound hq hQ
  unfold nrHashedWordConcreteError nrHashedLHLTerm
  game_trans using [hgroup, hlhl]

/-- **Concrete DDH-to-hashed-Naor–Reingold PRF bound (sampled exponents).** -/
theorem advantage_naorReingoldHashedProbGame_concrete_le (setup : ℕ → PMF F.Desc)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ) (adversary : OracleDistinguisher)
    (n Q descMin qMin : ℕ) (hq0 : 0 < qMin)
    (hbound : ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq : ∀ d ∈ (setup n).support, qMin ≤ F.order d)
    (hdesc : ∀ d ∈ (setup n).support, descMin ≤ (F.encDesc d).length)
    (hQ : ∀ d ∈ (setup n).support,
      ∀ seed : BitString (outLen n * (2 * bound d + 1)),
        (adversary n (F.withSeed.encDesc (d, List.ofFn seed))).IsQueryBounded Q) :
    Game.advantage
      (F.naorReingoldHashedProbRealGame setup inLen outLen bound adversary n)
      (F.naorReingoldHashedIdealGame setup inLen outLen bound adversary n) ≤
      nrHashedProbConcreteError (inLen n) (outLen n) Q qMin n
        (Game.advantage
          (F.ddhRealGame setup
            (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary) n)
          (F.ddhRandomGame setup
            (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary) n))
        (nrDDHSamplingTerm (inLen n) Q descMin n) := by
  unfold nrHashedProbConcreteError nrGroupProbConcreteError
  have h1 := F.advantage_naorReingoldHashedProbRealGame_hashedRealGame_le
    setup inLen outLen bound adversary n
  have h2 := F.advantage_naorReingoldHashedWordGame_concrete_le setup inLen outLen bound adversary
    n Q descMin qMin hq0 hbound hq hdesc hQ
  simp only [nrHashedWordConcreteError] at h2
  refine (Game.advantage_triangle _
    (F.naorReingoldHashedRealGame setup inLen outLen bound adversary n) _).trans ?_
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- **Concrete `(PRG + DDH)` security bound for `naorReingoldSeededPRF`.** -/
theorem advantage_naorReingoldSeededPRF_concrete_le (desc : ℕ → F.Desc)
    (bound : F.Desc → ℕ) (expWidth targetLen : ℕ → ℕ) (expand : List Bool → List Bool)
    (adversary : OracleDistinguisher) (n Q descMin qMin : ℕ) (hq0 : 0 < qMin)
    (hbound : ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound (desc n))
    (hq : qMin ≤ F.order (desc n)) (hdesc : descMin ≤ (F.encDesc (desc n)).length)
    (hexp : (F.order (desc n)).size + n ≤ expWidth n)
    (hlen : expWidth n + (n * expWidth n + n * (2 * bound (desc n) + 1)) ≤ targetLen n)
    (hQ : (adversary n []).IsQueryBounded Q) :
    Game.advantage
      ((prfRealGame id (F.naorReingoldSeededPRF desc bound expWidth expand) adversary n).eval)
      ((prfIdealGame id id adversary n).eval) ≤
      nrSeededConcreteError n Q qMin
        (Game.advantage
          (ProbComp.eval
            (prgRealGame expand (F.prfTapeDistinguisher desc bound expWidth adversary) n))
          (ProbComp.eval
            (prgIdealGame targetLen (F.prfTapeDistinguisher desc bound expWidth adversary) n)))
        (Game.advantage
          (F.ddhRealGame (fun k => PMF.pure (desc k))
            (F.naorReingoldHashedToDDHDistinguisher id id bound (fun k _ => adversary k [])) n)
          (F.ddhRandomGame (fun k => PMF.pure (desc k))
            (F.naorReingoldHashedToDDHDistinguisher id id bound (fun k _ => adversary k [])) n))
        (nrDDHSamplingTerm n Q descMin n) := by
  let need := expWidth n + (n * expWidth n + n * (2 * bound (desc n) + 1))
  let unifTapeGame : Game :=
    (BitString.uniformList need).bind fun tape =>
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun request =>
          PMF.pure (if request.2.length = n then
            F.evalNaorReingoldTape id id desc bound expWidth n tape request.2
          else []))
        (adversary n [])
  have hprg_real_eq :
      (prfRealGame id (F.naorReingoldSeededPRF desc bound expWidth expand) adversary n).eval =
        ProbComp.eval
          (prgRealGame expand (F.prfTapeDistinguisher desc bound expWidth adversary) n) := by
    simp only [pmf_norm, prfRealGame, id_eq, ProbOracleComp.run, distinguishingGame_eq_bind,
      generatorEnsemble, ProbOracleComp.eval_interpret, BitString.eval_sampleList,
      eval_prgRealGame, eval_prfTapeDistinguisher]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
    have hklen : key.length = n := BitString.length_of_mem_support_uniformList hkey
    congr 1 with q : 1
    cases q with
    | inl _ => rfl
    | inr request =>
      dsimp only [OracleComp.sumHandler, prfOracle]
      by_cases hq : request.2.length = n
      · simp only [hq, ↓reduceIte]
        change PMF.pure (F.evalNaorReingoldTape id id desc bound expWidth key.length
          (expand key) request.2) = _
        rw [hklen]
      · simp [hq]
  have hprg_rand :
      unifTapeGame =
        ProbComp.eval
          (prgIdealGame targetLen (F.prfTapeDistinguisher desc bound expWidth adversary) n) := by
    dsimp only [unifTapeGame]
    rw [eval_prgIdealGame, ← BitString.uniformList_take (show need ≤ targetLen n from hlen)]
    simp only [pmf_norm, distinguishingGame_eq_bind, eval_prfTapeDistinguisher]
    congr 1 with x : 1; congr 1 with q : 1
    cases q with
    | inl _ => rfl
    | inr request =>
      dsimp only [need, OracleComp.sumHandler]
      change PMF.pure (if request.2.length = n then
        F.evalNaorReingoldTape id id desc bound expWidth n
          (List.take (expWidth n + (id n * expWidth n + id n * (2 * bound (desc n) + 1))) x)
          request.2 else []) = _
      rw [F.evalNaorReingoldTape_take id id desc bound expWidth le_rfl]
  have hideal :
      (prfIdealGame id id adversary n).eval =
        F.naorReingoldHashedIdealGame (fun k => PMF.pure (desc k)) id id bound
          (fun k _ => adversary k []) n := by
    simp only [prfIdealGame, naorReingoldHashedIdealGame, id_eq, ProbOracleComp.run,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.eval_interpret, ProbComp.eval_pure,
      randomFunctionOracle, PMF.monad_bind_eq_bind, PMF.bind_const]
  have htape_unif := F.advantage_evalNaorReingoldTape_uniform_le id id desc bound expWidth adversary
    n hexp
  simp only [id_eq] at htape_unif
  have hhashed := F.advantage_naorReingoldHashedWordGame_concrete_le (fun k => PMF.pure (desc k))
    id id bound (fun k _ => adversary k []) n Q descMin qMin hq0
    (fun _ hd x => by simp only [PMF.mem_support_pure_iff] at hd; subst hd; exact hbound x)
    (fun _ hd => by simp only [PMF.mem_support_pure_iff] at hd; subst hd; exact hq)
    (fun _ hd => by simp only [PMF.mem_support_pure_iff] at hd; subst hd; exact hdesc)
    (fun _ _ _ => hQ)
  rw [hprg_real_eq, hideal]
  unfold nrSeededConcreteError
  calc
    Game.advantage
        (ProbComp.eval
          (prgRealGame expand (F.prfTapeDistinguisher desc bound expWidth adversary) n))
        (F.naorReingoldHashedIdealGame (fun k => PMF.pure (desc k)) id id bound
          (fun k _ => adversary k []) n)
      ≤ Game.advantage
          (ProbComp.eval
            (prgRealGame expand (F.prfTapeDistinguisher desc bound expWidth adversary) n))
          (ProbComp.eval
            (prgIdealGame targetLen (F.prfTapeDistinguisher desc bound expWidth adversary) n)) +
        Game.advantage unifTapeGame
          (F.naorReingoldHashedIdealGame (fun k => PMF.pure (desc k)) id id bound
            (fun k _ => adversary k []) n) := by
          rw [← hprg_rand]
          exact Game.advantage_triangle _ _ _
    _ ≤ _ := by
      have htri := (Game.advantage_triangle unifTapeGame
        (F.naorReingoldHashedRealGame (fun k => PMF.pure (desc k)) id id bound
          (fun k _ => adversary k []) n)
        (F.naorReingoldHashedIdealGame (fun k => PMF.pure (desc k)) id id bound
          (fun k _ => adversary k []) n)).trans (add_le_add htape_unif hhashed)
      simpa only [id_eq, add_assoc] using add_le_add le_rfl htri

end ConcreteAdvantage

/-! ### 2. Native Machine Overhead (`ComputesOracleInTime` -> `ComputesInTimeOn` /
`WithinDDHControl`) -/

section ConcreteOverhead

/-- Boolean decoder left-inverse to `encBool`. -/
@[expose] def nrBoolDecode (bits : List Bool) : Bool :=
  bits == [true]

theorem nrBoolDecode_encBool (b : Bool) : nrBoolDecode (encBool b) = b := by
  cases b <;> rfl

theorem computableInPolyTime_nrBoolDecode :
    ComputableInPolyTime nrBoolDecode encBits encBool := by
  unfold nrBoolDecode
  fun_prop

/-- Explicit clocked DDH runner executing `machine.runOracle clock` directly against
`F.naorReingoldFrontierOracle`, taking `(clock, ⟨n, d, u, v, w⟩)` on input so `prependConst`
supplies constant clocks in linear time. -/
@[expose] noncomputable def naorReingoldClockedDDHRunner
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (inLen : ℕ → ℕ) : ℕ × F.DDHInput → ProbComp Bool :=
  fun p => do
    let m := inLen p.2.secParam
    let level ← ProbComp.sampleDyadicIndex m
    if level < m then do
      let αs ← OracleComp.replicate (m - (level + 1))
        (F.sampleNaorReingoldExp p.2.secParam p.2.groupParameters)
      let res ← (OracleComp.interpret
        (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r))
          (fun request => F.naorReingoldFrontierOracle p.2.secParam m level
            p.2.groupParameters (F.encode _ p.2.leftPublic) (F.encode _ p.2.rightPublic)
            (F.encode _ p.2.candidateShared) αs request.2))
        (machine.runOracle p.1
          (encProd encUnary encBits (p.2.secParam, F.encDesc p.2.groupParameters)))).run []
      pure (nrBoolDecode res.1)
    else pure false

/-- Parameterized DDH distinguisher obtained by evaluating `naorReingoldClockedDDHRunner` at step
budget `clock n d`. -/
@[expose] noncomputable def naorReingoldMachineToDDHDistinguisher
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (inLen : ℕ → ℕ) (clock : ℕ → F.Desc → ℕ) : F.DDHDistinguisher :=
  fun n d u v w =>
    F.naorReingoldClockedDDHRunner machine inLen
      (clock n d, (⟨⟨n, d, u, v⟩, w⟩ : F.DDHInput))

/-- Combined frontier-plus-hash oracle handler used by `naorReingoldHashedClockedDDHRunner` to
run `machine.runOracle` directly in one `OpenOracleSimulation` pass. -/
@[expose] noncomputable def naorReingoldHashedFrontierOracle (inLen outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (n level : ℕ) (ds : F.withSeed.Desc)
    (u v w : List Bool) (αs : List ℕ) (query : List Bool) :
    StateT NaorReingoldCache ProbComp (List Bool) :=
  fun cache =>
    if query.length = inLen n then do
      let (raw, cache') ← F.withSeed.naorReingoldFrontierOracle n (inLen n) level ds
        u v w αs query cache
      pure (F.linearHashKDF (fun _ => outLen n) bound (ds, raw.take (bound ds.1)), cache')
    else pure ([], cache)

/-- Explicit clocked DDH runner for hashed Naor–Reingold taking
`(clock, F.withSeed.DDHInput)`. -/
@[expose] noncomputable def naorReingoldHashedClockedDDHRunner
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ) : ℕ × F.withSeed.DDHInput → ProbComp Bool :=
  fun p => do
    let m := inLen p.2.secParam
    let level ← ProbComp.sampleDyadicIndex m
    if level < m then do
      let αs ← OracleComp.replicate (m - (level + 1))
        (F.withSeed.sampleNaorReingoldExp p.2.secParam p.2.groupParameters)
      let res ← (OracleComp.interpret
        (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r))
          (fun request => F.naorReingoldHashedFrontierOracle inLen outLen bound
            p.2.secParam level p.2.groupParameters
            (F.encode _ p.2.leftPublic) (F.encode _ p.2.rightPublic)
            (F.encode _ p.2.candidateShared) αs request.2))
        (machine.runOracle p.1
          (encProd encUnary encBits (p.2.secParam, F.withSeed.encDesc p.2.groupParameters)))).run []
      pure (nrBoolDecode res.1)
    else pure false

/-- `naorReingoldHashedClockedDDHRunner` on `(n, ds, u, v, w)` at step budget `clock n ds`. -/
@[expose] noncomputable def naorReingoldHashedMachineToDDHDistinguisher
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ)
    (clock : ℕ → F.withSeed.Desc → ℕ) : F.DDHDistinguisher :=
  F.seededDDHDistinguisher (F.linearHashSeedLen outLen bound)
    (fun n ds u v w =>
      F.naorReingoldHashedClockedDDHRunner machine inLen outLen bound
        (clock n ds, (⟨⟨n, ds, u, v⟩, w⟩ : F.withSeed.DDHInput)))

private theorem isPPTOn_clockedDDHOuter {G : PrimeOrderGroupFamily} {inLen : ℕ → ℕ}
    {handler : ((ℕ × G.DDHInput) × ℕ) × List ℕ → Unit × List Bool →
      NaorReingoldCache → ProbComp (List Bool × NaorReingoldCache)}
    {k : ℕ} {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Unit)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hhandler : IsPPTOn
      (encProd (encProd (encProd (encProd encUnary G.encDDHInput) encUnary) (encList encNat))
        (encProd (encProd (encFinEnum Unit) encBits) naorReingoldCacheEncoding))
      (encProd encBits naorReingoldCacheEncoding)
      (fun ⟨caller, request, state⟩ => handler caller request state))
    (invariant : (((ℕ × G.DDHInput) × ℕ) × List ℕ) → NaorReingoldCache → Prop)
    (hinit : ∀ a, invariant a [])
    {resPoly : ℕ → ℕ} (hres : PolynomiallyBounded resPoly)
    (hpres : ∀ caller request cache result, invariant caller cache →
      result ∈ (ProbComp.eval (handler caller request cache)).support →
        invariant caller result.2 ∧
        result.1.length ≤ resPoly
          ((encProd (encProd (encProd encUnary G.encDDHInput) encUnary) (encList encNat)
            caller).length + request.2.length) ∧
        (naorReingoldCacheEncoding result.2).length ≤
          (naorReingoldCacheEncoding cache).length + resPoly
            ((encProd (encProd (encProd encUnary G.encDDHInput) encUnary) (encList encNat)
              caller).length + request.2.length)) :
    IsPPTOn (encProd encUnary G.encDDHInput) encBool (fun p => do
      let m := inLen p.2.secParam
      let level ← ProbComp.sampleDyadicIndex m
      if level < m then do
        let αs ← OracleComp.replicate (m - (level + 1))
          (G.sampleNaorReingoldExp p.2.secParam p.2.groupParameters)
        let res ← (OracleComp.interpret
          (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r))
            (handler ((p, level), αs)))
          (machine.runOracle p.1
            (encProd encUnary encBits (p.2.secParam, G.encDesc p.2.groupParameters)))).run []
        pure (nrBoolDecode res.1)
      else pure false) := by
  let Caller := ((ℕ × G.DDHInput) × ℕ) × List ℕ
  let callerEnc : Caller ↪ List Bool :=
    encProd (encProd (encProd encUnary G.encDDHInput) encUnary) (encList encNat)
  have hddh : ComputableInPolyTime (fun a : Caller => a.1.1.2) callerEnc G.encDDHInput := by
    fun_prop
  have hword : ComputableInPolyTime
      (fun a : Caller =>
        encProd encUnary encBits (a.1.1.2.secParam, G.encDesc a.1.1.2.groupParameters))
      callerEnc encBits :=
    ComputableInPolyTime.of_enc_eq
      ((G.encDDHInput_secParam_polyTime hddh).prod (G.encDDHInput_groupParameters_polyTime hddh))
      fun _ => rfl
  have hcount : ComputableInPolyTime (fun a : Caller => a.1.1.1) callerEnc encUnary := by
    fun_prop
  have hinit_c : ComputableInPolyTime (fun _ : Caller => ([] : NaorReingoldCache))
      callerEnc naorReingoldCacheEncoding :=
    ComputableInPolyTime.const ([] : NaorReingoldCache)
  have hloop_o := ((OpenOracleSimulation.isOraclePPTOn_run (External := Empty)
      (handler := fun a req st => ProbOracleComp.sample (handler a req st))
      machine hword hcount hhandler.isOraclePPTOn hinit_c invariant hinit hres
      fun a req st hinv res hres' => hpres a req st res hinv
        ((ProbOracleComp.support_sample _).subset hres')).congr
      fun _ _ _ _ => by rw [ProbOracleComp.sample_run_interpret]).isPPTOn
  have hloop : IsPPTOn callerEnc encBool (fun a => (fun res => nrBoolDecode res.1) <$>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r)) (handler a))
        (machine.runOracle a.1.1.1
          (encProd encUnary encBits
            (a.1.1.2.secParam, G.encDesc a.1.1.2.groupParameters)))).run []) :=
    hloop_o.map (computableInPolyTime_nrBoolDecode.comp (ComputableInPolyTime.fst _ _))
  have hlevel : IsPPTOn (encProd encUnary G.encDDHInput) encUnary
      (fun p => ProbComp.sampleDyadicIndex (inLen p.2.secParam)) :=
    isPPTOn_sampleDyadicIndex (hinLen.comp (G.encDDHInput_secParam_polyTime (by fun_prop)))
  have hcond : ComputableInPolyTime
      (fun q : (ℕ × G.DDHInput) × ℕ => decide (q.2 < inLen q.1.2.secParam))
      (encProd (encProd encUnary G.encDDHInput) encUnary) encBool := by
    have _ : ComputableInPolyTime (fun q : (ℕ × G.DDHInput) × ℕ => inLen q.1.2.secParam)
        (encProd (encProd encUnary G.encDDHInput) encUnary) encUnary :=
      hinLen.comp (G.encDDHInput_secParam_polyTime (by fun_prop))
    fun_prop
  have hexp : IsPPTOn (encProd (encProd encUnary G.encDDHInput) encUnary) (encList encNat)
      (fun q => OracleComp.replicate (inLen q.1.2.secParam - (q.2 + 1))
        (G.sampleNaorReingoldExp q.1.2.secParam q.1.2.groupParameters)) := by
    have hrep_len : ComputableInPolyTime
        (fun q : (ℕ × G.DDHInput) × ℕ => inLen q.1.2.secParam - (q.2 + 1))
        (encProd (encProd encUnary G.encDDHInput) encUnary) encUnary :=
      ComputableInPolyTime.unary_sub.comp
        ((hinLen.comp (G.encDDHInput_secParam_polyTime
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))).prod
          (ComputableInPolyTime.unary_add.comp
            ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const 1))))
    have hstep : IsPPTOn (encProd (encProd encUnary G.encDDHInput) encUnary) encNat
        (fun q => G.sampleNaorReingoldExp q.1.2.secParam q.1.2.groupParameters) :=
      G.isPPTOn_sampleNaorReingoldExp
        (G.encDDHInput_secParam_polyTime (by fun_prop))
        (G.encDDHInput_groupParameters_polyTime (by fun_prop))
    exact hstep.replicate hrep_len
  have hbranch : IsPPTOn (encProd (encProd encUnary G.encDDHInput) encUnary) encBool
      (fun q => do
        let αs ← OracleComp.replicate (inLen q.1.2.secParam - (q.2 + 1))
          (G.sampleNaorReingoldExp q.1.2.secParam q.1.2.groupParameters)
        let res ← (OracleComp.interpret
          (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r))
            (handler (q, αs)))
          (machine.runOracle q.1.1
            (encProd encUnary encBits (q.1.2.secParam, G.encDesc q.1.2.groupParameters)))).run []
        pure (nrBoolDecode res.1)) := by
    refine (IsPPTOn.bind_with (second := fun q αs =>
      (fun res => nrBoolDecode res.1) <$>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n)) (handler (q, αs)))
          (machine.runOracle q.1.1
            (encProd encUnary encBits (q.1.2.secParam, G.encDesc q.1.2.groupParameters)))).run
          []) hexp (hloop.congr fun _ => rfl)).congr fun _ => ?_
    rw [ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    exact congrArg ProbComp.eval
      (bind_pure_comp (fun res : List Bool × NaorReingoldCache => nrBoolDecode res.1) _).symm
  exact IsPPTOn.bind_with hlevel
    (IsPPTOn.ite hcond hbranch (ComputableInPolyTime.const false).isPPTOn)

private theorem list_lookup_mem_snd {α β : Type} [BEq α] (key : α) (val : β) :
    ∀ cache : List (α × β), List.lookup key cache = some val → ∃ p ∈ cache, p.2 = val
  | [], h => by simp at h
  | hd :: tl, h => by
    dsimp [List.lookup] at h
    split at h
    · exact ⟨hd, List.mem_cons_self, Option.some.inj h⟩
    · obtain ⟨p, hp, hv⟩ := list_lookup_mem_snd key val tl h
      exact ⟨p, List.mem_cons_of_mem _ hp, hv⟩

private theorem memoize_pair_mem_case {α β : Type} [BEq α]
    (compute : α → ProbComp β) (key : α) (cache : List (α × β))
    (vw : β) (cache' : List (α × β))
    (hmem : (vw, cache') ∈ (ProbComp.eval (Cslib.memoize compute key cache)).support) :
    (cache' = cache ∧ ∃ p ∈ cache, p.2 = vw) ∨
      (cache' = (key, vw) :: cache ∧ vw ∈ (ProbComp.eval (compute key)).support) := by
  cases hfind : List.lookup key cache with
  | none =>
    simp only [Cslib.memoize, hfind, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
    obtain ⟨vw0, hvw0, heq⟩ := hmem
    cases heq
    exact Or.inr ⟨rfl, hvw0⟩
  | some p =>
    simp only [Cslib.memoize, hfind, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
    cases hmem
    exact Or.inl ⟨rfl, list_lookup_mem_snd key vw cache hfind⟩

private theorem length_encList_cons_pair (key : List Bool) (vw : List Bool × List Bool)
    (cache : NaorReingoldCache) :
    (naorReingoldCacheEncoding ((key, vw) :: cache)).length =
      2 * (2 * key.length + 1 + (encProd encBits encBits vw).length) + 1 +
        (naorReingoldCacheEncoding cache).length := by
  simp only [naorReingoldCacheEncoding, encList_cons, List.length_append,
    length_delimit, length_encProd, encBits_apply]

private theorem frontierOracle_step_preserve (G : PrimeOrderGroupFamily) (inLen : ℕ → ℕ)
    {cp dp cs ds : ℕ}
    (hpair_len : ∀ (n : ℕ) (d : G.Desc) (u v w : List Bool) pair,
      pair ∈ (ProbComp.eval (G.sampleNaorReingoldPair n d u v w)).support →
        (encProd encBits encBits pair).length ≤
          cp * ((encProd encUnary (encProd G.encDesc
            (encProd encBits (encProd encBits encBits))) (n, d, u, v, w)).length + 1) ^ dp)
    (hsuf : ∀ x : G.Desc × List Bool × List ℕ × List Bool,
      (G.naorReingoldWordSuffix x.1 x.2.1 x.2.2.1 x.2.2.2).length ≤
        cs *
          ((encProd G.encDesc (encProd encBits (encProd (encList encNat) encBits)) x).length + 1) ^
            ds)
    (caller : ((ℕ × G.DDHInput) × ℕ) × List ℕ) (req : Unit × List Bool)
    (cache : NaorReingoldCache) (raw : List Bool) (cache' : NaorReingoldCache)
    (hlen : req.2.length = inLen caller.1.1.2.secParam)
    (hmem : (raw, cache') ∈ (ProbComp.eval (G.naorReingoldFrontierOracle
      caller.1.1.2.secParam (inLen caller.1.1.2.secParam) caller.1.2 caller.1.1.2.groupParameters
      (G.encode _ caller.1.1.2.leftPublic) (G.encode _ caller.1.1.2.rightPublic)
      (G.encode _ caller.1.1.2.candidateShared) caller.2 req.2 cache)).support)
    (hinv : ∀ entry ∈ cache,
      (encProd encBits encBits entry.2).length ≤
        max 1 (max cp cs) * (4 * (encProd (encProd (encProd encUnary G.encDDHInput) encUnary)
          (encList encNat) caller).length + 4) ^ max 1 (max dp ds)) :
    (∀ entry ∈ cache',
      (encProd encBits encBits entry.2).length ≤
        max 1 (max cp cs) * (4 * (encProd (encProd (encProd encUnary G.encDDHInput) encUnary)
          (encList encNat) caller).length + 4) ^ max 1 (max dp ds)) ∧
    raw.length ≤ 8 * (max 1 (max cp cs) * (4 * ((encProd (encProd (encProd encUnary G.encDDHInput)
      encUnary) (encList encNat) caller).length + req.2.length) +
      2 * (max 1 (max cp cs) * (4 * ((encProd (encProd (encProd encUnary G.encDDHInput) encUnary)
        (encList encNat) caller).length + req.2.length) + 4) ^ max 1 (max dp ds)) + 8) ^
      max 1 (max dp ds) + ((encProd (encProd (encProd encUnary G.encDDHInput) encUnary)
        (encList encNat) caller).length + req.2.length) + 8) ∧
    (naorReingoldCacheEncoding cache').length ≤
      (naorReingoldCacheEncoding cache).length +
        8 * (max 1 (max cp cs) * (4 * ((encProd (encProd (encProd encUnary G.encDDHInput) encUnary)
          (encList encNat) caller).length + req.2.length) +
          2 * (max 1 (max cp cs) *
            (4 * ((encProd (encProd (encProd encUnary G.encDDHInput) encUnary)
            (encList encNat) caller).length + req.2.length) + 4) ^ max 1 (max dp ds)) + 8) ^
          max 1 (max dp ds) + ((encProd (encProd (encProd encUnary G.encDDHInput) encUnary)
            (encList encNat) caller).length + req.2.length) + 8) := by
  let callerEnc := encProd (encProd (encProd encUnary G.encDDHInput) encUnary) (encList encNat)
  let c₀ := max 1 (max cp cs)
  let d₀ := max 1 (max dp ds)
  let pairCap := c₀ * (4 * (callerEnc caller).length + 4) ^ d₀
  simp only [naorReingoldFrontierOracle, hlen, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
  obtain ⟨⟨vw, cache0⟩, hmem', heq⟩ := hmem
  cases heq
  have hddh_in : (encProd encUnary (encProd G.encDesc (encProd encBits (encProd encBits encBits)))
      (caller.1.1.2.secParam, caller.1.1.2.groupParameters, G.encode _ caller.1.1.2.leftPublic,
        G.encode _ caller.1.1.2.rightPublic, G.encode _ caller.1.1.2.candidateShared)).length ≤
      (G.encDDHInput caller.1.1.2).length + 4 := by
    simp [G.encDDHInput_apply, encProd, length_delimit]
  have ha_ddh : (G.encDDHInput caller.1.1.2).length ≤ (callerEnc caller).length := by
    dsimp only [callerEnc]; enc_len
  have hcaller_pos : 1 ≤ (callerEnc caller).length := by
    dsimp only [callerEnc]; enc_len
  have hvw_len : (encProd encBits encBits vw).length ≤ pairCap := by
    rcases memoize_pair_mem_case _ _ _ _ _ hmem' with ⟨_, p, hp, rfl⟩ | ⟨_, hvw⟩
    · exact hinv p hp
    · exact (hpair_len _ _ _ _ _ vw hvw).trans (Nat.mul_le_mul (le_trans (le_max_left _ _)
        (le_max_right _ _)) (Nat.pow_le_pow_left (by omega) _) |>.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (le_trans (le_max_left _ _) (le_max_right _ _)))))
  have hinv' : ∀ entry ∈ cache0, (encProd encBits encBits entry.2).length ≤ pairCap := by
    rcases memoize_pair_mem_case _ _ _ _ _ hmem' with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hinv
    · intro e he; rcases List.mem_cons.mp he with rfl | he' <;> [exact hvw_len; exact hinv e he']
  have hchild_len :
      (if req.2.getD caller.1.2 false = true then vw.2 else vw.1).length ≤ pairCap := by
    have h1 : vw.1.length ≤ (encProd encBits encBits vw).length := by enc_len
    have h2 : vw.2.length ≤ (encProd encBits encBits vw).length := by enc_len
    split_ifs <;> omega
  have hαs_len : (encList encNat caller.2).length ≤ (callerEnc caller).length := by
    dsimp only [callerEnc]; enc_len
  have hdesc_len : (G.encDesc caller.1.1.2.groupParameters).length ≤ (callerEnc caller).length := by
    have : (G.encDesc caller.1.1.2.groupParameters).length ≤
        (G.encDDHInput caller.1.1.2).length := by
      simp [G.encDDHInput_apply, encProd, length_delimit]; omega
    omega
  have hsuf_in : (encProd G.encDesc (encProd encBits (encProd (encList encNat) encBits))
      (caller.1.1.2.groupParameters, if req.2.getD caller.1.2 false = true then vw.2 else vw.1,
        caller.2, req.2.drop (caller.1.2 + 1))).length + 1 ≤
      4 * ((callerEnc caller).length + req.2.length) +
        2 * (c₀ * (4 * ((callerEnc caller).length + req.2.length) + 4) ^ d₀) + 8 := by
    simp only [length_encProd, encBits_apply, List.length_drop]
    have hp_le : pairCap ≤ c₀ * (4 * ((callerEnc caller).length + req.2.length) + 4) ^ d₀ :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    omega
  have hrep_le : (G.naorReingoldWordSuffix caller.1.1.2.groupParameters
      (if req.2.getD caller.1.2 false = true then vw.2 else vw.1)
      caller.2 (req.2.drop (caller.1.2 + 1))).length ≤
      8 * (c₀ * (4 * ((callerEnc caller).length + req.2.length) +
        2 * (c₀ * (4 * ((callerEnc caller).length + req.2.length) + 4) ^ d₀) + 8) ^ d₀ +
        ((callerEnc caller).length + req.2.length) + 8) := by
    refine (hsuf (caller.1.1.2.groupParameters,
      if req.2.getD caller.1.2 false = true then vw.2 else vw.1, caller.2,
      req.2.drop (caller.1.2 + 1))).trans ?_
    have hs1 := Nat.mul_le_mul (le_trans (le_max_right cp cs) (le_max_right 1 (max cp cs)))
      (Nat.pow_le_pow_left hsuf_in ds)
    have hbase : 0 < 4 * ((callerEnc caller).length + req.2.length) +
        2 * (c₀ * (4 * ((callerEnc caller).length + req.2.length) + 4) ^ d₀) + 8 :=
      Nat.add_pos_right _ (Nat.zero_lt_succ 7)
    have hs2 := Nat.mul_le_mul_left c₀
      (Nat.pow_le_pow_right hbase (le_trans (le_max_right dp ds) (le_max_right 1 (max dp ds))))
    change _ ≤ c₀ * _ ^ ds at hs1
    change _ ≤ c₀ * _ ^ d₀ at hs2
    omega
  have hcache_le : (naorReingoldCacheEncoding cache0).length ≤
      (naorReingoldCacheEncoding cache).length +
        8 * (c₀ * (4 * ((callerEnc caller).length + req.2.length) +
          2 * (c₀ * (4 * ((callerEnc caller).length + req.2.length) + 4) ^ d₀) + 8) ^ d₀ +
          ((callerEnc caller).length + req.2.length) + 8) := by
    rcases memoize_pair_mem_case _ _ _ _ _ hmem' with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Nat.le_add_right _ _
    · rw [length_encList_cons_pair]
      have htake : (req.2.take caller.1.2).length ≤ req.2.length := by
        rw [List.length_take]; exact min_le_right _ _
      have hp_le : pairCap ≤ c₀ * (4 * ((callerEnc caller).length + req.2.length) + 4) ^ d₀ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      have hj_le : c₀ * (4 * ((callerEnc caller).length + req.2.length) + 4) ^ d₀ ≤
          c₀ * (4 * ((callerEnc caller).length + req.2.length) +
            2 * (c₀ * (4 * ((callerEnc caller).length + req.2.length) + 4) ^ d₀) + 8) ^ d₀ :=
        Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left (by omega) d₀)
      have hpow_ge : 1 ≤ (4 * ((callerEnc caller).length + req.2.length) +
          2 * (c₀ * (4 * ((callerEnc caller).length + req.2.length) + 4) ^ d₀) + 8) ^ d₀ :=
        Nat.one_le_pow _ _ (by omega)
      have hc0_ge : 1 ≤ c₀ := le_max_left _ _
      have hmul_ge : 1 ≤ c₀ * (4 * ((callerEnc caller).length + req.2.length) +
          2 * (c₀ * (4 * ((callerEnc caller).length + req.2.length) + 4) ^ d₀) + 8) ^ d₀ :=
        Nat.mul_pos hc0_ge hpow_ge
      omega
  exact ⟨hinv', hrep_le, hcache_le⟩

private theorem isPPTOn_sampleNaorReingoldPair_local {G : PrimeOrderGroupFamily} :
    IsPPTOn
      (encProd encUnary (encProd G.encDesc (encProd encBits (encProd encBits encBits))))
      (encProd encBits encBits)
      (fun p => G.sampleNaorReingoldPair p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  realize_ppt [sampleNaorReingoldPair]

/-- `naorReingoldClockedDDHRunner` is uniform strict PPT on `(ℕ × F.DDHInput)`, with machine
architecture depending only on `(F, inLen, machine)`. -/
theorem isPPTOn_naorReingoldClockedDDHRunner {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) {inLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    IsPPTOn (encProd encUnary F.encDDHInput) encBool
      (F.naorReingoldClockedDDHRunner machine inLen) := by
  let Caller := ((ℕ × F.DDHInput) × ℕ) × List ℕ
  let callerEnc : Caller ↪ List Bool :=
    encProd (encProd (encProd encUnary F.encDDHInput) encUnary) (encList encNat)
  let inEnc : (Caller × (Unit × List Bool) × NaorReingoldCache) ↪ List Bool :=
    encProd callerEnc (encProd (encProd (encFinEnum Unit) encBits) naorReingoldCacheEncoding)
  obtain ⟨cp, dp, hpair_len⟩ := (isPPTOn_sampleNaorReingoldPair_local (G := F)).length_le
  obtain ⟨cs, ds, hsuf⟩ :=
    F.computableInPolyTime_naorReingoldWordSuffix.polyBounded_length.exists_le
  let c₀ := max 1 (max cp cs)
  let d₀ := max 1 (max dp ds)
  let resPoly : ℕ → ℕ :=
    fun L => 8 * (c₀ * (4 * L + 2 * (c₀ * (4 * L + 4) ^ d₀) + 8) ^ d₀ + L + 8)
  have hres : PolynomiallyBounded resPoly := by unfold resPoly; fun_prop
  have hddhQ : ComputableInPolyTime
      (fun q : Caller × (Unit × List Bool) × NaorReingoldCache => q.1.1.1.2)
      inEnc F.encDDHInput :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst callerEnc _)))
  let handler : Caller → Unit × List Bool → NaorReingoldCache →
      ProbComp (List Bool × NaorReingoldCache) :=
    fun a req cache => F.naorReingoldFrontierOracle a.1.1.2.secParam (inLen a.1.1.2.secParam)
      a.1.2 a.1.1.2.groupParameters (F.encode _ a.1.1.2.leftPublic)
      (F.encode _ a.1.1.2.rightPublic) (F.encode _ a.1.1.2.candidateShared) a.2 req.2 cache
  have hhandler : IsPPTOn inEnc (encProd encBits naorReingoldCacheEncoding)
      (fun q => handler q.1 q.2.1 q.2.2) := by
    dsimp only [handler]
    exact F.isPPTOn_naorReingoldFrontierOracle
      (F.encDDHInput_secParam_polyTime hddhQ)
      (hinLen.comp (F.encDDHInput_secParam_polyTime hddhQ))
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst callerEnc _)))
      (F.encDDHInput_groupParameters_polyTime hddhQ)
      (F.encDDHInput_leftPublic_polyTime hddhQ)
      (F.encDDHInput_rightPublic_polyTime hddhQ)
      (F.encDDHInput_candidateShared_polyTime hddhQ)
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst callerEnc _))
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.snd callerEnc _)))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd callerEnc _))
  refine isPPTOn_clockedDDHOuter (G := F) machine hinLen (handler := handler)
    (hhandler := hhandler)
    (fun a cache => ∀ entry ∈ cache,
      (encProd encBits encBits entry.2).length ≤ c₀ * (4 * (callerEnc a).length + 4) ^ d₀)
    (fun _ _ hmem => by simp at hmem) hres fun a req cache res hinv hres' => ?_
  by_cases hlen : req.2.length = inLen a.1.1.2.secParam
  · exact frontierOracle_step_preserve F inLen
      (fun n d u v w pair hp => hpair_len (n, d, u, v, w) pair hp)
      (fun x => by simpa [encBits_apply] using hsuf x) a req cache res.1 res.2 hlen hres' hinv
  · simp only [handler, naorReingoldFrontierOracle, hlen, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hres'
    cases hres'
    exact ⟨hinv, by simp, Nat.le_add_right _ _⟩

/-- `naorReingoldHashedClockedDDHRunner` is uniform strict PPT on `(ℕ × F.withSeed.DDHInput)`,
with machine architecture depending only on `(F, inLen, outLen, bound, machine)`. -/
theorem isPPTOn_naorReingoldHashedClockedDDHRunner {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) {inLen outLen : ℕ → ℕ} {bound : F.Desc → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hbound : ComputableInPolyTime bound F.encDesc encUnary) :
    IsPPTOn (encProd encUnary F.withSeed.encDDHInput) encBool
      (F.naorReingoldHashedClockedDDHRunner machine inLen outLen bound) := by
  let Caller := ((ℕ × F.withSeed.DDHInput) × ℕ) × List ℕ
  let callerEnc : Caller ↪ List Bool :=
    encProd (encProd (encProd encUnary F.withSeed.encDDHInput) encUnary) (encList encNat)
  let inEnc : (Caller × (Unit × List Bool) × NaorReingoldCache) ↪ List Bool :=
    encProd callerEnc (encProd (encProd (encFinEnum Unit) encBits) naorReingoldCacheEncoding)
  obtain ⟨cp, dp, hpair_len⟩ := (isPPTOn_sampleNaorReingoldPair_local (G := F.withSeed)).length_le
  obtain ⟨cs, ds, hsuf⟩ :=
    F.withSeed.computableInPolyTime_naorReingoldWordSuffix.polyBounded_length.exists_le
  have hkdf_full : ComputableInPolyTime
      (fun q : ℕ × (F.withSeed.Desc × List Bool) =>
        F.linearHashKDF (fun _ => outLen q.1) bound q.2)
      (encProd encUnary (encProd F.withSeed.encDesc encBits)) encBits := by
    let encQ : (ℕ × (F.withSeed.Desc × List Bool)) ↪ List Bool :=
      encProd encUnary (encProd F.withSeed.encDesc encBits)
    let encDs : F.withSeed.Desc ↪ List Bool := encProd F.encDesc encBits
    have hds_eq : F.withSeed.encDesc = encDs := rfl
    have hds : ComputableInPolyTime (fun q : ℕ × (F.withSeed.Desc × List Bool) => q.2.1)
        encQ encDs :=
      hds_eq ▸ (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd encUnary _)
    have hbd : ComputableInPolyTime (fun q : ℕ × (F.withSeed.Desc × List Bool) => bound q.2.1.1)
        encQ encUnary :=
      hbound.comp ((ComputableInPolyTime.fst F.encDesc encBits).comp hds)
    have hpad := ComputableInPolyTime.bitsPadWord hbd
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd encUnary _))
    have hwh := BitString.LinearHash.computableInPolyTime_wordHash
      (houtLen.comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.snd F.encDesc encBits).comp hds) hpad
    exact hwh.of_enc_eq fun _ => rfl
  obtain ⟨ck, dk, hkd⟩ := hkdf_full.polyBounded_length.exists_le
  obtain ⟨cb, db, hbd⟩ := hbound.polyBounded_length.exists_le
  let c₁ := max 1 (max cp cs)
  let d₁ := max 1 (max dp ds)
  let pairCap (a : Caller) : ℕ := c₁ * (4 * (callerEnc a).length + 4) ^ d₁
  let kdfPoly (L : ℕ) : ℕ :=
    ck * (4 * L + 2 * (cb * (L + 1) ^ db + 1) + 8) ^ dk +
      8 * (c₁ * (4 * L + 2 * (c₁ * (4 * L + 4) ^ d₁) + 8) ^ d₁ + L + 8)
  have hres : PolynomiallyBounded kdfPoly := by unfold kdfPoly; fun_prop
  have hddhQ : ComputableInPolyTime
      (fun q : Caller × (Unit × List Bool) × NaorReingoldCache => q.1.1.1.2)
      inEnc F.withSeed.encDDHInput :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst callerEnc _)))
  let handler : Caller → Unit × List Bool → NaorReingoldCache →
      ProbComp (List Bool × NaorReingoldCache) :=
    fun a req cache => F.naorReingoldHashedFrontierOracle inLen outLen bound
      a.1.1.2.secParam a.1.2 a.1.1.2.groupParameters (F.encode _ a.1.1.2.leftPublic)
      (F.encode _ a.1.1.2.rightPublic) (F.encode _ a.1.1.2.candidateShared) a.2 req.2 cache
  have hhandler : IsPPTOn inEnc (encProd encBits naorReingoldCacheEncoding)
      (fun q => handler q.1 q.2.1 q.2.2) := by
    dsimp only [handler, naorReingoldHashedFrontierOracle]
    have hfront : IsPPTOn inEnc (encProd encBits naorReingoldCacheEncoding)
        (fun q => F.withSeed.naorReingoldFrontierOracle q.1.1.1.2.secParam
          (inLen q.1.1.1.2.secParam) q.1.1.2 q.1.1.1.2.groupParameters
          (F.encode _ q.1.1.1.2.leftPublic) (F.encode _ q.1.1.1.2.rightPublic)
          (F.encode _ q.1.1.1.2.candidateShared) q.1.2 q.2.1.2 q.2.2) :=
      F.withSeed.isPPTOn_naorReingoldFrontierOracle
        (F.withSeed.encDDHInput_secParam_polyTime hddhQ)
        (hinLen.comp (F.withSeed.encDDHInput_secParam_polyTime hddhQ))
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst callerEnc _)))
        (F.withSeed.encDDHInput_groupParameters_polyTime hddhQ)
        (F.withSeed.encDDHInput_leftPublic_polyTime hddhQ)
        (F.withSeed.encDDHInput_rightPublic_polyTime hddhQ)
        (F.withSeed.encDDHInput_candidateShared_polyTime hddhQ)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst callerEnc _))
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.snd callerEnc _)))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd callerEnc _))
    have hpost : ComputableInPolyTime
        (fun p : (Caller × (Unit × List Bool) × NaorReingoldCache) ×
            (List Bool × NaorReingoldCache) =>
          (F.linearHashKDF (fun _ => outLen p.1.1.1.1.2.secParam) bound
            (p.1.1.1.1.2.groupParameters, p.2.1.take (bound p.1.1.1.1.2.groupParameters.1)),
          p.2.2))
        (encProd inEnc (encProd encBits naorReingoldCacheEncoding))
        (encProd encBits naorReingoldCacheEncoding) := by
      have hsec : ComputableInPolyTime
          (fun p : (Caller × (Unit × List Bool) × NaorReingoldCache) ×
              (List Bool × NaorReingoldCache) => p.1.1.1.1.2.secParam)
          (encProd inEnc (encProd encBits naorReingoldCacheEncoding)) encUnary :=
        (F.withSeed.encDDHInput_secParam_polyTime hddhQ).comp (ComputableInPolyTime.fst _ _)
      have hgp : ComputableInPolyTime
          (fun p : (Caller × (Unit × List Bool) × NaorReingoldCache) ×
              (List Bool × NaorReingoldCache) => p.1.1.1.1.2.groupParameters)
          (encProd inEnc (encProd encBits naorReingoldCacheEncoding)) F.withSeed.encDesc :=
        (F.withSeed.encDDHInput_groupParameters_polyTime hddhQ).comp (ComputableInPolyTime.fst _ _)
      have enc_gp : F.withSeed.encDesc = encProd F.encDesc encBits := rfl
      have hgp_pair : ComputableInPolyTime
          (fun p : (Caller × (Unit × List Bool) × NaorReingoldCache) ×
              (List Bool × NaorReingoldCache) => p.1.1.1.1.2.groupParameters)
          (encProd inEnc (encProd encBits naorReingoldCacheEncoding))
          (encProd F.encDesc encBits) := enc_gp ▸ hgp
      have hraw : ComputableInPolyTime
          (fun p : (Caller × (Unit × List Bool) × NaorReingoldCache) ×
              (List Bool × NaorReingoldCache) => p.2.1)
          (encProd inEnc (encProd encBits naorReingoldCacheEncoding)) encBits :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have htake := ComputableInPolyTime.bitsTakeWithInput hraw
        (hbound.comp ((ComputableInPolyTime.fst F.encDesc encBits).comp hgp_pair))
      have hk := hkdf_full.comp (hsec.prod (hgp.prod htake))
      exact (hk.prod ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl
    have hmap := IsPPTOn.map_with
      (f := fun a res =>
        (F.linearHashKDF (fun _ => outLen a.1.1.1.2.secParam) bound
          (a.1.1.1.2.groupParameters, res.1.take (bound a.1.1.1.2.groupParameters.1)), res.2))
      hfront hpost
    have hcond : ComputableInPolyTime
        (fun q : Caller × (Unit × List Bool) × NaorReingoldCache =>
          decide (q.2.1.2.length = inLen q.1.1.1.2.secParam))
        inEnc encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.length_bits_comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd callerEnc _))))
        (hinLen.comp (F.withSeed.encDDHInput_secParam_polyTime hddhQ))
    have helse : IsPPTOn inEnc (encProd encBits naorReingoldCacheEncoding)
        (fun q => pure ([], q.2.2)) :=
      ((ComputableInPolyTime.const ([] : List Bool)).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd callerEnc _))).isPPTOn
    refine (IsPPTOn.ite hcond hmap helse).congr fun q => ?_
    dsimp only
    split_ifs <;> simp [ProbComp.eval_map, ProbComp.eval_pure]
  refine isPPTOn_clockedDDHOuter (G := F.withSeed) machine hinLen
    (handler := handler) (hhandler := hhandler)
    (fun a cache => ∀ entry ∈ cache, (encProd encBits encBits entry.2).length ≤ pairCap a)
    (fun _ _ hmem => by simp at hmem) hres fun a req cache res hinv hres' => ?_
  dsimp only [handler, naorReingoldHashedFrontierOracle] at hres'
  by_cases hlen : req.2.length = inLen a.1.1.2.secParam
  · simp only [hlen, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hres'
    rcases hres' with ⟨⟨raw, cache''⟩, hfront_mem, rfl⟩
    have hstep := frontierOracle_step_preserve F.withSeed inLen
      (fun n d u v w pair hp => hpair_len (n, d, u, v, w) pair hp)
      (fun x => by simpa [encBits_apply] using hsuf x) a req cache raw cache'' hlen hfront_mem
      hinv
    have hkd_le : (F.linearHashKDF (fun _ => outLen a.1.1.2.secParam) bound
        (a.1.1.2.groupParameters, raw.take (bound a.1.1.2.groupParameters.1))).length ≤
        kdfPoly ((callerEnc a).length + req.2.length) := by
      have ha_ddh : (F.withSeed.encDDHInput a.1.1.2).length ≤ (callerEnc a).length := by
        change (F.withSeed.encDDHInput a.1.1.2).length ≤
          (encProd (encProd (encProd encUnary F.withSeed.encDDHInput) encUnary)
            (encList encNat) a).length
        simp only [length_encProd]
        omega
      have hn_le : a.1.1.2.secParam ≤ (callerEnc a).length := by
        have : a.1.1.2.secParam ≤ (F.withSeed.encDDHInput a.1.1.2).length := by
          simp [F.withSeed.encDDHInput_apply, encProd, length_delimit]; omega
        omega
      have hds_le : (F.withSeed.encDesc a.1.1.2.groupParameters).length ≤ (callerEnc a).length := by
        have : (F.withSeed.encDesc a.1.1.2.groupParameters).length ≤
            (F.withSeed.encDDHInput a.1.1.2).length := by
          simp [F.withSeed.encDDHInput_apply, encProd, length_delimit]; omega
        omega
      have hd1_le : (F.encDesc a.1.1.2.groupParameters.1).length ≤ (callerEnc a).length :=
        (withSeed_encDesc_length_ge F _ _).trans hds_le
      have hbd1 := hbd a.1.1.2.groupParameters.1
      simp only [encUnary_apply, List.length_replicate] at hbd1
      have htake_le : (raw.take (bound a.1.1.2.groupParameters.1)).length ≤
          cb * ((callerEnc a).length + req.2.length + 1) ^ db := by
        rw [List.length_take]
        exact (min_le_left _ _).trans (hbd1.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
      have hk := hkd (a.1.1.2.secParam, a.1.1.2.groupParameters,
        raw.take (bound a.1.1.2.groupParameters.1))
      simp only [encBits_apply, length_encProd, encUnary_apply, List.length_replicate] at hk
      refine hk.trans ?_
      have hlen_ds :
          (F.withSeed.encDesc a.1.1.2.groupParameters).length =
            2 * (F.encDesc a.1.1.2.groupParameters.1).length + 1 +
              a.1.1.2.groupParameters.2.length := by
        change (encProd F.encDesc encBits a.1.1.2.groupParameters).length = _
        simp only [length_encProd, encBits_apply]
      have hk_arg :
          2 * a.1.1.2.secParam + 1 +
            (2 * (2 * (F.encDesc a.1.1.2.groupParameters.1).length + 1 +
              a.1.1.2.groupParameters.2.length) + 1 +
            (List.take (bound a.1.1.2.groupParameters.1) raw).length) + 1 ≤
          4 * ((callerEnc a).length + req.2.length) +
            2 * (cb * ((callerEnc a).length + req.2.length + 1) ^ db + 1) + 8 := by omega
      dsimp only [kdfPoly]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk_arg dk)).trans (Nat.le_add_right _ _)
    exact ⟨hstep.1, hkd_le, hstep.2.2.trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)⟩
  · simp only [hlen, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres'
    cases hres'
    exact ⟨hinv, by simp, Nat.le_add_right _ _⟩

/-- Parameter-independent `(C, D)` runtime bound for `naorReingoldClockedDDHRunner` on
`ComputesInTimeOn (encProd encUnary F.encDDHInput) encBool`. -/
theorem exists_computesInTimeOn_naorReingoldClockedDDHRunner {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Unit) {inLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    ∃ C D, ComputesInTimeOn (encProd encUnary F.encDDHInput) encBool
      (fun p => C * ((encProd encUnary F.encDDHInput p).length + 1) ^ D)
      (F.naorReingoldClockedDDHRunner machine inLen) := by
  obtain ⟨t, ht, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
    (F.isPPTOn_naorReingoldClockedDDHRunner machine hinLen)
  obtain ⟨C, D, hle⟩ := ht.exists_le
  exact ⟨C, D, hcomp.mono hle⟩

/-- Parameter-independent finite-control profile for `naorReingoldClockedDDHRunner`. -/
theorem exists_withinControlProfile_naorReingoldClockedDDHRunner {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Unit) {inLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    ∃ prof : ControlTime.ControlProfile, PolynomiallyBounded prof.profile ∧
      ∀ n, ControlTime.WithinControlProfile (encProd encUnary F.encDDHInput) encBool n prof
        (F.naorReingoldClockedDDHRunner machine inLen) :=
  ControlTime.exists_withinControlProfile_of_isPPTOn
    (F.isPPTOn_naorReingoldClockedDDHRunner machine hinLen)

/-- Exact distributional equivalence between `naorReingoldMachineToDDHDistinguisher` (at any
halting clock `T ≤ clock`) and `F.naorReingoldToDDHDistinguisher`. -/
theorem eval_naorReingoldMachineToDDHDistinguisher_eq
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (inLen : ℕ → ℕ) (clock : ℕ → F.Desc → ℕ) (adversary : OracleDistinguisher)
    (T : ℕ → ℕ → ℕ) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d)
    (hT : ∀ (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle (encBool <$> adversary n (F.encDesc d)) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle (T n (F.encDesc d).length)
            (encProd encUnary encBits (n, F.encDesc d))) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machine.runOracleConfigFrom (T n (F.encDesc d).length)
            (machine.initialConfig (encProd encUnary encBits (n, F.encDesc d)))) s).support,
        final.1.tapes.state = none)
    (hle : T n (F.encDesc d).length ≤ clock n d) :
    ProbComp.eval (F.naorReingoldMachineToDDHDistinguisher machine inLen clock n d u v w) =
      ProbComp.eval (F.naorReingoldToDDHDistinguisher inLen adversary n d u v w) := by
  simp only [naorReingoldMachineToDDHDistinguisher, naorReingoldClockedDDHRunner,
    naorReingoldToDDHDistinguisher, naorReingoldDescToDDHDistinguisher, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun level => ?_)
  split_ifs
  · simp only [ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun αs => ?_)
    simp only [ProbComp.eval_pure, ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith]
    let oracle : Unit × List Bool → StateT NaorReingoldCache PMF (List Bool) :=
      fun req st => ProbComp.eval (F.naorReingoldFrontierOracle n (inLen n) level d
        (F.encode d u) (F.encode d v) (F.encode d w) αs req.2 st)
    obtain ⟨hlaw, hhalt⟩ := hT NaorReingoldCache oracle []
    have hpad : ProbOracleComp.runWith oracle (machine.runOracle (clock n d)
          (encProd encUnary encBits (n, F.encDesc d))) [] =
        ProbOracleComp.runWith oracle (machine.runOracle (T n (F.encDesc d).length)
          (encProd encUnary encBits (n, F.encDesc d))) [] := by
      rw [MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
        MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted machine oracle _ hle [] hhalt]
    rw [hpad, ← hlaw, ProbOracleComp.runWith_map, PMF.bind_map, ← PMF.monad_map_eq_map,
      ← bind_pure_comp]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_def, Prod.map_fst,
      nrBoolDecode_encBool, oracle]
  · rfl

/-- Exact distributional equivalence between `naorReingoldHashedMachineToDDHDistinguisher` (at any
halting clock `T ≤ clock`) and `F.naorReingoldHashedToDDHDistinguisher`. -/
theorem eval_naorReingoldHashedMachineToDDHDistinguisher_eq
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ) (clock : ℕ → F.withSeed.Desc → ℕ)
    (adversary : OracleDistinguisher) (T : ℕ → ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (u v w : F.Carrier d)
    (hT : ∀ (ds : F.withSeed.Desc) (_ : ds.1 = d) (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle (encBool <$> adversary n (F.withSeed.encDesc ds)) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle (T n (F.withSeed.encDesc ds).length)
            (encProd encUnary encBits (n, F.withSeed.encDesc ds))) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machine.runOracleConfigFrom (T n (F.withSeed.encDesc ds).length)
            (machine.initialConfig
              (encProd encUnary encBits (n, F.withSeed.encDesc ds)))) s).support,
        final.1.tapes.state = none)
    (hle : ∀ ds : F.withSeed.Desc, ds.1 = d → T n (F.withSeed.encDesc ds).length ≤ clock n ds) :
    ProbComp.eval
        (F.naorReingoldHashedMachineToDDHDistinguisher machine inLen outLen bound clock n d u v w) =
      ProbComp.eval
        (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary n d u v w) := by
  simp only [naorReingoldHashedMachineToDDHDistinguisher, naorReingoldHashedToDDHDistinguisher,
    seededDDHDistinguisher, naorReingoldHashedClockedDDHRunner, naorReingoldDescToDDHDistinguisher,
    ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun seed => ?_)
  refine congrArg (PMF.bind _) (funext fun level => ?_)
  split_ifs
  · simp only [ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun αs => ?_)
    simp only [ProbComp.eval_pure, ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith]
    let ds : F.withSeed.Desc := (d, seed)
    let oracle : Unit × List Bool → StateT NaorReingoldCache PMF (List Bool) :=
      fun req st => ProbComp.eval (F.naorReingoldHashedFrontierOracle inLen outLen bound n level
        ds (F.encode d u) (F.encode d v) (F.encode d w) αs req.2 st)
    obtain ⟨hlaw, hhalt⟩ := hT ds rfl NaorReingoldCache oracle []
    have hpad : ProbOracleComp.runWith oracle (machine.runOracle (clock n ds)
          (encProd encUnary encBits (n, F.withSeed.encDesc ds))) [] =
        ProbOracleComp.runWith oracle (machine.runOracle (T n (F.withSeed.encDesc ds).length)
          (encProd encUnary encBits (n, F.withSeed.encDesc ds))) [] := by
      rw [MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
        MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted machine oracle _
          (hle ds rfl) [] hhalt]
    have hinterp_eq :
        ProbOracleComp.runWith
          (fun req st => ProbComp.eval (F.withSeed.naorReingoldFrontierOracle n (inLen n) level
            ds (F.withSeed.encode ds u) (F.withSeed.encode ds v) (F.withSeed.encode ds w)
            αs req.2 st))
          (F.hashedAdvGroup inLen outLen bound adversary n ds) [] =
        ProbOracleComp.runWith oracle (adversary n (F.withSeed.encDesc ds)) [] := by
      rw [← ProbOracleComp.eval_run_interpret_eq_runWith,
        ← ProbOracleComp.eval_run_interpret_eq_runWith]
      congr 2
      unfold hashedAdvGroup
      rw [OracleComp.interpret_interpret]
      congr 1
      funext q
      cases q with
      | inl r =>
        simp [OracleComp.sumHandler, ProbOracleComp.sample, ProbComp.unifFin]
      | inr req =>
        funext st
        dsimp only [oracle, ds, OracleComp.sumHandler, Function.comp_apply]
        unfold naorReingoldHashedFrontierOracle
        by_cases hq : req.2.length = inLen n
        · simp only [hq, ↓reduceIte, OracleComp.interpret_map, ProbOracleComp.interpret_query]
          dsimp only [Functor.map, StateT.map, Bind.bind, StateT.bind, Pure.pure, StateT.pure]
          dsimp
          simp
        · simp only [hq, ↓reduceIte]
          rfl
    rw [hpad, ← hlaw, ProbOracleComp.runWith_map, PMF.bind_map, hinterp_eq,
      ← PMF.monad_map_eq_map, ← bind_pure_comp]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_def, Prod.map_fst,
      nrBoolDecode_encBool]
  · rfl

private theorem ddhGame_eq_of_eval_eq (setup : ℕ → PMF F.Desc)
    {d1 d2 : F.DDHDistinguisher} (n : ℕ)
    (heval : ∀ d ∈ (setup n).support, ∀ u v w,
      ProbComp.eval (d1 n d u v w) = ProbComp.eval (d2 n d u v w)) :
    Game.advantage (F.ddhRealGame setup d1 n) (F.ddhRandomGame setup d1 n) =
      Game.advantage (F.ddhRealGame setup d2 n) (F.ddhRandomGame setup d2 n) := by
  have hr : F.ddhRealGame setup d1 n = F.ddhRealGame setup d2 n := by
    simp only [ddhRealGame, Game.withSetup, eval_ddhRealExperiment]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun b _ =>
      heval d hd (a • F.generator d) (b • F.generator d) ((a * b) • F.generator d)
  have hl : F.ddhRandomGame setup d1 n = F.ddhRandomGame setup d2 n := by
    simp only [ddhRandomGame, Game.withSetup, eval_ddhRandomExperiment]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ =>
      heval d hd (a • F.generator d) (b • F.generator d) (c • F.generator d)
  rw [hr, hl]

/-- **Fixed-budget unpacked concrete `(t, q, ε)` DDH reduction from `ComputesOracleInTime`:**
given any fixed-machine oracle adversary `ComputesOracleInTime encBool T adversary`, there exist
parameter- and budget-independent runtime constants `(C₀, D₀)` such that at any fixed security
parameter `n` and any step cap `B` bounding `T` on `(setup n).support`, an explicit
`ddh : F.DDHDistinguisher` runs in time `C₀ * (|F.encDDHInput x| + B + 1) ^ D₀` (`ComputesInTimeOn`)
and upper-bounds the `naorReingoldProbRealGame` advantage via `nrGroupProbConcreteError`. -/
theorem exists_naorReingoldFixedBudgetDDH_of_computesOracleInTime
    (setup : ℕ → PMF F.Desc) {inLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {T : ℕ → ℕ → ℕ} {adversary : OracleDistinguisher}
    (hadv : ComputesOracleInTime encBool T adversary) :
    ∃ C₀ D₀, ∀ (n B Q descMin qMin : ℕ), 0 < qMin →
      (∀ d ∈ (setup n).support, qMin ≤ F.order d) →
      (∀ d ∈ (setup n).support, descMin ≤ (F.encDesc d).length) →
      (∀ d ∈ (setup n).support, T n (F.encDesc d).length ≤ B) →
      (∀ d ∈ (setup n).support, (adversary n (F.encDesc d)).IsQueryBounded Q) →
      ∃ ddh : F.DDHDistinguisher,
        ComputesInTimeOn F.encDDHInput encBool
          (fun x => C₀ * ((F.encDDHInput x).length + B + 1) ^ D₀)
          (fun x =>
            ddh x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) ∧
        Game.advantage
          (F.naorReingoldProbRealGame setup inLen adversary n)
          (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
          nrGroupProbConcreteError (inLen n) n
            (Game.advantage (F.ddhRealGame setup ddh n) (F.ddhRandomGame setup ddh n))
            (nrDDHSamplingTerm (inLen n) Q descMin n) (1 / (qMin : ℝ≥0)) := by
  obtain ⟨_, k, Control, hfin, machine, hrun⟩ := hadv
  let _ := hfin
  obtain ⟨C, D, hcomp⟩ := F.exists_computesInTimeOn_naorReingoldClockedDDHRunner machine hinLen
  refine ⟨28 + C * 2 ^ D, max 1 D, fun n B Q descMin qMin hq0 hq hdesc hB hQ => ?_⟩
  let ddh := F.naorReingoldMachineToDDHDistinguisher machine inLen (fun _ _ => B)
  refine ⟨ddh, ?_, ?_⟩
  · have hprep := ComputesInTimeOn.prependConst encUnary F.encDDHInput B
    have hbind := hprep.bind hcomp
      (t₂' := fun x => C * (2 * ((F.encDDHInput x).length + B + 1)) ^ D)
      fun x p hp => by
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
        subst hp
        refine Nat.mul_le_mul_left C (Nat.pow_le_pow_left ?_ D)
        simp only [length_encProd, encUnary_apply, List.length_replicate]
        omega
    have hmono : ComputesInTimeOn F.encDDHInput encBool
        (fun x => (28 + C * 2 ^ D) * ((F.encDDHInput x).length + B + 1) ^ max 1 D)
        (fun x => do let p ← pure (B, x); F.naorReingoldClockedDDHRunner machine inLen p) := by
      refine hbind.mono fun x => ?_
      have hlin : (F.encDDHInput x).length + B + 1 ≤
          ((F.encDDHInput x).length + B + 1) ^ max 1 D := by
        simpa only [pow_one] using Nat.pow_le_pow_right
          (by omega : 0 < (F.encDDHInput x).length + B + 1) (le_max_left 1 D)
      have hpow : ((F.encDDHInput x).length + B + 1) ^ D ≤
          ((F.encDDHInput x).length + B + 1) ^ max 1 D :=
        Nat.pow_le_pow_right (by omega) (le_max_right 1 D)
      calc 2 * (2 * (2 * (encUnary B).length + 3) + 2 + (2 * (F.encDDHInput x).length + 4)) +
            C * (2 * ((F.encDDHInput x).length + B + 1)) ^ D + 4
          = 8 * B + 4 * (F.encDDHInput x).length + 28 +
            C * 2 ^ D * ((F.encDDHInput x).length + B + 1) ^ D := by
              rw [show (2 * ((F.encDDHInput x).length + B + 1)) ^ D =
                2 ^ D * ((F.encDDHInput x).length + B + 1) ^ D from mul_pow _ _ D]
              simp only [encUnary_apply, List.length_replicate]
              ring
        _ ≤ 28 * ((F.encDDHInput x).length + B + 1) ^ max 1 D +
            C * 2 ^ D * ((F.encDDHInput x).length + B + 1) ^ max 1 D := by
              refine Nat.add_le_add ?_ (Nat.mul_le_mul_left (C * 2 ^ D) hpow)
              exact (show 8 * B + 4 * (F.encDDHInput x).length + 28 ≤
                28 * ((F.encDDHInput x).length + B + 1) by omega).trans
                (Nat.mul_le_mul_left 28 hlin)
        _ = (28 + C * 2 ^ D) * ((F.encDDHInput x).length + B + 1) ^ max 1 D := by ring
    exact hmono.congr fun x => by
      rcases x with ⟨⟨n, d, u, v⟩, w⟩
      simp only [ddh, naorReingoldMachineToDDHDistinguisher, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind]
  · have heq := F.ddhGame_eq_of_eval_eq setup n fun d hd u v w =>
      F.eval_naorReingoldMachineToDDHDistinguisher_eq machine inLen (fun _ _ => B) adversary
        T n d u v w (fun State oracle s => hrun (n, F.encDesc d) State oracle s) (hB d hd)
    rw [heq]
    exact F.advantage_naorReingoldProbGame_concrete_le setup inLen adversary n Q descMin qMin
      hq0 hq hdesc hQ

/-- **Uniform polynomial-clocked `(t, q, ε)` DDH reduction from `ComputesOracleInTime`:**
whenever a fixed-machine `ComputesOracleInTime encBool T adversary` is bounded by a
`ComputableInPolyTime` clock envelope `clock` (in particular, whenever `T` is `PolyBounded`), a
single DDH distinguisher `ddh` simultaneously satisfies `ddh.IsPPT`, `F.WithinDDHControl n prof ddh`
for a single `n`-independent `prof` (`PolynomiallyBounded prof.profile`), an explicit polynomial
`ComputesInTimeOn`, and the concrete `nrGroupProbConcreteError` bound for all `n`. -/
theorem exists_naorReingoldUniformDDH_of_computesOracleInTime
    (setup : ℕ → PMF F.Desc) {inLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {T : ℕ → ℕ → ℕ} {clock : ℕ → F.Desc → ℕ} {adversary : OracleDistinguisher}
    (hadv : ComputesOracleInTime encBool T adversary)
    (hclock_poly : ComputableInPolyTime (fun p : ℕ × F.Desc => clock p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hle : ∀ n, ∀ d ∈ (setup n).support, T n (F.encDesc d).length ≤ clock n d) :
    ∃ (ddh : F.DDHDistinguisher) (prof : ControlTime.ControlProfile) (C D : ℕ),
      ddh.IsPPT ∧ PolynomiallyBounded prof.profile ∧
      (∀ n, F.WithinDDHControl n prof ddh) ∧
      ComputesInTimeOn F.encDDHInput encBool
        (fun x => C * ((F.encDDHInput x).length + 1) ^ D)
        (fun x => ddh x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) ∧
      ∀ n Q descMin qMin, 0 < qMin →
        (∀ d ∈ (setup n).support, qMin ≤ F.order d) →
        (∀ d ∈ (setup n).support, descMin ≤ (F.encDesc d).length) →
        (∀ d ∈ (setup n).support, (adversary n (F.encDesc d)).IsQueryBounded Q) →
        Game.advantage
          (F.naorReingoldProbRealGame setup inLen adversary n)
          (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
          nrGroupProbConcreteError (inLen n) n
            (Game.advantage (F.ddhRealGame setup ddh n) (F.ddhRandomGame setup ddh n))
            (nrDDHSamplingTerm (inLen n) Q descMin n) (1 / (qMin : ℝ≥0)) := by
  obtain ⟨_, k, Control, hfin, machine, hrun⟩ := hadv
  let _ := hfin
  let ddh := F.naorReingoldMachineToDDHDistinguisher machine inLen clock
  have hprep : ComputableInPolyTime (fun x : F.DDHInput => (clock x.secParam x.groupParameters, x))
      F.encDDHInput (encProd encUnary F.encDDHInput) :=
    (hclock_poly.comp ((F.encDDHInput_secParam_polyTime .id').prod
      (F.encDDHInput_groupParameters_polyTime .id'))).prod .id'
  have hppt_on : IsPPTOn F.encDDHInput encBool
      (fun x => ddh x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) :=
    (F.isPPTOn_naorReingoldClockedDDHRunner machine hinLen).preprocess hprep
  have hppt : ddh.IsPPT := hppt_on
  obtain ⟨prof, hprof_poly, hprof_within⟩ :=
    ControlTime.exists_withinControlProfile_of_isPPTOn hppt_on
  obtain ⟨t, ht, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hppt_on
  obtain ⟨C, D, hCD⟩ := ht.exists_le
  refine ⟨ddh, prof, C, D, hppt, hprof_poly, hprof_within, hcomp.mono hCD,
    fun n Q descMin qMin hq0 hq hdesc hQ => ?_⟩
  have heq := F.ddhGame_eq_of_eval_eq setup n fun d hd u v w =>
    F.eval_naorReingoldMachineToDDHDistinguisher_eq machine inLen clock adversary T n d u v w
      (fun State oracle s => hrun (n, F.encDesc d) State oracle s) (hle n d hd)
  rw [heq]
  exact F.advantage_naorReingoldProbGame_concrete_le setup inLen adversary n Q descMin qMin
    hq0 hq hdesc hQ

/-- **Uniform polynomial-clocked `(t, q, ε)` DDH reduction for hashed Naor–Reingold:**
analogous to `exists_naorReingoldUniformDDH_of_computesOracleInTime` for
`naorReingoldHashedProbRealGame` against `naorReingoldHashedIdealGame`. -/
theorem exists_naorReingoldHashedUniformDDH_of_computesOracleInTime
    (setup : ℕ → PMF F.Desc) {inLen outLen : ℕ → ℕ} {bound : F.Desc → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hbound_poly : ComputableInPolyTime bound F.encDesc encUnary)
    {T : ℕ → ℕ → ℕ} {clock : ℕ → F.withSeed.Desc → ℕ} {adversary : OracleDistinguisher}
    (hadv : ComputesOracleInTime encBool T adversary)
    (hclock_poly : ComputableInPolyTime (fun p : ℕ × F.withSeed.Desc => clock p.1 p.2)
      (encProd encUnary F.withSeed.encDesc) encUnary)
    (hle : ∀ n ds, ds.1 ∈ (setup n).support → T n (F.withSeed.encDesc ds).length ≤ clock n ds) :
    ∃ (ddh : F.DDHDistinguisher) (prof : ControlTime.ControlProfile) (C D : ℕ),
      ddh.IsPPT ∧ PolynomiallyBounded prof.profile ∧
      (∀ n, F.WithinDDHControl n prof ddh) ∧
      ComputesInTimeOn F.encDDHInput encBool
        (fun x => C * ((F.encDDHInput x).length + 1) ^ D)
        (fun x => ddh x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) ∧
      ∀ n Q descMin qMin, 0 < qMin →
        (∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d) →
        (∀ d ∈ (setup n).support, qMin ≤ F.order d) →
        (∀ d ∈ (setup n).support, descMin ≤ (F.encDesc d).length) →
        (∀ d ∈ (setup n).support,
          ∀ seed : BitString (outLen n * (2 * bound d + 1)),
            (adversary n (F.withSeed.encDesc (d, List.ofFn seed))).IsQueryBounded Q) →
        Game.advantage
          (F.naorReingoldHashedProbRealGame setup inLen outLen bound adversary n)
          (F.naorReingoldHashedIdealGame setup inLen outLen bound adversary n) ≤
          nrHashedProbConcreteError (inLen n) (outLen n) Q qMin n
            (Game.advantage (F.ddhRealGame setup ddh n) (F.ddhRandomGame setup ddh n))
            (nrDDHSamplingTerm (inLen n) Q descMin n) := by
  obtain ⟨_, k, Control, hfin, machine, hrun⟩ := hadv
  let _ := hfin
  let ddh := F.naorReingoldHashedMachineToDDHDistinguisher machine inLen outLen bound clock
  have hprep : ComputableInPolyTime
      (fun x : F.withSeed.DDHInput => (clock x.secParam x.groupParameters, x))
      F.withSeed.encDDHInput (encProd encUnary F.withSeed.encDDHInput) :=
    (hclock_poly.comp ((F.withSeed.encDDHInput_secParam_polyTime .id').prod
      (F.withSeed.encDDHInput_groupParameters_polyTime .id'))).prod .id'
  let seedDDH : F.withSeed.DDHDistinguisher := fun n ds u v w =>
    F.naorReingoldHashedClockedDDHRunner machine inLen outLen bound
      (clock n ds, (⟨⟨n, ds, u, v⟩, w⟩ : F.withSeed.DDHInput))
  have hseed_ppt : seedDDH.IsPPT :=
    (F.isPPTOn_naorReingoldHashedClockedDDHRunner machine hinLen houtLen hbound_poly).preprocess
      hprep
  have hppt : ddh.IsPPT :=
    F.isPPT_seededDDHDistinguisher (F.computableInPolyTime_linearHashSeedLen houtLen hbound_poly)
      hseed_ppt
  obtain ⟨prof, hprof_poly, hprof_within⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hppt
  obtain ⟨t, ht, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hppt
  obtain ⟨C, D, hCD⟩ := ht.exists_le
  refine ⟨ddh, prof, C, D, hppt, hprof_poly, hprof_within, hcomp.mono hCD,
    fun n Q descMin qMin hq0 hbound hq hdesc hQ => ?_⟩
  have heq := F.ddhGame_eq_of_eval_eq setup n fun d hd u v w =>
    F.eval_naorReingoldHashedMachineToDDHDistinguisher_eq machine inLen outLen bound clock
      adversary T n d u v w
      (fun ds _ State oracle s => hrun (n, F.withSeed.encDesc ds) State oracle s)
      (fun ds hds => hle n ds (hds ▸ hd))
  rw [heq]
  exact F.advantage_naorReingoldHashedProbGame_concrete_le setup inLen outLen bound adversary n
    Q descMin qMin hq0 hbound hq hdesc hQ

end ConcreteOverhead

/-! ### 3. `Game.IndistinguishableWithin` and Asymptotic Recovery -/

section IndistinguishableWithinSection

/-- Caller-supplied query-budget predicate over group descriptors drawn from `setup n`. -/
@[expose] def WithinNRGroupQueries (setup : ℕ → PMF F.Desc) :
    ℕ → ℕ → OracleDistinguisher → Prop :=
  fun n Q adversary => ∀ d ∈ (setup n).support, (adversary n (F.encDesc d)).IsQueryBounded Q

/-- Caller-supplied query-budget predicate for hashed Naor–Reingold over `setup n` and all
linear-hash seeds of length `outLen n * (2 * bound d + 1)`. -/
@[expose] def WithinNRHashedQueries (setup : ℕ → PMF F.Desc)
    (outLen : ℕ → ℕ) (bound : F.Desc → ℕ) :
    ℕ → ℕ → OracleDistinguisher → Prop :=
  fun n Q adversary => ∀ d ∈ (setup n).support,
    ∀ seed : BitString (outLen n * (2 * bound d + 1)),
      (adversary n (F.withSeed.encDesc (d, List.ofFn seed))).IsQueryBounded Q

/-- Resource bundle `(q, ddh)` pairing an oracle query bound with a finite-control DDH profile
for the reduction distinguisher (`#5285`). -/
structure NRControlResources where
  /-- Maximum number of oracle queries allowed per execution. -/
  queries : ℕ
  /-- Finite-control DDH resource profile for the reduction distinguisher (`#5285`). -/
  ddh : ControlTime.ControlProfile

/-- Caller-supplied finite-control predicate for the group-valued Naor–Reingold reduction
(`#5285`). -/
@[expose] def WithinNRGroupControlResources (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ) :
    ℕ → NRControlResources → OracleDistinguisher → Prop :=
  fun n r adversary =>
    F.WithinNRGroupQueries setup n r.queries adversary ∧
    F.WithinDDHControl n r.ddh (F.naorReingoldToDDHDistinguisher inLen adversary)

/-- Caller-supplied finite-control predicate for the hashed Naor–Reingold reduction (`#5285`). -/
@[expose] def WithinNRHashedControlResources (setup : ℕ → PMF F.Desc)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ) :
    ℕ → NRControlResources → OracleDistinguisher → Prop :=
  fun n r adversary =>
    F.WithinNRHashedQueries setup outLen bound n r.queries adversary ∧
    F.WithinDDHControl n r.ddh
      (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary)

/-- Conditional intermediate `IndistinguishableWithin` transfer for `naorReingoldProbRealGame` under
`WithinDDHControl` and `WithinNRGroupControlResources` (`#5285`). -/
theorem naorReingoldProbGame_indistinguishableWithin_of_control
    (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ) (descMin qMin : ℕ → ℕ)
    {εDDH : ℕ → ControlTime.ControlProfile → NNReal}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    (hq0 : ∀ n, 0 < qMin n) (hq : ∀ n, ∀ d ∈ (setup n).support, qMin n ≤ F.order d)
    (hdesc : ∀ n, ∀ d ∈ (setup n).support, descMin n ≤ (F.encDesc d).length) :
    Game.IndistinguishableWithin
      (F.naorReingoldProbRealGame setup inLen)
      (F.naorReingoldWordIdealGame setup inLen)
      (F.WithinNRGroupControlResources setup inLen)
      (fun n r => nrGroupProbConcreteError (inLen n) n (εDDH n r.ddh)
        (nrDDHSamplingTerm (inLen n) r.queries (descMin n) n) (1 / (qMin n : ℝ≥0))) := by
  intro n r adversary ⟨hQ, hddh⟩
  have hle := F.advantage_naorReingoldProbGame_concrete_le setup inLen adversary n r.queries
    (descMin n) (qMin n) (hq0 n) (hq n) (hdesc n) hQ
  refine hle.trans ?_
  unfold nrGroupProbConcreteError nrGroupWordConcreteError
  refine add_le_add ?_ le_rfl
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hDDH n r.ddh (F.naorReingoldToDDHDistinguisher inLen adversary) hddh)
      le_rfl) le_rfl)
    (by positivity)

/-- Conditional intermediate `IndistinguishableWithin` transfer for `naorReingoldHashedProbRealGame`
under `WithinDDHControl` and `WithinNRHashedControlResources` (`#5285`). -/
theorem naorReingoldHashedProbGame_indistinguishableWithin_of_control
    (setup : ℕ → PMF F.Desc) (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ)
    (descMin qMin : ℕ → ℕ) {εDDH : ℕ → ControlTime.ControlProfile → NNReal}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    (hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq0 : ∀ n, 0 < qMin n) (hq : ∀ n, ∀ d ∈ (setup n).support, qMin n ≤ F.order d)
    (hdesc : ∀ n, ∀ d ∈ (setup n).support, descMin n ≤ (F.encDesc d).length) :
    Game.IndistinguishableWithin
      (F.naorReingoldHashedProbRealGame setup inLen outLen bound)
      (F.naorReingoldHashedIdealGame setup inLen outLen bound)
      (F.WithinNRHashedControlResources setup inLen outLen bound)
      (fun n r => nrHashedProbConcreteError (inLen n) (outLen n) r.queries (qMin n) n
        (εDDH n r.ddh) (nrDDHSamplingTerm (inLen n) r.queries (descMin n) n)) := by
  intro n r adversary ⟨hQ, hddh⟩
  have hle := F.advantage_naorReingoldHashedProbGame_concrete_le setup inLen outLen bound adversary
    n r.queries (descMin n) (qMin n) (hq0 n) (hbound n) (hq n) (hdesc n) hQ
  refine hle.trans ?_
  unfold nrHashedProbConcreteError nrGroupProbConcreteError nrGroupWordConcreteError
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add
      (hDDH n r.ddh (F.naorReingoldHashedToDDHDistinguisher inLen outLen bound adversary) hddh)
      le_rfl) le_rfl)
    (by positivity)

/-- Resource bundle `(q, prgTime, ddh)` pairing an oracle query bound, a PRG-distinguisher
time budget, and a finite-control DDH profile for `naorReingoldSeededPRF` (`#5285`). -/
structure NRSeededControlResources where
  /-- Maximum number of oracle queries allowed per execution. -/
  queries : ℕ
  /-- Time budget allowed for the derived PRG tape distinguisher. -/
  prgTime : ℕ
  /-- Finite-control DDH resource profile for the derived DDH distinguisher (`#5285`). -/
  ddh : ControlTime.ControlProfile

/-- Caller-supplied finite-control predicate for `naorReingoldSeededPRF` (`#5285`). -/
@[expose] def WithinNRSeededControlResources (desc : ℕ → F.Desc) (bound : F.Desc → ℕ)
    (expWidth : ℕ → ℕ) : ℕ → NRSeededControlResources → OracleDistinguisher → Prop :=
  fun n r adversary =>
    (adversary n []).IsQueryBounded r.queries ∧
    Game.WithinTime encBool n r.prgTime (F.prfTapeDistinguisher desc bound expWidth adversary) ∧
    F.WithinDDHControl n r.ddh
      (F.naorReingoldHashedToDDHDistinguisher id id bound (fun k _ => adversary k []))

/-- Concrete `Game.IndistinguishableWithin` bound for `naorReingoldSeededPRF` against
`WithinNRSeededControlResources`, combining `Game.WithinTime encBool` PRG security and
`WithinDDHControl` DDH security (`#5285`). -/
theorem naorReingoldSeededPRF_indistinguishableWithin_of_control
    (desc : ℕ → F.Desc) (bound : F.Desc → ℕ) (expWidth targetLen : ℕ → ℕ)
    (expand : List Bool → List Bool) (descMin qMin : ℕ → ℕ)
    {εPRG : ℕ → ℕ → NNReal} {εDDH : ℕ → ControlTime.ControlProfile → NNReal}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame expand adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame targetLen adversary n))
      (Game.WithinTime encBool) εPRG)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (desc n))
      (F.ddhRandomGame fun n => PMF.pure (desc n)) F.WithinDDHControl εDDH)
    (hq0 : ∀ n, 0 < qMin n) (hq : ∀ n, qMin n ≤ F.order (desc n))
    (hdesc : ∀ n, descMin n ≤ (F.encDesc (desc n)).length)
    (hbound : ∀ n, ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound (desc n))
    (hexp : ∀ n, (F.order (desc n)).size + n ≤ expWidth n)
    (hlen : ∀ n, expWidth n + (n * expWidth n + n * (2 * bound (desc n) + 1)) ≤ targetLen n) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        (prfRealGame id (F.naorReingoldSeededPRF desc bound expWidth expand) adversary n).eval)
      (fun adversary n => (prfIdealGame id id adversary n).eval)
      (F.WithinNRSeededControlResources desc bound expWidth)
      (fun n r => nrSeededConcreteError n r.queries (qMin n) (εPRG n r.prgTime) (εDDH n r.ddh)
        (nrDDHSamplingTerm n r.queries (descMin n) n)) := by
  intro n r adversary ⟨hQ, hprg, hddh⟩
  have hconc := F.advantage_naorReingoldSeededPRF_concrete_le desc bound expWidth targetLen expand
    adversary n r.queries (descMin n) (qMin n) (hq0 n) (hbound n) (hq n) (hdesc n) (hexp n)
    (hlen n) hQ
  refine hconc.trans ?_
  unfold nrSeededConcreteError nrHashedWordConcreteError nrGroupWordConcreteError
  exact add_le_add
    (add_le_add (hPRG n r.prgTime _ hprg) le_rfl)
    (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add
        (add_le_add
          (hDDH n r.ddh
            (F.naorReingoldHashedToDDHDistinguisher id id bound (fun k _ => adversary k [])) hddh)
          le_rfl)
        le_rfl)
      (by positivity)) le_rfl)

/-- **Asymptotic recovery for `naorReingoldProbRealGame`:** recovers asymptotic
`Negligible` indistinguishability directly from concrete finite-control `WithinDDHControl` DDH. -/
theorem negligible_naorReingoldProbGame_of_controlWithin {setup : ℕ → PMF F.Desc}
    {inLen : ℕ → ℕ} {εDDH : ℕ → ControlTime.ControlProfile → NNReal}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    (hDDH_neg : ∀ b, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    Negligible fun n =>
      Game.advantage
        (F.naorReingoldProbRealGame setup inLen adversary n)
        (F.naorReingoldWordIdealGame setup inLen adversary n) :=
  (F.ddh_of_controlWithin hDDH hDDH_neg).negligible_naorReingoldProbGame hinLen hadversary

/-- **Asymptotic recovery for `naorReingoldHashedProbRealGame`:** recovers asymptotic
`Negligible` indistinguishability from concrete finite-control `WithinDDHControl` DDH. -/
theorem negligible_naorReingoldHashedProbGame_of_controlWithin {setup : ℕ → PMF F.Desc}
    {inLen outLen : ℕ → ℕ} {bound : F.Desc → ℕ} {descBound qMin : ℕ → ℕ}
    {εDDH : ℕ → ControlTime.ControlProfile → NNReal}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    (hDDH_neg : ∀ b, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hbound_poly : ComputableInPolyTime bound F.encDesc encUnary)
    (hdesc_poly : PolynomiallyBounded descBound)
    (hdesc : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n)
    (hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq0 : ∀ n, 0 < qMin n) (hq : ∀ n, ∀ d ∈ (setup n).support, qMin n ≤ F.order d)
    (hneg : Negligible fun n => (2 : ℝ≥0) ^ outLen n / (qMin n : ℝ≥0))
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    Negligible fun n =>
      Game.advantage
        (F.naorReingoldHashedProbRealGame setup inLen outLen bound adversary n)
        (F.naorReingoldHashedIdealGame setup inLen outLen bound adversary n) :=
  (F.ddh_of_controlWithin hDDH hDDH_neg).negligible_naorReingoldHashedProbGame hinLen houtLen
    hbound_poly hdesc_poly hdesc hbound hq0 hq hneg hadversary

/-- **Asymptotic recovery for `naorReingoldSeededPRF`:** recovers `PseudorandomFunction` from
concrete `WithinTimeAndQueries` PRG security and concrete `WithinDDHControl` DDH security. -/
theorem pseudorandomFunction_naorReingoldSeeded_of_concrete {desc : ℕ → F.Desc}
    {bound : F.Desc → ℕ} {expWidth targetLen : ℕ → ℕ} {expand : List Bool → List Bool}
    {εPRG : ℕ → ℕ → NNReal} {εDDH : ℕ → ControlTime.ControlProfile → NNReal}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (desc n))
      (F.ddhRandomGame fun n => PMF.pure (desc n)) F.WithinDDHControl εDDH)
    (hDDH_neg : ∀ b, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound_poly : ComputableInPolyTime bound F.encDesc encUnary)
    (hbound : ∀ n, ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound (desc n))
    (hexpWidth : ComputableInPolyTime expWidth encUnary encUnary)
    (hexp : ∀ n, (F.order (desc n)).size + n ≤ expWidth n)
    (hexpand_poly : ComputableInPolyTime expand encBits encBits)
    (hexpand_len : ∀ word, (expand word).length = targetLen word.length)
    (hstretch : ∀ n, n < targetLen n)
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame expand adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame targetLen adversary n))
      (Game.WithinTime encBool) εPRG)
    (hPRG_neg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => εPRG n (T n))
    (hlen : ∀ n, (n + 1) * expWidth n + n * (2 * bound (desc n) + 1) ≤ targetLen n)
    (hneg : Negligible fun n => (2 : ℝ≥0) ^ n / (F.order (desc n) : ℝ≥0)) :
    PseudorandomFunction (F.naorReingoldSeededPRF desc bound expWidth expand) := by
  have hprg_ind : ComputationallyIndistinguishable (generatorEnsemble expand)
      (fun n => BitString.uniformList (targetLen n)) := by
    have hgame := Game.Indistinguishable.of_timeBounded εPRG hPRG hPRG_neg
    intro D hD
    simpa only [eval_prgRealGame, eval_prgIdealGame] using hgame D hD
  have hprg := PseudorandomGenerator.of_indistinguishable hexpand_poly hexpand_len hstretch hprg_ind
  exact (F.ddh_of_controlWithin hDDH hDDH_neg).pseudorandomFunction_naorReingoldSeeded hdesc
    hbound_poly hbound hexpWidth hexp hprg hlen hneg

end IndistinguishableWithinSection

/-! ### 4. Non-Vacuous `< 1` Regimes and Sharpness / Necessity Witnesses -/

section Witnesses

/-- Explicit non-vacuous `< 1` regime for the group-valued Naor–Reingold PRF concrete error at
`inLen = 1, n = 5, εDDH = 1/64, Q = 1, descMin = 6, qMin = 11` (`< 1`). -/
theorem nrGroupProbConcreteError_lt_one_witness :
    nrGroupProbConcreteError 1 5 (1 / 64) (nrDDHSamplingTerm 1 1 6 5) (1 / 11) < 1 := by
  unfold nrGroupProbConcreteError nrGroupWordConcreteError nrDDHSamplingTerm
  have hdy : dyadicSize 1 = 2 := by decide
  rw [hdy]
  norm_num

/-- Explicit non-vacuous `< 1` regime for the hashed Naor–Reingold PRF concrete error at
`inLen = 1, outLen = 1, Q = 1, qMin = 11, n = 6, εDDH = 0, descMin = 6` (`< 1`). -/
theorem nrHashedProbConcreteError_lt_one_witness :
    nrHashedProbConcreteError 1 1 1 11 6 0 (nrDDHSamplingTerm 1 1 6 6) < 1 := by
  unfold nrHashedProbConcreteError nrGroupProbConcreteError nrGroupWordConcreteError
    nrDDHSamplingTerm nrHashedLHLTerm
  have hdy : dyadicSize 1 = 2 := by decide
  rw [hdy]
  have hsqrt : NNReal.sqrt ((2 : ℝ≥0) ^ 1 / (11 : ℝ≥0)) ≤ 1 := by
    refine NNReal.sqrt_le_one.mpr ?_
    rw [← NNReal.coe_le_coe]
    norm_num
  have h1 : ((2 : ℕ) : ℝ≥0) * (0 + 2 * (((1 + 2 * 1 : ℕ) : ℝ≥0) / 2 ^ (6 + 6)) + 1 / 11) +
      ((1 + 1 : ℕ) : ℝ≥0) / 2 ^ 6 < 1 / 4 := by norm_num
  have h2 : ((1 : ℕ) : ℝ≥0) * (NNReal.sqrt ((2 : ℝ≥0) ^ 1 / ((11 : ℕ) : ℝ≥0)) / 2) ≤
      1 / 2 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, one_mul] using
      div_le_div_of_nonneg_right hsqrt (by norm_num : (0 : ℝ≥0) ≤ 2)
  exact lt_trans (add_lt_add_of_lt_of_le h1 h2) (by norm_num)

/-- Single-query `IsOraclePPT` image-scan distinguisher witnessing sharpness of the Leftover Hash
Lemma `2 ^ outLen / qMin` requirement on small-order descriptors `d0`: it queries `0^{inLen n}`
and checks whether the returned `outLen n`-bit string belongs to the `F.order d0`-element image
of `F.linearHashKDF` on `d0`. -/
@[expose] noncomputable def nrImageScanDistinguisher (inLen outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (d0 : F.Desc) : OracleDistinguisher :=
  fun n dsEnc => do
    let seed := dsEnc.drop (delimit (F.encDesc d0)).length
    let y ← List.take (outLen n) <$> ProbOracleComp.query ((), List.replicate (inLen n) false)
    let image := (List.range (F.order d0)).map fun j =>
      F.linearHashKDF (fun _ => outLen n) bound ((d0, seed), F.encode d0 (j • F.generator d0))
    pure (image.contains y)

theorem isQueryBounded_nrImageScanDistinguisher (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ)
    (d0 : F.Desc) (n : ℕ) (aux : List Bool) :
    (F.nrImageScanDistinguisher inLen outLen bound d0 n aux).IsQueryBounded 1 := by
  dsimp only [nrImageScanDistinguisher]
  rw [map_eq_bind_pure_comp, bind_assoc]
  simpa only [Nat.add_zero, Function.comp_def, pure_bind] using
    (ProbOracleComp.IsQueryBounded.query ((), List.replicate (inLen n) false)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

private theorem computableInPolyTime_linearHashKDF_constList (F : PrimeOrderGroupFamily)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (bound : F.Desc → ℕ) (d0 : F.Desc) :
    ∀ elems : List (F.Carrier d0),
      ComputableInPolyTime
        (fun p : ℕ × List Bool => elems.map fun x =>
          F.linearHashKDF (fun _ => outLen p.1) bound ((d0, p.2), F.encode d0 x))
        (encProd encUnary encBits) (encList encBits) := by
  intro elems
  induction elems with
  | nil => exact ComputableInPolyTime.const ([] : List (List Bool))
  | cons x xs ih =>
    have hhead : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          F.linearHashKDF (fun _ => outLen p.1) bound ((d0, p.2), F.encode d0 x))
        (encProd encUnary encBits) encBits := by
      have hpad := ComputableInPolyTime.bitsPadWord
        (ComputableInPolyTime.const (encIn := encProd encUnary encBits) (bound d0))
        (ComputableInPolyTime.const (encIn := encProd encUnary encBits) (encOut := encBits)
          (F.encode d0 x))
      have hwh := BitString.LinearHash.computableInPolyTime_wordHash
        (houtLen.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd encUnary encBits) hpad
      exact hwh.of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.cons encBits).comp (hhead.prod ih)

private theorem pmf_bind_eq_pure_true {α : Type*} (μ : PMF α) (g : α → PMF Bool)
    (hg : ∀ a ∈ μ.support, g a = PMF.pure true) : μ.bind g = PMF.pure true := by
  have : μ.bind g = μ.bind (fun _ => PMF.pure true) :=
    Probability.PMF.bind_congr_on_support μ g _ fun a ha => hg a ha
  rw [this, PMF.bind_const]

theorem isOraclePPT_nrImageScanDistinguisher {inLen outLen : ℕ → ℕ} (bound : F.Desc → ℕ)
    (d0 : F.Desc)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPT encBool (F.nrImageScanDistinguisher inLen outLen bound d0) := by
  have himg : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (List.range (F.order d0)).map fun j =>
          F.linearHashKDF (fun _ => outLen p.1) bound
            ((d0, p.2.drop (delimit (F.encDesc d0)).length), F.encode d0 (j • F.generator d0)))
      (encProd encUnary encBits) (encList encBits) := by
    let elems := (List.range (F.order d0)).map (fun j => j • F.generator d0)
    have hdrop : ComputableInPolyTime
        (fun p : ℕ × List Bool => (p.1, p.2.drop (delimit (F.encDesc d0)).length))
        (encProd encUnary encBits) (encProd encUnary encBits) :=
      (ComputableInPolyTime.fst _ _).prod
        (ComputableInPolyTime.bitsDropWithInput (.snd _ _)
          (ComputableInPolyTime.const (delimit (F.encDesc d0)).length))
    have hm := (computableInPolyTime_linearHashKDF_constList F houtLen bound d0 elems).comp hdrop
    simpa only [elems, List.map_map, Function.comp_def] using hm
  have hcheck : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        ((List.range (F.order d0)).map fun j =>
          F.linearHashKDF (fun _ => outLen q.1.1) bound
            ((d0, q.1.2.drop (delimit (F.encDesc d0)).length),
              F.encode d0 (j • F.generator d0))).contains q.2)
      (encProd (encProd encUnary encBits) encBits) encBool :=
    ComputableInPolyTime.contains (himg.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  have hreq : ComputableInPolyTime
      (fun p : ℕ × List Bool => List.replicate (inLen p.1) false)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp (hinLen.comp (ComputableInPolyTime.fst _ _))
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take (outLen p.1) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), List.replicate (inLen p.1) false)) :=
    IsOraclePPTOn.query_take () hreq (houtLen.comp (.fst _ _))
  exact (IsOraclePPTOn.map_with hq hcheck).congr fun _ _ _ _ => rfl

private theorem mem_image_of_smul (F : PrimeOrderGroupFamily) (outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (d0 : F.Desc) (seed : List Bool) (n : ℕ) (z : ZMod (F.order d0)) :
    F.linearHashKDF (fun _ => outLen n) bound ((d0, seed), F.encode d0 (z • F.generator d0)) ∈
      (List.range (F.order d0)).map fun j =>
        F.linearHashKDF (fun _ => outLen n) bound
          ((d0, seed), F.encode d0 (j • F.generator d0)) := by
  have : NeZero (F.order d0) := ⟨(F.prime_order d0).ne_zero⟩
  refine List.mem_map.mpr ⟨z.val, List.mem_range.mpr (ZMod.val_lt z), ?_⟩
  have hsmul : z.val • F.generator d0 = z • F.generator d0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod (F.order d0)), ZMod.natCast_zmod_val]
  rw [hsmul]

/-- In `naorReingoldHashedRealGame` on `fun _ => PMF.pure d0`, `nrImageScanDistinguisher` accepts
with probability `1`. -/
theorem eval_naorReingoldHashedRealGame_imageScan (inLen outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (d0 : F.Desc) (n : ℕ) :
    F.naorReingoldHashedRealGame (fun _ => PMF.pure d0) inLen outLen bound
        (F.nrImageScanDistinguisher inLen outLen bound d0) n true = 1 := by
  have hgame : F.naorReingoldHashedRealGame (fun _ => PMF.pure d0) inLen outLen bound
      (F.nrImageScanDistinguisher inLen outLen bound d0) n = PMF.pure true := by
    simp only [naorReingoldHashedRealGame, seededSetup, linearHashSeedLen, naorReingoldEval,
      nrImageScanDistinguisher, ProbOracleComp.query, OracleComp.interpret_bind,
      OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
      OracleComp.sumHandler, PMF.monad_bind_eq_bind, PMF.monad_map_eq_map,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.pure_map,
      List.length_replicate, ↓reduceIte, List.contains_eq_mem, withSeed, encProd_apply,
      encBits_apply, List.drop_left]
    refine pmf_bind_eq_pure_true _ _ fun s _ =>
      pmf_bind_eq_pure_true _ _ fun α₀ _ => pmf_bind_eq_pure_true _ _ fun α _ => ?_
    rw [List.take_of_length_le (by simp)]
    simp only [F.mem_image_of_smul outLen bound d0 s n, decide_true]
  simp [hgame]

/-- In `naorReingoldHashedProbRealGame` on `fun _ => PMF.pure d0`, `nrImageScanDistinguisher`
also accepts with probability `1`. -/
theorem eval_naorReingoldHashedProbRealGame_imageScan (inLen outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (d0 : F.Desc) (n : ℕ) :
    F.naorReingoldHashedProbRealGame (fun _ => PMF.pure d0) inLen outLen bound
        (F.nrImageScanDistinguisher inLen outLen bound d0) n true = 1 := by
  have hgame : F.naorReingoldHashedProbRealGame (fun _ => PMF.pure d0) inLen outLen bound
      (F.nrImageScanDistinguisher inLen outLen bound d0) n = PMF.pure true := by
    simp only [naorReingoldHashedProbRealGame, seededSetup, linearHashSeedLen,
      naorReingoldHashedWordEval, nrImageScanDistinguisher, ProbOracleComp.query,
      OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_query,
      OracleComp.interpret_pure, OracleComp.sumHandler, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, List.length_replicate, ↓reduceIte,
      List.contains_eq_mem, withSeed, encProd_apply, encBits_apply, List.drop_left]
    refine pmf_bind_eq_pure_true _ _ fun s _ =>
      pmf_bind_eq_pure_true _ _ fun α₀ _ => pmf_bind_eq_pure_true _ _ fun αs hαs => ?_
    have hlen : αs.length = inLen n :=
      ((ProbComp.mem_support_replicate_iff _ _ _).mp hαs).1
    have hvec : F.naorReingoldWordEval d0 α₀ αs (List.replicate (inLen n) false) =
        F.encode d0 (F.naorReingoldEval d0 (α₀ : ZMod (F.order d0))
          (fun i : Fin (inLen n) => (αs[i]'(i.isLt.trans_eq hlen.symm) : ZMod (F.order d0)))
          (fun _ => false)) := by
      have h1 : αs = List.ofFn (fun i : Fin (inLen n) => αs[i]'(i.isLt.trans_eq hlen.symm)) :=
        List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp
      have h2 : List.replicate (inLen n) false = List.ofFn (fun _ : Fin (inLen n) => false) := by
        simp
      conv_lhs => rw [h1, h2]
      exact F.naorReingoldWordEval_eq_encode d0 α₀ _ _
    rw [hvec, List.take_of_length_le (by simp)]
    simp only [naorReingoldEval, F.mem_image_of_smul outLen bound d0 s n, decide_true]
  simp [hgame]

private theorem prob_uniform_mem_list_le {m : ℕ} (L : List (List Bool)) :
    ((PMF.uniformOfFintype (BitString m)).bind fun y =>
      PMF.pure (L.contains (List.ofFn y))) true ≤ (L.length : ℝ≥0∞) / (2 ^ m : ℝ≥0∞) := by
  classical
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, List.contains_eq_mem]
  rw [tsum_fintype, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simp_rw [@eq_comm Bool true (decide _), decide_eq_true_eq]
  rw [Finset.sum_boole]
  exact_mod_cast (Finset.card_le_card_of_injOn List.ofFn
    (fun y hy => List.mem_toFinset.mpr (Finset.mem_filter.mp hy).2)
    fun y₁ _ y₂ _ h => List.ofFn_injective h).trans (List.toFinset_card_le L)

/-- In `naorReingoldHashedIdealGame` on `fun _ => PMF.pure d0`, `nrImageScanDistinguisher` accepts
with probability at most `F.order d0 / 2 ^ outLen n`. -/
theorem eval_naorReingoldHashedIdealGame_imageScan_le (inLen outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (d0 : F.Desc) (n : ℕ) :
    F.naorReingoldHashedIdealGame (fun _ => PMF.pure d0) inLen outLen bound
        (F.nrImageScanDistinguisher inLen outLen bound d0) n true ≤
      ((F.order d0 : ℝ≥0) / (2 : ℝ≥0) ^ (outLen n) : ℝ≥0) := by
  simp only [naorReingoldHashedIdealGame, seededSetup, linearHashSeedLen,
    nrImageScanDistinguisher, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
    OracleComp.sumHandler, PMF.monad_bind_eq_bind, PMF.monad_map_eq_map,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, List.length_replicate,
    ↓reduceIte, withSeed, encProd_apply, encBits_apply, List.drop_left]
  let x0 := BitString.ofList (inLen n) (List.replicate (inLen n) false)
  have h1 : ∀ s : List Bool,
      ((PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))).bind fun f =>
        PMF.pure (((List.range (F.order d0)).map fun j =>
          F.linearHashKDF (fun _ => outLen n) bound
            ((d0, s), F.encode d0 (j • F.generator d0))).contains
            ((List.ofFn (f x0)).take (outLen n)))) true ≤
        (((F.order d0 : ℝ≥0) / (2 : ℝ≥0) ^ (outLen n) : ℝ≥0) : ℝ≥0∞) := by
    intro s
    have htake : ∀ y : BitString (outLen n),
        (List.ofFn y).take (outLen n) = List.ofFn y := fun y =>
      List.take_of_length_le (by simp)
    have heval : ((PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))).bind fun f =>
        PMF.pure (((List.range (F.order d0)).map fun j =>
          F.linearHashKDF (fun _ => outLen n) bound
            ((d0, s), F.encode d0 (j • F.generator d0))).contains
            ((List.ofFn (f x0)).take (outLen n)))) =
        (PMF.uniformOfFintype (BitString (outLen n))).bind fun y =>
          PMF.pure (((List.range (F.order d0)).map fun j =>
            F.linearHashKDF (fun _ => outLen n) bound
              ((d0, s), F.encode d0 (j • F.generator d0))).contains (List.ofFn y)) := by
      simp_rw [htake]
      have hmap := congrArg
        (fun μ : PMF (BitString (outLen n)) =>
          μ.bind fun y => PMF.pure (((List.range (F.order d0)).map fun j =>
            F.linearHashKDF (fun _ => outLen n) bound
              ((d0, s), F.encode d0 (j • F.generator d0))).contains (List.ofFn y)))
        (Probability.PMF.uniformOfFintype_pi_map_eval (ι := BitString (inLen n))
          (π := fun _ => BitString (outLen n)) x0)
      simpa [PMF.bind_map, Function.comp_def] using hmap
    rw [heval]
    refine (prob_uniform_mem_list_le _).trans ?_
    simp only [List.length_map, List.length_range]
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_ofNat, ← ENNReal.coe_pow,
      ← ENNReal.coe_div (pow_ne_zero _ (by norm_num))]
  calc ((BitString.uniformList (outLen n * (2 * bound d0 + 1))).bind fun s =>
        (PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))).bind fun f =>
          PMF.pure (((List.range (F.order d0)).map fun j =>
            F.linearHashKDF (fun _ => outLen n) bound
              ((d0, s), F.encode d0 (j • F.generator d0))).contains
              ((List.ofFn (f x0)).take (outLen n)))) true
      = ∑' s : List Bool, (BitString.uniformList (outLen n * (2 * bound d0 + 1))) s *
          ((PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))).bind fun f =>
            PMF.pure (((List.range (F.order d0)).map fun j =>
              F.linearHashKDF (fun _ => outLen n) bound
                ((d0, s), F.encode d0 (j • F.generator d0))).contains
                ((List.ofFn (f x0)).take (outLen n)))) true := by
        rw [PMF.bind_apply]
    _ ≤ ∑' s : List Bool, (BitString.uniformList (outLen n * (2 * bound d0 + 1))) s *
          (((F.order d0 : ℝ≥0) / (2 : ℝ≥0) ^ (outLen n) : ℝ≥0) : ℝ≥0∞) :=
        tsum_le_tsum fun s => mul_le_mul_of_nonneg_left (h1 s) (by positivity)
    _ = (((F.order d0 : ℝ≥0) / (2 : ℝ≥0) ^ (outLen n) : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, (BitString.uniformList _).tsum_coe, one_mul]

/-- Concrete `1`-query advantage lower bound for `nrImageScanDistinguisher`, proving sharpness of
the `2 ^ outLen / qMin` LHL hypothesis. -/
theorem advantage_naorReingoldHashedGame_imageScan_ge (inLen outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (d0 : F.Desc) (n : ℕ) :
    1 - (F.order d0 : ℝ≥0) / (2 : ℝ≥0) ^ (outLen n) ≤
      Game.advantage
        (F.naorReingoldHashedRealGame (fun _ => PMF.pure d0) inLen outLen bound
          (F.nrImageScanDistinguisher inLen outLen bound d0) n)
        (F.naorReingoldHashedIdealGame (fun _ => PMF.pure d0) inLen outLen bound
          (F.nrImageScanDistinguisher inLen outLen bound d0) n) := by
  have hreal := F.eval_naorReingoldHashedRealGame_imageScan inLen outLen bound d0 n
  have hideal := F.eval_naorReingoldHashedIdealGame_imageScan_le inLen outLen bound d0 n
  rw [Game.advantage, NNReal.nnDist_eq]
  refine le_max_of_le_left ?_
  rw [Game.succProbability, hreal, ENNReal.toNNReal_one]
  exact tsub_le_tsub_left ((ENNReal.toNNReal_mono ENNReal.coe_ne_top hideal).trans_eq
    (ENNReal.toNNReal_coe _)) 1

/-- Refutation of concrete hashed Naor–Reingold security against `WithinNRHashedQueries` whenever
the concrete error surface `ε n 1` lies strictly below `1 - F.order d0 / 2 ^ (outLen n)`. -/
theorem not_indistinguishableWithin_naorReingoldHashed_of_small_order (inLen outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (d0 : F.Desc) {ε : ℕ → ℕ → NNReal} (n : ℕ)
    (hlt : ε n 1 < 1 - (F.order d0 : ℝ≥0) / (2 : ℝ≥0) ^ (outLen n)) :
    ¬ Game.IndistinguishableWithin
        (F.naorReingoldHashedRealGame (fun _ => PMF.pure d0) inLen outLen bound)
        (F.naorReingoldHashedIdealGame (fun _ => PMF.pure d0) inLen outLen bound)
        (F.WithinNRHashedQueries (fun _ => PMF.pure d0) outLen bound) ε :=
  Game.IndistinguishableWithin.not_of_lt n 1 (F.nrImageScanDistinguisher inLen outLen bound d0)
    (fun _ _ _ => F.isQueryBounded_nrImageScanDistinguisher inLen outLen bound d0 n _)
    (hlt.trans_le (F.advantage_naorReingoldHashedGame_imageScan_ge inLen outLen bound d0 n))

/-- Maximum element of a list of natural numbers (`0` on the empty list). -/
@[expose] def nrListMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (nrListMax xs)

private theorem le_nrListMax {x : ℕ} : ∀ {xs : List ℕ}, x ∈ xs → x ≤ nrListMax xs
  | [], h => by simp at h
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_max_left _ _
    · exact (le_nrListMax hmem).trans (le_max_right _ _)

/-- Constant upper bound on the encoded bit-length of group elements in `F.Carrier d0`. -/
@[expose] noncomputable def nrGroupWordCap (d0 : F.Desc) : ℕ :=
  nrListMax ((List.range (F.order d0)).map fun j => (F.encode d0 (j • F.generator d0)).length)

private theorem length_encode_smul_le_nrGroupWordCap (d0 : F.Desc) (z : ZMod (F.order d0)) :
    (F.encode d0 (z • F.generator d0)).length ≤ F.nrGroupWordCap d0 := by
  have : NeZero (F.order d0) := ⟨(F.prime_order d0).ne_zero⟩
  refine le_nrListMax (List.mem_map.mpr ⟨z.val, List.mem_range.mpr (ZMod.val_lt z), ?_⟩)
  rw [← Nat.cast_smul_eq_nsmul (ZMod (F.order d0)), ZMod.natCast_zmod_val]

/-- Bounded discrete-log finder in `F.Carrier d0` (polytime for fixed `d0`) used by
`nrDDHTupleDistinguisher`. -/
@[expose] noncomputable def nrDDHTupleLog (d0 : F.Desc) (word : List Bool) : ℕ :=
  ((List.range (F.order d0)).find? (fun j => F.encode d0 (j • F.generator d0) == word)).getD 0

/-- Four-query `IsOraclePPT` DDH-tuple distinguisher for `F` on fixed descriptor `d0`: queries
the `2`-bit prefix inputs `00, 10, 01, 11` (padded with `false`) and checks the DDH exponent
product identity modulo `F.order d0`. -/
@[expose] noncomputable def nrDDHTupleDistinguisher (inLen : ℕ → ℕ) (d0 : F.Desc) :
    OracleDistinguisher :=
  fun n _ => do
    let m := inLen n
    if 2 ≤ m then do
      let pad := List.replicate (m - 2) false
      let w₀₀ ← List.take (F.nrGroupWordCap d0) <$> ProbOracleComp.query ((), false :: false :: pad)
      let w₁₀ ← List.take (F.nrGroupWordCap d0) <$> ProbOracleComp.query ((), true :: false :: pad)
      let w₀₁ ← List.take (F.nrGroupWordCap d0) <$> ProbOracleComp.query ((), false :: true :: pad)
      let w₁₁ ← List.take (F.nrGroupWordCap d0) <$> ProbOracleComp.query ((), true :: true :: pad)
      let z₀₀ := F.nrDDHTupleLog d0 w₀₀
      let z₁₀ := F.nrDDHTupleLog d0 w₁₀
      let z₀₁ := F.nrDDHTupleLog d0 w₀₁
      let z₁₁ := F.nrDDHTupleLog d0 w₁₁
      let q := F.order d0
      pure (if z₀₀ = 0 then (z₁₀ == 0 && z₀₁ == 0 && z₁₁ == 0)
            else ((z₀₀ * z₁₁) % q == (z₁₀ * z₀₁) % q))
    else pure false

theorem isQueryBounded_nrDDHTupleDistinguisher (inLen : ℕ → ℕ) (d0 : F.Desc)
    (n : ℕ) (aux : List Bool) :
    (F.nrDDHTupleDistinguisher inLen d0 n aux).IsQueryBounded 4 := by
  by_cases hm : 2 ≤ inLen n
  · simp only [nrDDHTupleDistinguisher, hm, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc,
      Function.comp_def, pure_bind]
    exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0
  · simp only [nrDDHTupleDistinguisher, hm, ↓reduceIte]
    exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le 4)

private theorem computableInPolyTime_nrDDHTupleLog (F : PrimeOrderGroupFamily) (d0 : F.Desc) :
    ComputableInPolyTime (F.nrDDHTupleLog d0) encBits encNat := by
  unfold nrDDHTupleLog
  have hlist : ∀ elems : List ℕ,
      ComputableInPolyTime
        (fun w => ((elems.find? (fun j => F.encode d0 (j • F.generator d0) == w)).getD 0))
        encBits encNat := by
    intro elems
    induction elems with
    | nil =>
      simp only [List.find?_nil, Option.getD_none]
      exact ComputableInPolyTime.const 0
    | cons j js ih =>
      simp only [List.find?_cons]
      have hcond : ComputableInPolyTime (fun w => F.encode d0 (j • F.generator d0) == w)
          encBits encBool :=
        (ComputableInPolyTime.const (encOut := encBits) (F.encode d0 (j • F.generator d0))).beq .id'
      exact (ComputableInPolyTime.ite hcond (ComputableInPolyTime.const j) ih).of_enc_eq
        fun w => by cases F.encode d0 (j • F.generator d0) == w <;> simp
  exact hlist (List.range (F.order d0))

private theorem computableInPolyTime_nrDDHTupleCheck (F : PrimeOrderGroupFamily) (d0 : F.Desc) :
    ComputableInPolyTime
      (fun w : (((List Bool × List Bool) × List Bool) × List Bool) =>
        let z₀₀ := F.nrDDHTupleLog d0 w.1.1.1
        let z₁₀ := F.nrDDHTupleLog d0 w.1.1.2
        let z₀₁ := F.nrDDHTupleLog d0 w.1.2
        let z₁₁ := F.nrDDHTupleLog d0 w.2
        let q' := F.order d0
        if z₀₀ = 0 then (z₁₀ == 0 && z₀₁ == 0 && z₁₁ == 0)
        else ((z₀₀ * z₁₁) % q' == (z₁₀ * z₀₁) % q'))
      (encProd (encProd (encProd encBits encBits) encBits) encBits) encBool := by
  have hlog := computableInPolyTime_nrDDHTupleLog F d0
  have hz00 : ComputableInPolyTime (fun w => F.nrDDHTupleLog d0 w.1.1.1)
      (encProd (encProd (encProd encBits encBits) encBits) encBits) encNat :=
    hlog.comp ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _)))
  have hz10 : ComputableInPolyTime (fun w => F.nrDDHTupleLog d0 w.1.1.2)
      (encProd (encProd (encProd encBits encBits) encBits) encBits) encNat :=
    hlog.comp ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _)))
  have hz01 : ComputableInPolyTime (fun w => F.nrDDHTupleLog d0 w.1.2)
      (encProd (encProd (encProd encBits encBits) encBits) encBits) encNat :=
    hlog.comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hz11 : ComputableInPolyTime (fun w => F.nrDDHTupleLog d0 w.2)
      (encProd (encProd (encProd encBits encBits) encBits) encBits) encNat :=
    hlog.comp (ComputableInPolyTime.snd _ _)
  have hzero : ComputableInPolyTime
      (fun _ : (((List Bool × List Bool) × List Bool) × List Bool) => (0 : ℕ))
      (encProd (encProd (encProd encBits encBits) encBits) encBits) encNat :=
    ComputableInPolyTime.const 0
  have hq : ComputableInPolyTime
      (fun _ : (((List Bool × List Bool) × List Bool) × List Bool) => F.order d0)
      (encProd (encProd (encProd encBits encBits) encBits) encBits) encNat :=
    ComputableInPolyTime.const (F.order d0)
  have hcond := ComputableInPolyTime.decide_eq' hz00 hzero
  have hthen := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (hz10.beq hzero) (hz01.beq hzero)) (hz11.beq hzero)
  have helse :=
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hz00 hz11) hq).beq
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hz10 hz01) hq)
  exact (ComputableInPolyTime.ite hcond hthen helse).of_enc_eq fun _ => by
    simp only [decide_eq_true_eq]

theorem isOraclePPT_nrDDHTupleDistinguisher {inLen : ℕ → ℕ} (d0 : F.Desc)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    IsOraclePPT encBool (F.nrDDHTupleDistinguisher inLen d0) := by
  unfold nrDDHTupleDistinguisher
  have hcap : ∀ {γ : Type} {enc : γ ↪ List Bool},
      ComputableInPolyTime (fun _ : γ => F.nrGroupWordCap d0) enc encUnary :=
    fun {_ _} => ComputableInPolyTime.const (F.nrGroupWordCap d0)
  let mkQuery (b₀ b₁ : Bool) {γ : Type} (encγ : γ ↪ List Bool) (getN : γ → ℕ)
      (hgetN : ComputableInPolyTime getN encγ encUnary) :
      IsOraclePPTOn encγ encBits (fun x => List.take (F.nrGroupWordCap d0) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), b₀ :: b₁ :: List.replicate (inLen (getN x) - 2) false)) := by
    have hpre : ComputableInPolyTime (fun _ : γ => [b₀, b₁]) encγ encBits :=
      ComputableInPolyTime.const (encOut := encBits) [b₀, b₁]
    have hrep : ComputableInPolyTime (fun x : γ => List.replicate (inLen (getN x) - 2) false)
        encγ encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp
        (ComputableInPolyTime.unary_sub.comp ((hinLen.comp hgetN).prod
          (ComputableInPolyTime.const (encIn := encγ) 2)))
    have hpad := (ComputableInPolyTime.bitsAppend hpre hrep).of_enc_eq fun _ => rfl
    exact IsOraclePPTOn.query_take () hpad hcap
  have hcond : ComputableInPolyTime (fun p : ℕ × List Bool => decide (2 ≤ inLen p.1))
      (encProd encUnary encBits) encBool := by
    have _ : ComputableInPolyTime (fun p : ℕ × List Bool => inLen p.1)
        (encProd encUnary encBits) encUnary :=
      hinLen.comp (ComputableInPolyTime.fst _ _)
    fun_prop
  have h00 := mkQuery false false (encProd encUnary encBits) (fun p => p.1)
    (ComputableInPolyTime.fst _ _)
  have h10 := mkQuery true false (encProd (encProd encUnary encBits) encBits) (fun q => q.1.1)
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have h01 := mkQuery false true
    (encProd (encProd (encProd encUnary encBits) encBits) encBits) (fun q => q.1.1.1)
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _)))
  have h11 := mkQuery true true
    (encProd (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits)
    (fun q => q.1.1.1.1)
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  let tupleCheck :
      ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool → Bool :=
    fun q =>
      let z₀₀ := F.nrDDHTupleLog d0 q.1.1.1.2
      let z₁₀ := F.nrDDHTupleLog d0 q.1.1.2
      let z₀₁ := F.nrDDHTupleLog d0 q.1.2
      let z₁₁ := F.nrDDHTupleLog d0 q.2
      let q' := F.order d0
      if z₀₀ = 0 then (z₁₀ == 0 && z₀₁ == 0 && z₁₁ == 0)
      else ((z₀₀ * z₁₁) % q' == (z₁₀ * z₀₁) % q')
  have hout : ComputableInPolyTime
      (fun q : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool =>
        tupleCheck (q.1, q.2))
      (encProd (encProd (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits)
        encBits) encBool :=
    (computableInPolyTime_nrDDHTupleCheck F d0).comp
      ((((((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))).prod
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _)))).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
        (ComputableInPolyTime.snd _ _)))
  have hstep1 := IsOraclePPTOn.map_with (f := fun a b => tupleCheck (a, b)) h11 hout
  have hstep2 := IsOraclePPTOn.bind_with
    (second := fun a b =>
      (fun b' => tupleCheck ((a, b), b')) <$>
        (List.take (F.nrGroupWordCap d0) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), true :: true :: List.replicate (inLen a.1.1.1 - 2) false)))
    h01 hstep1
  have hstep3 := IsOraclePPTOn.bind_with
    (second := fun a b => do
      let b₁ ← List.take (F.nrGroupWordCap d0) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), false :: true :: List.replicate (inLen a.1.1 - 2) false)
      (fun b' => tupleCheck (((a, b), b₁), b')) <$>
        (List.take (F.nrGroupWordCap d0) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), true :: true :: List.replicate (inLen a.1.1 - 2) false)))
    h10 hstep2
  have hbranch := IsOraclePPTOn.bind_with
    (second := fun a b => do
      let b₁ ← List.take (F.nrGroupWordCap d0) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), true :: false :: List.replicate (inLen a.1 - 2) false)
      let b₂ ← List.take (F.nrGroupWordCap d0) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), false :: true :: List.replicate (inLen a.1 - 2) false)
      (fun b' => tupleCheck ((((a, b), b₁), b₂), b')) <$>
        (List.take (F.nrGroupWordCap d0) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), true :: true :: List.replicate (inLen a.1 - 2) false)))
    h00 hstep3
  have hite := IsOraclePPTOn.ite hcond hbranch
    (ComputableInPolyTime.const (encIn := encProd encUnary encBits) false).isOraclePPTOn
  exact hite.congr fun p State oracle s => by
    dsimp only [tupleCheck]
    split_ifs <;> simp [bind_pure_comp]

private theorem find?_range_eq_some :
    ∀ (m j : ℕ) (p : ℕ → Bool), j < m → p j = true → (∀ k < j, p k = false) →
      (List.range m).find? p = some j
  | 0, _, _, hj, _, _ => (Nat.not_lt_zero _ hj).elim
  | m + 1, j, p, hj, hpj, hlt => by
    rw [List.range_succ, List.find?_append]
    by_cases hjm : j < m
    · rw [find?_range_eq_some m j p hjm hpj hlt]
      simp
    · have heq : j = m := by omega
      subst heq
      have hnone : (List.range j).find? p = none :=
        List.find?_eq_none.mpr fun k hk => by simp [hlt k (List.mem_range.mp hk)]
      simp [hnone, hpj]

private theorem nrDDHTupleLog_smul_generator (F : PrimeOrderGroupFamily) (d0 : F.Desc)
    (z : ZMod (F.order d0)) :
    F.nrDDHTupleLog d0 (F.encode d0 (z • F.generator d0)) = z.val := by
  have hp : Fact (F.order d0).Prime := ⟨F.prime_order d0⟩
  have : NeZero (F.order d0) := ⟨(F.prime_order d0).ne_zero⟩
  have hinj : ∀ j₁ j₂ : ZMod (F.order d0),
      j₁ • F.generator d0 = j₂ • F.generator d0 → j₁ = j₂ := by
    intro j₁ j₂ h
    by_contra hne
    have hsub : (j₁ - j₂) • F.generator d0 = 0 := by rw [sub_smul, h, sub_self]
    have h0 : F.generator d0 = 0 := by
      have hi := congrArg (fun x => (j₁ - j₂)⁻¹ • x) hsub
      simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne)] using hi
    exact F.generator_ne_zero d0 h0
  have hmem : (List.range (F.order d0)).find?
      (fun j => F.encode d0 (j • F.generator d0) == F.encode d0 (z • F.generator d0)) =
      some z.val := by
    refine find?_range_eq_some (F.order d0) z.val _ (ZMod.val_lt z) ?_ ?_
    · simp only [beq_iff_eq]
      rw [← Nat.cast_smul_eq_nsmul (ZMod (F.order d0)), ZMod.natCast_zmod_val]
    · intro k hkj
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro heq
      have hsm := hinj k z (by
        rw [Nat.cast_smul_eq_nsmul (ZMod (F.order d0))]
        exact F.encode_injective d0 heq)
      have hk_lt : k < F.order d0 := hkj.trans (ZMod.val_lt z)
      have hkv : (k : ZMod (F.order d0)).val = k := ZMod.val_natCast_of_lt hk_lt
      rw [← hkv, hsm] at hkj
      exact lt_irrefl _ hkj
  simp [nrDDHTupleLog, hmem]

private theorem naorReingoldExp_pairPrefix (F : PrimeOrderGroupFamily) (d0 : F.Desc) {m : ℕ}
    (hm : 2 ≤ m) (α₀ : ZMod (F.order d0)) (α : Fin m → ZMod (F.order d0))
    (b₀ b₁ : Bool) :
    F.naorReingoldExp d0 α₀ α (BitString.ofList m (b₀ :: b₁ :: List.replicate (m - 2) false)) =
      α₀ * (if b₀ = true then α ⟨0, by omega⟩ else 1) *
        (if b₁ = true then α ⟨1, by omega⟩ else 1) := by
  unfold naorReingoldExp
  have hprod : (∏ i : Fin m,
      if BitString.ofList m (b₀ :: b₁ :: List.replicate (m - 2) false) i = true then α i else 1) =
      (if b₀ = true then α ⟨0, by omega⟩ else 1) * (if b₁ = true then α ⟨1, by omega⟩ else 1) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hrest : (∏ i : Fin m',
        if BitString.ofList (m' + 2)
            (b₀ :: b₁ :: List.replicate (m' + 2 - 2) false) i.succ.succ = true
        then α i.succ.succ else 1) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      simp [BitString.ofList]
    rw [hrest, mul_one]
    simp [BitString.ofList]
  rw [hprod, mul_assoc]

/-- In `naorReingoldWordRealGame` on `d0` with `2 ≤ inLen n`, `nrDDHTupleDistinguisher` accepts
with probability `1` (without assuming DDH). -/
theorem eval_naorReingoldWordRealGame_ddhTuple (inLen : ℕ → ℕ) (d0 : F.Desc) (n : ℕ)
    (hm : 2 ≤ inLen n) :
    F.naorReingoldWordRealGame (fun _ => PMF.pure d0) inLen
        (F.nrDDHTupleDistinguisher inLen d0) n true = 1 := by
  have : NeZero (F.order d0) := ⟨(F.prime_order d0).ne_zero⟩
  have hgame : F.naorReingoldWordRealGame (fun _ => PMF.pure d0) inLen
      (F.nrDDHTupleDistinguisher inLen d0) n = PMF.pure true := by
    simp only [naorReingoldWordRealGame, naorReingoldFunctionOracle, nrDDHTupleDistinguisher,
      ProbOracleComp.query, hm, ↓reduceIte, OracleComp.interpret_bind, OracleComp.interpret_map,
      OracleComp.interpret_query, OracleComp.interpret_pure, OracleComp.sumHandler,
      PMF.monad_bind_eq_bind, PMF.monad_map_eq_map, PMF.monad_pure_eq_pure, PMF.pure_bind,
      PMF.pure_map, List.length_cons, List.length_replicate,
      show inLen n - 2 + 1 + 1 = inLen n by omega]
    refine pmf_bind_eq_pure_true _ _ fun α₀ _ => pmf_bind_eq_pure_true _ _ fun α _ => ?_
    simp only [naorReingoldEval, F.naorReingoldExp_pairPrefix d0 hm,
      List.take_of_length_le (F.length_encode_smul_le_nrGroupWordCap d0 _),
      F.nrDDHTupleLog_smul_generator d0, Bool.false_eq_true, ↓reduceIte, mul_one]
    by_cases h0 : α₀.val = 0
    · have hz : α₀ = 0 := ZMod.val_injective _ (by simpa using h0)
      simp [hz]
    · simp only [h0, ↓reduceIte]
      have hmul : (α₀ * (α₀ * α ⟨0, by omega⟩ * α ⟨1, by omega⟩) : ZMod (F.order d0)) =
          (α₀ * α ⟨0, by omega⟩) * (α₀ * α ⟨1, by omega⟩) := by ring
      have hv' : (α₀.val * (α₀ * α ⟨0, by omega⟩ * α ⟨1, by omega⟩).val) % F.order d0 =
          ((α₀ * α ⟨0, by omega⟩).val * (α₀ * α ⟨1, by omega⟩).val) % F.order d0 := by
        rw [← ZMod.val_mul, ← ZMod.val_mul]
        exact congrArg ZMod.val hmul
      simp [hv']
  simp [hgame]

private theorem idealQuad_count_le (q : ℕ) [Fact q.Prime] :
    (Finset.univ.filter fun p : ZMod q × ZMod q × ZMod q × ZMod q =>
      if p.1.val = 0 then p.2.1.val = 0 ∧ p.2.2.1.val = 0 ∧ p.2.2.2.val = 0
      else (p.1.val * p.2.2.2.val) % q = (p.2.1.val * p.2.2.1.val) % q).card ≤ q ^ 3 := by
  classical
  let P (p : ZMod q × ZMod q × ZMod q × ZMod q) : Prop :=
    if p.1.val = 0 then p.2.1.val = 0 ∧ p.2.2.1.val = 0 ∧ p.2.2.2.val = 0
    else (p.1.val * p.2.2.2.val) % q = (p.2.1.val * p.2.2.1.val) % q
  have hinj : (Finset.univ.filter P).card ≤
      (Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2.1, p.2.2.1))
      (fun _ _ => Finset.mem_univ _) ?_
    rintro ⟨a, b, c, d₁⟩ ha ⟨a', b', c', d₂⟩ ha' heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp ha').2
    dsimp only [P] at h1 h2
    by_cases ha0 : a.val = 0
    · simp only [ha0, ↓reduceIte] at h1 h2
      have hd : d₁ = d₂ := ZMod.val_injective q (h1.2.2.trans h2.2.2.symm)
      subst hd; rfl
    · simp only [ha0, ↓reduceIte] at h1 h2
      have ha_ne : a ≠ 0 := fun hz => ha0 (by simp [hz])
      have hz1 : a * d₁ = b * c := ZMod.val_injective q (by simpa [ZMod.val_mul] using h1)
      have hz2 : a * d₂ = b * c := ZMod.val_injective q (by simpa [ZMod.val_mul] using h2)
      have hd : d₁ = d₂ := mul_left_cancel₀ ha_ne (hz1.trans hz2.symm)
      subst hd; rfl
  have hcard : (Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).card = q ^ 3 := by
    simp [Fintype.card_prod, ZMod.card]
    ring
  exact hinj.trans_eq hcard

/-- In `naorReingoldWordIdealGame` on `d0` with `2 ≤ inLen n`, `nrDDHTupleDistinguisher` accepts
with probability at most `1 / F.order d0`. -/
theorem eval_naorReingoldWordIdealGame_ddhTuple_le (inLen : ℕ → ℕ) (d0 : F.Desc) (n : ℕ)
    (hm : 2 ≤ inLen n) :
    F.naorReingoldWordIdealGame (fun _ => PMF.pure d0) inLen
        (F.nrDDHTupleDistinguisher inLen d0) n true ≤ (1 : ℝ≥0) / (F.order d0 : ℝ≥0) := by
  classical
  have hp : Fact (F.order d0).Prime := ⟨F.prime_order d0⟩
  have hne : (F.order d0 : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let m := inLen n
  let pad := List.replicate (m - 2) false
  let x₀₀ := BitString.ofList m (false :: false :: pad)
  let x₁₀ := BitString.ofList m (true :: false :: pad)
  let x₀₁ := BitString.ofList m (false :: true :: pad)
  let x₁₁ := BitString.ofList m (true :: true :: pad)
  have h00_0 : x₀₀ ⟨0, by omega⟩ = false := by simp [x₀₀, BitString.ofList]
  have h00_1 : x₀₀ ⟨1, by omega⟩ = false := by simp [x₀₀, BitString.ofList]
  have h10_0 : x₁₀ ⟨0, by omega⟩ = true := by simp [x₁₀, BitString.ofList]
  have h10_1 : x₁₀ ⟨1, by omega⟩ = false := by simp [x₁₀, BitString.ofList]
  have h01_0 : x₀₁ ⟨0, by omega⟩ = false := by simp [x₀₁, BitString.ofList]
  have h01_1 : x₀₁ ⟨1, by omega⟩ = true := by simp [x₀₁, BitString.ofList]
  have h11_0 : x₁₁ ⟨0, by omega⟩ = true := by simp [x₁₁, BitString.ofList]
  have h11_1 : x₁₁ ⟨1, by omega⟩ = true := by simp [x₁₁, BitString.ofList]
  have d01 : x₀₀ ≠ x₁₀ := fun h => by have := congrFun h ⟨0, by omega⟩; simp [h00_0, h10_0] at this
  have d02 : x₀₀ ≠ x₀₁ := fun h => by have := congrFun h ⟨1, by omega⟩; simp [h00_1, h01_1] at this
  have d03 : x₀₀ ≠ x₁₁ := fun h => by have := congrFun h ⟨0, by omega⟩; simp [h00_0, h11_0] at this
  have d12 : x₁₀ ≠ x₀₁ := fun h => by have := congrFun h ⟨0, by omega⟩; simp [h10_0, h01_0] at this
  have d13 : x₁₀ ≠ x₁₁ := fun h => by have := congrFun h ⟨1, by omega⟩; simp [h10_1, h11_1] at this
  have d23 : x₀₁ ≠ x₁₁ := fun h => by have := congrFun h ⟨0, by omega⟩; simp [h01_0, h11_0] at this
  let Rest := {x : BitString m // x ≠ x₀₀ ∧ x ≠ x₁₀ ∧ x ≠ x₀₁ ∧ x ≠ x₁₁}
  let e : (BitString m → ZMod (F.order d0)) ≃
      (ZMod (F.order d0) × ZMod (F.order d0) × ZMod (F.order d0) × ZMod (F.order d0)) ×
        (Rest → ZMod (F.order d0)) :=
    { toFun := fun B => ((B x₀₀, B x₁₀, B x₀₁, B x₁₁), fun x => B x.val)
      invFun := fun ⟨q, g⟩ x =>
        if h0 : x = x₀₀ then q.1 else if h1 : x = x₁₀ then q.2.1 else
        if h2 : x = x₀₁ then q.2.2.1 else if h3 : x = x₁₁ then q.2.2.2 else
        g ⟨x, h0, h1, h2, h3⟩
      left_inv := fun B => by
        ext x
        dsimp only
        split_ifs <;> simp [*]
      right_inv := fun ⟨⟨a, b, c, d'⟩, g⟩ => by
        refine Prod.ext ?_ ?_
        · simp [d01.symm, d02.symm, d03.symm, d12.symm, d13.symm, d23.symm]
        · funext x
          simp only [x.property.1, x.property.2.1, x.property.2.2.1, x.property.2.2.2,
            ↓reduceDIte]
          rfl }
  let test4 (p : ZMod (F.order d0) × ZMod (F.order d0) × ZMod (F.order d0) ×
      ZMod (F.order d0)) : Bool :=
    if p.1.val = 0 then (p.2.1.val == 0 && p.2.2.1.val == 0 && p.2.2.2.val == 0)
    else ((p.1.val * p.2.2.2.val) % F.order d0 == (p.2.1.val * p.2.2.1.val) % F.order d0)
  have heval : F.naorReingoldWordIdealGame (fun _ => PMF.pure d0) inLen
      (F.nrDDHTupleDistinguisher inLen d0) n =
      (PMF.uniformOfFintype (ZMod (F.order d0) × ZMod (F.order d0) × ZMod (F.order d0) ×
        ZMod (F.order d0))).bind (fun p => PMF.pure (test4 p)) := by
    simp only [naorReingoldWordIdealGame, naorReingoldFunctionOracle, nrDDHTupleDistinguisher,
      ProbOracleComp.query, hm, ↓reduceIte, OracleComp.interpret_bind, OracleComp.interpret_map,
      OracleComp.interpret_query, OracleComp.interpret_pure, OracleComp.sumHandler,
      PMF.monad_bind_eq_bind, PMF.monad_map_eq_map, PMF.monad_pure_eq_pure, PMF.pure_bind,
      PMF.pure_map, List.length_cons, List.length_replicate,
      show inLen n - 2 + 1 + 1 = inLen n by omega]
    change (PMF.uniformOfFintype (BitString m → ZMod (F.order d0))).bind (fun B =>
      PMF.pure (
        let w₀₀ := List.take (F.nrGroupWordCap d0) (F.encode d0 (B x₀₀ • F.generator d0))
        let w₁₀ := List.take (F.nrGroupWordCap d0) (F.encode d0 (B x₁₀ • F.generator d0))
        let w₀₁ := List.take (F.nrGroupWordCap d0) (F.encode d0 (B x₀₁ • F.generator d0))
        let w₁₁ := List.take (F.nrGroupWordCap d0) (F.encode d0 (B x₁₁ • F.generator d0))
        let z₀₀ := F.nrDDHTupleLog d0 w₀₀
        let z₁₀ := F.nrDDHTupleLog d0 w₁₀
        let z₀₁ := F.nrDDHTupleLog d0 w₀₁
        let z₁₁ := F.nrDDHTupleLog d0 w₁₁
        let q := F.order d0
        if z₀₀ = 0 then (z₁₀ == 0 && z₀₁ == 0 && z₁₁ == 0)
        else ((z₀₀ * z₁₁) % q == (z₁₀ * z₀₁) % q))) = _
    have htake_log : ∀ x : BitString m, ∀ B : BitString m → ZMod (F.order d0),
        F.nrDDHTupleLog d0 (List.take (F.nrGroupWordCap d0)
          (F.encode d0 (B x • F.generator d0))) = (B x).val := by
      intro x B
      rw [List.take_of_length_le (F.length_encode_smul_le_nrGroupWordCap d0 (B x)),
        F.nrDDHTupleLog_smul_generator d0]
    simp_rw [htake_log]
    change (PMF.uniformOfFintype (BitString m → ZMod (F.order d0))).bind
      (fun B => PMF.pure (test4 (e B).1)) = _
    rw [← PMF.uniformOfFintype_map_equiv e.symm]
    simp only [PMF.bind_map, Function.comp_def, Equiv.apply_symm_apply]
    rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, PMF.bind_const]
  rw [heval]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_prod,
    ZMod.card, show F.order d0 * (F.order d0 * (F.order d0 * F.order d0)) = F.order d0 ^ 4 by ring]
  rw [tsum_fintype, ← Finset.mul_sum, mul_comm]
  have hcard := idealQuad_count_le (F.order d0)
  have hle : ((F.order d0 ^ 3 : ℕ) : ℝ≥0∞) * ((F.order d0 ^ 4 : ℕ) : ℝ≥0∞)⁻¹ ≤
      ((1 : ℝ≥0) : ℝ≥0∞) / ((F.order d0 : ℝ≥0) : ℝ≥0∞) := by
    have hp4 : (F.order d0 : ℝ≥0∞) ^ 4 = (F.order d0 : ℝ≥0∞) ^ 3 * F.order d0 := by ring
    rw [Nat.cast_pow, Nat.cast_pow, hp4,
      ENNReal.mul_inv (Or.inl (pow_ne_zero 3 hne)) (Or.inr hne),
      ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero 3 hne)
        (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)), one_mul,
      ← one_div, ENNReal.coe_one, ENNReal.coe_natCast]
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans hle
  simp_rw [@eq_comm Bool true (test4 _)]
  rw [Finset.sum_boole]
  exact_mod_cast (le_of_eq_of_le (congrArg Finset.card (Finset.filter_congr fun p _ => by
    simp only [test4]; split_ifs <;> simp [Bool.and_eq_true, beq_iff_eq, and_assoc])) hcard)

theorem advantage_naorReingoldWordGame_ddhTuple_ge (inLen : ℕ → ℕ) (d0 : F.Desc) (n : ℕ)
    (hm : 2 ≤ inLen n) :
    1 - 1 / (F.order d0 : ℝ≥0) ≤
      Game.advantage
        (F.naorReingoldWordRealGame (fun _ => PMF.pure d0) inLen
          (F.nrDDHTupleDistinguisher inLen d0) n)
        (F.naorReingoldWordIdealGame (fun _ => PMF.pure d0) inLen
          (F.nrDDHTupleDistinguisher inLen d0) n) := by
  have hreal := F.eval_naorReingoldWordRealGame_ddhTuple inLen d0 n hm
  have hideal := F.eval_naorReingoldWordIdealGame_ddhTuple_le inLen d0 n hm
  have hideal' :
      F.naorReingoldWordIdealGame (fun _ => PMF.pure d0) inLen
          (F.nrDDHTupleDistinguisher inLen d0) n true ≤
        ↑((1 : ℝ≥0) / (F.order d0 : ℝ≥0)) := by
    simpa [ENNReal.coe_div (Nat.cast_ne_zero.mpr (F.prime_order d0).ne_zero)] using hideal
  rw [Game.advantage, NNReal.nnDist_eq]
  refine le_max_of_le_left ?_
  rw [Game.succProbability, hreal, ENNReal.toNNReal_one]
  exact tsub_le_tsub_left ((ENNReal.toNNReal_mono ENNReal.coe_ne_top hideal').trans_eq
    (ENNReal.toNNReal_coe _)) 1

theorem advantage_naorReingoldProbGame_ddhTuple_ge (inLen : ℕ → ℕ) (d0 : F.Desc) (n : ℕ)
    (hm : 2 ≤ inLen n) :
    1 - 1 / (F.order d0 : ℝ≥0) - ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n ≤
      Game.advantage
        (F.naorReingoldProbRealGame (fun _ => PMF.pure d0) inLen
          (F.nrDDHTupleDistinguisher inLen d0) n)
        (F.naorReingoldWordIdealGame (fun _ => PMF.pure d0) inLen
          (F.nrDDHTupleDistinguisher inLen d0) n) := by
  have hgap := F.advantage_naorReingoldProbRealGame_wordRealGame_le (fun _ => PMF.pure d0) inLen
    (F.nrDDHTupleDistinguisher inLen d0) n
  have hword := F.advantage_naorReingoldWordGame_ddhTuple_ge inLen d0 n hm
  have htri := Game.advantage_triangle
    (F.naorReingoldWordRealGame (fun _ => PMF.pure d0) inLen
      (F.nrDDHTupleDistinguisher inLen d0) n)
    (F.naorReingoldProbRealGame (fun _ => PMF.pure d0) inLen
      (F.nrDDHTupleDistinguisher inLen d0) n)
    (F.naorReingoldWordIdealGame (fun _ => PMF.pure d0) inLen
      (F.nrDDHTupleDistinguisher inLen d0) n)
  rw [Game.advantage_comm
    (F.naorReingoldWordRealGame (fun _ => PMF.pure d0) inLen
      (F.nrDDHTupleDistinguisher inLen d0) n)
    (F.naorReingoldProbRealGame (fun _ => PMF.pure d0) inLen
      (F.nrDDHTupleDistinguisher inLen d0) n)] at htri
  refine tsub_le_iff_right.mpr ?_
  calc 1 - 1 / (F.order d0 : ℝ≥0)
      ≤ Game.advantage
          (F.naorReingoldWordRealGame (fun _ => PMF.pure d0) inLen
            (F.nrDDHTupleDistinguisher inLen d0) n)
          (F.naorReingoldWordIdealGame (fun _ => PMF.pure d0) inLen
            (F.nrDDHTupleDistinguisher inLen d0) n) := hword
    _ ≤ Game.advantage
          (F.naorReingoldProbRealGame (fun _ => PMF.pure d0) inLen
            (F.nrDDHTupleDistinguisher inLen d0) n)
          (F.naorReingoldWordRealGame (fun _ => PMF.pure d0) inLen
            (F.nrDDHTupleDistinguisher inLen d0) n) +
        Game.advantage
          (F.naorReingoldProbRealGame (fun _ => PMF.pure d0) inLen
            (F.nrDDHTupleDistinguisher inLen d0) n)
          (F.naorReingoldWordIdealGame (fun _ => PMF.pure d0) inLen
            (F.nrDDHTupleDistinguisher inLen d0) n) := htri
    _ ≤ ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n +
        Game.advantage
          (F.naorReingoldProbRealGame (fun _ => PMF.pure d0) inLen
            (F.nrDDHTupleDistinguisher inLen d0) n)
          (F.naorReingoldWordIdealGame (fun _ => PMF.pure d0) inLen
            (F.nrDDHTupleDistinguisher inLen d0) n) := add_le_add hgap le_rfl
    _ = Game.advantage
          (F.naorReingoldProbRealGame (fun _ => PMF.pure d0) inLen
            (F.nrDDHTupleDistinguisher inLen d0) n)
          (F.naorReingoldWordIdealGame (fun _ => PMF.pure d0) inLen
            (F.nrDDHTupleDistinguisher inLen d0) n) +
        ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := add_comm _ _

/-- Refutation of concrete group-PRF security against `WithinNRGroupQueries` below
`1 - 1 / F.order d0` without a DDH assumption. -/
theorem not_indistinguishableWithin_naorReingoldWordGame_of_not_ddh (inLen : ℕ → ℕ) (d0 : F.Desc)
    {ε : ℕ → ℕ → NNReal} (n : ℕ) (hm : 2 ≤ inLen n)
    (hlt : ε n 4 < 1 - 1 / (F.order d0 : ℝ≥0)) :
    ¬ Game.IndistinguishableWithin
        (F.naorReingoldWordRealGame (fun _ => PMF.pure d0) inLen)
        (F.naorReingoldWordIdealGame (fun _ => PMF.pure d0) inLen)
        (F.WithinNRGroupQueries (fun _ => PMF.pure d0)) ε :=
  Game.IndistinguishableWithin.not_of_lt n 4 (F.nrDDHTupleDistinguisher inLen d0)
    (fun _ _ => F.isQueryBounded_nrDDHTupleDistinguisher inLen d0 n _)
    (hlt.trans_le (F.advantage_naorReingoldWordGame_ddhTuple_ge inLen d0 n hm))

end Witnesses

end Cslib.Crypto.PrimeOrderGroupFamily
