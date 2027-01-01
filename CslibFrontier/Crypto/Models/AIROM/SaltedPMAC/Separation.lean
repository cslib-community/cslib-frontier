/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.MAC
import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.PRF
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Separation for Random-Oracle PMAC

This module gives zero-RO-query table-lookup preprocessing adversaries breaking unsalted
(`Salt = Unit`) single-block (`L = 1`) random-oracle PMAC in both the PRF game (`q = 2, T = 0`)
and the EUF-CMA game (`q = 1, T = 0`) whenever `|BitString m -> BitString m| <= 2 ^ S`, proves a
concrete numerical separation witness on `m = 5`, `L = 1`, `K = BitString 5`, `S = 160`, `T = 0`
(`>= 1 / 2` unsalted vs `< 1 / 4` salted with `Salt = BitString 32`), and records closed
non-vacuity examples (including `T >= 1` strictly `< 1`, `L = 0`, `q = 0`, `P = 0`, and
`Salt n = Unit` with `S n = 0`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPMAC.unsaltedPmacPrfAdversary`: zero-RO-query, two-query PRF
  preprocessing adversary against unsalted PMAC.
* `Cslib.Crypto.AIROM.SaltedPMAC.unsaltedPmacMacAdversary`: zero-RO-query, one-signing-query
  EUF-CMA preprocessing adversary against unsalted PMAC.

## Main results

* `Cslib.Crypto.AIROM.SaltedPMAC.isQueryBounded_unsaltedPmacPrfAdversary`,
  `Cslib.Crypto.AIROM.SaltedPMAC.isQueryBounded_unsaltedPmacMacAdversary`: zero-RO-query bounds.
* `Cslib.Crypto.AIROM.SaltedPMAC.advantage_unsaltedPmacPrfAdversary_ge`: unsalted PRF advantage
  lower bound `(2 ^ m / |K|) * (1 - (1 - 1 / 2 ^ m) ^ |K|) - 1 / 2 ^ m`.
* `Cslib.Crypto.AIROM.SaltedPMAC.succProbability_unsaltedPmacMacAdversary_ge`: unsalted EUF-CMA
  forgery probability lower bound `(2 ^ m / |K|) * (1 - (1 - 1 / 2 ^ m) ^ |K|)`.
* `Cslib.Crypto.AIROM.SaltedPMAC.salted_vs_unsalted_pmac_separation`: concrete separation witness
  (`>= 1 / 2` unsalted vs `< 1 / 4` salted for both PRF and EUF-CMA).
-/

namespace Cslib.Crypto.AIROM.SaltedPMAC

open Cslib.Crypto Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Table-Lookup Adversaries -/

section Attacks

variable {K : Type} {m : ℕ}

private noncomputable def pmacTable (m0 m1 : PMACMsg m 1)
    (H : PMACDomain Unit K m 1 → BitString m) : BitString m → BitString m :=
  open scoped Classical in
  Function.extend (fun k : K => saltedPmacEval H () k m0) (fun k => saltedPmacEval H () k m1)
    fun _ => 0

/-- Zero-RO-query, two-query preprocessing PRF distinguisher against unsalted (`Salt = Unit`)
single-block PMAC: queries `m0` and `m1` and checks whether the second tag matches the precomputed
table. -/
public noncomputable def unsaltedPmacPrfAdversary (m0 m1 : PMACMsg m 1) {S : ℕ}
    (hS : Fintype.card (BitString m → BitString m) ≤ 2 ^ S) :
    AIROMAdversary (PMACDomain Unit K m 1) (BitString m) S
      (Unit × Option (Option (BitString m) × BitString m))
      ((PMACMsg m 1 × Option (BitString m)) ⊕ Bool) where
  preprocess H := tableEmb hS (pmacTable m0 m1 H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (m0, none))
    | some (none, t0) => pure (Sum.inl (m1, some t0))
    | some (some t0, t1) =>
      pure (Sum.inr (decide (t1 = Function.invFun (tableEmb hS) σ t0)))

/-- Zero-RO-query, one-signing-query preprocessing EUF-CMA adversary against unsalted
(`Salt = Unit`) single-block PMAC: requests a tag on `m0` and forges `m1` via the precomputed
lookup table. -/
public noncomputable def unsaltedPmacMacAdversary (m0 m1 : PMACMsg m 1) {S : ℕ}
    (hS : Fintype.card (BitString m → BitString m) ≤ 2 ^ S) :
    AIROMAdversary (PMACDomain Unit K m 1) (BitString m) S
      (Unit × Option (Unit × BitString m))
      ((PMACMsg m 1 × Unit) ⊕ (PMACMsg m 1 × BitString m)) where
  preprocess H := tableEmb hS (pmacTable m0 m1 H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (m0, ()))
    | some (_, t0) => pure (Sum.inr (m1, Function.invFun (tableEmb hS) σ t0))

/-- `unsaltedPmacPrfAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedPmacPrfAdversary (m0 m1 : PMACMsg m 1) {S : ℕ}
    (hS : Fintype.card (BitString m → BitString m) ≤ 2 ^ S) :
    (unsaltedPmacPrfAdversary (K := K) m0 m1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedPmacPrfAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `unsaltedPmacMacAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedPmacMacAdversary (m0 m1 : PMACMsg m 1) {S : ℕ}
    (hS : Fintype.card (BitString m → BitString m) ≤ 2 ^ S) :
    (unsaltedPmacMacAdversary (K := K) m0 m1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedPmacMacAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

/-! ### Expected Hit Count of `k |-> PMAC_H((), k, [b0])` -/

private def domainEquiv :
    (K × BitString m) ⊕ (K × BitString m) ≃ PMACDomain Unit K m 1 where
  toFun
    | Sum.inl (k, b) => ((), Sum.inl (k, 0, b))
    | Sum.inr (k, d) => ((), Sum.inr (k, d))
  invFun
    | (_, Sum.inl (k, _, b)) => Sum.inl (k, b)
    | (_, Sum.inr (k, d)) => Sum.inr (k, d)
  left_inv := by rintro (⟨k, b⟩ | ⟨k, d⟩) <;> rfl
  right_inv := by
    rintro ⟨⟨⟩, ⟨k, i, b⟩ | ⟨k, d⟩⟩
    · simp only [Fin.eq_zero i]
    · rfl

private theorem bind_uniform_pmac_hit_eq [Fintype K]
    (b0 : BitString m) (t : BitString m) :
    open scoped Classical in
    (uniformOracle (PMACDomain Unit K m 1) (BitString m)).bind
      (fun H => PMF.pure (decide (∃ k : K, saltedPmacEval H () k ⟨[b0], by simp⟩ = t))) =
      (PMF.uniformOfFintype (K × BitString m → BitString m)).bind fun fIn =>
        (PMF.uniformOfFintype (K × BitString m → BitString m)).bind fun fOut =>
          PMF.pure (decide (∃ k : K, fOut (k, fIn (k, b0)) = t)) := by
  classical
  let eAll : ((K × BitString m → BitString m) × (K × BitString m → BitString m)) ≃
      (PMACDomain Unit K m 1 → BitString m) :=
    (Equiv.sumArrowEquivProdArrow (K × BitString m) (K × BitString m) (BitString m)).symm.trans
      (Equiv.arrowCongr (domainEquiv (K := K) (m := m)) (Equiv.refl (BitString m)))
  rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv eAll, PMF.bind_map,
    ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun fIn => congrArg _ (funext fun fOut => ?_))
  have heval : ∀ k, saltedPmacEval (eAll (fIn, fOut)) () k ⟨[b0], by simp⟩ =
      fOut (k, fIn (k, b0)) := fun k => by
    simp [saltedPmacEval, pmacDigest, UHF.xorHash, UHF.xorHashQueryAt, eAll, domainEquiv]
  simp_rw [heval]

private theorem prob_hit_pmac_tag_eq [Fintype K]
    (b0 : BitString m) (t : BitString m) :
    open scoped Classical in
    ∑ H : PMACDomain Unit K m 1 → BitString m,
      (uniformOracle (PMACDomain Unit K m 1) (BitString m) H).toReal *
        (if ∃ k : K, saltedPmacEval H () k ⟨[b0], by simp⟩ = t then (1 : ℝ) else 0) =
      1 - (1 - 1 / (2 : ℝ) ^ m) ^ Fintype.card K := by
  classical
  let inEmb (fIn : K × BitString m → BitString m) : Fin (Fintype.card K) ↪ (K × BitString m) :=
    ⟨fun i => ((Fintype.equivFin K).symm i, fIn ((Fintype.equivFin K).symm i, b0)),
      fun _ _ h => by simpa using (Prod.mk.inj h).1⟩
  have hinner (fIn : K × BitString m → BitString m) :
      ((PMF.uniformOfFintype (K × BitString m → BitString m)).bind fun fOut =>
          PMF.pure (decide (∃ k : K, fOut (k, fIn (k, b0)) = t))) true =
        1 - (1 - (Fintype.card (BitString m) : ℝ≥0∞)⁻¹) ^ Fintype.card K := by
    have hset : {fOut : K × BitString m → BitString m | ∃ k : K, fOut (k, fIn (k, b0)) = t} =
        (fun fOut i => fOut (inEmb fIn i)) ⁻¹' {v | ∃ i, v i ∈ ({t} : Set (BitString m))} := by
      ext fOut
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, inEmb]
      exact ⟨fun ⟨k, hk⟩ => ⟨Fintype.equivFin K k, by
          change fOut ((Fintype.equivFin K).symm (Fintype.equivFin K k),
            fIn ((Fintype.equivFin K).symm (Fintype.equivFin K k), b0)) = t
          simpa using hk⟩,
        fun ⟨i, hi⟩ => ⟨(Fintype.equivFin K).symm i, hi⟩⟩
    have hp := Probability.PMF.toOuterMeasure_iid_exists
      (PMF.uniformOfFintype (BitString m)) ({t} : Set (BitString m)) (Fintype.card K)
    rw [Probability.PMF.iid_uniformOfFintype,
      ← Probability.PMF.uniformOfFintype_pi_map_comp_embedding (inEmb fIn),
      PMF.toOuterMeasure_map_apply, ← hset, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply] at hp
    rw [PMF.bind_apply, ← hp, PMF.toOuterMeasure_apply]
    exact tsum_congr fun fOut => by
      by_cases h : ∃ k : K, fOut (k, fIn (k, b0)) = t <;> simp [h]
  rw [show ∑ H : PMACDomain Unit K m 1 → BitString m,
        (uniformOracle (PMACDomain Unit K m 1) (BitString m) H).toReal *
          (if ∃ k : K, saltedPmacEval H () k ⟨[b0], by simp⟩ = t then (1 : ℝ) else 0) =
        (((uniformOracle (PMACDomain Unit K m 1) (BitString m)).bind
          fun H => PMF.pure (decide (∃ k : K, saltedPmacEval H () k ⟨[b0], by simp⟩ = t)))
            true).toReal by
      rw [Probability.PMF.bind_apply_toReal]
      exact Finset.sum_congr rfl fun H _ => by
        by_cases h : ∃ k : K, saltedPmacEval H () k ⟨[b0], by simp⟩ = t <;> simp [h],
    bind_uniform_pmac_hit_eq, PMF.bind_apply]
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, one_div]
  have hle : (Fintype.card (BitString m) : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Fintype.card_pos (α := BitString m))
  have hcard : (Fintype.card (BitString m) : ℝ) = (2 : ℝ) ^ m := by
    rw [BitString.card]
    push_cast
    rfl
  rw [← hcard]
  ennreal_to_real

private theorem expected_pmac_table_hits_ge [Fintype K] [Nonempty K]
    (b0 : BitString m) (m1 : PMACMsg m 1) :
    open scoped Classical in
    ((2 : ℝ) ^ m / (Fintype.card K : ℝ)) * (1 - (1 - 1 / (2 : ℝ) ^ m) ^ Fintype.card K) ≤
      ∑ H : PMACDomain Unit K m 1 → BitString m,
        (uniformOracle (PMACDomain Unit K m 1) (BitString m) H).toReal *
          ((Fintype.card K : ℝ)⁻¹ * ∑ k : K,
            if saltedPmacEval H () k m1 =
              pmacTable ⟨[b0], by simp⟩ m1 H (saltedPmacEval H () k ⟨[b0], by simp⟩)
            then (1 : ℝ) else 0) := by
  classical
  let m0 : PMACMsg m 1 := ⟨[b0], by simp⟩
  have hexp : (2 : ℝ) ^ m * (1 - (1 - 1 / (2 : ℝ) ^ m) ^ Fintype.card K) =
      ∑ H : PMACDomain Unit K m 1 → BitString m,
        (uniformOracle (PMACDomain Unit K m 1) (BitString m) H).toReal *
          ((Finset.univ.image fun k : K => saltedPmacEval H () k m0).card : ℝ) := by
    simp_rw [show ∀ H : PMACDomain Unit K m 1 → BitString m,
      ((Finset.univ.image fun k : K => saltedPmacEval H () k m0).card : ℝ) =
        ∑ t : BitString m, if ∃ k : K, saltedPmacEval H () k m0 = t then (1 : ℝ) else 0
      from fun _ => by simp, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [m0, prob_hit_pmac_tag_eq b0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [show ((2 : ℝ) ^ m / (Fintype.card K : ℝ)) * (1 - (1 - 1 / (2 : ℝ) ^ m) ^ Fintype.card K) =
      (Fintype.card K : ℝ)⁻¹ * ((2 : ℝ) ^ m * (1 - (1 - 1 / (2 : ℝ) ^ m) ^ Fintype.card K)) by
      ring, hexp, Finset.mul_sum]
  exact Finset.sum_le_sum fun H _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (image_card_le_sum_extend (fun k : K => saltedPmacEval H () k m0)
        (fun k _ => saltedPmacEval H () k m1) (fun _ => 0))
      (by positivity)) ENNReal.toReal_nonneg

private theorem unsaltedPmacPrf_rand_eq [Fintype K]
    {m0 m1 : PMACMsg m 1} (hne : m0 ≠ m1) {S : ℕ}
    (hS : Fintype.card (BitString m → BitString m) ≤ 2 ^ S) :
    (Game.succProbability
      (saltedPmacRandGame (Salt := Unit) 2 (unsaltedPmacPrfAdversary (K := K) m0 m1 hS)) : ℝ) =
      1 / (2 : ℝ) ^ m := by
  classical
  set A := unsaltedPmacPrfAdversary (K := K) m0 m1 hS
  have hrun (H : PMACDomain Unit K m 1 → BitString m) :
      ProbComp.eval ((saltedPmacRandExp 2 (A.online (A.preprocess H))).run
        fun x => pure (H x)) true = (Fintype.card (BitString m) : ℝ≥0∞)⁻¹ := by
    have hrf : (PMF.uniformOfFintype (PMACMsg m 1 → BitString m)).bind
        (fun rf => PMF.pure (decide (rf m1 = pmacTable m0 m1 H (rf m0)))) true =
        (Fintype.card (BitString m) : ℝ≥0∞)⁻¹ := by
      rw [Probability.PMF.bind_uniformOfFintype_pi_pair hne
        (fun x₀ x₁ => PMF.pure (decide (x₁ = pmacTable m0 m1 H x₀))), PMF.bind_apply]
      trans ∑' x₀ : BitString m,
        (PMF.uniformOfFintype (BitString m)) x₀ * (Fintype.card (BitString m) : ℝ≥0∞)⁻¹
      · exact tsum_congr fun x₀ => congrArg (_ * ·) (by simpa only [eq_comm] using
          Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (pmacTable m0 m1 H x₀))
      · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    convert hrf using 1
    simp only [saltedPmacRandExp, saltedPmacRandLoop, pmacLoop, A, unsaltedPmacPrfAdversary,
      run_bind, run_sample, run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_apply, tsum_fintype, Fintype.sum_unique,
      PMF.uniformOfFintype_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
    rw [Function.leftInverse_invFun (tableEmb hS).injective]
  rw [Game.coe_succProbability, saltedPmacRandGame, airomGame, PMF.bind_apply]
  simp_rw [hrun]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    BitString.card, Nat.cast_pow, Nat.cast_ofNat, one_div]

/-- **Unsalted PMAC PRF Break.** Whenever `[b0] != m1` and
`|BitString m -> BitString m| <= 2 ^ S`, the zero-RO-query, two-query `unsaltedPmacPrfAdversary`
distinguishes unsalted single-block PMAC from a random function with advantage at least
`(2 ^ m / |K|) * (1 - (1 - 1 / 2 ^ m) ^ |K|) - 1 / 2 ^ m`. -/
public theorem advantage_unsaltedPmacPrfAdversary_ge [Fintype K] [Nonempty K]
    (b0 : BitString m) {m1 : PMACMsg m 1} (hne : (⟨[b0], by simp⟩ : PMACMsg m 1) ≠ m1) {S : ℕ}
    (hS : Fintype.card (BitString m → BitString m) ≤ 2 ^ S) :
    ((2 : ℝ) ^ m / (Fintype.card K : ℝ)) * (1 - (1 - 1 / (2 : ℝ) ^ m) ^ Fintype.card K) -
        1 / (2 : ℝ) ^ m ≤
      (Game.advantage
        (saltedPmacRealGame (Salt := Unit) 2
          (unsaltedPmacPrfAdversary (K := K) ⟨[b0], by simp⟩ m1 hS))
        (saltedPmacRandGame (Salt := Unit) 2
          (unsaltedPmacPrfAdversary (K := K) ⟨[b0], by simp⟩ m1 hS)) : ℝ) := by
  classical
  let m0 : PMACMsg m 1 := ⟨[b0], by simp⟩
  set A := unsaltedPmacPrfAdversary (K := K) m0 m1 hS
  have hreal_ge : ((2 : ℝ) ^ m / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (2 : ℝ) ^ m) ^ Fintype.card K) ≤
      (Game.succProbability (saltedPmacRealGame (Salt := Unit) 2 A) : ℝ) := by
    refine (expected_pmac_table_hits_ge b0 m1).trans_eq ?_
    rw [Game.coe_succProbability, saltedPmacRealGame, airomGame,
      Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun H _ => congrArg (_ * ·) ?_
    simp only [saltedPmacRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
      Nat.cast_one, inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, ← Finset.mul_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => ?_)
    simp only [saltedPmacRealLoop, pmacLoop, A, unsaltedPmacPrfAdversary, run_bind,
      run_saltedPmacEvalM_pure, run_pure, pure_bind]
    change (if saltedPmacEval H () k m1 = pmacTable m0 m1 H (saltedPmacEval H () k m0)
        then (1 : ℝ) else 0) =
      Pr[pure (decide (saltedPmacEval H () k m1 =
        Function.invFun (tableEmb hS) (tableEmb hS (pmacTable m0 m1 H))
          (saltedPmacEval H () k m0)))]
    rw [Function.leftInverse_invFun (tableEmb hS).injective]
    by_cases h : saltedPmacEval H () k m1 = pmacTable m0 m1 H (saltedPmacEval H () k m0) <;>
      simp [h, ProbComp.eval_pure]
  have hrand_eq := unsaltedPmacPrf_rand_eq (K := K) hne hS
  rw [Game.coe_advantage]
  linarith [le_abs_self ((Game.succProbability (saltedPmacRealGame (Salt := Unit) 2 A) : ℝ) -
    (Game.succProbability (saltedPmacRandGame (Salt := Unit) 2 A) : ℝ))]

/-- **Unsalted PMAC EUF-CMA Break.** Whenever `[b0] != m1` and
`|BitString m -> BitString m| <= 2 ^ S`, the zero-RO-query, one-signing-query
`unsaltedPmacMacAdversary` forges with probability at least
`(2 ^ m / |K|) * (1 - (1 - 1 / 2 ^ m) ^ |K|)`. -/
public theorem succProbability_unsaltedPmacMacAdversary_ge [Fintype K] [Nonempty K]
    (b0 : BitString m) {m1 : PMACMsg m 1} (hne : (⟨[b0], by simp⟩ : PMACMsg m 1) ≠ m1) {S : ℕ}
    (hS : Fintype.card (BitString m → BitString m) ≤ 2 ^ S) :
    ((2 : ℝ) ^ m / (Fintype.card K : ℝ)) * (1 - (1 - 1 / (2 : ℝ) ^ m) ^ Fintype.card K) ≤
      (Game.succProbability
        (saltedPmacMacGame (Salt := Unit) 1
          (unsaltedPmacMacAdversary (K := K) ⟨[b0], by simp⟩ m1 hS)) : ℝ) := by
  classical
  let m0 : PMACMsg m 1 := ⟨[b0], by simp⟩
  let A := unsaltedPmacMacAdversary (K := K) m0 m1 hS
  refine (expected_pmac_table_hits_ge b0 m1).trans_eq ?_
  rw [Game.coe_succProbability, saltedPmacMacGame, airomGame, Probability.PMF.bind_apply_toReal]
  refine Finset.sum_congr rfl fun H _ => congrArg (_ * ·) ?_
  unfold saltedPmacMacExp
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, ← Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => ?_)
  simp only [saltedPmacMacLoop, unsaltedPmacMacAdversary, run_bind, run_saltedPmacEvalM_pure,
    run_pure, pure_bind]
  change (if saltedPmacEval H () k m1 = pmacTable m0 m1 H (saltedPmacEval H () k m0)
      then (1 : ℝ) else 0) =
    Pr[pure (decide (m1 ∉ [m0] ∧
      saltedPmacEval H () k m1 =
        Function.invFun (tableEmb hS) (tableEmb hS (pmacTable m0 m1 H))
          (saltedPmacEval H () k m0)))]
  rw [Function.leftInverse_invFun (tableEmb hS).injective]
  have hne' : m1 ≠ m0 := hne.symm
  by_cases h : saltedPmacEval H () k m1 = pmacTable m0 m1 H (saltedPmacEval H () k m0) <;>
    simp [h, hne', ProbComp.eval_pure]

end Attacks

/-! ### Concrete Separation Witness and Non-Vacuity Examples -/

private theorem one_sub_pow_le_two_fifths :
    ((1 - 1 / (32 : ℝ)) ^ 32 : ℝ) ≤ 2 / 5 := by
  have h1 : (1 - 1 / (32 : ℝ)) ≤ Real.exp (-(1 / 32 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 32 : ℝ))]
  have h2 : ((1 - 1 / (32 : ℝ)) ^ 32 : ℝ) ≤ (Real.exp (-(1 / 32 : ℝ))) ^ 32 :=
    pow_le_pow_left₀ (by norm_num) h1 32
  have h3 : (Real.exp (-(1 / 32 : ℝ))) ^ 32 = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]
    norm_num
  have h4 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  exact (h2.trans_eq h3).trans ((inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith))

/-- **Salted vs. Unsalted PMAC Separation Witness.** On `m = 5`, `L = 1`, `K = BitString 5`,
`S = 160`, and `T = 0`: unsalted (`Salt = Unit`) PMAC is broken with PRF advantage `>= 1 / 2`
(`q = 2`) and EUF-CMA forgery probability `>= 1 / 2` (`q = 1`), whereas every `(160, 0)`-`AI-ROM`
adversary against salted PMAC with `Salt = BitString 32` achieves strictly below `1 / 4` in both. -/
public theorem salted_vs_unsalted_pmac_separation :
    let m0 : PMACMsg 5 1 := ⟨[fun _ => false], by simp⟩
    let m1 : PMACMsg 5 1 := ⟨[fun _ => true], by simp⟩
    (∃ (hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160),
      (unsaltedPmacPrfAdversary (K := BitString 5) m0 m1 hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedPmacRealGame (Salt := Unit) 2
          (unsaltedPmacPrfAdversary (K := BitString 5) m0 m1 hS))
        (saltedPmacRandGame (Salt := Unit) 2
          (unsaltedPmacPrfAdversary (K := BitString 5) m0 m1 hS)) : ℝ) ∧
      (unsaltedPmacMacAdversary (K := BitString 5) m0 m1 hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (saltedPmacMacGame (Salt := Unit) 1
          (unsaltedPmacMacAdversary (K := BitString 5) m0 m1 hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (PMACDomain (BitString 32) (BitString 5) 5 1) (BitString 5)
        160 (BitString 32 × Option (State × BitString 5)) ((PMACMsg 5 1 × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedPmacRealGame 2 A) (saltedPmacRandGame 2 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (PMACDomain (BitString 32) (BitString 5) 5 1) (BitString 5)
        160 (BitString 32 × Option (State × BitString 5))
        ((PMACMsg 5 1 × State) ⊕ (PMACMsg 5 1 × BitString 5))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedPmacMacGame 1 A) : ℝ) < 1 / 4) := by
  intro m0 m1
  have hne : m0 ≠ m1 := fun h => by
    simp only [m0, m1, Subtype.mk.injEq, List.cons.injEq, and_true] at h
    exact Bool.false_ne_true (congrFun h 0)
  have hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160 := by simp [BitString]
  have hcard : Fintype.card (BitString 5) = 32 := by simp [BitString]
  have hSalt : Fintype.card (BitString 32) = 2 ^ 32 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  refine ⟨⟨hS, isQueryBounded_unsaltedPmacPrfAdversary _ _ hS, ?_,
      isQueryBounded_unsaltedPmacMacAdversary _ _ hS, ?_⟩, ?_, ?_⟩
  · have h := advantage_unsaltedPmacPrfAdversary_ge (K := BitString 5) (fun _ => false) hne hS
    rw [hcard] at h
    exact le_trans (by linarith [one_sub_pow_le_two_fifths]) h
  · have h := succProbability_unsaltedPmacMacAdversary_ge (K := BitString 5) (fun _ => false) hne hS
    rw [hcard] at h
    exact le_trans (by linarith [one_sub_pow_le_two_fifths]) h
  · intro State A hA
    have h := airom_saltedPmacPRF_le (q := 2) (P := 32768) A hA (by norm_num)
      (slack := 5) (by norm_num)
    have hlin := Real.add_one_le_exp
      (-(Real.log 2 * ((160 : ℝ) + 5) * (4 : ℝ) / (32768 : ℝ)))
    have hlog : Real.log 2 ≤ 1 := Real.log_two_lt_one.le
    rw [show Nat.choose 2 2 = 1 by decide] at h
    simp only [Nat.cast_ofNat, mul_zero, Nat.cast_zero, zero_div, add_zero,
      Nat.cast_one, hSalt, hcard, h2pow] at h
    norm_num at h hlin
    exact lt_of_le_of_lt h (by linarith)
  · intro State A hA
    have h := airom_saltedPmacMac_le_two (q := 1) (P := 1024) A hA 5 (by norm_num)
    rw [show Nat.choose 2 2 = 1 by decide] at h
    simp only [Nat.cast_ofNat, mul_zero, Nat.cast_zero, zero_div, add_zero,
      Nat.cast_one, hSalt, hcard, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

private example :
    open scoped Classical in
    let O : BitFixingOracle (PMACDomain (BitString 8) (BitString 8) 8 2) (BitString 8) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ _ => 0 }
    let msg0 : PMACMsg 8 2 := ⟨[], by simp⟩
    let B (c : BitString 8 × Option (Unit × BitString 8)) :
        ProbOracleComp (fun _ : PMACDomain (BitString 8) (BitString 8) 8 2 => BitString 8)
          ((PMACMsg 8 2 × Unit) ⊕ Bool) := do
      let _ ← ProbOracleComp.query (c.1, Sum.inr (0, 0))
      match c.2 with
      | none => return Sum.inl (msg0, ())
      | some _ => return Sum.inr false
    (Game.advantage (bfromGame O (saltedPmacRealExp 2) B)
      (bfromGame O (saltedPmacRandExp 2) B) : ℝ) < 1 := by
  classical
  intro O msg0 B
  have hb := bfrom_saltedPmacPRF_le (q := 2) (T := 1) O B fun c => by
    refine ((IsQueryBounded.query (spec := fun _ : PMACDomain (BitString 8) (BitString 8) 8 2 =>
      BitString 8) (c.1, Sum.inr (0, 0))).bind (m := 0) fun _ => ?_).mono (by omega)
    cases c.2 <;> exact (.pure _ 0 : (pure _ : ProbOracleComp _ _).IsQueryBounded 0)
  simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at hb
  rw [show Nat.choose 2 2 = 1 by decide] at hb
  exact lt_of_le_of_lt hb (by norm_num)

private example :
    open scoped Classical in
    let O : BitFixingOracle (PMACDomain (BitString 8) (BitString 8) 8 0) (BitString 8) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ _ => 0 }
    let msg0 : PMACMsg 8 0 := ⟨[], by simp⟩
    let B (_ : BitString 8 × Option (Unit × BitString 8)) :
        ProbOracleComp (fun _ : PMACDomain (BitString 8) (BitString 8) 8 0 => BitString 8)
          ((PMACMsg 8 0 × Unit) ⊕ (PMACMsg 8 0 × BitString 8)) :=
      pure (Sum.inr (msg0, 0))
    (Game.succProbability (bfromGame O (saltedPmacMacExp 0) B) : ℝ) ≤ 1 / 256 := by
  classical
  intro O msg0 B
  refine (bfrom_saltedPmacMac_le (T := 0) O B fun _ => .pure _ 0).trans_eq ?_
  simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  norm_num

private example {State : Type}
    (A : AIROMAdversary (PMACDomain (BitString 8) (BitString 8) 8 2) (BitString 8) 8
      (BitString 8 × Option (State × BitString 8))
      ((PMACMsg 8 2 × State) ⊕ (PMACMsg 8 2 × BitString 8)))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedPmacMacGame 1 A) : ℝ) < 1 := by
  have h := airom_saltedPmacMac_le_two (q := 1) (P := 96) A hA 4 (by norm_num)
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [show Nat.choose 2 2 = 1 by decide] at h
  simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, h2pow] at h
  exact lt_of_le_of_lt h (by norm_num)

private theorem negligible_bitString_two_pow :
    Negligible (fun n => ((2 ^ n : ℕ) : ℝ≥0) /
      ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (BitString n) : ℝ≥0))) := by
  have hle : ∀ᶠ n in Filter.atTop,
      (((2 ^ n : ℕ) : ℝ≥0) /
        ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (BitString n) : ℝ≥0)) : ℝ) ≤
      ((1 : ℕ) : ℝ) / (2 : ℝ) ^ n := .of_forall fun n => by
    simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, NNReal.coe_pow, NNReal.coe_ofNat,
      Nat.cast_one]
    exact le_of_eq (by field_simp)
  have hp : PolynomiallyBounded (fun _ : ℕ => 1) := .const 1
  negligible eventually hle

private example {State : ℕ → Type}
    (A : ∀ n, AIROMAdversary (PMACDomain (BitString n) (BitString n) n n) (BitString n) (2 ^ n)
      (BitString n × Option (State n × BitString n)) ((PMACMsg n n × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.advantage (saltedPmacRealGame n (A n))
      (saltedPmacRandGame n (A n))) :=
  negligible_airom_saltedPmacPRF .id .id .id negligible_bitString_two_pow
    (.of_forall fun n => by simp [BitString]) (.of_forall fun _ => le_rfl) A (.of_forall hA)

private example {State : ℕ → Type}
    (A : ∀ n, AIROMAdversary (PMACDomain Unit (BitString n) n n) (BitString n) 0
      (Unit × Option (State n × BitString n)) ((PMACMsg n n × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.advantage (saltedPmacRealGame n (A n))
      (saltedPmacRandGame n (A n))) :=
  negligible_airom_saltedPmacPRF .id .id .id
    (by
      have h0 : (fun n => ((0 : ℕ) : ℝ≥0) /
          ((Fintype.card Unit : ℝ≥0) * (Fintype.card (BitString n) : ℝ≥0))) = fun _ => 0 := by
        funext n
        simp
      rw [h0]
      negligible)
    (.of_forall fun n => by simp [BitString]) (.of_forall fun _ => le_rfl) A (.of_forall hA)

private example {State : ℕ → Type}
    (A : ∀ n, AIROMAdversary (PMACDomain (BitString n) (BitString n) n n) (BitString n) (2 ^ n)
      (BitString n × Option (State n × BitString n))
      ((PMACMsg n n × State n) ⊕ (PMACMsg n n × BitString n)))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.succProbability (saltedPmacMacGame n (A n))) :=
  negligible_airom_saltedPmacMac .id .id .id negligible_bitString_two_pow
    (.of_forall fun n => by simp [BitString]) (.of_forall fun _ => le_rfl) A (.of_forall hA)

end Cslib.Crypto.AIROM.SaltedPMAC
