/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.HashChainAuth
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import CslibFrontier.Crypto.Computational.HashChainAuth
import CslibFrontier.Crypto.Computational.HashChainAuth.Concrete
import CslibFrontier.Tactic.RealizePPT

/-!
# Hash-Chain Authentication and Forgery-Game Tests

Consolidated concrete hash-chain authentication and forgery-game boundary tests.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.Protocols.HashChainAuth

open Cslib
open Cslib.Crypto.Protocols.HashChainAuth
open scoped ENNReal


/-- Bijective `10`-cycle transition `x ↦ 2 * x + 1` on `ZMod 11` (`0 → 1 → 3 → 7 → 4 → 9 → 8 → 6
→ 2 → 5 → 0`). -/
def hStep11 (x : ZMod 11) : ZMod 11 :=
  2 * x + 1

/-- Non-injective transition on `ZMod 7` with prefix `0 → 1 → 2 → 3` and cycle `3 → 1`. -/
def hCycle7 (x : ZMod 7) : ZMod 7 :=
  if x = 3 then 1 else x + 1

/-- Concrete MAC over `ZMod 11`. -/
def mac11 (k m : ZMod 11) : ZMod 11 :=
  k * m + 3

/-- Concrete MAC over `ZMod 7`. -/
def mac7 (k m : ZMod 7) : ZMod 7 :=
  2 * k + m

/-- TESLA key-disclosure schedule `i ↦ 10 * i`. -/
def discloseSch (i : ℕ) : ℕ :=
  10 * i

/-- Uniform 2-seed sampler over `ZMod 11` (`0` or `6`). -/
noncomputable def seedSample11 : ProbComp (ZMod 11) :=
  (fun b : Fin 2 => if b.val = 0 then (0 : ZMod 11) else 6) <$> ProbComp.unifFin 1

/-- Concrete skip adversary accepting when `st.current = otp hStep11 0 5 0` and returning `(0, 0)`
otherwise. -/
def skipAdv11 (st : VerifierState (ZMod 11)) : ProbComp (ℕ × ZMod 11) :=
  pure (if st.current = otp hStep11 0 5 0 then (3, otp hStep11 0 5 3) else (0, 0))

/-- Concrete S/KEY sequential execution (`authenticateSeq`), step invariant, and chain-exhaustion
rejection once `step` hits `limit`. -/
theorem skey_execution_and_limit_boundary :
    otp hStep11 0 5 0 = (9 : ZMod 11) ∧
      authenticateSeq hStep11 (initState hStep11 0 5)
          ((List.range 5).map fun k => otp hStep11 0 5 (k + 1)) =
        some ⟨0, 5, 5⟩ ∧
      verifySkip hStep11 ⟨otp hStep11 0 5 1, 1, 5⟩ 3 (otp hStep11 0 5 4) = true ∧
      hStep11 (5 : ZMod 11) = 0 ∧
      verifyNext hStep11 ⟨0, 5, 5⟩ (5 : ZMod 11) = false ∧
      hStep11^[3] (5 : ZMod 11) = otp hStep11 0 5 3 ∧
      verifySkip hStep11 ⟨otp hStep11 0 5 3, 3, 5⟩ 3 (5 : ZMod 11) = false := by
  have hseq : authenticateSeq hStep11 (initState hStep11 0 5)
      ((List.range 5).map fun k => otp hStep11 0 5 (k + 1)) = some ⟨0, 5, 5⟩ := by
    have hmap : (authenticateSeq hStep11 (initState hStep11 0 5)
        ((List.range 5).map fun k => otp hStep11 0 5 (k + 1))).map
          (fun st => (st.current, st.step, st.limit)) = some (0, 5, 5) := by decide
    rcases Option.map_eq_some_iff.mp hmap with ⟨⟨c, s, l⟩, hauth, heq⟩
    cases heq
    exact hauth
  exact ⟨by decide, hseq, by decide, by decide, by decide, by decide, by decide⟩

/-- Anti-replay under `ChainAcyclic hStep11 0 9` contrasted with **both** an injective `10`-cycle
replay witness (`hStep11`, `skip = 10`) and a non-injective short-cycle replay witness (`hCycle7`,
`0 → 1 → 2 → 3 → 1`). -/
theorem antiReplay_and_cycle_counterexamples :
    ChainAcyclic hStep11 0 9 ∧
      verifySkip hStep11 ⟨otp hStep11 0 5 3, 3, 5⟩ 2 (otp hStep11 0 5 2) = false ∧
      verifySkip hStep11 ⟨otp hStep11 0 5 2, 2, 5⟩ 1 (otp hStep11 0 5 0) = false ∧
      Function.Injective hStep11 ∧
      verifySkip hStep11 ⟨otp hStep11 0 15 2, 2, 15⟩ 10 (otp hStep11 0 15 2) = true ∧
      ChainAcyclic hCycle7 0 3 ∧
      verifySkip hCycle7 ⟨otp hCycle7 0 3 0, 0, 3⟩ 3 (otp hCycle7 0 3 0) = true ∧
      verifySkip hCycle7 ⟨otp hCycle7 0 5 2, 2, 5⟩ 2 (otp hCycle7 0 5 1) = true := by
  have hacyc11 : ChainAcyclic hStep11 0 9 := by
    have hfin : ∀ a b : Fin 10, a.val < b.val → hStep11^[a.val] 0 ≠ hStep11^[b.val] 0 := by
      decide
    intro a b hab hbm
    exact hfin ⟨a, by omega⟩ ⟨b, Nat.lt_succ_of_le hbm⟩ hab
  have hinj11 : Function.Injective hStep11 := by
    intro a b hab
    have hfin : ∀ x y : ZMod 11, hStep11 x = hStep11 y → x = y := by decide
    exact hfin a b hab
  have hacyc7 : ChainAcyclic hCycle7 0 3 := by
    have hfin : ∀ a b : Fin 4, a.val < b.val → hCycle7^[a.val] 0 ≠ hCycle7^[b.val] 0 := by
      decide
    intro a b hab hbm
    exact hfin ⟨a, by omega⟩ ⟨b, Nat.lt_succ_of_le hbm⟩ hab
  refine ⟨hacyc11,
    not_verifySkip_replay hStep11 0 (n := 5) (m := 9) (s := 3) (i' := 2) (skip := 2)
      (by decide) (by decide) hacyc11,
    not_verifySkip_replay hStep11 0 (n := 5) (m := 9) (s := 2) (i' := 0) (skip := 1)
      (by decide) (by decide) hacyc11,
    hinj11, by decide, hacyc7, by decide, by decide⟩

/-- Seed-sampled `ProbComp` skip-adversary reduction to `Cslib.Crypto.inversionExperiment` on
`ZMod 11` with exact `(2 : ℝ≥0∞)⁻¹` success probability. -/
theorem inversion_reduction_zmod11 :
    (ProbComp.eval do
      let seed ← seedSample11
      let p ← skipAdv11 ⟨otp hStep11 seed 5 0, 0, 5⟩
      return verifySkip hStep11 ⟨otp hStep11 seed 5 0, 0, 5⟩ p.fst p.snd) true = (2 : ℝ≥0∞)⁻¹ ∧
    (ProbComp.eval do
      let seed ← seedSample11
      let p ← skipAdv11 ⟨otp hStep11 seed 5 0, 0, 5⟩
      return verifySkip hStep11 ⟨otp hStep11 seed 5 0, 0, 5⟩ p.fst p.snd) true ≤
    (ProbComp.eval (Cslib.Crypto.inversionExperiment
      (hStep11^[5 - 0 - 1] <$> seedSample11) hStep11 fun y => do
        let p ← skipAdv11 ⟨y, 0, 5⟩
        return hStep11^[p.fst - 1] p.snd)) true := by
  have hred := probComp_verifySkip_le_inversionExperiment seedSample11 hStep11 (n := 5) (s := 0)
    (by decide) skipAdv11
  have hlhs :
      (ProbComp.eval do
        let seed ← seedSample11
        let p ← skipAdv11 ⟨otp hStep11 seed 5 0, 0, 5⟩
        return verifySkip hStep11 ⟨otp hStep11 seed 5 0, 0, 5⟩ p.fst p.snd)
          true = (2 : ℝ≥0∞)⁻¹ := by
    have h0 : verifySkip hStep11 ⟨otp hStep11 0 5 0, 0, 5⟩ 3 (otp hStep11 0 5 3) = true := by
      decide
    have h1 : verifySkip hStep11 ⟨otp hStep11 6 5 0, 0, 5⟩ 0 (0 : ZMod 11) = false := by
      decide
    have hne : otp hStep11 6 5 0 ≠ otp hStep11 0 5 0 := by decide
    rw [seedSample11, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
      ProbComp.eval_unifFin, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
    simp only [Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero,
      skipAdv11, ite_eq_right hne, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      h0, h1, PMF.pure_apply, Bool.true_eq_false, mul_one, mul_zero, add_zero,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    norm_num
  exact ⟨hlhs, hred⟩

/-- TESLA concrete verification, non-MAC second-preimage collision branch (`hCycle7`),
injective-chain key binding (`hStep11`), and late-packet rejection vs post-disclosure bypass. -/
theorem tesla_concrete_boundaries :
    teslaAuthenticate hStep11 mac11 discloseSch 1 (otp hStep11 0 5 1) 35
        (teslaMakePacket mac11 4 (otp hStep11 0 5 4) 6) (otp hStep11 0 5 4) = true ∧
      (∀ (pkt : Packet (ZMod 11) (ZMod 11)) (k : ZMod 11), pkt.interval ≤ 5 →
        teslaAuthenticate hStep11 mac11 discloseSch 1 (otp hStep11 0 5 1) 35 pkt k = true →
        k = otp hStep11 0 5 pkt.interval ∧ mac11 (otp hStep11 0 5 pkt.interval) pkt.msg = pkt.tag) ∧
      ((3 : ZMod 7) ≠ otp hCycle7 0 2 2 ∧
        hCycle7 3 = otp hCycle7 0 2 1 ∧
        teslaAuthenticate hCycle7 mac7 discloseSch 0 (otp hCycle7 0 2 0) 15
          (teslaMakePacket mac7 2 3 5) 3 = true ∧
        mac7 3 5 ≠ mac7 (otp hCycle7 0 2 2) 5 ∧
        ∃ m < 2, hCycle7^[m] (3 : ZMod 7) ≠ otp hCycle7 0 2 (2 - m) ∧
          hCycle7 (hCycle7^[m] 3) = otp hCycle7 0 2 (2 - m - 1)) ∧
      teslaAuthenticate hStep11 mac11 discloseSch 1 (otp hStep11 0 5 1) 40
          (teslaMakePacket mac11 4 (otp hStep11 0 5 4) 9) (otp hStep11 0 5 4) = false ∧
      (teslaVerifyKey hStep11 1 (otp hStep11 0 5 1) 4 (otp hStep11 0 5 4) &&
        decide (mac11 (otp hStep11 0 5 4) (teslaMakePacket mac11 4 (otp hStep11 0 5 4) 9).msg =
          (teslaMakePacket mac11 4 (otp hStep11 0 5 4) 9).tag)) = true := by
  have hinj11 : Function.Injective hStep11 := by
    intro a b hab
    have hfin : ∀ x y : ZMod 11, hStep11 x = hStep11 y → x = y := by decide
    exact hfin a b hab
  have hcol : ∃ m < 2, hCycle7^[m] (3 : ZMod 7) ≠ otp hCycle7 0 2 (2 - m) ∧
      hCycle7 (hCycle7^[m] 3) = otp hCycle7 0 2 (2 - m - 1) := by
    have hdiv := tesla_forgery_dichotomy hCycle7 mac7 discloseSch 0 (n := 2) (j := 0)
      (arrivalTime := 15) (teslaMakePacket mac7 2 3 5) 3 (by decide) (by decide)
    rcases hdiv.right with hmac | ⟨_, _, hcol⟩
    · exact absurd hmac (by decide)
    · exact hcol
  refine ⟨by decide,
    fun pkt k hle hauth =>
      match tesla_of_injective hStep11 hinj11 mac11 discloseSch 0 pkt k hle hauth with
      | ⟨_, _, hk, hmac⟩ => ⟨hk, hmac⟩,
    ⟨by decide, by decide, by decide, by decide, hcol⟩,
    by decide, by decide⟩


end CslibFrontierTests.Crypto.Protocols.HashChainAuth

end

section

namespace CslibFrontierTests.Crypto.HashChainAuthSecurity

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.HashChainAuth Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/- ### Zero-depth, replay, collapse, and concrete reduction checks -/

private def fixedStepForger (step : ℕ) : HashChainForger :=
  fun _ _ => return (step, [])

private def replayQueryForger (step : ℕ) : HashChainForger := fun _ _ => do
  let v ← ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), encUnary step)
  return (step, v)

private def stepAheadForger (qStep claimStep : ℕ) : HashChainForger := fun _ _ => do
  let v ← ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), encUnary qStep)
  return (claimStep, v)

private def falseForger (step : ℕ) : HashChainForger :=
  fun _ _ => return (step, [false])

/-- At depth `0`, even a valid-looking output cannot pass `verifySkip` (`0 < skip ≤ 0`). -/
example :
    Game.succProbability (ProbComp.eval
      (hashChainAuthGame id (fun _ => 0) (fixedStepForger 1) 1)) = 0 := by
  simp [hashChainAuthGame, fixedStepForger, initState, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_pure, StateT.run_pure, verifySkip, Game.succProbability]

/-- Querying step `2` and replaying the revealed token for step `2` fails freshness (`= 0`). -/
example :
    Game.succProbability (ProbComp.eval
      (hashChainAuthGame id (fun _ => 3) (replayQueryForger 2) 1)) = 0 := by
  simp [hashChainAuthGame, replayQueryForger, initState, hashChainOracle, hashChainFresh,
    hashChainRequestStep, ProbOracleComp.runLogWith, ProbOracleComp.runState_query,
    ProbOracleComp.logOracle_run, verifySkip, otp, Game.succProbability, Decoder.unary]

/-- Querying step `1` on `id` and claiming unrevealed step `2` succeeds with probability `1`. -/
example :
    Game.succProbability (ProbComp.eval
      (hashChainAuthGame id (fun _ => 3) (stepAheadForger 1 2) 1)) = 1 := by
  simp [hashChainAuthGame, stepAheadForger, initState, hashChainOracle, hashChainFresh,
    hashChainRequestStep, ProbOracleComp.runLogWith, ProbOracleComp.runState_query,
    ProbOracleComp.logOracle_run, verifySkip, otp, Game.succProbability, Decoder.unary]

/-- On a collapsing non-permutation `f w = [false]`, returning `[false]` wins at depth `3` with
probability `1` without any oracle queries. -/
example :
    Game.succProbability (ProbComp.eval
      (hashChainAuthGame (fun _ : List Bool => [false]) (fun _ => 3) (falseForger 2) 1)) = 1 := by
  simp [hashChainAuthGame, falseForger, initState, hashChainFresh,
    ProbOracleComp.runLogWith, ProbOracleComp.runState_pure, StateT.run_pure,
    verifySkip, otp, Game.succProbability]

/-- In `hashChainStateGame`, returning the exact `st.current` token for `f = id` at `s = 1`,
`d = 3`, `skip = 2` passes `verifySkip` (`1 + 2 ≤ 3`) with probability `1`. -/
example :
    Game.succProbability (ProbComp.eval
      (hashChainStateGame id (fun _ => 3) (fun _ => 1) (fun _ st => return (2, st.current)) 1)) =
      1 := by
  simp [hashChainStateGame, verifySkip, otp, Game.succProbability]

/-- On `f = id` at `n = 1` and `d = 2`, the dyadic reduction hits `g ∈ {0, 1}` out of
`dyadicSize 2 = 4` slots and recovers `x` on `anchor = c`, giving inversion probability `1 / 2`. -/
example :
    Game.succProbability (ProbComp.eval
      (inversionGame id (hashChainInverter id (fun _ => 2) (fun _ anchor => return (2, anchor)))
        1)) = 1 / 2 := by
  have hdy : dyadicSize 2 = 4 := by decide
  have hsum (g : Fin (dyadicSize 2) → ENNReal) :
      (∑ a : Fin (dyadicSize 2), g a) = ∑ i : Fin 4, g (Fin.cast hdy.symm i) :=
    Fintype.sum_equiv (finCongr hdy) g (fun i => g (Fin.cast hdy.symm i)) fun _ => rfl
  simp only [inversionGame, inversionExperiment, hashChainInverter, ProbComp.eval_bind,
    ProbComp.eval_sampleDyadicIndex, BitString.eval_sampleList, BitString.uniformList_succ,
    BitString.uniformList_zero, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
    ProbComp.eval_pure, Game.succProbability, PMF.bind_apply, PMF.uniformOfFintype_apply,
    Fintype.card_bool, tsum_fintype, Fintype.sum_bool, Function.comp_apply,
    ProbOracleComp.runState_pure, StateT.run_pure]
  rw [hsum, hsum]
  suffices hsum_val :
      (2⁻¹ * (4⁻¹ + 4⁻¹) + 2⁻¹ * (4⁻¹ + 4⁻¹) : ENNReal).toNNReal = 1 / 2 by
    simpa [Fin.sum_univ_four, Fintype.card_fin, hdy] using hsum_val
  have h2 : (2 : ENNReal) = ((2 : ℝ≥0) : ENNReal) := rfl
  have h4 : (4 : ENNReal) = ((4 : ℝ≥0) : ENNReal) := rfl
  have hval : (2⁻¹ * (4⁻¹ + 4⁻¹) + 2⁻¹ * (4⁻¹ + 4⁻¹) : ENNReal) = ((1 / 2 : ℝ≥0) : ENNReal) := by
    rw [h2, h4]
    simp only [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_add, ← ENNReal.coe_mul]
    congr 1
    norm_num
  rw [hval, ENNReal.toNNReal_coe]

/- ### Concrete security, finite-control lifting, guessing floors, collapse breaks, and replay -/

/-- Non-vacuity of `WithinInversionControl`, `oneWay_of_controlWithin`, and
`oneWayPermutation_of_controlWithin`: constant-identity inversion runs within a single
polynomially bounded finite-control profile, and the asymptotic endpoints compose cleanly. -/
example :
    (∃ B : Probability.ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
        ∀ n, WithinInversionControl n B (fun _ c => pure c)) ∧
      (∀ {f : List Bool → List Bool} {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0},
        ComputableInPolyTime f encBits encBits →
        (∀ word, (f word).length = word.length) → Function.Bijective f →
        Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
          WithinInversionControl ε →
        (∀ B : Probability.ControlTime.ControlProfile,
          PolynomiallyBounded B.profile → Negligible fun n => ε n B) →
        OneWay f ∧ OneWayPermutation f) := by
  refine ⟨Probability.ControlTime.exists_withinControlProfile_of_isPPTOn (by realize_ppt),
    fun hf hlen hbij hinv hneg =>
      ⟨oneWay_of_controlWithin hf hinv hneg,
        oneWayPermutation_of_controlWithin hf hlen hbij hinv hneg⟩⟩

/-- Fixed-state S/KEY finite-control lifting
(`exists_withinInversionControl_hashChainStateInverter`,
`polynomiallyBounded_hashChainStateControlProfile`,
`exists_hashChainState_succWithin_of_inversionControl`,
`hashChainState_of_inversionControlWithin`) and the degenerate `d n ≤ s n` `= 0` boundary
(`succProbability_hashChainStateGame_eq_zero_of_le`). -/
example :
    (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
        ∀ (n : ℕ) (B : Probability.ControlTime.ControlProfile) (adv : HashChainStateForger),
          WithinHashChainStateControl n B adv →
          WithinInversionControl n (hashChainStateControlProfile kGlue sGlue c dGlue B)
            (hashChainStateInverter id (fun k => k + 2) (fun k => k) adv)) ∧
      (∀ (kGlue sGlue c dGlue : ℕ) (B : Probability.ControlTime.ControlProfile),
        PolynomiallyBounded B.profile →
        PolynomiallyBounded (hashChainStateControlProfile kGlue sGlue c dGlue B).profile) ∧
      (∀ {εInv : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0},
        Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame id adv n))
          WithinInversionControl εInv →
        (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
          Game.SuccWithin
            (fun adv n => ProbComp.eval
              (hashChainStateGame id (fun k => k + 2) (fun k => k) adv n))
            WithinHashChainStateControl
            fun n B => εInv n (hashChainStateControlProfile kGlue sGlue c dGlue B)) ∧
        ((∀ B : Probability.ControlTime.ControlProfile,
            PolynomiallyBounded B.profile → Negligible fun n => εInv n B) →
          ∀ (adv : HashChainStateForger),
            IsPPTOn encHashChainStateIn encHashChainOut (fun p => adv p.1 p.2) →
            Negligible fun n => Game.succProbability (ProbComp.eval
              (hashChainStateGame id (fun k => k + 2) (fun k => k) adv n)))) ∧
      Game.succProbability
        (ProbComp.eval (hashChainStateGame id (fun _ => 3) (fun _ => 3)
          (fun _ st => pure (1, st.current)) 5)) = 0 := by
  have hId : ComputableInPolyTime (id : List Bool → List Bool) encBits encBits :=
    ComputableInPolyTime.of_eq (fun _ => rfl)
  have hd : ComputableInPolyTime (fun k : ℕ => k + 2) encUnary encUnary := by realize_ppt
  have hs : ComputableInPolyTime (fun k : ℕ => k) encUnary encUnary := by realize_ppt
  refine ⟨exists_withinInversionControl_hashChainStateInverter hId (fun _ => rfl) hd hs,
    fun _ _ _ _ _ hB => polynomiallyBounded_hashChainStateControlProfile hB,
    fun hinv => ⟨exists_hashChainState_succWithin_of_inversionControl Function.bijective_id hId
      (fun _ => rfl) hd hs hinv, fun hneg adv hadv =>
      hashChainState_of_inversionControlWithin Function.bijective_id hId (fun _ => rfl) hd hs
        hinv hneg adv hadv⟩,
    succProbability_hashChainStateGame_eq_zero_of_le id (fun _ => 3) (fun _ => 3) _ le_rfl⟩

/-- Adaptive S/KEY concrete bounds (`succProbability_hashChainAuthGame_le_two_mul`,
`exists_bound_hashChainAuthGame_of_inversionControlWithin`,
`hashChainAuth_of_inversionControlWithin`), zero-depth `= 0`
(`succProbability_hashChainAuthGame_eq_zero_of_zero`), and inline numeric `< 1` regime arithmetic
(`2 * 10 * (1 / 40) < 1`). -/
example :
    ((2 : ℝ≥0) * (10 : ℝ≥0) * (1 / 40 : ℝ≥0) < 1) ∧
      (∀ (d : ℕ → ℕ) (adv : HashChainForger) (n : ℕ),
        Game.succProbability (ProbComp.eval (hashChainAuthGame id d adv n)) ≤
          (2 * (d n : ℝ≥0)) *
            Game.succProbability
              (ProbComp.eval (inversionGame id (hashChainInverter id d adv) n))) ∧
      (∀ {εInv : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0},
        Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame id adv n))
          WithinInversionControl εInv →
        (∀ adv : HashChainForger, IsOraclePPT encHashChainOut adv →
          ∃ B : Probability.ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
            ∀ n, Game.succProbability
              (ProbComp.eval (hashChainAuthGame id (fun k => k + 2) adv n)) ≤
              (2 * ((n + 2 : ℕ) : ℝ≥0)) * εInv n B) ∧
        ((∀ B : Probability.ControlTime.ControlProfile,
            PolynomiallyBounded B.profile → Negligible fun n => εInv n B) →
          ∀ adv : HashChainForger, IsOraclePPT encHashChainOut adv →
            Negligible fun n =>
              Game.succProbability
                (ProbComp.eval (hashChainAuthGame id (fun k => k + 2) adv n)))) ∧
      Game.succProbability
        (ProbComp.eval (hashChainAuthGame id (fun _ => 0) authAnchorForger 4)) = 0 := by
  have hId : ComputableInPolyTime (id : List Bool → List Bool) encBits encBits :=
    ComputableInPolyTime.of_eq (fun _ => rfl)
  have hd : ComputableInPolyTime (fun k : ℕ => k + 2) encUnary encUnary := by realize_ppt
  refine ⟨by norm_num, fun d adv n =>
    succProbability_hashChainAuthGame_le_two_mul Function.bijective_id (fun _ => rfl) d adv n,
    fun hinv => ⟨fun adv hadv => by
      simpa only using exists_bound_hashChainAuthGame_of_inversionControlWithin
        Function.bijective_id hId (fun _ => rfl) hd hinv adv hadv,
      fun hneg adv hadv => hashChainAuth_of_inversionControlWithin Function.bijective_id hId
        (fun _ => rfl) hd hinv hneg adv hadv⟩,
    succProbability_hashChainAuthGame_eq_zero_of_zero id (fun _ => 0) authAnchorForger rfl⟩

/-- Universal `0`-query guessing floor (`zeroQueryAllFalseForger`,
`inv_two_pow_le_succProbability_hashChainAuthGame`,
`not_succWithin_hashChainAuth_of_lt_inv_two_pow`) at both `n = 3` (`(1 / 8 : ℝ≥0) ≤
succProbability`, refuting `(1 / 16 : ℝ≥0)`) and `n = 0` (`1 ≤ succProbability`, refuting
`(1 / 2 : ℝ≥0)`). -/
example :
    IsOraclePPT encHashChainOut (zeroQueryAllFalseForger fun _ => 2) ∧
      ((1 / 8 : ℝ≥0) ≤
        Game.succProbability (ProbComp.eval
          (hashChainAuthGame id (fun _ => 2) (zeroQueryAllFalseForger fun _ => 2) 3))) ∧
      ¬ Game.SuccWithin
          (fun adv n => ProbComp.eval (hashChainAuthGame id (fun _ => 2) adv n))
          (Game.WithinAllQueries (α := ℕ × List Bool)) (fun _ _ => (1 / 16 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
          (fun adv n => ProbComp.eval (hashChainAuthGame id (fun _ => 2) adv n))
          (Game.WithinAllQueries (α := ℕ × List Bool)) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hd : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := by realize_ppt
  have hfloor :=
    inv_two_pow_le_succProbability_hashChainAuthGame id (fun _ => 2) (n := 3) (by decide)
  have h18 : (1 / 8 : ℝ≥0) = ((2 : ℝ≥0) ^ 3)⁻¹ := by norm_num
  refine ⟨isOraclePPT_zeroQueryAllFalseForger hd, h18 ▸ hfloor, ?_, ?_⟩
  · exact not_succWithin_hashChainAuth_of_lt_inv_two_pow id (fun _ => 2)
      (Game.WithinAllQueries (α := ℕ × List Bool)) (fun _ _ => (1 / 16 : ℝ≥0)) (n₀ := 3)
      (r₀ := 0) (by decide) (withinAllQueries_zeroQueryAllFalseForger (fun _ => 2) 3 0)
      (by norm_num)
  · exact not_succWithin_hashChainAuth_of_lt_inv_two_pow id (fun _ => 2)
      (Game.WithinAllQueries (α := ℕ × List Bool)) (fun _ _ => (1 / 2 : ℝ≥0)) (n₀ := 0)
      (r₀ := 0) (by decide) (withinAllQueries_zeroQueryAllFalseForger (fun _ => 2) 0 0)
      (by norm_num)

/-- Identity breaks (`authAnchorForger`, `stateCurrentForger`), `OneWay` collapse separations
(`IterateCounterexample.collapse`, `stateEndForger`, `exists_oneWay_not_hashChainAuth_secure`,
`exists_oneWay_not_hashChainState_secure`), and `1`-query replay (`replayForger`). -/
example :
    IsOraclePPT encHashChainOut authAnchorForger ∧
      Game.succProbability
        (ProbComp.eval (hashChainAuthGame id (fun _ => 2) authAnchorForger 3)) = 1 ∧
      (¬ ∀ adv : HashChainForger, IsOraclePPT encHashChainOut adv →
        Negligible fun n =>
          Game.succProbability (ProbComp.eval (hashChainAuthGame id (fun _ => 2) adv n))) ∧
      (¬ Game.SuccWithin
        (fun adv n => ProbComp.eval (hashChainStateGame id (fun _ => 3) (fun _ => 1) adv n))
        WithinHashChainStateControl (fun _ _ => (1 / 2 : ℝ≥0))) ∧
      Game.succProbability
        (ProbComp.eval (hashChainAuthGame (IterateCounterexample.collapse id) (fun _ => 2)
          (zeroQueryAllFalseForger fun _ => 2) 3)) = 1 ∧
      ¬ Game.SuccWithin
        (fun adv n => ProbComp.eval
          (hashChainAuthGame (IterateCounterexample.collapse id) (fun _ => 2) adv n))
        (Game.WithinAllQueries (α := ℕ × List Bool)) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      (¬ Game.SuccWithin
        (fun adv n => ProbComp.eval
          (hashChainStateGame (IterateCounterexample.collapse id) (fun _ => 3) (fun _ => 1) adv n))
        WithinHashChainStateControl (fun _ _ => (1 / 2 : ℝ≥0))) ∧
      ((∃ g : List Bool → List Bool, OneWay g) →
        (∃ f : List Bool → List Bool, OneWay f ∧ ∃ adv : HashChainForger,
          IsOraclePPT encHashChainOut adv ∧
          ¬ Negligible fun n =>
            Game.succProbability (ProbComp.eval (hashChainAuthGame f (fun _ => 2) adv n))) ∧
        (∃ f : List Bool → List Bool, OneWay f ∧ ∃ adv : HashChainStateForger,
          (∃ B : Probability.ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
            ∀ n, WithinHashChainStateControl n B adv) ∧
          IsPPTOn encHashChainStateIn encHashChainOut (fun p => adv p.1 p.2) ∧
          ¬ Negligible fun n =>
            Game.succProbability
              (ProbComp.eval (hashChainStateGame f (fun _ => 3) (fun _ => 1) adv n)))) ∧
      IsOraclePPT encHashChainOut (replayForger fun _ => 2) ∧
      Game.WithinAllQueries 3 1 (replayForger fun _ => 2) ∧
      Game.succProbability
        (ProbComp.eval (hashChainAuthGame id (fun _ => 3) (replayForger fun _ => 2) 3)) = 0 := by
  have hd2 : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := by realize_ppt
  have hd3 : ComputableInPolyTime (fun _ : ℕ => 3) encUnary encUnary := by realize_ppt
  have hs1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := by realize_ppt
  obtain ⟨Bcurr, -, hBcurr⟩ := exists_withinHashChainStateControl_stateCurrentForger
  obtain ⟨Bend, -, hBend⟩ := exists_withinHashChainStateControl_stateEndForger hd3 hs1
  refine ⟨isOraclePPT_authAnchorForger,
    succProbability_hashChainAuthGame_id_eq_one (fun _ => 2) (by decide),
    not_hashChainAuth_id (Filter.Eventually.of_forall fun _ => by decide),
    not_succWithin_hashChainState_id_of_lt_one (fun _ => 3) (fun _ => 1)
      WithinHashChainStateControl (fun _ _ => (1 / 2 : ℝ≥0)) (by decide) (hBcurr 2)
      (by norm_num),
    succProbability_hashChainAuthGame_collapse_eq_one (length := id) (fun _ => rfl) (fun _ => 2)
      (by decide),
    not_succWithin_hashChainAuth_collapse_of_lt_one (length := id) (fun _ => rfl) (fun _ => 2)
      (Game.WithinAllQueries (α := ℕ × List Bool)) (fun _ _ => (1 / 2 : ℝ≥0)) (n₀ := 3)
      (r₀ := 0) (by decide) (withinAllQueries_zeroQueryAllFalseForger (fun _ => 2) 3 0)
      (by norm_num),
    not_succWithin_hashChainState_collapse_of_lt_one (length := id) (fun _ => rfl) (fun _ => 3)
      (fun _ => 1) WithinHashChainStateControl (fun _ _ => (1 / 2 : ℝ≥0)) (n₀ := 2) (r₀ := Bend)
      (by decide) (hBend 2) (by norm_num),
    fun hOWF => ⟨exists_oneWay_not_hashChainAuth_secure hOWF hd2
      (Filter.Eventually.of_forall fun _ => by decide),
      exists_oneWay_not_hashChainState_secure hOWF hd3 hs1
        (Filter.Eventually.of_forall fun _ => by decide)⟩,
    isOraclePPT_replayForger hd2, withinAllQueries_replayForger (fun _ => 2) 3,
    succProbability_hashChainAuthGame_replay_eq_zero id (fun _ => 3) (fun _ => 2) (by decide)
      (by decide)⟩

end CslibFrontierTests.Crypto.HashChainAuthSecurity

end
