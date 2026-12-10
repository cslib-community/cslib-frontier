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

end CslibFrontierTests.Crypto.HashChainAuthSecurity

end
