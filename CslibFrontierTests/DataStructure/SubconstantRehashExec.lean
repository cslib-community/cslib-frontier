/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.RehashExec
import CslibFrontier.Languages.Probabilistic.QueryCount.PiChain
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontierTests.DataStructure.SubconstantSeedTestSupport
import CslibFrontierTests.SubconstantParams
import Mathlib.Tactic.NormNum

/-!
# Concrete Boundary and Non-Vacuity Tests for `Expected`, `PiChain`, and `RehashExec`

Exercises `CslibFrontier.Languages.Probabilistic.QueryCount.Expected`,
`CslibFrontier.Languages.Probabilistic.QueryCount.PiChain`, and
`CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.RehashExec` via plain
`public import`:
1. Exact `{0, 1}` evaluation of `seedDrawLevelCost` and concrete state- and coordinate-dependent
   expected-cost identities for `Expected` (`expectedCost_bind_congr`,
   `expectedCost_bind_of_zero`, `expectedCost_foldlM_congr`) and `PiChain`
   (`expectedCost_comm_independent`, `expectedCost_runPiChain`, `expectedCost_pi_bind_runPiChain`)
   whose expected costs depend non-trivially on step, coordinate, and state (`10 ≠ 6`, `12`).
2. Arbitrary-weight, exact per-level, and scaled initialization bounds
   (`expectedCost_initIdealTrunc_eq_sum`, `expectedCost_initIdealTrunc_eq`,
   `expectedCost_initIdealTrunc_le`) on `canonicalSchedule sublinearRegime`, including invalid `∅`
   and off-range `ℓ = canonP.depth + 1`.
3. Concrete 2-step `PaddedStep` chain `[stepDel, stepIns]` (`rootSetHi → rootSetLo → rootSetHi`)
   exercising `mkDeleteStep`, `mkInsertStep`, `ChainSteps`, explicit non-emptiness and
   `mem_support_execIdealSeedSteps`, `expectedCost_execIdealTruncHistory_zero_le` (on `rootSetHi`
   and `∅`), `expectedCost_execIdealTruncHistory_succ_le` (`0 → 1`), the `1 / nFloor ℓ`-preserving
   `expectedCost_runIdealTruncSteps_le` (`ℓ = 1` and `ℓ = canonP.depth + 1`), and
   `expectedCost_execIdealSeedSteps_le`.
4. General weight-`w` `seedDrawLaw` initialization transfer (`expectedCost_execInitSeeds_le`)
   instantiated at level-`0` indicator, level-`1` `nFloor`-weighted, and total unit weights.
-/

public section

namespace CslibFrontierTests.DataStructure.SubconstantRehashExec

open scoped ENNReal
open Cslib Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.OracleComp Cslib.Probability
open CslibFrontierTests.DataStructure.SubconstantSeedTestSupport
open CslibFrontierTests.SubconstantParams Finset

theorem seedDrawLevelCost_indicator :
    seedDrawLevelCost 0 0 = 1 ∧
    seedDrawLevelCost 0 1 = 0 ∧
    seedDrawLevelCost 2 2 = 1 ∧
    seedDrawLevelCost 2 1 = 0 := by
  simp [seedDrawLevelCost]

private abbrev bitSpec : OracleSpec.{0, 0} Bool := fun _ => Bool

private noncomputable def bitLaw : (q : Bool) → PMF Bool :=
  fun _ => PMF.uniformOfFintype Bool

private def bitCost (q : Bool) : ℝ≥0∞ := if q then 4 else 0

private theorem bitLaw_apply (q b : Bool) : bitLaw q b = (2 : ℝ≥0∞)⁻¹ := by
  simp [bitLaw, PMF.uniformOfFintype_apply]

example :
    let initC : (i : Fin 2) → OracleComp bitSpec Bool :=
      fun i => OracleComp.query (decide (i = 0))
    let stepC : Bool → (i : Fin 2) → Bool → OracleComp bitSpec Bool :=
      fun flag i b =>
        if flag then
          if b then OracleComp.query (decide (i = 0)) else pure true
        else
          if b then OracleComp.query true else pure false
    expectedCost bitLaw bitCost
        (OracleComp.query true >>= fun a =>
          OracleComp.query false >>= fun b =>
            if a && b then OracleComp.query true else pure false) =
      expectedCost bitLaw bitCost
        (OracleComp.query false >>= fun b =>
          OracleComp.query true >>= fun a =>
            if a && b then OracleComp.query true else pure false) ∧
    expectedCost bitLaw bitCost
        ((pure true : OracleComp bitSpec Bool) >>= fun b =>
          if b then OracleComp.query true else OracleComp.query true) =
      expectedCost bitLaw bitCost
        ((pure true : OracleComp bitSpec Bool) >>= fun b =>
          if b then OracleComp.query true else pure false) ∧
    expectedCost bitLaw bitCost
        ((pure true : OracleComp bitSpec Bool) >>= fun b =>
          if b then OracleComp.query true else pure false) = 4 ∧
    expectedCost bitLaw bitCost
        ([true, false].foldlM (fun cur flag => stepC flag 0 cur) true) =
      expectedCost bitLaw (fun q => if q then 4 else 99)
        ([true, false].foldlM (fun cur flag => stepC flag 0 cur) true) ∧
    expectedCost bitLaw bitCost (runPiChain stepC [true, false] fun i => decide (i = 0)) = 10 ∧
    expectedCost bitLaw bitCost (runPiChain stepC [true, false] fun i => decide (i = 1)) = 6 ∧
    expectedCost bitLaw bitCost (OracleComp.pi initC >>= runPiChain stepC [true, false]) = 12 := by
  intro initC stepC
  have hqTrue : expectedCost bitLaw bitCost (OracleComp.query true) = 4 := by
    simp [bitCost]
  have hqFalse : expectedCost bitLaw bitCost (OracleComp.query false) = 0 := by
    simp [bitCost]
  have hhalf_avg (q : Bool) (a b : ℕ) :
      (∑' x : Bool, evalWith bitLaw (OracleComp.query q) x *
          (if x then (2 * (a : ℝ≥0∞)) else (2 * (b : ℝ≥0∞)))) = (a : ℝ≥0∞) + b := by
    have h2 : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    rw [tsum_fintype, Fintype.sum_bool]
    simp only [evalWith_query, bitLaw_apply, ↓reduceIte, Bool.false_eq_true, ← mul_assoc, h2,
      one_mul]
  have hcoord : ∀ (i : Fin 2) (b : Bool),
      expectedCost bitLaw bitCost ([true, false].foldlM (fun cur flag => stepC flag i cur) b) =
        if b then (if i = 0 then 6 else 2) else 4 := by
    intro i b
    cases b with
    | false =>
      simp only [List.foldlM_cons, List.foldlM_nil, stepC, Bool.false_eq_true, ↓reduceIte,
        pure_bind, bind_pure, hqTrue]
    | true =>
      simp only [List.foldlM_cons, List.foldlM_nil, stepC, ↓reduceIte, Bool.false_eq_true,
        bind_pure, expectedCost_bind]
      have hstep2 : (∑' x : Bool, evalWith bitLaw (OracleComp.query (decide (i = 0))) x *
          expectedCost bitLaw bitCost (if x then OracleComp.query true else pure false)) = 2 := by
        have heq : ∀ x : Bool, expectedCost bitLaw bitCost
            (if x then OracleComp.query true else pure false) =
              if x then (2 * ((2 : ℕ) : ℝ≥0∞)) else (2 * ((0 : ℕ) : ℝ≥0∞)) := fun x => by
          cases x
          · simp
          · simp only [↓reduceIte, hqTrue]
            norm_num
        simp_rw [heq]
        simpa using hhalf_avg (decide (i = 0)) 2 0
      rw [hstep2, expectedCost_query]
      by_cases hi : i = 0
      · simp only [hi, decide_true, ↓reduceIte, bitCost]
        norm_num
      · simp only [hi, decide_false, ↓reduceIte, Bool.false_eq_true, bitCost, zero_add]
  refine ⟨expectedCost_comm_independent bitLaw bitCost _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine expectedCost_bind_congr bitLaw bitCost (pure true) fun b hb => ?_
    obtain rfl : b = true := by simpa [evalWith_pure] using hb
    rfl
  · refine expectedCost_bind_of_zero bitLaw bitCost (pure true) _ (expectedCost_pure _ _ _)
      fun b hb => ?_
    obtain rfl : b = true := by simpa [evalWith_pure] using hb
    exact hqTrue
  · refine expectedCost_foldlM_congr bitLaw [true, false] true fun cur flag _ => ?_
    cases flag <;> cases cur <;> simp [stepC, bitCost]
  · rw [expectedCost_runPiChain, Fin.sum_univ_two, hcoord 0, hcoord 1]
    norm_num
  · rw [expectedCost_runPiChain, Fin.sum_univ_two, hcoord 0, hcoord 1]
    norm_num
  · rw [expectedCost_pi_bind_runPiChain, Fin.sum_univ_two]
    have hq0 : decide ((0 : Fin 2) = 0) = true := rfl
    have hq1 : decide ((1 : Fin 2) = 0) = false := rfl
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [expectedCost_bind, hcoord, initC, Fin.isValue, ↓reduceIte, ite_eq_right h10]
    rw [hq0, hq1, hqTrue, hqFalse, zero_add]
    have h0 : (∑' a : Bool, evalWith bitLaw (OracleComp.query true) a *
          if a = true then (6 : ℝ≥0∞) else 4) = 5 := by
      have heq : ∀ a : Bool, (if a = true then (6 : ℝ≥0∞) else 4) =
          if a = true then 2 * ((3 : ℕ) : ℝ≥0∞) else 2 * ((2 : ℕ) : ℝ≥0∞) := fun a => by
        cases a <;> norm_num
      simp_rw [heq]
      rw [hhalf_avg true 3 2]
      norm_num
    have h1 : (∑' a : Bool, evalWith bitLaw (OracleComp.query false) a *
          if a = true then (2 : ℝ≥0∞) else 4) = 3 := by
      have heq : ∀ a : Bool, (if a = true then (2 : ℝ≥0∞) else 4) =
          if a = true then 2 * ((1 : ℕ) : ℝ≥0∞) else 2 * ((2 : ℕ) : ℝ≥0∞) := fun a => by
        cases a <;> norm_num
      simp_rw [heq]
      rw [hhalf_avg false 1 2]
      norm_num
    rw [h0, h1]
    norm_num

private def sentinel0 : Fin canonP.paddedUniv :=
  canonP.sentinelKey ⟨0, Nat.lt_of_lt_of_le (by decide) canonP.two_le_cap⟩

private def rootSetLo : Finset (Fin canonP.paddedUniv) :=
  rootSetHi.erase sentinel0

private theorem card_rootSetHi : #rootSetHi = canonP.cap := by
  dsimp only [rootSetHi]
  rw [canonP.paddedDom_initPaddedDict, card_map, card_univ, Fintype.card_fin]

private theorem sentinel0_mem_rootSetHi : sentinel0 ∈ rootSetHi := by
  dsimp only [rootSetHi, sentinel0]
  rw [canonP.paddedDom_initPaddedDict, mem_map]
  exact ⟨⟨0, Nat.lt_of_lt_of_le (by decide) canonP.two_le_cap⟩, mem_univ _, rfl⟩

private theorem rootBounds_rootSetLo :
    canonP.nLow 0 ≤ #rootSetLo ∧ #rootSetLo ≤ canonP.nHigh 0 := by
  dsimp only [TreeSchedule.nLow, TreeSchedule.nHigh, rootSetLo]
  rw [card_erase_of_mem sentinel0_mem_rootSetHi, card_rootSetHi]
  exact ⟨le_rfl, Nat.sub_le _ _⟩

private def stepDel : canonP.PaddedStep :=
  canonP.mkDeleteStep rootSetHi sentinel0 rootBounds_rootSetLo

private def stepIns : canonP.PaddedStep :=
  canonP.mkInsertStep rootSetLo sentinel0
    (by simpa [rootSetLo, insert_erase sentinel0_mem_rootSetHi] using rootBounds_rootSetHi)

private theorem chain_del_ins : TreeSchedule.ChainSteps rootSetHi [stepDel, stepIns] :=
  ⟨rfl, rfl, trivial⟩

example :
    let h := canonP.goodSeedLaw sublinearConcentrationReady
    let w : ℕ → ℝ≥0∞ := fun j => (j + 1 : ℝ≥0∞)
    expectedCost h (fun q => w q.lvl) (canonP.initIdealTrunc (canonP.depth + 1) le_rfl rootSetHi) =
      ∑ j ∈ range (canonP.depth + 1), w j * (canonP.numNodes j : ℝ≥0∞) ∧
    expectedCost h (canonP.levelQueryCost 0)
        (canonP.initIdealTrunc (canonP.depth + 1) le_rfl rootSetHi) = 1 ∧
    expectedCost h (canonP.levelQueryCost 1)
        (canonP.initIdealTrunc (canonP.depth + 1) le_rfl rootSetHi) =
      (canonP.numNodes 1 : ℝ≥0∞) ∧
    (canonP.nFloor 1 : ℝ≥0∞) * expectedCost h (canonP.levelQueryCost 1)
        (canonP.initIdealTrunc (canonP.depth + 1) le_rfl ∅) ≤ (canonP.cap : ℝ≥0∞) ∧
    (canonP.nFloor (canonP.depth + 1) : ℝ≥0∞) *
        expectedCost h (canonP.levelQueryCost (canonP.depth + 1))
          (canonP.initIdealTrunc (canonP.depth + 1) le_rfl rootSetHi) ≤ (canonP.cap : ℝ≥0∞) := by
  intro h w
  refine ⟨TreeSchedule.expectedCost_initIdealTrunc_eq_sum h w rootBounds_rootSetHi _ le_rfl, ?_,
    TreeSchedule.expectedCost_initIdealTrunc_eq h (Nat.lt_succ_of_le one_le_depth) le_rfl
      rootBounds_rootSetHi,
    TreeSchedule.expectedCost_initIdealTrunc_le h 1 le_rfl ∅,
    TreeSchedule.expectedCost_initIdealTrunc_le h (canonP.depth + 1) le_rfl rootSetHi⟩
  simpa [canonP.numNodes_zero] using
    TreeSchedule.expectedCost_initIdealTrunc_eq h (Nat.zero_lt_succ _) le_rfl rootBounds_rootSetHi

example :
    let hcr := sublinearConcentrationReady
    let h := canonP.goodSeedLaw hcr
    let sts := [stepDel, stepIns]
    expectedCost h (canonP.levelQueryCost 0)
        (canonP.execIdealTruncHistory 1 (Nat.succ_le_succ (Nat.zero_le _)) rootSetHi sts) ≤
      ENNReal.ofReal (1 + 20 * (2 : ℝ) / (canonP.nFloor 0 : ℝ) ^ 2) ∧
    expectedCost h (canonP.levelQueryCost 0)
        (canonP.execIdealTruncHistory 1 (Nat.succ_le_succ (Nat.zero_le _)) ∅ sts) ≤
      ENNReal.ofReal (1 + 20 * (2 : ℝ) / (canonP.nFloor 0 : ℝ) ^ 2) ∧
    expectedCost h (canonP.levelQueryCost 1)
        (canonP.execIdealTruncHistory 2 (Nat.succ_le_succ zero_lt_depth) rootSetHi sts) ≤
      expectedCost h (canonP.levelQueryCost 0)
          (canonP.execIdealTruncHistory 1 (Nat.succ_le_succ zero_lt_depth.le) rootSetHi sts) *
          (canonP.branchFactor 0 : ℝ≥0∞) +
        ENNReal.ofReal (20 * (2 : ℝ) / (canonP.nFloor 1 : ℝ) ^ 2) ∧
    (canonP.nFloor 1 : ℝ≥0∞) ^ 2 *
        (∑' ts₀, evalWith h (canonP.initIdealTrunc (canonP.depth + 1) le_rfl rootSetHi) ts₀ *
          expectedCost h (canonP.levelQueryCost 1)
            (canonP.runIdealTruncSteps (canonP.depth + 1) le_rfl sts ts₀)) ≤ 80 ∧
    (canonP.nFloor (canonP.depth + 1) : ℝ≥0∞) ^ 2 *
        (∑' ts₀, evalWith h (canonP.initIdealTrunc (canonP.depth + 1) le_rfl rootSetHi) ts₀ *
          expectedCost h (canonP.levelQueryCost (canonP.depth + 1))
            (canonP.runIdealTruncSteps (canonP.depth + 1) le_rfl sts ts₀)) ≤ 80 ∧
    (canonP.nFloor 1 : ℝ≥0∞) * expectedCost h (canonP.levelQueryCost 1)
        (canonP.execIdealSeedSteps rootSetHi sts) ≤
      (canonP.cap : ℝ≥0∞) + 80 / (canonP.nFloor 1 : ℝ≥0∞) ∧
    (∃ seeds, seeds ∈ (canonP.execIdealSeedSteps rootSetHi sts).support) ∧
    ∀ seeds ∈ (canonP.execIdealSeedSteps rootSetHi sts).support,
      seeds.AllGoodSeeds rootSetHi := by
  intro hcr h sts
  have hlenR : (sts.length : ℝ) = 2 := by simp [sts]
  have h80 : (40 : ℝ≥0∞) * (sts.length : ℝ≥0∞) = 80 := by
    simp [sts]
    norm_num
  obtain ⟨sWit, hsWit⟩ := (evalWith h (canonP.execIdealSeedSteps rootSetHi sts)).support_nonempty
  refine ⟨
    by
      simpa [hlenR] using
        TreeSchedule.expectedCost_execIdealTruncHistory_zero_le hcr rootSetHi sts,
    by
      simpa [hlenR] using TreeSchedule.expectedCost_execIdealTruncHistory_zero_le hcr ∅ sts,
    by
      simpa [hlenR] using TreeSchedule.expectedCost_execIdealTruncHistory_succ_le hcr
        zero_lt_depth rootBounds_rootSetHi chain_del_ins,
    by
      rw [← h80]
      exact TreeSchedule.expectedCost_runIdealTruncSteps_le hcr 1
        rootBounds_rootSetHi chain_del_ins,
    by
      rw [← h80]
      exact TreeSchedule.expectedCost_runIdealTruncSteps_le hcr (canonP.depth + 1)
        rootBounds_rootSetHi chain_del_ins,
    by
      rw [← h80]
      exact TreeSchedule.expectedCost_execIdealSeedSteps_le hcr one_le_depth
        rootBounds_rootSetHi chain_del_ins,
    ⟨sWit, mem_support_of_mem_support_evalWith hsWit⟩,
    fun seeds hs => ?_⟩
  have hgood := TreeSchedule.mem_support_execIdealSeedSteps rootBounds_rootSetHi sts hs
  have hlast : (sts.map TreeSchedule.PaddedStep.postSet).getLastD rootSetHi = rootSetHi := by
    simp only [sts, List.map_cons, List.map_nil, List.getLastD_cons, List.getLastD_nil,
      stepIns, rootSetLo]
    exact insert_erase sentinel0_mem_rootSetHi
  rwa [hlast] at hgood

example :
    let fuel := canonP.sumNumNodes (canonP.depth + 1) + 1
    expectedCost canonP.seedDrawLaw (seedDrawLevelCost 0)
        (canonP.execInitSeeds fuel rootSetHi) ≤ 2 ∧
    expectedCost canonP.seedDrawLaw
        (fun ℓ => (canonP.nFloor ℓ : ℝ≥0∞) * seedDrawLevelCost 1 ℓ)
        (canonP.execInitSeeds fuel rootSetHi) ≤
      2 * ((canonP.nFloor 1 : ℝ≥0∞) * (canonP.numNodes 1 : ℝ≥0∞)) ∧
    expectedCost canonP.seedDrawLaw (fun _ => 1) (canonP.execInitSeeds fuel rootSetHi) ≤
      2 * (canonP.sumNumNodes (canonP.depth + 1) : ℝ≥0∞) := by
  intro fuel
  let hcr := sublinearConcentrationReady
  refine ⟨?_, ?_, ?_⟩
  · have h0 := TreeSchedule.expectedCost_execInitSeeds_le hcr fuel (seedDrawLevelCost 0)
      rootBounds_rootSetHi
    simpa [seedDrawLevelCost, canonP.numNodes_zero] using h0
  · have h1 := TreeSchedule.expectedCost_execInitSeeds_le hcr fuel
      (fun ℓ => (canonP.nFloor ℓ : ℝ≥0∞) * seedDrawLevelCost 1 ℓ) rootBounds_rootSetHi
    have hmem : 1 ∈ range (canonP.depth + 1) := mem_range.mpr (Nat.lt_succ_of_le one_le_depth)
    have hsum : (∑ ℓ ∈ range (canonP.depth + 1),
          ((canonP.nFloor ℓ : ℝ≥0∞) * seedDrawLevelCost 1 ℓ) * (canonP.numNodes ℓ : ℝ≥0∞)) =
        (canonP.nFloor 1 : ℝ≥0∞) * (canonP.numNodes 1 : ℝ≥0∞) := by
      rw [sum_eq_single 1]
      · simp [seedDrawLevelCost]
      · intro b _ hne
        simp [seedDrawLevelCost, hne]
      · intro hnot
        exact absurd hmem hnot
    rwa [hsum] at h1
  · have hu := TreeSchedule.expectedCost_execInitSeeds_le hcr fuel (fun _ => 1) rootBounds_rootSetHi
    simpa [TreeSchedule.sumNumNodes] using hu

end CslibFrontierTests.DataStructure.SubconstantRehashExec
