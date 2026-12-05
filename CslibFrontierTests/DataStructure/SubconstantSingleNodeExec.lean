/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.RehashBounds
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.SingleNodeExec
public import CslibFrontierTests.SubconstantParams

/-!
# Concrete Boundary Tests for `RehashBounds` and `SingleNodeExec`

Exercises concrete non-vacuous boundaries of
`CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.RehashBounds` and
`CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.SingleNodeExec` via plain
`public import`:
1. Exact `rehashWindow` ceiling arithmetic on `smallDepth3Sched` and stutter/forced-reset
   accounting for `unresetChanges`, `listChanges`, and `List.countP ResetStep.reset`.
2. Non-vacuous `ℓ = 1` static survival ratio (`goodNodeSeed_survives_treeWindow_ratio_ge_half`)
   with genuine `j = 0 < 1` ancestor hypotheses (`hanc_good`, `hanc_eq`) and non-constant level-`1`
   seeds, plus stutter-invariant `expectedSubseqSuccesses_le` on `canonicalSchedule sublinearRegime`
   using distinct upper- and lower-boundary root sets (`#S₀ = cap = nHigh 0` and
   `#S₁ = cap - 1 = nLow 0`).
3. Fuel-bounded rejection sampling (`sampleGoodNodeSeed`) at `fuel = 0` and `fuel = 10` under unit
   query cost (`fun _ => 1`), the defining PMF equation (`goodSeedLaw_apply`), invalid-load
   `queryGoodOrArb` fallback on `∅`, and `singleNodeFresh` stepping equations
   (`singleNodeFresh_nil`, `singleNodeFresh_append_reset`, `singleNodeFresh_append_false`),
   output-goodness postcondition (`isGoodNodeSeed_of_mem_support_evalWith_singleNodeFresh`),
   non-triviality lower bound (`one_le_expectedCost_singleNodeFresh`), and mixed-trace upper bound.
-/

public section

namespace CslibFrontierTests.DataStructure.SubconstantSingleNodeExec

open scoped ENNReal
open Cslib
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.OracleComp
open CslibFrontierTests.SubconstantParams
open Finset

theorem smallDepth3Sched_rehashWindow_exact :
    smallDepth3Sched.rehashWindow 0 = 26 ∧
    smallDepth3Sched.rehashWindow 1 = 7 ∧
    smallDepth3Sched.rehashWindow 2 = 2 ∧
    smallDepth3Sched.rehashWindow 3 = 1 := by
  decide

theorem reset_transition_counts_boundaries :
    unresetChanges (0 : ℕ) [] = 0 ∧
    ([] : List (ResetStep ℕ)).countP ResetStep.reset = 0 ∧
    unresetChanges (0 : ℕ) [⟨0, false⟩, ⟨5, true⟩, ⟨5, false⟩, ⟨0, false⟩, ⟨5, false⟩] = 2 ∧
    ([⟨0, false⟩, ⟨5, true⟩, ⟨5, false⟩, ⟨0, false⟩, ⟨5, false⟩] :
      List (ResetStep ℕ)).countP ResetStep.reset = 1 ∧
    listChanges (1 : ℕ) [1, 2, 2, 1] = 2 := by
  decide

private abbrev canonP : TreeSchedule := canonicalSchedule sublinearRegime

private def canonSeeds : canonP.SeedAssignment where
  seed _ _ _ := default

private def rootNode0 : Fin (canonP.numNodes 0) :=
  ⟨0, by
    rw [canonP.numNodes_zero]
    omega⟩

private def rootSetHi : Finset (Fin canonP.paddedUniv) :=
  canonP.paddedDom canonP.initPaddedDict

private def rootSetLo : Finset (Fin canonP.paddedUniv) :=
  rootSetHi.erase (canonP.sentinelKey ⟨0, Nat.lt_of_lt_of_le (by decide) canonP.two_le_cap⟩)

private theorem card_rootSetHi : #rootSetHi = canonP.cap := by
  dsimp only [rootSetHi]
  rw [canonP.paddedDom_initPaddedDict, card_map, card_univ, Fintype.card_fin]

private theorem sentinel0_mem_rootSetHi :
    canonP.sentinelKey ⟨0, Nat.lt_of_lt_of_le (by decide) canonP.two_le_cap⟩ ∈ rootSetHi := by
  dsimp only [rootSetHi]
  rw [canonP.paddedDom_initPaddedDict, mem_map]
  exact ⟨⟨0, Nat.lt_of_lt_of_le (by decide) canonP.two_le_cap⟩, mem_univ _, rfl⟩

private theorem card_rootSetLo : #rootSetLo = canonP.cap - 1 := by
  dsimp only [rootSetLo]
  rw [card_erase_of_mem sentinel0_mem_rootSetHi, card_rootSetHi]

private theorem rootBounds_rootSetHi :
    canonP.nLow 0 ≤ #rootSetHi ∧ #rootSetHi ≤ canonP.nHigh 0 := by
  dsimp only [TreeSchedule.nLow, TreeSchedule.nHigh]
  rw [card_rootSetHi]
  exact ⟨Nat.sub_le _ _, le_rfl⟩

private theorem rootBounds_rootSetLo :
    canonP.nLow 0 ≤ #rootSetLo ∧ #rootSetLo ≤ canonP.nHigh 0 := by
  dsimp only [TreeSchedule.nLow, TreeSchedule.nHigh]
  rw [card_rootSetLo]
  exact ⟨le_rfl, Nat.sub_le _ _⟩

private noncomputable def primSetHi : Finset (canonP.PrimId 0) :=
  canonSeeds.primSetAt rootSetHi 0 (Nat.zero_le _) rootNode0

private noncomputable def primSetLo : Finset (canonP.PrimId 0) :=
  canonSeeds.primSetAt rootSetLo 0 (Nat.zero_le _) rootNode0

private theorem card_primSetHi : #primSetHi = canonP.cap := by
  have hinj := (canonSeeds.ancestorsGood_invariants rootBounds_rootSetHi 0 (Nat.zero_le _)
    rootNode0 (fun _ hj => False.elim (Nat.not_lt_zero _ hj))).1
  dsimp only [primSetHi, TreeSchedule.SeedAssignment.primSetAt]
  rw [card_image_of_injOn hinj, canonSeeds.activeAt_zero rootSetHi rootNode0, card_rootSetHi]

private theorem card_primSetLo : #primSetLo = canonP.cap - 1 := by
  have hinj := (canonSeeds.ancestorsGood_invariants rootBounds_rootSetLo 0 (Nat.zero_le _)
    rootNode0 (fun _ hj => False.elim (Nat.not_lt_zero _ hj))).1
  dsimp only [primSetLo, TreeSchedule.SeedAssignment.primSetAt]
  rw [card_image_of_injOn hinj, canonSeeds.activeAt_zero rootSetLo rootNode0, card_rootSetLo]

private theorem validPrimBounds_primSetHi : canonP.validPrimBounds 0 primSetHi := by
  dsimp only [TreeSchedule.validPrimBounds, TreeSchedule.nLow, TreeSchedule.nHigh]
  rw [card_primSetHi]
  exact ⟨Nat.sub_le _ _, le_rfl⟩

private theorem validPrimBounds_primSetLo : canonP.validPrimBounds 0 primSetLo := by
  dsimp only [TreeSchedule.validPrimBounds, TreeSchedule.nLow, TreeSchedule.nHigh]
  rw [card_primSetLo]
  exact ⟨le_rfl, Nat.sub_le _ _⟩

private theorem primSetLo_ne_primSetHi : primSetLo ≠ primSetHi := by
  intro heq
  have hcard : #primSetLo = #primSetHi := congrArg Finset.card heq
  rw [card_primSetLo, card_primSetHi] at hcard
  have hcap := canonP.two_le_cap
  omega

private def rootStepSeq : Fin 3 → Finset (Fin canonP.paddedUniv)
  | ⟨0, _⟩ => rootSetHi
  | ⟨1, _⟩ => rootSetLo
  | ⟨_, _⟩ => rootSetHi

private theorem one_le_canonP_depth : 1 ≤ canonP.depth :=
  Nat.le_trans (by decide) canonP.two_le_depth

private def level1Node0 : Fin (canonP.numNodes 1) :=
  ⟨0, canonP.numNodes_pos 1⟩

example :
    ∃ seeds : Fin 3 → canonP.SeedAssignment,
      (seeds 1).seed 1 one_le_canonP_depth level1Node0 ≠
        (seeds 0).seed 1 one_le_canonP_depth level1Node0 ∧
      let G₀ := open scoped Classical in Finset.univ.filter fun g : canonP.NodeSeed 1 =>
        canonP.IsGoodNodeSeed 1 g
          ((seeds 0).primSetAt (rootStepSeq 0) 1 one_le_canonP_depth level1Node0)
      let G_all := open scoped Classical in G₀.filter fun g =>
        ∀ i : Fin 3, canonP.IsGoodNodeSeed 1 g
          ((seeds 0).primSetAt (rootStepSeq i) 1 one_le_canonP_depth level1Node0)
      (1 : ℝ) / 2 ≤ (#G_all : ℝ) / (#G₀ : ℝ) := by
  have h6_1 : 6 ≤ canonP.nFloor 1 :=
    sublinearConcentrationReady.six_le_nFloor 1 one_le_canonP_depth
  have hid1 : 1 ≤ canonP.idBits 1 := by
    by_contra h0
    have hhi := canonP.nHigh_le_two_pow_idBits 1 le_rfl one_le_canonP_depth
    have hnf : canonP.nFloor 1 ≤ canonP.nHigh 1 := by
      dsimp only [TreeSchedule.nHigh]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      omega
    have hpow : 2 ^ canonP.idBits 1 = 1 := by
      rw [show canonP.idBits 1 = 0 by omega, pow_zero]
    omega
  have hcard1 : 1 < Fintype.card (canonP.NodeSeed 1) := by
    rw [canonP.card_nodeSeed 1]
    dsimp only [TreeSchedule.nodeHashSeedBits]
    rw [FeistelPerm.idCompressorSeedBits_eq]
    have hdeg := hid1.trans (Cslib.Probability.le_trinomialDeg (canonP.idCompRightUniv 1) _)
    have hexp : 1 ≤ (if 1 < canonP.depth then canonP.routerSeedBits 1 else 0) +
        2 * Cslib.Probability.trinomialDeg (canonP.idCompRightUniv 1) (canonP.idBits 1) := by omega
    exact Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hexp)
  have : Nontrivial (canonP.NodeSeed 1) := Fintype.one_lt_card_iff_nontrivial.mp hcard1
  obtain ⟨g₁, hg₁_ne⟩ := exists_ne (default : canonP.NodeSeed 1)
  obtain ⟨g₀, hg₀_hi, hg₀_lo⟩ :
      ∃ g : canonP.NodeSeed 0,
        canonP.IsGoodNodeSeed 0 g primSetHi ∧ canonP.IsGoodNodeSeed 0 g primSetLo := by
    classical
    let G_hi : Finset (canonP.NodeSeed 0) :=
      Finset.univ.filter fun g => canonP.IsGoodNodeSeed 0 g primSetHi
    let G_lo : Finset (canonP.NodeSeed 0) :=
      Finset.univ.filter fun g => canonP.IsGoodNodeSeed 0 g primSetLo
    have hhi : ((canonP.nFloor 0) ^ 2 - 3) * Fintype.card (canonP.NodeSeed 0) ≤
        (canonP.nFloor 0) ^ 2 * #G_hi :=
      canonP.card_isGoodNodeSeed_ge sublinearConcentrationReady (Nat.zero_le _)
        primSetHi validPrimBounds_primSetHi.1 validPrimBounds_primSetHi.2
    have hlo : ((canonP.nFloor 0) ^ 2 - 3) * Fintype.card (canonP.NodeSeed 0) ≤
        (canonP.nFloor 0) ^ 2 * #G_lo :=
      canonP.card_isGoodNodeSeed_ge sublinearConcentrationReady (Nat.zero_le _)
        primSetLo validPrimBounds_primSetLo.1 validPrimBounds_primSetLo.2
    have h6 := sublinearConcentrationReady.six_le_nFloor 0 (Nat.zero_le _)
    have h36 : 36 ≤ (canonP.nFloor 0) ^ 2 := by rw [sq]; exact Nat.mul_le_mul h6 h6
    have hsum := Nat.lt_of_mul_lt_mul_left (a := (canonP.nFloor 0) ^ 2)
      ((Nat.mul_lt_mul_of_pos_right
          (by omega : (canonP.nFloor 0) ^ 2 < 2 * ((canonP.nFloor 0) ^ 2 - 3))
          Fintype.card_pos).trans_le
        (by rw [Nat.two_mul, Nat.add_mul, Nat.mul_add]; exact Nat.add_le_add hhi hlo))
    have hu := Finset.card_union_add_card_inter G_hi G_lo
    have hle : #(G_hi ∪ G_lo) ≤ Fintype.card (canonP.NodeSeed 0) := by
      simpa only [Finset.card_univ] using Finset.card_le_univ (G_hi ∪ G_lo)
    obtain ⟨g, hg⟩ := Finset.card_pos.mp (by omega : 0 < #(G_hi ∩ G_lo))
    exact ⟨g, (Finset.mem_filter.mp (Finset.mem_inter.mp hg).1).2,
      (Finset.mem_filter.mp (Finset.mem_inter.mp hg).2).2⟩
  let sa₀ : canonP.SeedAssignment :=
    { seed := fun j _ _ => match j with
        | 0 => g₀
        | _ + 1 => default }
  let sa₁ : canonP.SeedAssignment :=
    { seed := fun j _ _ => match j with
        | 0 => g₀
        | 1 => g₁
        | _ + 2 => default }
  let seeds : Fin 3 → canonP.SeedAssignment := fun
    | ⟨0, _⟩ => sa₀
    | ⟨1, _⟩ => sa₁
    | ⟨_, _⟩ => sa₀
  have hwin : 2 ≤ canonP.rehashWindow 1 := by
    dsimp only [TreeSchedule.rehashWindow]
    have h36 : 36 ≤ (canonP.nFloor 1) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul h6_1 h6_1
    omega
  refine ⟨seeds, hg₁_ne, canonP.goodNodeSeed_survives_treeWindow_ratio_ge_half
    sublinearConcentrationReady one_le_canonP_depth hwin level1Node0
    (S := rootStepSeq) (seeds := seeds)
    (fun i => by
      match i with
      | ⟨0, _⟩ => exact rootBounds_rootSetHi
      | ⟨1, _⟩ => exact rootBounds_rootSetLo
      | ⟨2, _⟩ => exact rootBounds_rootSetHi)
    (fun i j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      rw [Subsingleton.elim (canonP.ancestorAt (Nat.zero_le 1) level1Node0) rootNode0,
        TreeSchedule.SeedAssignment.primSetAt_congr_ancestors (s₂ := canonSeeds)
          (rootStepSeq i) (Nat.zero_le _) rootNode0 (fun _ h => False.elim (Nat.not_lt_zero _ h))]
      match i with
      | ⟨0, _⟩ => exact hg₀_hi
      | ⟨1, _⟩ => exact hg₀_lo
      | ⟨2, _⟩ => exact hg₀_hi)
    (fun i j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl)⟩

example :
    canonP.expectedSubseqSuccesses 0 primSetHi [primSetLo, primSetLo, primSetHi] ≤
      1 + 20 * (2 : ℝ) / (canonP.nFloor 0 : ℝ) ^ 2 := by
  have hchg : listChanges primSetHi [primSetLo, primSetLo, primSetHi] = 2 := by
    rw [listChanges_cons, ite_eq_right primSetLo_ne_primSetHi,
      listChanges_cons, ite_eq_left rfl,
      listChanges_cons, ite_eq_right primSetLo_ne_primSetHi.symm]
    rfl
  have hbound := canonP.expectedSubseqSuccesses_le sublinearConcentrationReady (Nat.zero_le _)
    primSetHi [primSetLo, primSetLo, primSetHi] validPrimBounds_primSetHi (fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact validPrimBounds_primSetLo
      · exact validPrimBounds_primSetLo
      · exact validPrimBounds_primSetHi)
  rw [hchg] at hbound
  simpa using hbound

example (a : canonP.NodeSeed 0) :
    (∀ r : canonP.goodSeedSpec ⟨0, Nat.zero_le _, primSetHi, validPrimBounds_primSetHi⟩,
      canonP.goodSeedLaw sublinearConcentrationReady
        ⟨0, Nat.zero_le _, primSetHi, validPrimBounds_primSetHi⟩ r =
        (open scoped Classical in
          (#(Finset.univ.filter fun g : canonP.NodeSeed 0 =>
            canonP.IsGoodNodeSeed 0 g primSetHi) : ℝ≥0∞)⁻¹)) ∧
    OracleComp.evalWith canonP.seedDrawLaw (canonP.sampleGoodNodeSeed 0 0 primSetHi) none = 1 ∧
    OracleComp.expectedCost canonP.seedDrawLaw (fun _ => 1)
        (canonP.sampleGoodNodeSeed 0 0 primSetHi) = 0 ∧
    OracleComp.evalWith canonP.seedDrawLaw (canonP.sampleGoodNodeSeed 10 0 primSetHi) none ≤
        (2⁻¹ : ℝ≥0∞) ^ 10 ∧
    OracleComp.expectedCost canonP.seedDrawLaw (fun _ => 1)
        (canonP.sampleGoodNodeSeed 10 0 primSetHi) ≤ 2 ∧
    OracleComp.evalWith canonP.seedDrawLaw (canonP.sampleGoodNodeSeed 10 0 primSetHi) (some a) ≤
      OracleComp.evalWith (canonP.goodSeedLaw sublinearConcentrationReady)
        (canonP.queryGoodOrArb 0 (Nat.zero_le _) primSetHi) a :=
  ⟨fun r => canonP.goodSeedLaw_apply sublinearConcentrationReady _ r,
   by simp [TreeSchedule.sampleGoodNodeSeed],
   by simp [TreeSchedule.sampleGoodNodeSeed],
   canonP.evalWith_sampleGoodNodeSeed_none_le sublinearConcentrationReady 10 (Nat.zero_le _)
     validPrimBounds_primSetHi,
   canonP.expectedCost_sampleGoodNodeSeed_le sublinearConcentrationReady 10 (Nat.zero_le _)
     validPrimBounds_primSetHi,
   canonP.evalWith_sampleGoodNodeSeed_some_le sublinearConcentrationReady 10 (Nat.zero_le _)
     validPrimBounds_primSetHi a⟩

example :
    OracleComp.expectedCost (canonP.goodSeedLaw sublinearConcentrationReady) (fun _ => 1)
        (canonP.queryGoodOrArb 0 (Nat.zero_le _) ∅) = 0 := by
  have hnot : ¬ canonP.validPrimBounds 0 (∅ : Finset (canonP.PrimId 0)) := by
    intro hb
    have hpos := canonP.nLow_pos (Nat.zero_le _)
    have hlo := hb.1
    rw [Finset.card_empty] at hlo
    omega
  dsimp only [TreeSchedule.queryGoodOrArb]
  rw [dite_eq_right hnot, OracleComp.expectedCost_pure]

example :
    let evs : List (ResetStep (Finset (canonP.PrimId 0))) :=
      [⟨primSetHi, false⟩, ⟨primSetLo, true⟩, ⟨primSetLo, false⟩, ⟨primSetHi, false⟩]
    canonP.singleNodeFresh 0 (Nat.zero_le _) primSetHi [] =
      canonP.queryGoodOrArb 0 (Nat.zero_le _) primSetHi ∧
    canonP.singleNodeFresh 0 (Nat.zero_le _) primSetHi evs =
      (canonP.singleNodeFresh 0 (Nat.zero_le _) primSetHi [⟨primSetHi, false⟩] >>= fun _ =>
        canonP.singleNodeFresh 0 (Nat.zero_le _) primSetLo [⟨primSetLo, false⟩] >>= fun g =>
          open scoped Classical in
          if canonP.IsGoodNodeSeed 0 g primSetHi then pure g
          else canonP.queryGoodOrArb 0 (Nat.zero_le _) primSetHi) ∧
    (∀ g ∈ (OracleComp.evalWith (canonP.goodSeedLaw sublinearConcentrationReady)
        (canonP.singleNodeFresh 0 (Nat.zero_le _) primSetHi evs)).support,
      canonP.IsGoodNodeSeed 0 g primSetHi) ∧
    1 ≤ OracleComp.expectedCost (canonP.goodSeedLaw sublinearConcentrationReady) (fun _ => 1)
        (canonP.singleNodeFresh 0 (Nat.zero_le _) primSetHi evs) ∧
    OracleComp.IsQueryBounded (canonP.singleNodeFresh 0 (Nat.zero_le _) primSetHi evs) 5 ∧
    OracleComp.expectedCost (canonP.goodSeedLaw sublinearConcentrationReady) (fun _ => 1)
        (canonP.singleNodeFresh 0 (Nat.zero_le _) primSetHi evs) ≤
      ENNReal.ofReal (2 + 20 / (canonP.nFloor 0 : ℝ) ^ 2) := by
  intro evs
  have hvalid : ∀ p ∈ evs, canonP.validPrimBounds 0 p.val := fun p hp => by
    dsimp only [evs] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact validPrimBounds_primSetHi
    · exact validPrimBounds_primSetLo
    · exact validPrimBounds_primSetLo
    · exact validPrimBounds_primSetHi
  have hstep : canonP.singleNodeFresh 0 (Nat.zero_le _) primSetHi evs =
      (canonP.singleNodeFresh 0 (Nat.zero_le _) primSetHi [⟨primSetHi, false⟩] >>= fun _ =>
        canonP.singleNodeFresh 0 (Nat.zero_le _) primSetLo [⟨primSetLo, false⟩] >>= fun g =>
          open scoped Classical in
          if canonP.IsGoodNodeSeed 0 g primSetHi then pure g
          else canonP.queryGoodOrArb 0 (Nat.zero_le _) primSetHi) := by
    calc canonP.singleNodeFresh 0 (Nat.zero_le _) primSetHi evs
        = canonP.singleNodeFresh 0 (Nat.zero_le _) primSetHi
            ([⟨primSetHi, false⟩] ++
              ⟨primSetLo, true⟩ :: ([⟨primSetLo, false⟩] ++ [⟨primSetHi, false⟩])) := rfl
      _ = (canonP.singleNodeFresh 0 (Nat.zero_le _) primSetHi [⟨primSetHi, false⟩] >>= fun _ =>
            canonP.singleNodeFresh 0 (Nat.zero_le _) primSetLo
              ([⟨primSetLo, false⟩] ++ [⟨primSetHi, false⟩])) :=
          canonP.singleNodeFresh_append_reset 0 (Nat.zero_le _) primSetHi primSetLo _ _
      _ = _ := by
          congr 1
          funext _
          exact canonP.singleNodeFresh_append_false 0 (Nat.zero_le _) primSetLo primSetHi
            [⟨primSetLo, false⟩]
  have hgood : ∀ g ∈ (OracleComp.evalWith (canonP.goodSeedLaw sublinearConcentrationReady)
        (canonP.singleNodeFresh 0 (Nat.zero_le _) primSetHi evs)).support,
      canonP.IsGoodNodeSeed 0 g primSetHi := fun g hg =>
    canonP.isGoodNodeSeed_of_mem_support_evalWith_singleNodeFresh sublinearConcentrationReady
      (Nat.zero_le _) primSetHi evs validPrimBounds_primSetHi hg
  have hres : evs.countP ResetStep.reset = 1 := by
    dsimp only [evs]
    decide
  have hchg : unresetChanges primSetHi evs = 1 := by
    dsimp only [evs, unresetChanges]
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right primSetLo_ne_primSetHi.symm]
  have hbound := canonP.expectedCost_singleNodeFresh_le sublinearConcentrationReady
    (Nat.zero_le _) primSetHi evs validPrimBounds_primSetHi hvalid
  rw [hres, hchg] at hbound
  refine ⟨canonP.singleNodeFresh_nil 0 (Nat.zero_le _) primSetHi, hstep, hgood,
    canonP.one_le_expectedCost_singleNodeFresh sublinearConcentrationReady (Nat.zero_le _)
      primSetHi evs validPrimBounds_primSetHi,
    canonP.isQueryBounded_singleNodeFresh 0 (Nat.zero_le _) primSetHi evs,
    hbound.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))⟩
  rw [Nat.cast_one, one_add_one_eq_two, mul_one]

end CslibFrontierTests.DataStructure.SubconstantSingleNodeExec
