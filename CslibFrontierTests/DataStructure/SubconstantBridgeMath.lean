/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.BridgeMath
public import CslibFrontierTests.SubconstantParams
import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeBuild
import Mathlib.Tactic.Positivity

/-!
# Concrete Instantiation Tests for `SubconstantRedundancy.BridgeMath`

Exercises `CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.BridgeMath` via plain
`public import` on `canonP := canonicalSchedule sublinearRegime`:
1. `PrimId 1` invariance across two distinct `SeedAssignment`s and `liftPrimOne` round-trips.
2. `BridgeSeed` mass `≥ 1 / 2`, nonemptiness, `curBridgeSet` bounds/transitions/sdiff/sum, and
   trivial `PrefixBalanced` on `∅`.
3. Relaxed level-`1` good-seed existence at `#S = canonP.nLow 1 - 2 * canonP.delta 1`, bridge scale
   and pool parameter bounds, and `2 * N₁`-bucket conservation with nonzero overflow `ov`.
4. `buildTreeFromSeeds` recovery (`leafDom`, `storeLvl`), out-of-range `waitEntriesOf ... 1 0 = []`,
   and scheme-independent transitions for `rawOverwrite`, `normalInsertFresh`,
   `deleteAndGetQuotient`, and `normalDeleteMem`.
-/

public section

namespace CslibFrontierTests.DataStructure.SubconstantBridgeMath

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability
open CslibFrontierTests.SubconstantParams
open Finset
open scoped BigOperators ENNReal

abbrev canonP : TreeSchedule := canonicalSchedule sublinearRegime

theorem one_lt_depth : 1 < canonP.depth :=
  Nat.lt_of_lt_of_le (by decide) canonP.two_le_depth

theorem one_le_depth : 1 ≤ canonP.depth := one_lt_depth.le

theorem paddedUniv_pos_test : 0 < canonP.paddedUniv := by
  have hle : canonP.cap ≤ canonP.paddedUniv := by
    calc canonP.cap
        = #(canonP.paddedDom canonP.initPaddedDict) := by
          rw [canonP.paddedDom_initPaddedDict, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      _ ≤ Fintype.card (Fin canonP.paddedUniv) := Finset.card_le_univ _
      _ = canonP.paddedUniv := Fintype.card_fin _
  have := canonP.two_le_cap
  omega

private theorem nHigh_one_le_card_primOne :
    canonP.nHigh 1 ≤ Fintype.card (canonP.PrimId 1) := by
  have hle := canonP.nHigh_le_two_pow_idBits 1 le_rfl one_le_depth
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact hle.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by
    dsimp only [TreeSchedule.idCompRightUniv]
    rw [ite_eq_left le_rfl]
    have := canonP.quotOne_pos
    omega)))

@[expose] def root0 : Fin (canonP.numNodes 0) := ⟨0, canonP.numNodes_pos 0⟩

@[expose] def node10 : Fin (canonP.numNodes 1) :=
  ⟨0, canonP.numNodes_pos 1⟩

@[expose] def sampleKey0 : Fin canonP.paddedUniv := ⟨0, paddedUniv_pos_test⟩

@[expose] def samplePrim0 : canonP.PrimId 1 :=
  (⟨0, Nat.two_pow_pos _⟩, ⟨0, by
    dsimp only [TreeSchedule.idCompRightUniv]
    rw [ite_eq_left le_rfl]
    exact canonP.quotOne_pos⟩)

def flippedSeed (s : canonP.SeedAssignment) : canonP.SeedAssignment where
  seed ℓ hℓ u :=
    if h0 : ℓ = 0 then
      h0 ▸
        let r : canonP.RouterSeed 0 :=
          if hdt : canonP.usesDoubleTabRouter 0 then
            .doubleTab hdt (fun _ _ _ => ⟨1, Nat.one_lt_two_pow (by
              rw [FeistelPerm.childRouterCharBits_eq]
              omega)⟩,
              fun _ _ => ⟨0, Nat.two_pow_pos _⟩)
          else
            .trinomial hdt (fun _ => ⟨1, Nat.one_lt_two_pow (by
              have := le_trinomialDeg (canonP.routerRightUniv 0) (canonP.branchBits 0)
              have := canonP.branchBits_pos 0 (Nat.zero_lt_two.trans_le canonP.two_le_depth)
              omega)⟩)
        TreeSchedule.NodeSeed.top r
    else s.seed ℓ hℓ u

private theorem delta_one_pos : 1 ≤ canonP.delta 1 := by
  have hL : 2560000 ≤ Nat.log 2 testN :=
    (Nat.le_mul_of_pos_right 2560000 (by positivity)).trans
      ((poly_le_thresholdLogN 1 1).trans sublinearRegime.thresholdLogN_le_log)
  have hs1 : 2560000 ≤ Nat.log 2 testU := hL.trans sublinearRegime.log_univ_bounds.1
  have hp : 1 ≤ Nat.log 2 testU ^ 6 := Nat.one_le_pow 6 _ (by omega)
  exact hp.trans (canonical_bridge_scale_bounds sublinearRegime).1

theorem nonempty_seed : Nonempty canonP.SeedAssignment := by
  have hm := canonP.matchesExternal_initPaddedDict
  obtain ⟨s, _⟩ := TreeSchedule.exists_allGoodSeeds sublinearConcentrationReady
    ⟨by
      dsimp only [TreeSchedule.nLow]
      rw [ite_eq_left rfl]
      exact hm.card_lo,
    by
      dsimp only [TreeSchedule.nHigh]
      rw [ite_eq_left rfl]
      exact hm.card_hi⟩
  exact ⟨s⟩

/-! ## Group 1: `PrimId 1` Seed Independence and `liftPrimOne` -/

theorem prim1_two_seeds_and_lift :
    let s1 : canonP.SeedAssignment := nonempty_seed.some
    let s2 : canonP.SeedAssignment := flippedSeed s1
    (s1.primCoordAt 1 one_le_depth sampleKey0).2 = prim1OfPaddedKey canonP sampleKey0 ∧
      (s2.primCoordAt 1 one_le_depth sampleKey0).2 = prim1OfPaddedKey canonP sampleKey0 ∧
      s1.primCoordAt 1 one_le_depth (liftPrimOne s1 node10 samplePrim0) = (node10, samplePrim0) ∧
      liftPrimOne s1 (s1.nodeAt 1 one_le_depth sampleKey0) (prim1OfPaddedKey canonP sampleKey0) =
        sampleKey0 ∧
      s1.primSetAt (({samplePrim0} : Finset _).map (liftPrimOne s1 node10)) 1 one_le_depth node10 =
        {samplePrim0} := by
  intro s1 s2
  refine ⟨primCoordAt_one_snd_eq s1 one_le_depth sampleKey0,
    primCoordAt_one_snd_eq s2 one_le_depth sampleKey0,
    primCoordAt_one_liftPrimOne s1 one_le_depth node10 samplePrim0,
    liftPrimOne_prim1OfPaddedKey s1 one_le_depth rfl,
    primSetAt_one_map_liftPrimOne s1 one_le_depth node10 {samplePrim0}⟩

/-! ## Group 2: `BridgeSeed` Mass, Nonemptiness, and `curBridgeSet` Invariants -/

theorem empty_prefixBalanced_and_goodBridgeSeed (θ : BridgeSeed canonP) :
    PrefixBalanced canonP θ ∅ ∧ IsGoodBridgeSeed canonP θ (fun _ => ∅) (fun _ => ∅) := by
  have hemp : PrefixBalanced canonP θ ∅ := fun t => by simp
  exact ⟨hemp, fun _ => ⟨hemp, hemp⟩⟩

private theorem exists_subset_nLow_one :
    ∃ A : Finset (canonP.PrimId 1),
      canonP.nLow 1 ≤ #A ∧ #A ≤ canonP.nHigh 1 := by
  have hle := (canonP.nLow_le_nHigh 1).trans nHigh_one_le_card_primOne
  obtain ⟨A, _, hcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (canonP.PrimId 1))) hle
  exact ⟨A, hcard.symm ▸ le_rfl, hcard.symm ▸ canonP.nLow_le_nHigh 1⟩

open scoped Classical in
theorem bridgeSeed_and_curBridgeSet_test :
    ∃ (Ao An : Fin (canonP.numNodes 1) → Finset (canonP.PrimId 1))
      (θ : BridgeSeed canonP),
      (1 : ℝ≥0∞) / 2 ≤
        (PMF.uniformOfFintype (BridgeSeed canonP)).toOuterMeasure
          (goodBridgeSeeds canonP Ao An : Set _) ∧
      θ ∈ goodBridgeSeeds canonP Ao An ∧
      curBridgeSet canonP θ Ao An node10 0 = Ao node10 ∧
      curBridgeSet canonP θ Ao An node10 (2 ^ bridgeStepBits canonP) = An node10 ∧
      curBridgeSet canonP θ Ao An node10 2 =
        (curBridgeSet canonP θ Ao An node10 1 \ roundSlice canonP θ (Ao node10) 1) ∪
          roundSlice canonP θ (An node10) 1 ∧
      canonP.nLow 1 - 2 * (canonP.delta 1 / 4) ≤ #(curBridgeSet canonP θ Ao An node10 1) ∧
      #(curBridgeSet canonP θ Ao An node10 1) ≤ canonP.nHigh 1 + 2 * (canonP.delta 1 / 4) ∧
      #(roundSlice canonP θ (Ao node10) 1) < 3 * (canonP.delta 1 / 4) ∧
      canonP.nLow 1 - 3 * (canonP.delta 1 / 4) ≤
        #(curBridgeSet canonP θ Ao An node10 1 \ roundSlice canonP θ (Ao node10) 1) := by
  obtain ⟨A, hlo, hhi⟩ := exists_subset_nLow_one
  let Ao : Fin (canonP.numNodes 1) → Finset (canonP.PrimId 1) := fun _ => A
  let An : Fin (canonP.numNodes 1) → Finset (canonP.PrimId 1) := fun _ => A
  have ho : ∀ u, #(Ao u) ≤ canonP.nHigh 1 := fun _ => hhi
  have hn : ∀ u, #(An u) ≤ canonP.nHigh 1 := fun _ => hhi
  have hmass := uniform_goodBridgeSeeds_ge_half sublinearRegime Ao An ho hn
  obtain ⟨θ, hθ⟩ := goodBridgeSeeds_nonempty sublinearRegime Ao An ho hn
  have hg : IsGoodBridgeSeed canonP θ Ao An := (Finset.mem_filter.mp hθ).2
  have ht1 : 1 ≤ 2 ^ bridgeStepBits canonP := Nat.one_le_two_pow
  have hr1 : 1 < 2 ^ bridgeStepBits canonP := by
    have := (canonical_bridge_scale_bounds sublinearRegime).2.1
    have hL : 2560000 ≤ Nat.log 2 testN :=
      (Nat.le_mul_of_pos_right 2560000 (by positivity)).trans
        ((poly_le_thresholdLogN 1 1).trans sublinearRegime.thresholdLogN_le_log)
    have hs1 : 2560000 ≤ Nat.log 2 testU := hL.trans sublinearRegime.log_univ_bounds.1
    have hp : 1 ≤ Nat.log 2 testU ^ 3 := Nat.one_le_pow 3 _ (by omega)
    nlinarith
  have hbds := card_curBridgeSet_bounds node10 hg ⟨hlo, hhi⟩ ⟨hlo, hhi⟩ ht1
  refine ⟨Ao, An, θ, hmass, hθ, curBridgeSet_zero θ Ao An node10,
    curBridgeSet_end θ Ao An node10, curBridgeSet_succ_eq θ Ao An node10 1,
    hbds.1, hbds.2, card_roundSlice_lt_delta sublinearRegime (hg node10).1 hhi hr1,
    card_curBridgeSet_sdiff_dep_ge sublinearRegime hg node10 hlo hlo hr1⟩

theorem sum_card_curBridgeSet_le_test (θ : BridgeSeed canonP) :
    let s0 : canonP.SeedAssignment := nonempty_seed.some
    let g : canonP.SeedAssignment := flippedSeed s0
    let S0 := canonP.paddedDom canonP.initPaddedDict
    (∑ v, #(curBridgeSet canonP θ (s0.primSetAt S0 1 one_le_depth)
      (g.primSetAt S0 1 one_le_depth) v 1)) ≤ #S0 := by
  intro s0 g S0
  simpa only [Finset.union_self] using sum_card_curBridgeSet_le θ s0 g S0 S0 1

/-! ## Group 3: Relaxed Level-1 Concentration, Pool Params, and `2 * N₁` Conservation -/

open scoped Classical in
theorem reduced_lvl1_and_pool_conservation_test :
    ∃ (S : Finset (canonP.PrimId 1)) (g : canonP.NodeSeed 1),
      #S = canonP.nLow 1 - 2 * canonP.delta 1 ∧
      canonP.IsGoodNodeSeed 1 g S ∧
      canonP.branchFactor 1 * canonP.nLow 2 + 2 * canonP.delta 1 ≤ canonP.nLow 1 ∧
      2 * canonP.delta 1 ≤ canonP.tableCap 1 ∧
      64 ≤ canonP.rootSlabSize ∧
      ∃ (tL ov : Fin (canonP.numNodes 1) → ℕ),
        ov node10 ≠ 0 ∧
        (∑ v, ((tL v - canonP.branchFactor 1 * canonP.nLow 2) + ov v)) ≤ canonP.rootValPoolCap := by
  have hle : canonP.nLow 1 - 2 * canonP.delta 1 ≤ Fintype.card (canonP.PrimId 1) :=
    (Nat.sub_le _ _).trans ((canonP.nLow_le_nHigh 1).trans nHigh_one_le_card_primOne)
  obtain ⟨S, _, hcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (canonP.PrimId 1))) hle
  have hlo : canonP.nLow 1 - 2 * canonP.delta 1 ≤ #S := hcard.symm ▸ le_rfl
  have hhi : #S ≤ canonP.nHigh 1 :=
    hcard.symm ▸ (Nat.sub_le _ _).trans (canonP.nLow_le_nHigh 1)
  have hdens := dens_not_isGoodNodeSeed_lvl1_reduced_le sublinearRegime S hlo hhi
  have h2mul := card_le_two_mul_card_isGoodNodeSeed_lvl1_reduced sublinearRegime S hlo hhi
  have hpos : 0 < #{g : canonP.NodeSeed 1 | canonP.IsGoodNodeSeed 1 g S} := by
    have hcard_pos : 0 < Fintype.card ((canonicalSchedule sublinearRegime).NodeSeed 1) :=
      Fintype.card_pos
    change 0 < #{g : (canonicalSchedule sublinearRegime).NodeSeed 1 |
      (canonicalSchedule sublinearRegime).IsGoodNodeSeed 1 g S}
    omega
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hpos
  have hpool := canonical_bridge_pool_params sublinearRegime
  have hd1_pos : 0 < canonP.delta 1 := delta_one_pos
  let tL : Fin (canonP.numNodes 1) → ℕ := fun _ => canonP.branchFactor 1 * canonP.nLow 2
  let ov : Fin (canonP.numNodes 1) → ℕ := fun v => if v = node10 then 2 * canonP.delta 1 else 0
  have hsum_le : ∑ v, (tL v + ov v) ≤ canonP.cap := by
    have hsplit : ∑ v, (tL v + ov v) = canonP.numNodes 2 * canonP.nLow 2 + 2 * canonP.delta 1 := by
      rw [Finset.sum_add_distrib]
      have ht : ∑ _v : Fin (canonP.numNodes 1), tL _v = canonP.numNodes 2 * canonP.nLow 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          canonP.numNodes_succ 1, Nat.mul_assoc]
      have ho : ∑ v : Fin (canonP.numNodes 1), ov v = 2 * canonP.delta 1 := by
        dsimp only [ov]
        simp
      rw [ht, ho]
    have hroot : canonP.numNodes 1 * canonP.nLow 1 ≤ canonP.cap := by
      have hsub : canonP.nLow 1 ≤ canonP.nFloor 1 := Nat.sub_le _ _
      calc canonP.numNodes 1 * canonP.nLow 1 ≤ canonP.numNodes 1 * canonP.nFloor 1 :=
            Nat.mul_le_mul_left _ hsub
        _ ≤ canonP.nFloor 0 := by
            rw [canonP.numNodes_succ 0, canonP.numNodes_zero, one_mul]
            exact canonP.nFloor_step_le 0 (Nat.zero_lt_two.trans_le canonP.two_le_depth)
        _ = canonP.cap := canonP.nFloor_zero
    have h11 : canonP.numNodes 2 * canonP.nLow 2 + 2 * canonP.delta 1 ≤
        canonP.numNodes 1 * canonP.nLow 1 := by
      have hp1 : canonP.branchFactor 1 * canonP.nLow 2 + 2 * canonP.delta 1 ≤ canonP.nLow 1 :=
        hpool.1
      have hmul := Nat.mul_le_mul_left (canonP.numNodes 1) hp1
      rw [Nat.mul_add, ← Nat.mul_assoc, ← canonP.numNodes_succ 1] at hmul
      dsimp only [Nat.reduceAdd] at hmul
      have hle2 : 2 * canonP.delta 1 ≤ canonP.numNodes 1 * (2 * canonP.delta 1) :=
        Nat.le_mul_of_pos_left _ (canonP.numNodes_pos 1)
      omega
    rw [hsplit]
    exact h11.trans hroot
  have hov0 : ov node10 ≠ 0 := by
    dsimp only [ov]
    simp [hd1_pos.ne']
  refine ⟨S, g, hcard, (Finset.mem_filter.mp hg).2, hpool.1, hpool.2.1, hpool.2.2,
    tL, ov, hov0,
    bridge_two_bucket_pool_conservation tL ov (fun _ => le_rfl) hsum_le⟩

/-! ## Group 4: `buildTreeFromSeeds` and `WaitEntries` Transitions -/

private theorem branchFactor_mul_nLow_succ_le (m : ℕ) (hm : m < canonP.depth) :
    canonP.branchFactor m * canonP.nLow (m + 1) ≤ canonP.nLow m := by
  rcases lt_trichotomy m 1 with hm0 | rfl | hm2
  · obtain rfl : m = 0 := by omega
    dsimp only [TreeSchedule.nLow]
    rw [ite_eq_left rfl, ite_eq_right (by decide : 1 ≠ 0), Nat.zero_add]
    have hbf : canonP.branchFactor 0 * canonP.nFloor 1 ≤ canonP.cap := by
      rw [← canonP.nFloor_zero]
      exact canonP.nFloor_step_le 0 (by omega)
    have hpos1 : 1 ≤ canonP.branchFactor 0 * canonP.delta 1 :=
      Nat.mul_pos (Nat.two_pow_pos _) delta_one_pos
    rw [Nat.mul_sub]
    omega
  · have hpool1 : canonP.branchFactor 1 * canonP.nLow 2 + 2 * canonP.delta 1 ≤ canonP.nLow 1 :=
      (canonical_bridge_pool_params sublinearRegime).1
    rw [show (1 : ℕ) + 1 = 2 from rfl]
    omega
  · exact canonP.branchFactor_mul_nLow_succ_le_nLow hm2 hm

private theorem sum_activeAt_children_eq (seeds : canonP.SeedAssignment)
    (S : Finset (Fin canonP.paddedUniv)) {m : ℕ} (hm : m < canonP.depth)
    (u : Fin (canonP.numNodes m)) :
    ∑ b : Fin (2 ^ canonP.branchBits m),
      #(seeds.activeAt S (m + 1) hm (canonP.childNodeEquiv m (u, b))) =
      #(seeds.activeAt S m hm.le u) := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext y
    simp only [TreeSchedule.SeedAssignment.mem_activeAt_iff, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hyS, hch⟩
      refine ⟨hyS, ?_⟩
      rw [← seeds.parentNode_nodeAt hm y, hch, canonP.parentNode_childNodeEquiv]
    · rintro ⟨hyS, hnm⟩
      refine ⟨canonP.childBranch m (seeds.nodeAt (m + 1) hm y), hyS, ?_⟩
      have hpar := seeds.parentNode_nodeAt hm y
      rw [← hnm, ← hpar]
      exact (canonP.childNodeEquiv_parent_branch m (seeds.nodeAt (m + 1) hm y)).symm
  · intro b1 _ b2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have h1 := (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hy1).2
    have h2 := (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hy2).2
    exact hne (congrArg Prod.snd ((canonP.childNodeEquiv m).injective (h1.symm.trans h2)))

private theorem exists_heavy_path_node (seeds : canonP.SeedAssignment)
    (S : Finset (Fin canonP.paddedUniv)) (hcard : #S = canonP.cap) :
    ∀ (m : ℕ) (hm : m ≤ canonP.depth),
      ∃ u : Fin (canonP.numNodes m),
        ∀ (j : ℕ) (hj : j ≤ m),
          canonP.nLow j < #(seeds.activeAt S j (hj.trans hm) (canonP.ancestorAt hj u)) := by
  intro m
  induction m with
  | zero =>
    intro hm
    refine ⟨root0, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [canonP.ancestorAt_refl, seeds.activeAt_zero, hcard]
    dsimp only [TreeSchedule.nLow]
    rw [ite_eq_left rfl]
    have := canonP.two_le_cap
    omega
  | succ m ih =>
    intro hm
    obtain ⟨u, hu⟩ := ih (by omega)
    have hu_m : canonP.nLow m < #(seeds.activeAt S m (by omega) u) := by
      have := hu m le_rfl
      rwa [canonP.ancestorAt_refl] at this
    have hsum := sum_activeAt_children_eq seeds S hm u
    have hchild_lt := branchFactor_mul_nLow_succ_le m hm
    dsimp only [TreeSchedule.branchFactor] at hchild_lt
    have hex_b : ∃ b : Fin (2 ^ canonP.branchBits m),
        canonP.nLow (m + 1) <
          #(seeds.activeAt S (m + 1) hm (canonP.childNodeEquiv m (u, b))) := by
      by_contra hno
      push Not at hno
      have hsum_le : ∑ b : Fin (2 ^ canonP.branchBits m),
          #(seeds.activeAt S (m + 1) hm (canonP.childNodeEquiv m (u, b))) ≤
          2 ^ canonP.branchBits m * canonP.nLow (m + 1) := by
        calc ∑ b : Fin (2 ^ canonP.branchBits m),
              #(seeds.activeAt S (m + 1) hm (canonP.childNodeEquiv m (u, b)))
            ≤ ∑ _b : Fin (2 ^ canonP.branchBits m), canonP.nLow (m + 1) :=
              Finset.sum_le_sum fun b _ => hno _
          _ = 2 ^ canonP.branchBits m * canonP.nLow (m + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    obtain ⟨b, hb⟩ := hex_b
    refine ⟨canonP.childNodeEquiv m (u, b), fun j hj => ?_⟩
    rcases lt_or_eq_of_le hj with hj_lt | rfl
    · have hj_le : j ≤ m := Nat.lt_succ_iff.mp hj_lt
      rw [show hj = Nat.le_succ_of_le hj_le from rfl,
        canonP.ancestorAt_succ hj_le, canonP.parentNode_childNodeEquiv]
      exact hu j hj_le
    · rw [canonP.ancestorAt_refl]
      exact hb

private theorem exists_erasable_key (seeds : canonP.SeedAssignment)
    (S : Finset (Fin canonP.paddedUniv)) (hcard : #S = canonP.cap)
    (hgood : seeds.AllGoodSeeds S) :
    ∃ x ∈ S, seeds.AllGoodSeeds (S.erase x) := by
  obtain ⟨u_d, hud⟩ := exists_heavy_path_node seeds S hcard canonP.depth le_rfl
  have hud_top : canonP.nLow canonP.depth < #(seeds.activeAt S canonP.depth le_rfl u_d) := by
    have := hud canonP.depth le_rfl
    rwa [canonP.ancestorAt_refl] at this
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #(seeds.activeAt S canonP.depth le_rfl u_d))
  have hxS : x ∈ S := (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx).1
  have hxu : seeds.nodeAt canonP.depth le_rfl x = u_d :=
    (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx).2
  refine ⟨x, hxS, (seeds.allGoodSeeds_erase_iff hgood hxS).mpr ⟨?_, fun ℓ _ hℓ => ?_⟩⟩
  · dsimp only [TreeSchedule.nLow]
    rw [ite_eq_left rfl, Finset.card_erase_of_mem hxS, hcard]
  · rw [← seeds.ancestorAt_nodeAt hℓ le_rfl x, hxu]
    exact hud ℓ hℓ

theorem waitEntries_buildTreeFromSeeds_test
    (scheme : DynamicMatching.Scheme
      (2 ^ canonP.idBits canonP.depth) (canonP.nLow canonP.depth)) :
    ∃ (st st_del : canonP.TreeState) (d_del : canonP.PaddedDict)
      (x0 : Fin canonP.paddedUniv) (u_d : Fin (canonP.numNodes canonP.depth))
      (v0 : Fin canonP.valBound),
      x0 ∈ canonP.paddedDom canonP.initPaddedDict ∧
      x0 ∉ canonP.paddedDom d_del ∧
      waitEntriesOf canonP st 1 0 = [] ∧
      (st.leaves u_d).dom =
        leafDomOfWaitEntries canonP st.seeds (waitEntriesOf canonP st)
          (canonP.paddedDom canonP.initPaddedDict) u_d ∧
      (∃ sl : Fin canonP.paddedUniv → ℕ,
        sl x0 = storeLvlOfWaitEntries canonP st.seeds (waitEntriesOf canonP st) x0) ∧
      waitEntriesOf canonP (st.rawOverwrite scheme x0 v0) = waitEntriesOf canonP st ∧
      waitEntriesOf canonP (st.normalDeleteMem scheme x0) =
        stepWaitDeleteAt canonP (waitEntriesOf canonP st) canonP.depth
          (st.seeds.nodeAt canonP.depth le_rfl x0).val
          (st.seeds.idAt canonP.depth one_le_depth le_rfl x0).val ∧
      ∃ (sl_del : Fin canonP.paddedUniv → ℕ)
        (hwf_del : st_del.WellFormedPadded scheme d_del sl_del)
        (hx_fresh : x0 ∉ canonP.paddedDom d_del)
        (hg' : st_del.seeds.AllGoodSeeds (Insert.insert x0 (canonP.paddedDom d_del))),
        waitEntriesOf canonP (st_del.normalInsertFresh hwf_del x0 v0 hx_fresh hg') =
          stepWaitNormalInsert canonP st_del.seeds (waitEntriesOf canonP st_del) x0 := by
  let S0 := canonP.paddedDom canonP.initPaddedDict
  have hm := canonP.matchesExternal_initPaddedDict
  have hex := TreeSchedule.exists_allGoodSeeds sublinearConcentrationReady
    ⟨by
      dsimp only [TreeSchedule.nLow]
      rw [ite_eq_left rfl]
      exact hm.card_lo,
    by
      dsimp only [TreeSchedule.nHigh]
      rw [ite_eq_left rfl]
      exact hm.card_hi⟩
  obtain ⟨seeds, hgood⟩ := hex
  have hcard0 : #S0 = canonP.cap := by
    rw [show S0 = canonP.paddedDom canonP.initPaddedDict from rfl, canonP.paddedDom_initPaddedDict,
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
  obtain ⟨x0, hx0, hgood_del⟩ := exists_erasable_key seeds S0 hcard0 hgood
  let d_del : canonP.PaddedDict := Function.update canonP.initPaddedDict x0 none
  have hdom_del : canonP.paddedDom d_del = S0.erase x0 := canonP.paddedDom_update_none ..
  have hgood_d_del : seeds.AllGoodSeeds (canonP.paddedDom d_del) := hdom_del ▸ hgood_del
  let st := canonP.buildTreeFromSeeds scheme canonP.initPaddedDict canonP.cap seeds hgood
  have hwf := canonP.wellFormedPadded_buildTreeFromSeeds scheme canonP.initPaddedDict
    canonP.cap seeds hgood
  let st_del := canonP.buildTreeFromSeeds scheme d_del (canonP.cap - 1) seeds hgood_d_del
  have hwf_del := canonP.wellFormedPadded_buildTreeFromSeeds scheme d_del (canonP.cap - 1)
    seeds hgood_d_del
  let u_d := st.seeds.nodeAt canonP.depth le_rfl x0
  let v0 : Fin canonP.valBound := ⟨0, canonP.val_pos⟩
  have hx_fresh : x0 ∉ canonP.paddedDom d_del := by
    rw [hdom_del]
    exact Finset.notMem_erase _ _
  have hwe_one : waitEntriesOf canonP st 1 0 = [] := by
    dsimp only [waitEntriesOf]
    rw [dite_eq_right (by omega)]
  have hg' : st_del.seeds.AllGoodSeeds (Insert.insert x0 (canonP.paddedDom d_del)) := by
    rw [canonP.seeds_buildTreeFromSeeds, hdom_del, Finset.insert_erase hx0]
    exact hgood
  exact ⟨st, st_del, d_del, x0, u_d, v0, hx0, hx_fresh, hwe_one,
    leafDom_eq_of_wellFormedPadded hwf u_d,
    ⟨_, storeLvl_eq_of_waitEntries hwf hx0⟩,
    waitEntriesOf_rawOverwrite st x0 v0,
    waitEntriesOf_normalDeleteMem hwf hx0,
    _, hwf_del, hx_fresh, hg',
    waitEntriesOf_normalInsertFresh hwf_del x0 v0 hx_fresh hg'⟩

end CslibFrontierTests.DataStructure.SubconstantBridgeMath
