/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.Canonical
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeDelete
public import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Foundations.Probability.TwoStage
import CslibFrontier.Probability.KWiseIndependent.VarianceTail
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gradual Global-Rehash Bridge Mathematics and Waiting-List Tracking (`Section 5.6`)

This module formalizes the remaining pure Section 5 mathematics of
[LiLiangYuZhou2024] (`arXiv:2310.20536v1`, Sections 5.5–5.6, PDF pp. 34–36 / printed pp. 33–35)
needed to close `#5349` cleanly without Word-RAM dependencies:

1. **Seed-independent `PrimId 1` coordinates and synthetic lifting (`Section 1`)**: proves that
   `(seeds.primCoordAt 1 h1d x).2` is independent of `seeds` (`prim1OfPaddedKey P x`) and defines
   the canonical per-root padded-key lift `liftPrimOne`.
2. **`BridgeSeed` concentration, intermediate load bounds, and `2 * N₁` pool conservation
   (`Section 2`)**: defines `bridgeRound`, `PrefixBalanced`, `IsGoodBridgeSeed`, and `curBridgeSet`,
   proves `dens_not_isGoodBridgeSeed_le ≤ 1 / 2`, `uniform_goodBridgeSeeds_ge_half`, relaxed
   level-1 node-seed concentration `dens_not_isGoodNodeSeed_lvl1_reduced_le ≤ 3 / (nFloor 1) ^ 2`
   on `[nLow 1 - 2 * delta 1, nHigh 1]`, and `bridge_two_bucket_pool_conservation`.
3. **Scheme-independent waiting-list tracking (`Section 3`)**: defines `WaitEntries`,
   `waitEntriesOf`, `leafDomOfWaitEntries`, `storeLvlOfWaitEntries`, `stepWaitNormalInsert`, and
   `stepWaitDeleteAt`, proving leaf domains and storage levels depend only on `(seeds, dom, we)`
   and giving exact scheme-independent transition laws for overwrite, normal insert, and normal
   delete.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ## Section 1: Seed-Independent `PrimId 1` Coordinates and Synthetic Lifting -/

section PrimOne

variable (P : TreeSchedule)

/-- Exact mixed-domain bijection `P.PrimId 1 ≃ Fin (P.routerRightUniv 0)`. -/
@[expose] def prim1ToRouterRight : P.PrimId 1 ≃ Fin (P.routerRightUniv 0) :=
  (FeistelPerm.mixedDomainEquiv (P.idBits 1) (P.idCompRightUniv 1)).symm.trans
    (finCongr (rfl : 2 ^ P.idBits 1 * P.idCompRightUniv 1 = P.routerRightUniv 0))

/-- Seed-independent level-`1` primitive identifier of `x : Fin P.paddedUniv`. -/
@[expose] def prim1OfPaddedKey (x : Fin P.paddedUniv) : P.PrimId 1 :=
  let (_, _, r) := P.paddedToPrimZeroEquiv x
  (prim1ToRouterRight P).symm r

variable {P} (seeds : P.SeedAssignment) (h1d : 1 ≤ P.depth) (u : Fin (P.numNodes 1))

/-- Every `SeedAssignment` assigns `prim1OfPaddedKey P x` as the `PrimId 1` coordinate of `x`. -/
theorem primCoordAt_one_snd_eq (x : Fin P.paddedUniv) :
    (seeds.primCoordAt 1 h1d x).2 = prim1OfPaddedKey P x := by
  rw [TreeSchedule.SeedAssignment.primCoordAt_one]
  rw [TreeSchedule.SeedAssignment.primZeroToOneEquiv_snd]
  dsimp only [prim1OfPaddedKey, prim1ToRouterRight]
  rw [Equiv.symm_trans_apply, Equiv.symm_symm]
  rfl

private theorem primSetAt_one_eq_image (S : Finset (Fin P.paddedUniv)) :
    seeds.primSetAt S 1 h1d u = (seeds.activeAt S 1 h1d u).image (prim1OfPaddedKey P) := by
  dsimp only [TreeSchedule.SeedAssignment.primSetAt]
  exact Finset.image_congr fun x _ => primCoordAt_one_snd_eq seeds h1d x

private theorem injOn_prim1OfPaddedKey_nodeAt :
    Set.InjOn (prim1OfPaddedKey P) {x : Fin P.paddedUniv | seeds.nodeAt 1 h1d x = u} := by
  intro x1 hx1 x2 hx2 hp
  have hpc : seeds.primCoordAt 1 h1d x1 = seeds.primCoordAt 1 h1d x2 :=
    Prod.ext (hx1.trans hx2.symm)
      ((primCoordAt_one_snd_eq seeds h1d x1).trans
        (hp.trans (primCoordAt_one_snd_eq seeds h1d x2).symm))
  rw [TreeSchedule.SeedAssignment.primCoordAt_one] at hpc
  rw [TreeSchedule.SeedAssignment.primCoordAt_one] at hpc
  exact (P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).injective hpc

/-- Canonical embedding lifting a primitive ID `p` at root `u` to a padded key. -/
@[expose] noncomputable def liftPrimOne : P.PrimId 1 ↪ Fin P.paddedUniv where
  toFun p := (P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).symm (u, p)
  inj' _ _ h :=
    (Prod.mk.inj ((P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).symm.injective h)).2

/-- `primCoordAt 1` recovers `(u, p)` on `liftPrimOne seeds u p`. -/
theorem primCoordAt_one_liftPrimOne (p : P.PrimId 1) :
    seeds.primCoordAt 1 h1d (liftPrimOne seeds u p) = (u, p) := by
  rw [TreeSchedule.SeedAssignment.primCoordAt_one]
  exact (P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).apply_symm_apply (u, p)

/-- Lifting `prim1OfPaddedKey P x` at `seeds.nodeAt 1 h1d x` recovers `x`. -/
theorem liftPrimOne_prim1OfPaddedKey {u} {x : Fin P.paddedUniv}
    (hx : seeds.nodeAt 1 h1d x = u) :
    liftPrimOne seeds u (prim1OfPaddedKey P x) = x := by
  have hpair : (u, prim1OfPaddedKey P x) = seeds.primCoordAt 1 h1d x :=
    Prod.ext hx.symm (primCoordAt_one_snd_eq seeds h1d x).symm
  change (P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).symm
    (u, prim1OfPaddedKey P x) = x
  rw [hpair, TreeSchedule.SeedAssignment.primCoordAt_one]
  exact (P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).symm_apply_apply x

/-- `primSetAt` of `A.map (liftPrimOne seeds u)` at `(1, u)` equals `A`. -/
theorem primSetAt_one_map_liftPrimOne (A : Finset (P.PrimId 1)) :
    seeds.primSetAt (A.map (liftPrimOne seeds u)) 1 h1d u = A := by
  have hact :
      seeds.activeAt (A.map (liftPrimOne seeds u)) 1 h1d u = A.map (liftPrimOne seeds u) := by
    ext x
    simp only [TreeSchedule.SeedAssignment.mem_activeAt_iff, Finset.mem_map]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    rcases h with ⟨p, _, rfl⟩
    exact congrArg Prod.fst (primCoordAt_one_liftPrimOne seeds h1d u p)
  rw [primSetAt_one_eq_image, hact]
  ext p
  simp only [Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, hp⟩
    have hq' : prim1OfPaddedKey P (liftPrimOne seeds u q) = q := by
      rw [← primCoordAt_one_snd_eq seeds h1d, primCoordAt_one_liftPrimOne]
    rw [hq'] at hp
    exact hp ▸ hq
  · intro hp
    refine ⟨liftPrimOne seeds u p, ⟨p, hp, rfl⟩, ?_⟩
    rw [← primCoordAt_one_snd_eq seeds h1d, primCoordAt_one_liftPrimOne]

end PrimOne

/-! ## Section 2: `BridgeSeed`, Concentration, and `2 * N₁` Pool Conservation -/

section BridgeSeed

variable (P : TreeSchedule)

/-- Bit length of the gradual global-rehash bridge round index (`T = 2 ^ bridgeStepBits P`). -/
@[expose] def bridgeStepBits : ℕ := 3 * Nat.clog 2 (max (Nat.log 2 P.univ) 2) + 8

/-- Independence degree `2 * childRouterHalfInd (P.nHigh 0)` of the bridge round hash. -/
@[expose] def bridgeKDeg : ℕ := 2 * FeistelPerm.childRouterHalfInd (P.nHigh 0)

/-- Trinomial field-extension step for `(P.routerRightUniv 0, bridgeStepBits P)`. -/
@[expose] def bridgeTriStep : ℕ := trinomialStep (P.routerRightUniv 0) (bridgeStepBits P)

/-- Bit length of a gradual-bridge hash seed. -/
@[expose] def bridgeSeedBits : ℕ := bridgeKDeg P * (2 * 3 ^ bridgeTriStep P)

/-- Seed space `Fin (bridgeKDeg P) → Fin (2 ^ (2 * 3 ^ bridgeTriStep P))` for `bridgeRound`. -/
abbrev BridgeSeed : Type := Fin (bridgeKDeg P) → Fin (2 ^ (2 * 3 ^ bridgeTriStep P))

/-- Equivalence between `bridgeSeedBits P`-bit tuples and `BridgeSeed P`. -/
@[expose] def bridgeSeedBitsEquiv : (Fin (bridgeSeedBits P) → Fin 2) ≃ BridgeSeed P :=
  BitString.blocksEquiv.trans <| Equiv.piCongrRight fun _ =>
    (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv).trans (BitString.equivFin _)

/-- `BridgeSeed P` has cardinality `2 ^ bridgeSeedBits P`. -/
theorem card_bridgeSeed : Fintype.card (BridgeSeed P) = 2 ^ bridgeSeedBits P := by
  rw [← Fintype.card_congr (bridgeSeedBitsEquiv P), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- Bridge round assignment `p ↦ h(prim1ToRouterRight P p)` in `Fin (2 ^ bridgeStepBits P)`. -/
@[expose] noncomputable def bridgeRound (θ : BridgeSeed P) (p : P.PrimId 1) :
    Fin (2 ^ bridgeStepBits P) :=
  trinomialPolyHash (bridgeTriStep P) (bridgeKDeg P) (P.routerRightUniv 0) (bridgeStepBits P)
    θ (prim1ToRouterRight P p)

/-- `bridgeRound P` is `(bridgeKDeg P)`-wise independent on `P.PrimId 1`. -/
theorem isKWiseIndependentHash_bridgeRound :
    IsKWiseIndependentHash (bridgeKDeg P) (bridgeRound P) :=
  (isKWiseIndependentHash_trinomialPolyHash
    (le_two_pow_trinomialDeg (P.routerRightUniv 0) (bridgeStepBits P))
    (le_trinomialDeg (P.routerRightUniv 0) (bridgeStepBits P))).comp
    (prim1ToRouterRight P).injective

variable (θ : BridgeSeed P)

/-- Subset of `A` scheduled at bridge round `r`. -/
@[expose] noncomputable def roundSlice (A : Finset (P.PrimId 1)) (r : ℕ) : Finset (P.PrimId 1) :=
  A.filter fun p => (bridgeRound P θ p).val = r

/-- Prefix-load balance condition for `A` across all non-empty prefixes `[0, t + 1)`. -/
@[expose] def PrefixBalanced (A : Finset (P.PrimId 1)) : Prop :=
  let T := 2 ^ bridgeStepBits P
  let q := P.delta 1 / 4
  ∀ t : Fin T, let t1 := t.val + 1
    let pf := #(A.filter fun p => (bridgeRound P θ p).val < t1)
    #A * t1 ≤ (pf + q) * T ∧ pf * T ≤ #A * t1 + q * T

variable (Ao An : Fin (P.numNodes 1) → Finset (P.PrimId 1))

/-- Goodness of a bridge seed across all `N₁` roots for both `Ao` and `An`. -/
@[expose] def IsGoodBridgeSeed : Prop :=
  ∀ u, PrefixBalanced P θ (Ao u) ∧ PrefixBalanced P θ (An u)

open scoped Classical in
/-- Finset of good bridge seeds for `(Ao, An)`. -/
@[expose] noncomputable def goodBridgeSeeds : Finset (BridgeSeed P) :=
  Finset.univ.filter fun θ => IsGoodBridgeSeed P θ Ao An

variable (u : Fin (P.numNodes 1))

/-- Per-root set of `PrimId 1`s held at root `u` at the start of bridge round `t`. -/
@[expose] noncomputable def curBridgeSet (t : ℕ) : Finset (P.PrimId 1) :=
  (Ao u).filter (fun p => t ≤ (bridgeRound P θ p).val) ∪
    (An u).filter fun p => (bridgeRound P θ p).val < t

variable {P}

private noncomputable def prefixRoundLoad (P : TreeSchedule) (θ : BridgeSeed P)
    (A : Finset (P.PrimId 1)) (t : ℕ) : ℕ :=
  #(A.filter fun p => (bridgeRound P θ p).val < t)

private theorem prefixRoundLoad_succ (P : TreeSchedule) (θ : BridgeSeed P)
    (A : Finset (P.PrimId 1)) (t : ℕ) :
    prefixRoundLoad P θ A (t + 1) = prefixRoundLoad P θ A t + #(roundSlice P θ A t) := by
  dsimp only [prefixRoundLoad, roundSlice]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp, hlt⟩
      exact (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h1 => Or.inl ⟨hp, h1⟩)
        (fun h2 => Or.inr ⟨hp, h2⟩)
    · rintro (⟨hp, h1⟩ | ⟨hp, h2⟩)
      · exact ⟨hp, Nat.lt_succ_of_lt h1⟩
      · exact ⟨hp, by omega⟩
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega

private theorem prefixBalanced_at (P : TreeSchedule) {θ : BridgeSeed P}
    {A : Finset (P.PrimId 1)} (hb : PrefixBalanced P θ A) {t : ℕ}
    (ht : t ≤ 2 ^ bridgeStepBits P) :
    #A * t ≤ (prefixRoundLoad P θ A t + P.delta 1 / 4) * 2 ^ bridgeStepBits P ∧
      prefixRoundLoad P θ A t * 2 ^ bridgeStepBits P ≤
        #A * t + (P.delta 1 / 4) * 2 ^ bridgeStepBits P := by
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · simp [prefixRoundLoad]
  · have hbt := hb ⟨t - 1, by omega⟩
    dsimp only at hbt
    rw [Nat.sub_add_cancel hpos] at hbt
    exact hbt

/-- At round `0`, `curBridgeSet` equals `Ao u`. -/
theorem curBridgeSet_zero : curBridgeSet P θ Ao An u 0 = Ao u := by
  ext p
  simp [curBridgeSet]

/-- At round `2 ^ bridgeStepBits P`, `curBridgeSet` equals `An u`. -/
theorem curBridgeSet_end : curBridgeSet P θ Ao An u (2 ^ bridgeStepBits P) = An u := by
  ext p
  simp only [curBridgeSet, Finset.mem_union, Finset.mem_filter]
  have hlt := (bridgeRound P θ p).isLt
  exact ⟨fun h => h.elim (fun ⟨_, hge⟩ => absurd hlt (not_lt_of_ge hge)) And.left,
    fun hp => Or.inr ⟨hp, hlt⟩⟩

/-- One-round transition identity for `curBridgeSet`. -/
theorem curBridgeSet_succ_eq (t : ℕ) :
    curBridgeSet P θ Ao An u (t + 1) =
      (curBridgeSet P θ Ao An u t \ roundSlice P θ (Ao u) t) ∪ roundSlice P θ (An u) t := by
  ext p
  simp only [curBridgeSet, roundSlice, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
  constructor
  · rintro (⟨hpo, hge⟩ | ⟨hpn, hlt⟩)
    · exact Or.inl ⟨Or.inl ⟨hpo, by omega⟩, fun ⟨_, heq⟩ => by omega⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
      · exact Or.inl ⟨Or.inr ⟨hpn, h1⟩, fun ⟨_, heq⟩ => by omega⟩
      · exact Or.inr ⟨hpn, h2⟩
  · rintro (⟨⟨hpo, hge⟩ | ⟨hpn, hlt⟩, hnot⟩ | ⟨hpn, heq⟩)
    · exact Or.inl ⟨hpo, Nat.succ_le_of_lt (lt_of_le_of_ne hge fun he => hnot ⟨hpo, he.symm⟩)⟩
    · exact Or.inr ⟨hpn, Nat.lt_succ_of_lt hlt⟩
    · exact Or.inr ⟨hpn, by omega⟩

private theorem card_curBridgeSet_eq (P : TreeSchedule) (θ : BridgeSeed P)
    (Ao An : Fin (P.numNodes 1) → Finset (P.PrimId 1)) (u : Fin (P.numNodes 1)) (t : ℕ) :
    #(curBridgeSet P θ Ao An u t) =
      (#(Ao u) - prefixRoundLoad P θ (Ao u) t) + prefixRoundLoad P θ (An u) t := by
  dsimp only [curBridgeSet, prefixRoundLoad]
  rw [Finset.card_union_of_disjoint]
  · congr 1
    have hdisj : Disjoint ((Ao u).filter fun p => t ≤ (bridgeRound P θ p).val)
        ((Ao u).filter fun p => (bridgeRound P θ p).val < t) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hpart : Ao u = (Ao u).filter (fun p => t ≤ (bridgeRound P θ p).val) ∪
        (Ao u).filter (fun p => (bridgeRound P θ p).val < t) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hp => (le_or_gt t (bridgeRound P θ p).val).imp (⟨hp, ·⟩) (⟨hp, ·⟩),
        fun h => h.elim And.left And.left⟩
    have hsum : #(Ao u) = #((Ao u).filter fun p => t ≤ (bridgeRound P θ p).val) +
        #((Ao u).filter fun p => (bridgeRound P θ p).val < t) := by
      conv_lhs => rw [hpart]
      exact Finset.card_union_of_disjoint hdisj
    omega
  · rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega

/-- Under `IsGoodBridgeSeed`, `curBridgeSet` size stays in `[nLow 1 - 2 * q, nHigh 1 + 2 * q]`. -/
theorem card_curBridgeSet_bounds {θ Ao An} (hg : IsGoodBridgeSeed P θ Ao An)
    (ho : P.nLow 1 ≤ #(Ao u) ∧ #(Ao u) ≤ P.nHigh 1)
    (hn : P.nLow 1 ≤ #(An u) ∧ #(An u) ≤ P.nHigh 1)
    {t : ℕ} (ht : t ≤ 2 ^ bridgeStepBits P) :
    let q := P.delta 1 / 4
    let c := #(curBridgeSet P θ Ao An u t)
    P.nLow 1 - 2 * q ≤ c ∧ c ≤ P.nHigh 1 + 2 * q := by
  obtain ⟨hbo_lo, hbo_hi⟩ := prefixBalanced_at P (hg u).1 ht
  obtain ⟨hbn_lo, hbn_hi⟩ := prefixBalanced_at P (hg u).2 ht
  have hpo_le : prefixRoundLoad P θ (Ao u) t ≤ #(Ao u) := Finset.card_filter_le _ _
  rw [card_curBridgeSet_eq]
  set T := 2 ^ bridgeStepBits P
  set q := P.delta 1 / 4
  set po := prefixRoundLoad P θ (Ao u) t
  set pn := prefixRoundLoad P θ (An u) t
  have hT_pos : 0 < T := Nat.two_pow_pos _
  have hid_t : #(Ao u) * (T - t) + #(Ao u) * t = #(Ao u) * T := by
    rw [← Nat.mul_add, Nat.sub_add_cancel ht]
  have hid_po : (#(Ao u) - po) * T + po * T = #(Ao u) * T := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hpo_le]
  have hlo_sum : P.nLow 1 * T ≤ #(Ao u) * (T - t) + #(An u) * t := by
    calc P.nLow 1 * T = P.nLow 1 * (T - t) + P.nLow 1 * t := by
          rw [← Nat.mul_add, Nat.sub_add_cancel ht]
      _ ≤ #(Ao u) * (T - t) + #(An u) * t :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ho.1) (Nat.mul_le_mul_right _ hn.1)
  have hhi_sum : #(Ao u) * (T - t) + #(An u) * t ≤ P.nHigh 1 * T := by
    calc #(Ao u) * (T - t) + #(An u) * t
        ≤ P.nHigh 1 * (T - t) + P.nHigh 1 * t :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ho.2) (Nat.mul_le_mul_right _ hn.2)
      _ = P.nHigh 1 * T := by rw [← Nat.mul_add, Nat.sub_add_cancel ht]
  have hmul_lo : P.nLow 1 * T ≤ ((#(Ao u) - po) + pn + 2 * q) * T := by
    rw [Nat.add_mul] at hbn_lo
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2]
    omega
  have hmul_hi : ((#(Ao u) - po) + pn) * T ≤ (P.nHigh 1 + 2 * q) * T := by
    rw [Nat.add_mul] at hbo_lo
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2]
    omega
  have hlo := Nat.le_of_mul_le_mul_right hmul_lo hT_pos
  have hhi := Nat.le_of_mul_le_mul_right hmul_hi hT_pos
  exact ⟨by omega, hhi⟩

private theorem sum_primSetAt_filter_eq (θ : BridgeSeed P) (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (pred : ℕ → Prop) [DecidablePred pred] :
    let h1d := Nat.one_le_of_lt P.two_le_depth
    (∑ v : Fin (P.numNodes 1),
      #((seeds.primSetAt S 1 h1d v).filter fun p => pred (bridgeRound P θ p).val)) =
      #(S.filter fun y => pred (bridgeRound P θ (prim1OfPaddedKey P y)).val) := by
  intro h1d
  have hpart : S.filter (fun y => pred (bridgeRound P θ (prim1OfPaddedKey P y)).val) =
      (Finset.univ : Finset (Fin (P.numNodes 1))).biUnion fun v =>
        (seeds.activeAt S 1 h1d v).filter
          fun y => pred (bridgeRound P θ (prim1OfPaddedKey P y)).val := by
    ext y
    simp [TreeSchedule.SeedAssignment.mem_activeAt_iff]
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [primSetAt_one_eq_image, Finset.filter_image]
    refine Finset.card_image_of_injOn fun x1 hx1 x2 hx2 hp =>
      injOn_prim1OfPaddedKey_nodeAt seeds h1d v ?_ ?_ hp
    · exact (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp (Finset.mem_filter.mp hx1).1).2
    · exact (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp (Finset.mem_filter.mp hx2).1).2
  · intro v1 _ v2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have h1 := (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp (Finset.mem_filter.mp hy1).1).2
    have h2 := (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp (Finset.mem_filter.mp hy2).1).2
    exact hne (h1.symm.trans h2)

/-- Total active keys across all level-`1` roots at round `t` never exceed `#(So ∪ S')`. -/
theorem sum_card_curBridgeSet_le (s0 g : P.SeedAssignment) (So S' : Finset (Fin P.paddedUniv))
    (t : ℕ) :
    let h1d := Nat.one_le_of_lt P.two_le_depth
    (∑ v, #(curBridgeSet P θ (s0.primSetAt So 1 h1d) (g.primSetAt S' 1 h1d) v t)) ≤
      #(So ∪ S') := by
  intro h1d
  let Ao := fun v => s0.primSetAt So 1 h1d v
  let An := fun v => g.primSetAt S' 1 h1d v
  have hdisj_u : ∀ v : Fin (P.numNodes 1),
      Disjoint ((Ao v).filter fun p => t ≤ (bridgeRound P θ p).val)
        ((An v).filter fun p => (bridgeRound P θ p).val < t) := fun v => by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hsum_eq : (∑ v, #(curBridgeSet P θ Ao An v t)) =
      #(So.filter fun y => t ≤ (bridgeRound P θ (prim1OfPaddedKey P y)).val) +
        #(S'.filter fun y => (bridgeRound P θ (prim1OfPaddedKey P y)).val < t) := by
    calc (∑ v, #(curBridgeSet P θ Ao An v t))
        = ∑ v, (#((Ao v).filter fun p => t ≤ (bridgeRound P θ p).val) +
            #((An v).filter fun p => (bridgeRound P θ p).val < t)) :=
          Finset.sum_congr rfl fun v _ => Finset.card_union_of_disjoint (hdisj_u v)
      _ = (∑ v, #((Ao v).filter fun p => t ≤ (bridgeRound P θ p).val)) +
            (∑ v, #((An v).filter fun p => (bridgeRound P θ p).val < t)) :=
          Finset.sum_add_distrib
      _ = _ := by
          rw [sum_primSetAt_filter_eq θ s0 So (fun r => t ≤ r)]
          rw [sum_primSetAt_filter_eq θ g S' (fun r => r < t)]
  rw [hsum_eq, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun y hy => ?_
    rcases Finset.mem_union.mp hy with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp h1).1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp h2).1
  · rw [Finset.disjoint_left]
    intro y h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega

/-- Global conservation for the `2 * N₁`-bucket root value pool. -/
theorem bridge_two_bucket_pool_conservation (tL ov : Fin (P.numNodes 1) → ℕ)
    (hlo : ∀ v, P.branchFactor 1 * P.nLow 2 ≤ tL v)
    (hsum : ∑ v, (tL v + ov v) ≤ P.cap) :
    (∑ v, ((tL v - P.branchFactor 1 * P.nLow 2) + ov v)) ≤ P.rootValPoolCap := by
  have hsplit : (∑ v, ((tL v - P.branchFactor 1 * P.nLow 2) + ov v)) +
      P.numNodes 2 * P.nLow 2 = ∑ v, (tL v + ov v) := by
    calc (∑ v, ((tL v - P.branchFactor 1 * P.nLow 2) + ov v)) + P.numNodes 2 * P.nLow 2
        = (∑ v, ((tL v - P.branchFactor 1 * P.nLow 2) + ov v)) +
            ∑ _v : Fin (P.numNodes 1), P.branchFactor 1 * P.nLow 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            P.numNodes_succ 1, Nat.mul_assoc]
      _ = ∑ v, (((tL v - P.branchFactor 1 * P.nLow 2) + ov v) +
            P.branchFactor 1 * P.nLow 2) :=
          Finset.sum_add_distrib.symm
      _ = ∑ v, (tL v + ov v) := Finset.sum_congr rfl fun v _ => by
          have := hlo v
          omega
  dsimp only [TreeSchedule.rootValPoolCap]
  omega

end BridgeSeed

section CanonicalBridge

variable {U V n R p_min q_min p_max q_max : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
include h

local notation "cP" => canonicalSchedule h

private theorem clog_log_univ_le_div_eight :
    Nat.clog 2 (max (Nat.log 2 U) 2) ≤ Nat.log 2 n / 8 := by
  set L := Nat.log 2 n
  set m := L / 8
  have hpoly : 2560000 * (max q_min 1 + p_max + 4) ^ 4 ≤ L :=
    (poly_le_thresholdLogN q_min p_max).trans h.thresholdLogN_le_log
  have hbase_p : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
    Nat.le_self_pow (by decide) _
  have hm_ge : 320000 ≤ m := by
    dsimp only [m]
    omega
  obtain ⟨_, hs1_hi⟩ := h.log_univ_bounds
  have hs1_L2 : Nat.log 2 U ≤ L ^ 2 := by
    calc Nat.log 2 U ≤ 2 * (p_max + 1) * L := hs1_hi
      _ ≤ L * L := Nat.mul_le_mul_right L (by omega)
      _ = L ^ 2 := (sq L).symm
  have hL2_pow : L ^ 2 ≤ 2 ^ m := by
    have hm_split : m = 10 + (m - 10) := by omega
    have hsq : (m - 10) ^ 2 ≤ 2 ^ (m - 10) := Nat.sq_le_two_pow (by omega)
    have hL_le32 : L ≤ 32 * (m - 10) := by
      dsimp only [m]
      omega
    calc L ^ 2 ≤ (32 * (m - 10)) ^ 2 := Nat.pow_le_pow_left hL_le32 2
      _ = 1024 * (m - 10) ^ 2 := by ring
      _ ≤ 1024 * 2 ^ (m - 10) := Nat.mul_le_mul_left 1024 hsq
      _ = 2 ^ 10 * 2 ^ (m - 10) := by norm_num
      _ = 2 ^ m := by rw [← Nat.pow_add, ← hm_split]
  refine Nat.clog_le_of_le_pow (max_le (hs1_L2.trans hL2_pow) ?_)
  exact (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right Nat.two_pos (by omega)

private theorem log_univ_ge_2560000 : 2560000 ≤ Nat.log 2 U :=
  ((Nat.le_mul_of_pos_right 2560000 (by positivity)).trans
    ((poly_le_thresholdLogN q_min p_max).trans h.thresholdLogN_le_log)).trans
    h.log_univ_bounds.1

private theorem canonical_delta_one_and_nFloor_one :
    let s1 := Nat.log 2 U
    s1 ^ 6 ≤ (cP).delta 1 ∧ 6 * (cP).delta 1 ≤ (cP).nFloor 1 ∧ (cP).nHigh 1 ≤ 3 * s1 ^ 9 := by
  intro s1
  set r := redundancyRatio n R
  set k := treeDepth U r
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have h1k : 1 ≤ k := le_trans (by decide : 1 ≤ 2) (two_le_treeDepth U r)
  obtain ⟨ht_lo, ht_hi⟩ := targetSize_le_nFloor_and_lt (hT_pos 1 h1k) (hT_le 1 h1k)
  have ht1_eq : targetSize n U r k 1 = s1 ^ 9 := by
    rw [targetSize_eq_levelScale_pow le_rfl]
    dsimp only [levelScale]
    rw [ite_eq_left (lt_of_lt_of_le Nat.one_lt_two (two_le_treeDepth U r))]
    simp [s1]
  have hnf1_lo : s1 ^ 9 ≤ (cP).nFloor 1 := by
    rw [canonicalSchedule_nFloor_eq h 1, ← ht1_eq]
    exact ht_lo
  have hnf1_hi : (cP).nFloor 1 < 2 * s1 ^ 9 := by
    rw [canonicalSchedule_nFloor_eq h 1, ← ht1_eq]
    exact ht_hi
  have hd1_lo : s1 ^ 6 ≤ (cP).delta 1 := by
    rw [canonicalSchedule_delta_eq h 1]
    dsimp only [delta]
    rw [Nat.le_nthRoot_iff (by decide)]
    calc (s1 ^ 6) ^ 3 = (s1 ^ 9) ^ 2 := by ring
      _ ≤ (nFloor n U r k 1) ^ 2 := Nat.pow_le_pow_left (ht1_eq ▸ ht_lo) 2
  have h6d : 6 * (cP).delta 1 ≤ (cP).nFloor 1 := by
    have hd3 : ((cP).delta 1) ^ 3 ≤ ((cP).nFloor 1) ^ 2 := by
      rw [canonicalSchedule_delta_eq h 1, canonicalSchedule_nFloor_eq h 1]
      exact Nat.pow_nthRoot_le (.inl (by decide))
    have hs1_256 : 2560000 ≤ s1 := log_univ_ge_2560000 h
    have hy216 : 216 ≤ (cP).nFloor 1 :=
      ((by omega : 216 ≤ s1).trans (Nat.le_self_pow (by decide : 9 ≠ 0) s1)).trans hnf1_lo
    have hcube : (6 * (cP).delta 1) ^ 3 ≤ ((cP).nFloor 1) ^ 3 := by
      calc (6 * (cP).delta 1) ^ 3 = 216 * ((cP).delta 1) ^ 3 := by ring
        _ ≤ 216 * ((cP).nFloor 1) ^ 2 := Nat.mul_le_mul_left 216 hd3
        _ ≤ (cP).nFloor 1 * ((cP).nFloor 1) ^ 2 := Nat.mul_le_mul_right _ hy216
        _ = ((cP).nFloor 1) ^ 3 := (pow_succ' _ 2).symm
    exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp hcube
  have hnh1_le : (cP).nHigh 1 ≤ 3 * s1 ^ 9 := by
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_right (by decide : 1 ≠ 0)]
    omega
  exact ⟨hd1_lo, h6d, hnh1_le⟩

private theorem canonical_bridgeStepBits_bounds :
    let s1 := Nat.log 2 U
    let T := 2 ^ bridgeStepBits (cP)
    256 * s1 ^ 3 ≤ T ∧ T ≤ 2048 * s1 ^ 3 ∧ bridgeStepBits (cP) < Nat.log 2 n ∧ T < n := by
  intro s1 T
  have hs1_256 : 2560000 ≤ s1 := log_univ_ge_2560000 h
  set cs := Nat.clog 2 (max s1 2)
  have hs_le_pow : s1 ≤ 2 ^ cs := (le_max_left s1 2).trans (Nat.le_pow_clog Nat.one_lt_two _)
  have hpow_le_2s : 2 ^ cs ≤ 2 * s1 := by
    calc 2 ^ cs ≤ 2 * max s1 2 := Nat.pow_clog_le_mul Nat.one_lt_two (by omega)
      _ = 2 * s1 := by rw [max_eq_left (by omega : 2 ≤ s1)]
  have hT_eq : T = 256 * (2 ^ cs) ^ 3 := by
    dsimp only [T, bridgeStepBits, cs, s1]
    rw [canonicalSchedule_univ h, Nat.add_comm _ 8, Nat.pow_add,
      show (2 : ℕ) ^ 8 = 256 by decide, Nat.mul_comm 3 cs, Nat.pow_mul]
  have hT_lo : 256 * s1 ^ 3 ≤ T := by
    rw [hT_eq]
    exact Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hs_le_pow 3)
  have hT_hi : T ≤ 2048 * s1 ^ 3 := by
    rw [hT_eq]
    calc 256 * (2 ^ cs) ^ 3 ≤ 256 * (2 * s1) ^ 3 :=
          Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hpow_le_2s 3)
      _ = 2048 * s1 ^ 3 := by ring
  have hbsb_lt_L : bridgeStepBits (cP) < Nat.log 2 n := by
    have hL_ge : 2560000 ≤ Nat.log 2 n :=
      (Nat.le_mul_of_pos_right 2560000 (by positivity)).trans
        ((poly_le_thresholdLogN q_min p_max).trans h.thresholdLogN_le_log)
    have hcs_div := clog_log_univ_le_div_eight h
    dsimp only [bridgeStepBits]
    rw [canonicalSchedule_univ h]
    omega
  have hT_lt_n : T < n :=
    (Nat.pow_lt_pow_right Nat.one_lt_two hbsb_lt_L).trans_le
      (Nat.pow_log_le_self 2 (by
        have := h.two_le_n
        omega))
  exact ⟨hT_lo, hT_hi, hbsb_lt_L, hT_lt_n⟩

/-- Quantitative scale bounds for the gradual global-rehash bridge under `ValidRegime`. -/
theorem canonical_bridge_scale_bounds :
    let s1 := Nat.log 2 U
    let T := 2 ^ bridgeStepBits (cP)
    s1 ^ 6 ≤ (cP).delta 1 ∧ 256 * s1 ^ 3 ≤ T ∧ T ≤ 2048 * s1 ^ 3 ∧
      (cP).nHigh 1 < ((cP).delta 1 / 4) * T ∧ bridgeStepBits (cP) < Nat.log 2 n ∧ T < n ∧
      T ≤ (cP).delta 1 ∧ 6 * (cP).delta 1 ≤ (cP).nFloor 1 := by
  intro s1 T
  dsimp only [s1] at *
  obtain ⟨hd1_lo, h6d, hnh1_le⟩ := canonical_delta_one_and_nFloor_one h
  obtain ⟨hT_lo, hT_hi, hbsb_lt_L, hT_lt_n⟩ := canonical_bridgeStepBits_bounds h
  have hs1_256 : 2560000 ≤ Nat.log 2 U := log_univ_ge_2560000 h
  have hs6_big : 2560000 ≤ (Nat.log 2 U) ^ 6 :=
    hs1_256.trans (Nat.le_self_pow (by decide) _)
  have h8q : (Nat.log 2 U) ^ 6 ≤ 8 * ((cP).delta 1 / 4) := by omega
  have hnh_lt_qT : (cP).nHigh 1 < ((cP).delta 1 / 4) * T := by
    have hmul : 256 * (Nat.log 2 U) ^ 9 ≤ 8 * (((cP).delta 1 / 4) * T) := by
      calc 256 * (Nat.log 2 U) ^ 9 = (Nat.log 2 U) ^ 6 * (256 * (Nat.log 2 U) ^ 3) := by ring
        _ ≤ (8 * ((cP).delta 1 / 4)) * T := Nat.mul_le_mul h8q hT_lo
        _ = 8 * (((cP).delta 1 / 4) * T) := by ring
    have hs9_pos : 1 ≤ (Nat.log 2 U) ^ 9 := Nat.one_le_pow 9 (Nat.log 2 U) (by omega)
    omega
  have hT_le_d1 : T ≤ (cP).delta 1 := by
    have hs1_2048 : 2048 ≤ s1 ^ 3 := (by omega : 2048 ≤ s1).trans (Nat.le_self_pow (by decide) s1)
    have hs3 : 2048 * s1 ^ 3 ≤ s1 ^ 6 := by
      calc 2048 * s1 ^ 3 ≤ s1 ^ 3 * s1 ^ 3 := Nat.mul_le_mul_right _ hs1_2048
        _ = s1 ^ 6 := by ring
    exact hT_hi.trans (hs3.trans hd1_lo)
  exact ⟨hd1_lo, hT_lo, hT_hi, hnh_lt_qT, hbsb_lt_L, hT_lt_n, hT_le_d1, h6d⟩

/-- Structural pool-capacity inequalities for the `2 * N₁`-bucket root value pool. -/
theorem canonical_bridge_pool_params :
    (cP).branchFactor 1 * (cP).nLow 2 + 2 * (cP).delta 1 ≤ (cP).nLow 1 ∧
      2 * (cP).delta 1 ≤ (cP).tableCap 1 ∧ 64 ≤ (cP).rootSlabSize := by
  have h1lt : 1 < treeDepth U (redundancyRatio n R) :=
    lt_of_lt_of_le Nat.one_lt_two (two_le_treeDepth U (redundancyRatio n R))
  have hS17 := canonical_cumBranchBits_add_seventeen_le h h1lt
  have hx_ge : 256 ^ 9 ≤ nFloor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 2 :=
    canonical_nFloor_ge_pow_256 h h1lt
  have h10 : 10 * (cP).delta 1 ≤ (cP).branchFactor 1 * (cP).delta 2 := by
    rw [canonicalSchedule_delta_eq h 1, canonicalSchedule_branchFactor_eq h 1,
      canonicalSchedule_delta_eq h 2]
    exact ten_mul_delta_le_branchFactor_mul_delta_succ hS17
      (le_trans (by decide : 8 ≤ 256 ^ 9) hx_ge)
  have hx_div : (cP).nFloor 2 = (cP).nFloor 1 / (cP).branchFactor 1 := by
    rw [canonicalSchedule_nFloor_eq h 2, canonicalSchedule_nFloor_eq h 1,
      canonicalSchedule_branchFactor_eq h 1]
    exact nFloor_succ_eq_div (Nat.le_trans (Nat.le_add_right _ 17) hS17)
  have hBx_le : (cP).branchFactor 1 * (cP).nFloor 2 ≤ (cP).nFloor 1 :=
    hx_div ▸ Nat.mul_div_le ((cP).nFloor 1) ((cP).branchFactor 1)
  have hd2_le_x : (cP).delta 2 ≤ (cP).nFloor 2 :=
    ((cP).delta_lt_nFloor 2 (by decide) (by
      rw [canonicalSchedule_depth]
      exact h1lt)).le
  have hnl1 : (cP).nLow 1 = (cP).nFloor 1 - (cP).delta 1 := by
    dsimp only [TreeSchedule.nLow]
    rw [ite_eq_right (by decide : 1 ≠ 0)]
  have hnh1 : (cP).nHigh 1 = (cP).nFloor 1 + (cP).delta 1 := by
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_right (by decide : 1 ≠ 0)]
  have hnl2 : (cP).nLow 2 = (cP).nFloor 2 - (cP).delta 2 := by
    dsimp only [TreeSchedule.nLow]
    rw [ite_eq_right (by decide : 2 ≠ 0)]
  have hcap1 : (cP).tableCap 1 = (cP).nHigh 1 - (cP).branchFactor 1 * (cP).nLow 2 := by
    dsimp only [TreeSchedule.tableCap]
    rw [ite_eq_left rfl]
  have hmul_sub : (cP).branchFactor 1 * ((cP).nFloor 2 - (cP).delta 2) =
      (cP).branchFactor 1 * (cP).nFloor 2 - (cP).branchFactor 1 * (cP).delta 2 := Nat.mul_sub ..
  have h6d := (canonical_bridge_scale_bounds h).2.2.2.2.2.2.2
  have hBd2_le : (cP).branchFactor 1 * (cP).delta 2 ≤ (cP).branchFactor 1 * (cP).nFloor 2 :=
    Nat.mul_le_mul_left _ hd2_le_x
  have hL_256 : 2560000 ≤ Nat.log 2 n :=
    (Nat.le_mul_of_pos_right 2560000 (by positivity)).trans
      ((poly_le_thresholdLogN q_min p_max).trans h.thresholdLogN_le_log)
  have hlog_ge8 : 8 ≤ Nat.clog 2 ((cP).cap + 2) := by
    rw [canonicalSchedule_cap h]
    have hn256 : 256 ≤ n + 2 := by
      have hle_n : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by
        have := h.two_le_n
        omega)
      calc 256 = 2 ^ 8 := by decide
        _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right Nat.two_pos (by omega)
        _ ≤ n := hle_n
        _ ≤ n + 2 := Nat.le_add_right _ _
    calc 8 = Nat.clog 2 (2 ^ 8) := by decide
      _ ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
  have hslab : 64 ≤ (cP).rootSlabSize := by
    dsimp only [TreeSchedule.rootSlabSize]
    calc 64 = 8 ^ 2 := by decide
      _ ≤ (Nat.clog 2 ((cP).cap + 2)) ^ 2 := Nat.pow_le_pow_left hlog_ge8 2
  rw [hnl1, hcap1, hnh1, hnl2, hmul_sub]
  exact ⟨by omega, by omega, hslab⟩

/-- Under `PrefixBalanced`, each round slice has strictly fewer than `3 * (delta 1 / 4)` keys. -/
theorem card_roundSlice_lt_delta {θ : BridgeSeed (cP)} {A : Finset ((cP).PrimId 1)}
    (hb : PrefixBalanced (cP) θ A) (hhi : #A ≤ (cP).nHigh 1)
    {r : ℕ} (hr : r < 2 ^ bridgeStepBits (cP)) :
    #(roundSlice (cP) θ A r) < 3 * ((cP).delta 1 / 4) := by
  have hA_lt : #A < ((cP).delta 1 / 4) * 2 ^ bridgeStepBits (cP) :=
    hhi.trans_lt (canonical_bridge_scale_bounds h).2.2.2.1
  obtain ⟨hb0_lo, _⟩ := prefixBalanced_at (cP) hb hr.le
  obtain ⟨_, hb1_hi⟩ := prefixBalanced_at (cP) hb (Nat.succ_le_of_lt hr)
  have hsucc := prefixRoundLoad_succ (cP) θ A r
  set T := 2 ^ bridgeStepBits (cP)
  set q := (cP).delta 1 / 4
  have hmul : #(roundSlice (cP) θ A r) * T < (3 * q) * T := by
    rw [hsucc, Nat.add_mul, Nat.mul_succ] at hb1_hi
    rw [Nat.add_mul] at hb0_lo
    rw [Nat.mul_assoc 3]
    omega
  exact Nat.lt_of_mul_lt_mul_right hmul

section BridgeSets

variable (Ao An : Fin ((cP).numNodes 1) → Finset ((cP).PrimId 1))

/-- After removing departing round-`r` items, `curBridgeSet` remains at least
`nLow 1 - 3 * (delta 1 / 4)`. -/
theorem card_curBridgeSet_sdiff_dep_ge {θ : BridgeSeed (cP)} {Ao An}
    (hg : IsGoodBridgeSeed (cP) θ Ao An) (u : Fin ((cP).numNodes 1))
    (ho : (cP).nLow 1 ≤ #(Ao u)) (hn : (cP).nLow 1 ≤ #(An u))
    {r : ℕ} (hr : r < 2 ^ bridgeStepBits (cP)) :
    (cP).nLow 1 - 3 * ((cP).delta 1 / 4) ≤
      #(curBridgeSet (cP) θ Ao An u r \ roundSlice (cP) θ (Ao u) r) := by
  have hsdiff_eq : #(curBridgeSet (cP) θ Ao An u r \ roundSlice (cP) θ (Ao u) r) =
      (#(Ao u) - prefixRoundLoad (cP) θ (Ao u) (r + 1)) + prefixRoundLoad (cP) θ (An u) r := by
    have hsub_in : roundSlice (cP) θ (Ao u) r ⊆ curBridgeSet (cP) θ Ao An u r := by
      intro p hp
      obtain ⟨hpo, heq⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpo, by omega⟩)
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_in, card_curBridgeSet_eq,
      prefixRoundLoad_succ]
    have hpo_le : prefixRoundLoad (cP) θ (Ao u) (r + 1) ≤ #(Ao u) := Finset.card_filter_le _ _
    rw [prefixRoundLoad_succ] at hpo_le
    omega
  rw [hsdiff_eq]
  obtain ⟨_, hbo_hi⟩ := prefixBalanced_at (cP) (hg u).1 (Nat.succ_le_of_lt hr)
  dsimp only [Nat.succ_eq_add_one] at hbo_hi
  obtain ⟨hbn_lo, _⟩ := prefixBalanced_at (cP) (hg u).2 hr.le
  have hpo_le : prefixRoundLoad (cP) θ (Ao u) (r + 1) ≤ #(Ao u) :=
    Finset.card_filter_le _ _
  have hnh_lt_qT := (canonical_bridge_scale_bounds h).2.2.2.1
  set T := 2 ^ bridgeStepBits (cP)
  set q := (cP).delta 1 / 4
  set po1 := prefixRoundLoad (cP) θ (Ao u) (r + 1)
  set pn := prefixRoundLoad (cP) θ (An u) r
  have hT_pos : 0 < T := Nat.two_pow_pos _
  have hlow_lt_qT : (cP).nLow 1 < q * T :=
    ((cP).nLow_le_nHigh 1).trans_lt hnh_lt_qT
  set M := min #(Ao u) (q * T)
  have hM_lo : (cP).nLow 1 ≤ M := le_min ho hlow_lt_qT.le
  have hM_hi : M ≤ q * T := min_le_right _ _
  have hM_Ao : M ≤ #(Ao u) := min_le_left _ _
  have hid_po : (#(Ao u) - po1) * T + po1 * T = #(Ao u) * T := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hpo_le]
  have hAo_split : #(Ao u) * T = #(Ao u) * (T - (r + 1)) + #(Ao u) * (r + 1) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.succ_le_of_lt hr)]
  have hM_step : M * (T - (r + 1)) ≤ #(Ao u) * (T - (r + 1)) := Nat.mul_le_mul_right _ hM_Ao
  have hM_expand : M * (T - (r + 1)) + M = M * (T - r) := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hn_low_part : (cP).nLow 1 * (T - r) ≤ M * (T - r) := Nat.mul_le_mul_right _ hM_lo
  have hAn_part : (cP).nLow 1 * r ≤ #(An u) * r := Nat.mul_le_mul_right _ hn
  have hn_full : (cP).nLow 1 * T = (cP).nLow 1 * (T - r) + (cP).nLow 1 * r := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hr.le]
  have hmul_lo : (cP).nLow 1 * T ≤ ((#(Ao u) - po1) + pn + 3 * q) * T := by
    rw [Nat.add_mul] at hbn_lo
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 3]
    omega
  have hlo := Nat.le_of_mul_le_mul_right hmul_lo hT_pos
  omega

omit h in
private theorem card_fin_lt_eq {N k : ℕ} (hk : k ≤ N) :
    #((Finset.univ : Finset (Fin N)).filter fun y => y.val < k) = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hN_pos : 0 < N := lt_of_lt_of_le hk_pos hk
    refine (Finset.card_nbij' (fun y => y.val) (fun i => ⟨i % N, Nat.mod_lt _ hN_pos⟩)
      ?_ ?_ ?_ ?_).trans (Finset.card_range k)
    · intro y hy
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
    · intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only
        rwa [Nat.mod_eq_of_lt (hik.trans_le hk)]⟩
    · intro y _
      exact Fin.ext (Nat.mod_eq_of_lt y.isLt)
    · intro i hi
      exact Nat.mod_eq_of_lt ((Finset.mem_range.mp hi).trans_le hk)

private theorem prefixBalanced_bad_subset (A : Finset ((cP).PrimId 1))
    (t : Fin (2 ^ bridgeStepBits (cP))) :
    let T := 2 ^ bridgeStepBits (cP)
    let q := (cP).delta 1 / 4
    let g_ind : (cP).PrimId 1 → Fin T → ℝ := fun _ y => if y.val < t.val + 1 then 1 else 0
    (Finset.univ.filter fun θ : BridgeSeed (cP) =>
      ¬ (#A * (t.val + 1) ≤ (prefixRoundLoad (cP) θ A (t.val + 1) + q) * T ∧
          prefixRoundLoad (cP) θ A (t.val + 1) * T ≤ #A * (t.val + 1) + q * T)) ⊆
      Finset.univ.filter fun θ : BridgeSeed (cP) =>
        (q : ℝ) ≤ |∑ p ∈ A, (g_ind p (bridgeRound (cP) θ p) - 𝔼 y : Fin T, g_ind p y)| := by
  intro T q g_ind θ hθ
  set t1 := t.val + 1
  have ht1_le : t1 ≤ T := t.isLt
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    dsimp only [T]
    positivity
  have hexp : ∀ p : (cP).PrimId 1, (𝔼 y : Fin T, g_ind p y) = (t1 : ℝ) / (T : ℝ) := by
    intro p
    dsimp only [g_ind]
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_boole, card_fin_lt_eq ht1_le]
  have hsum_exp : ∑ p ∈ A, (𝔼 y : Fin T, g_ind p y) = (#A : ℝ) * (t1 : ℝ) / (T : ℝ) := by
    simp only [hexp, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  have hsum_g : ∑ p ∈ A, (g_ind p (bridgeRound (cP) θ p) - 𝔼 y : Fin T, g_ind p y) =
      (prefixRoundLoad (cP) θ A t1 : ℝ) - (#A : ℝ) * (t1 : ℝ) / (T : ℝ) := by
    rw [Finset.sum_sub_distrib, hsum_exp]
    congr 1
    dsimp only [g_ind, prefixRoundLoad]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsum_g] at hθ ⊢
  by_contra hlt
  push Not at hlt
  obtain ⟨h1, h2⟩ := abs_lt.mp hlt
  refine hθ ⟨?_, ?_⟩
  · have hr : (#A : ℝ) * (t1 : ℝ) ≤ ((prefixRoundLoad (cP) θ A t1 : ℝ) + (q : ℝ)) * (T : ℝ) := by
      have := (div_lt_iff₀ hT_pos).mp (by linarith :
        (#A : ℝ) * (t1 : ℝ) / (T : ℝ) < (prefixRoundLoad (cP) θ A t1 : ℝ) + (q : ℝ))
      linarith
    exact_mod_cast hr
  · have hr : (prefixRoundLoad (cP) θ A t1 : ℝ) * (T : ℝ) ≤
        (#A : ℝ) * (t1 : ℝ) + (q : ℝ) * (T : ℝ) := by
      have := (lt_div_iff₀ hT_pos).mp (by linarith :
        (prefixRoundLoad (cP) θ A t1 : ℝ) - (q : ℝ) < (#A : ℝ) * (t1 : ℝ) / (T : ℝ))
      linarith
    exact_mod_cast hr

private theorem prefixBalanced_m0_bounds :
    let s1 := Nat.log 2 U
    let q := (cP).delta 1 / 4
    let m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
    1 ≤ m0 ∧ 1 ≤ q ∧ m0 ≤ 4 * s1 ∧ s1 ^ 6 ≤ 8 * q ∧ 2560000 ≤ s1 := by
  intro s1 q m0
  have hs1_256 : 2560000 ≤ Nat.log 2 U := log_univ_ge_2560000 h
  have hs6_big : 2560000 ≤ (Nat.log 2 U) ^ 6 := hs1_256.trans (Nat.le_self_pow (by decide) _)
  have hd1_lo := (canonical_delta_one_and_nFloor_one h).1
  have h8q : (Nat.log 2 U) ^ 6 ≤ 8 * q := by
    dsimp only [q]
    omega
  have hq1 : 1 ≤ q := by
    dsimp only [q]
    omega
  have hnh0 : (cP).nHigh 0 = n := by
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_left rfl, canonicalSchedule_cap h]
  have hm0_le : m0 ≤ 4 * s1 := by
    dsimp only [m0]
    rw [hnh0, FeistelPerm.childRouterHalfInd_eq, max_eq_left h.two_le_n]
    have hcl : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
    have := h.log_univ_bounds.1
    omega
  have hm1 : 1 ≤ m0 := by
    dsimp only [m0]
    rw [FeistelPerm.childRouterHalfInd_eq]
    omega
  exact ⟨hm1, hq1, hm0_le, h8q, hs1_256⟩

private theorem prefixBalanced_ratio_le (A : Finset ((cP).PrimId 1)) (hhi : #A ≤ (cP).nHigh 1)
    (t : Fin (2 ^ bridgeStepBits (cP))) :
    let T := 2 ^ bridgeStepBits (cP)
    let q := (cP).delta 1 / 4
    let m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
    let g_ind : (cP).PrimId 1 → Fin T → ℝ := fun _ y => if y.val < t.val + 1 then 1 else 0
    1 ≤ m0 ∧ 1 ≤ q ∧
      (m0 : ℝ) ^ 2 * max (∑ p ∈ A, 𝔼 y : Fin T, g_ind p y) 1 / (q : ℝ) ^ 2 ≤ (1 : ℝ) / 2 := by
  intro T q m0 g_ind
  obtain ⟨_, _, hnh1_le⟩ := canonical_delta_one_and_nFloor_one h
  obtain ⟨hm1, hq1, hm0_le, h8q, hs1_256⟩ := prefixBalanced_m0_bounds h
  set s1 := Nat.log 2 U
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    dsimp only [T]
    positivity
  have ha_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hexp_eq : ∑ p ∈ A, (𝔼 y : Fin T, g_ind p y) =
      (#A : ℝ) * ((t.val + 1 : ℕ) : ℝ) / (T : ℝ) := by
    have hep : ∀ p : (cP).PrimId 1, (𝔼 y : Fin T, g_ind p y) = ((t.val + 1 : ℕ) : ℝ) / (T : ℝ) := by
      intro p
      dsimp only [g_ind]
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_boole,
        card_fin_lt_eq t.isLt]
    simp only [hep, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  have hmax_le : max (∑ p ∈ A, 𝔼 y : Fin T, g_ind p y) 1 ≤ (3 * s1 ^ 9 : ℝ) := by
    rw [hexp_eq, mul_div_assoc]
    have ht1_r : ((t.val + 1 : ℕ) : ℝ) / (T : ℝ) ≤ 1 :=
      (div_le_one hT_pos).mpr (by exact_mod_cast t.isLt)
    have hA_3 : (#A : ℝ) ≤ (3 * s1 ^ 9 : ℝ) := by exact_mod_cast hhi.trans hnh1_le
    have h1_le : (1 : ℝ) ≤ (3 * s1 ^ 9 : ℝ) := by
      exact_mod_cast Nat.mul_pos (by decide) (Nat.one_le_pow 9 s1 (by omega))
    exact max_le (by nlinarith) h1_le
  have h96_nat : 2 * ((4 * s1) ^ 2 * (3 * s1 ^ 9)) ≤ q ^ 2 := by
    have h96_eq : 2 * ((4 * s1) ^ 2 * (3 * s1 ^ 9)) = 96 * s1 ^ 11 := by ring
    have h64 : 64 * (96 * s1 ^ 11) ≤ 64 * q ^ 2 := by
      calc 64 * (96 * s1 ^ 11) = 6144 * s1 ^ 11 := by ring
        _ ≤ s1 * s1 ^ 11 := Nat.mul_le_mul_right _ (by omega)
        _ = (s1 ^ 6) ^ 2 := by ring
        _ ≤ (8 * q) ^ 2 := Nat.pow_le_pow_left h8q 2
        _ = 64 * q ^ 2 := by ring
    omega
  refine ⟨hm1, hq1, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos ha_pos)]
  have hm_r : (m0 : ℝ) ^ 2 ≤ ((4 * s1 : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm0_le) 2
  have h96_r : (2 : ℝ) * (((4 * s1 : ℕ) : ℝ) ^ 2 * (3 * (s1 : ℝ) ^ 9)) ≤ (q : ℝ) ^ 2 := by
    exact_mod_cast h96_nat
  have hmax_nn : 0 ≤ max (∑ p ∈ A, 𝔼 y : Fin T, g_ind p y) 1 :=
    le_trans zero_le_one (le_max_right _ _)
  nlinarith [mul_le_mul hm_r hmax_le hmax_nn (by positivity)]

open scoped Classical in
private theorem dens_not_prefixBalanced_step_le (A : Finset ((cP).PrimId 1))
    (hhi : #A ≤ (cP).nHigh 1) (t : Fin (2 ^ bridgeStepBits (cP))) :
    let T : ℕ := 2 ^ bridgeStepBits (cP)
    let q := (cP).delta 1 / 4
    let m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
    (dens {θ : BridgeSeed (cP) |
      ¬ (#A * (t.val + 1) ≤ (prefixRoundLoad (cP) θ A (t.val + 1) + q) * T ∧
          prefixRoundLoad (cP) θ A (t.val + 1) * T ≤ #A * (t.val + 1) + q * T)} : ℝ) ≤
      (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0 := by
  intro T q m0
  let g_ind : (cP).PrimId 1 → Fin T → ℝ := fun _ y => if y.val < t.val + 1 then 1 else 0
  obtain ⟨hm1, hq1, hrat⟩ := prefixBalanced_ratio_le h A hhi t
  have ha_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hg_icc : ∀ p ∈ A, ∀ y : Fin T, g_ind p y ∈ Set.Icc 0 1 := by
    intro _ _ y
    dsimp only [g_ind]
    split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have htail :=
    (isKWiseIndependentHash_bridgeRound (cP)).dens_filter_le_abs_sum_sub_expect_of_Icc
      hm1 A g_ind hg_icc ha_pos
  have hsub : (Finset.univ.filter fun θ : BridgeSeed (cP) =>
      ¬ (#A * (t.val + 1) ≤ (prefixRoundLoad (cP) θ A (t.val + 1) + q) * T ∧
          prefixRoundLoad (cP) θ A (t.val + 1) * T ≤ #A * (t.val + 1) + q * T)) ⊆
      Finset.univ.filter fun θ : BridgeSeed (cP) =>
        (q : ℝ) ≤ |∑ p ∈ A, (g_ind p (bridgeRound (cP) θ p) - 𝔼 y : Fin T, g_ind p y)| := by
    intro θ hθ
    have hθ' := prefixBalanced_bad_subset h A t (by
      rw [Finset.mem_filter] at hθ ⊢
      exact hθ)
    rw [Finset.mem_filter] at hθ' ⊢
    exact hθ'
  have hle : (dens {θ : BridgeSeed (cP) |
      ¬ (#A * (t.val + 1) ≤ (prefixRoundLoad (cP) θ A (t.val + 1) + q) * T ∧
          prefixRoundLoad (cP) θ A (t.val + 1) * T ≤ #A * (t.val + 1) + q * T)} : ℝ) ≤
      (dens {θ : BridgeSeed (cP) |
        (q : ℝ) ≤ |∑ p ∈ A, (g_ind p (bridgeRound (cP) θ p) - 𝔼 y : Fin T, g_ind p y)|} : ℝ) :=
    NNRat.cast_le.mpr (dens_le_dens hsub)
  exact hle.trans (htail.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat m0) (by positivity)))

open scoped Classical in
private theorem dens_not_prefixBalanced_le (A : Finset ((cP).PrimId 1)) (hhi : #A ≤ (cP).nHigh 1) :
    let T : ℕ := 2 ^ bridgeStepBits (cP)
    let m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
    (dens {θ : BridgeSeed (cP) | ¬ PrefixBalanced (cP) θ A} : ℝ) ≤
      (T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0 := by
  intro T m0
  let q := (cP).delta 1 / 4
  let badAt (t : Fin T) : Finset (BridgeSeed (cP)) :=
    Finset.univ.filter fun θ =>
      ¬ (#A * (t.val + 1) ≤ (prefixRoundLoad (cP) θ A (t.val + 1) + q) * T ∧
          prefixRoundLoad (cP) θ A (t.val + 1) * T ≤ #A * (t.val + 1) + q * T)
  have hsub :
      (Finset.univ.filter fun θ : BridgeSeed (cP) => ¬ PrefixBalanced (cP) θ A) ⊆
        (Finset.univ : Finset (Fin T)).biUnion badAt := by
    intro θ hθ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PrefixBalanced, not_forall] at hθ
    obtain ⟨t, ht⟩ := hθ
    let t' : Fin T := ⟨t.val, t.isLt⟩
    refine Finset.mem_biUnion.mpr ⟨t', Finset.mem_univ t', ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ θ, by
      dsimp only [T, q, prefixRoundLoad]
      exact ht⟩
  have hbi : (((Finset.univ : Finset (Fin T)).biUnion badAt).dens : ℝ) ≤
      ∑ t : Fin T, ((badAt t).dens : ℝ) :=
    (NNRat.cast_le.mpr dens_biUnion_le).trans_eq (map_sum (NNRat.castHom ℝ) _ _)
  calc (dens _ : ℝ)
      ≤ _ := (NNRat.cast_le.mpr (dens_le_dens hsub)).trans hbi
    _ ≤ ∑ _t : Fin T, (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0 :=
        Finset.sum_le_sum fun t _ => dens_not_prefixBalanced_step_le h A hhi t
    _ = (T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private theorem bridgeSeed_union_prod_le :
    let T : ℕ := 2 ^ bridgeStepBits (cP)
    let m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
    ((cP).numNodes 1 : ℝ) * (2 * (T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0) ≤ 1 / 2 := by
  intro T m0
  obtain ⟨_, _, hbsb_lt_L, _⟩ := canonical_bridgeStepBits_bounds h
  set L := Nat.log 2 n
  have hL_256 : 2560000 ≤ L :=
    (Nat.le_mul_of_pos_right 2560000 (by positivity)).trans
      ((poly_le_thresholdLogN q_min p_max).trans h.thresholdLogN_le_log)
  have hN1_le : (cP).numNodes 1 ≤ 2 * 2 ^ L := by
    have hle : (cP).numNodes 1 ≤ (cP).cap := by
      calc (cP).numNodes 1
          = (cP).branchFactor 0 := by
            rw [TreeSchedule.numNodes_succ, TreeSchedule.numNodes_zero, Nat.one_mul]
        _ ≤ (cP).branchFactor 0 * (cP).nFloor 1 :=
            Nat.le_mul_of_pos_right _ ((cP).nFloor_pos 1 (Nat.one_le_of_lt (cP).two_le_depth))
        _ ≤ (cP).nFloor 0 :=
            (cP).nFloor_step_le 0 (Nat.zero_lt_of_lt (cP).two_le_depth)
        _ = (cP).cap := (cP).nFloor_zero
    rw [canonicalSchedule_cap h] at hle
    have hn_lt := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    rw [Nat.pow_succ'] at hn_lt
    exact hle.trans hn_lt.le
  have hT_le : T ≤ 2 ^ L := (Nat.pow_lt_pow_right Nat.one_lt_two hbsb_lt_L).le
  have hnh0 : (cP).nHigh 0 = n := by
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_left rfl, canonicalSchedule_cap h]
  have hm0_bounds : 3 * L + 4 ≤ m0 ∧ m0 ≤ 2 ^ L := by
    dsimp only [m0]
    rw [hnh0, FeistelPerm.childRouterHalfInd_eq, max_eq_left h.two_le_n]
    have hL_cl : L ≤ Nat.clog 2 n :=
      (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
        ((Nat.pow_log_le_self 2 (by
          have := h.two_le_n
          omega)).trans
          (Nat.le_pow_clog Nat.one_lt_two n))
    have hcl_hi : Nat.clog 2 n ≤ L + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
    have h4L_pow : 4 * L ≤ 2 ^ L :=
      (show 4 * L ≤ L ^ 2 by nlinarith).trans (Nat.sq_le_two_pow (by omega))
    exact ⟨by omega, by omega⟩
  have hprod_nat : 4 * (cP).numNodes 1 * T * m0 ≤ 2 ^ m0 := by
    calc 4 * (cP).numNodes 1 * T * m0
        ≤ 4 * (2 * 2 ^ L) * 2 ^ L * 2 ^ L :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hN1_le) hT_le) hm0_bounds.2
      _ = 2 ^ 3 * 2 ^ L * 2 ^ L * 2 ^ L := by ring
      _ = 2 ^ (3 * L + 3) := by
          simp only [← Nat.pow_add]
          congr 1
          omega
      _ ≤ 2 ^ m0 := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m0 := by positivity
  have hr : (4 : ℝ) * ((cP).numNodes 1 : ℝ) * (T : ℝ) * (m0 : ℝ) ≤ (2 : ℝ) ^ m0 := by
    exact_mod_cast hprod_nat
  have heq : ((cP).numNodes 1 : ℝ) * (2 * (T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0) =
      (2 * ((cP).numNodes 1 : ℝ) * (T : ℝ) * (m0 : ℝ)) / (2 : ℝ) ^ m0 := by
    rw [one_div_pow]
    ring
  rw [heq, div_le_div_iff₀ h2pos (by norm_num)]
  linarith

open scoped Classical in
/-- At most half of all `BridgeSeed (cP)` fail `IsGoodBridgeSeed`. -/
theorem dens_not_isGoodBridgeSeed_le
    (Ao An : Fin ((cP).numNodes 1) → Finset ((cP).PrimId 1))
    (ho : ∀ u, #(Ao u) ≤ (cP).nHigh 1) (hn : ∀ u, #(An u) ≤ (cP).nHigh 1) :
    (dens {θ : BridgeSeed (cP) | ¬ IsGoodBridgeSeed (cP) θ Ao An} : ℝ) ≤ 1 / 2 := by
  set T := 2 ^ bridgeStepBits (cP)
  set m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
  let badRoot (u : Fin ((cP).numNodes 1)) : Finset (BridgeSeed (cP)) :=
    (Finset.univ.filter fun θ => ¬ PrefixBalanced (cP) θ (Ao u)) ∪
      (Finset.univ.filter fun θ => ¬ PrefixBalanced (cP) θ (An u))
  have hsub : (Finset.univ.filter fun θ : BridgeSeed (cP) => ¬ IsGoodBridgeSeed (cP) θ Ao An) ⊆
      (Finset.univ : Finset (Fin ((cP).numNodes 1))).biUnion badRoot := by
    intro θ hθ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsGoodBridgeSeed, not_forall,
      not_and_or] at hθ
    obtain ⟨u, h1 | h2⟩ := hθ
    · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ θ, h1⟩)⟩
    · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ θ, h2⟩)⟩
  have hbi : (((Finset.univ : Finset (Fin ((cP).numNodes 1))).biUnion badRoot).dens : ℝ) ≤
      ∑ u : Fin ((cP).numNodes 1), ((badRoot u).dens : ℝ) :=
    (NNRat.cast_le.mpr dens_biUnion_le).trans_eq (map_sum (NNRat.castHom ℝ) _ _)
  have hu_le : ∀ u : Fin ((cP).numNodes 1),
      ((badRoot u).dens : ℝ) ≤ 2 * (T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0 := fun u => by
    have hun : ((badRoot u).dens : ℝ) ≤
        (dens {θ : BridgeSeed (cP) | ¬ PrefixBalanced (cP) θ (Ao u)} : ℝ) +
        (dens {θ : BridgeSeed (cP) | ¬ PrefixBalanced (cP) θ (An u)} : ℝ) := by
      exact_mod_cast dens_union_le _ _
    have h1 := dens_not_prefixBalanced_le h (Ao u) (ho u)
    have h2 := dens_not_prefixBalanced_le h (An u) (hn u)
    linarith
  calc (dens _ : ℝ)
      ≤ ∑ u : Fin ((cP).numNodes 1), ((badRoot u).dens : ℝ) :=
          (NNRat.cast_le.mpr (dens_le_dens hsub)).trans hbi
    _ ≤ ∑ _u : Fin ((cP).numNodes 1), 2 * (T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0 :=
        Finset.sum_le_sum fun u _ => hu_le u
    _ = ((cP).numNodes 1 : ℝ) * (2 * (T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 1 / 2 := bridgeSeed_union_prod_le h

open scoped Classical in
private theorem card_le_two_mul_card_goodBridgeSeeds
    (Ao An : Fin ((cP).numNodes 1) → Finset ((cP).PrimId 1))
    (ho : ∀ u, #(Ao u) ≤ (cP).nHigh 1) (hn : ∀ u, #(An u) ≤ (cP).nHigh 1) :
    Fintype.card (BridgeSeed (cP)) ≤ 2 * #(goodBridgeSeeds (cP) Ao An) := by
  let G := goodBridgeSeeds (cP) Ao An
  let B := Finset.univ.filter fun θ : BridgeSeed (cP) => ¬ IsGoodBridgeSeed (cP) θ Ao An
  have hun : G ∪ B = Finset.univ := by
    ext θ
    simp only [G, B, goodBridgeSeeds, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  have hdisj : Disjoint G B := by
    rw [Finset.disjoint_left]
    intro θ h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hsum : #G + #B = Fintype.card (BridgeSeed (cP)) := by
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ]
  have hdens := dens_not_isGoodBridgeSeed_le h Ao An ho hn
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast] at hdens
  have hcard_pos : (0 : ℝ) < (Fintype.card (BridgeSeed (cP)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hB_r : 2 * (#B : ℝ) ≤ (Fintype.card (BridgeSeed (cP)) : ℝ) := by
    rw [div_le_div_iff₀ hcard_pos (by norm_num)] at hdens
    linarith
  have hB_nat : 2 * #B ≤ Fintype.card (BridgeSeed (cP)) := by exact_mod_cast hB_r
  dsimp only [G] at hsum
  omega

open scoped Classical in
/-- The set of good bridge seeds is nonempty. -/
theorem goodBridgeSeeds_nonempty
    (Ao An : Fin ((cP).numNodes 1) → Finset ((cP).PrimId 1))
    (ho : ∀ u, #(Ao u) ≤ (cP).nHigh 1) (hn : ∀ u, #(An u) ≤ (cP).nHigh 1) :
    (goodBridgeSeeds (cP) Ao An).Nonempty := by
  have hle := card_le_two_mul_card_goodBridgeSeeds h Ao An ho hn
  have hpos : 0 < Fintype.card (BridgeSeed (cP)) := Fintype.card_pos
  exact Finset.card_pos.mp (by omega)

open scoped Classical in
/-- Uniform `BridgeSeed (cP)` assigns probability at least `1 / 2` to `goodBridgeSeeds`. -/
theorem uniform_goodBridgeSeeds_ge_half
    (Ao An : Fin ((cP).numNodes 1) → Finset ((cP).PrimId 1))
    (ho : ∀ u, #(Ao u) ≤ (cP).nHigh 1) (hn : ∀ u, #(An u) ≤ (cP).nHigh 1) :
    (1 : ℝ≥0∞) / 2 ≤
      (PMF.uniformOfFintype (BridgeSeed cP)).toOuterMeasure (goodBridgeSeeds cP Ao An : Set _) := by
  let G := goodBridgeSeeds (cP) Ao An
  have hcard_pos : 0 < Fintype.card (BridgeSeed (cP)) := Fintype.card_pos
  have hle := card_le_two_mul_card_goodBridgeSeeds h Ao An ho hn
  have hmeas : (PMF.uniformOfFintype (BridgeSeed (cP))).toOuterMeasure (G : Set _) =
      (#G : ℝ≥0∞) * (Fintype.card (BridgeSeed (cP)) : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_apply_fintype]
    calc (∑ θ : BridgeSeed (cP),
            Set.indicator (G : Set (BridgeSeed (cP)))
              (fun x => (PMF.uniformOfFintype (BridgeSeed (cP))) x) θ)
        = ∑ _θ ∈ G, (Fintype.card (BridgeSeed (cP)) : ℝ≥0∞)⁻¹ := by
          rw [← Finset.sum_subset (Finset.subset_univ G)]
          · refine Finset.sum_congr rfl fun θ hθ => ?_
            simp [Set.indicator_of_mem, Finset.mem_coe.mpr hθ, PMF.uniformOfFintype_apply]
          · intro θ _ hθ
            simp [Set.indicator_of_notMem, hθ]
      _ = (#G : ℝ≥0∞) * (Fintype.card (BridgeSeed (cP)) : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hmeas, ← div_eq_mul_inv]
  have hne0 : (Fintype.card (BridgeSeed (cP)) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  have hneT : (Fintype.card (BridgeSeed (cP)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hneT),
    one_div, ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
  calc (Fintype.card (BridgeSeed (cP)) : ℝ≥0∞) ≤ ((2 * #G : ℕ) : ℝ≥0∞) := by exact_mod_cast hle
    _ = 2 * (#G : ℝ≥0∞) := by
        push_cast
        ring

end BridgeSets

section ReducedLvl1

private theorem lvl1_reduced_mean_bounds (m : ℕ)
    (hm_lo : (cP).nLow 1 - 2 * (cP).delta 1 ≤ m) (hm_hi : m ≤ (cP).nHigh 1) :
    let B := branchFactor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1
    let x := nFloor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 2
    let d_next := delta n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 2
    (x : ℝ) - 3 * (d_next : ℝ) / 10 - 1 ≤ (m : ℝ) / (B : ℝ) ∧
      (m : ℝ) / (B : ℝ) ≤ (x : ℝ) + (d_next : ℝ) / 10 + 2 ∧
      (m : ℝ) / (B : ℝ) ≤ 2 * (x : ℝ) := by
  intro B x d_next
  let r := redundancyRatio n R
  let k := treeDepth U r
  have h1lt : 1 < k := lt_of_lt_of_le Nat.one_lt_two (two_le_treeDepth U r)
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have hstep := two_pow_eighteen_mul_targetSize_succ_le h.redundancyRatio_bounds.1
    h.four_mul_redundancyRatio_le_log_univ h.two_pow_eighteen_mul_log_univ_pow_le h1lt
  have hS17 := cumBranchBits_add_seventeen_le (hT_pos 1 h1lt.le) (hT_pos 2 h1lt)
    (hT_le 1 h1lt.le) hstep
  have hB_pos : (0 : ℝ) < (B : ℝ) := by
    dsimp only [B, branchFactor]
    positivity
  have hx_ge : 256 ^ 9 ≤ x := canonical_nFloor_ge_pow_256 h h1lt
  have hx_eq : x = nFloor n U r k 1 / B := nFloor_succ_eq_div ((Nat.le_add_right _ 17).trans hS17)
  have hy_bounds : B * x ≤ nFloor n U r k 1 ∧ nFloor n U r k 1 < B * x + B := by
    refine ⟨hx_eq ▸ Nat.mul_div_le _ B, ?_⟩
    have hdiv := Nat.div_add_mod (nFloor n U r k 1) B
    have hmod : nFloor n U r k 1 % B < B := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [← hx_eq] at hdiv
    omega
  have h10 : 10 * delta n U r k 1 ≤ B * d_next :=
    ten_mul_delta_le_branchFactor_mul_delta_succ hS17 (le_trans (by decide : 8 ≤ 256 ^ 9) hx_ge)
  dsimp only [r, k] at hy_bounds h10
  have hnl1 : (cP).nLow 1 = nFloor n U r k 1 - delta n U r k 1 := by
    dsimp only [TreeSchedule.nLow]
    rw [ite_eq_right (by decide : 1 ≠ 0), canonicalSchedule_nFloor_eq h 1,
      canonicalSchedule_delta_eq h 1]
  have hnh1 : (cP).nHigh 1 = nFloor n U r k 1 + delta n U r k 1 := by
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_right (by decide : 1 ≠ 0), canonicalSchedule_nFloor_eq h 1,
      canonicalSchedule_delta_eq h 1]
  rw [hnl1, canonicalSchedule_delta_eq h 1] at hm_lo
  rw [hnh1] at hm_hi
  dsimp only [r, k] at hy_bounds h10 hm_lo hm_hi
  have h10_1 : 10 * delta n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1 ≤
      B * d_next := h10
  have hB1 : B * x ≤ nFloor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1 :=
    hy_bounds.1
  have hB2 : nFloor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1 < B * x + B :=
    hy_bounds.2
  have hμ_hi : (m : ℝ) / (B : ℝ) ≤ (x : ℝ) + (d_next : ℝ) / 10 + 2 := by
    rw [div_le_iff₀ hB_pos]
    have h1r : (10 : ℝ) * (m : ℝ) ≤
        (10 : ℝ) * ((B : ℝ) * (x : ℝ) + (B : ℝ)) + (B : ℝ) * (d_next : ℝ) := by
      exact_mod_cast (by omega : 10 * m ≤ 10 * (B * x + B) + B * d_next)
    linarith
  have hμ_lo : (x : ℝ) - 3 * (d_next : ℝ) / 10 - 1 ≤ (m : ℝ) / (B : ℝ) := by
    rw [le_div_iff₀ hB_pos]
    have h1r : (10 : ℝ) * ((B : ℝ) * (x : ℝ)) ≤
        (10 : ℝ) * (m : ℝ) + 3 * ((B : ℝ) * (d_next : ℝ)) := by
      exact_mod_cast (by omega : 10 * (B * x) ≤ 10 * m + 3 * (B * d_next))
    linarith
  have hd_r : (2 : ℝ) * (d_next : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast two_mul_delta_le_nFloor_of_eight_le (le_trans (by decide) hx_ge)
  have hx_r : (100 : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast (le_trans (by decide : 100 ≤ 256 ^ 9) hx_ge)
  exact ⟨hμ_lo, hμ_hi, by linarith⟩

private theorem window_contained_lvl1_reduced (m b_load : ℕ)
    (hm_lo : (cP).nLow 1 - 2 * (cP).delta 1 ≤ m) (hm_hi : m ≤ (cP).nHigh 1)
    (hb_lo : (m : ℝ) / (2 ^ (cP).branchBits 1 : ℝ) -
        ((1 : ℝ) / 5) * ((m : ℝ) / (2 ^ (cP).branchBits 1 : ℝ)) ^ ((2 : ℝ) / 3) ≤ (b_load : ℝ))
    (hb_hi : (b_load : ℝ) ≤ (m : ℝ) / (2 ^ (cP).branchBits 1 : ℝ) +
        ((1 : ℝ) / 5) * ((m : ℝ) / (2 ^ (cP).branchBits 1 : ℝ)) ^ ((2 : ℝ) / 3)) :
    (cP).nLow 2 ≤ b_load ∧ b_load ≤ (cP).nHigh 2 := by
  set r := redundancyRatio n R
  set k := treeDepth U r
  have h1lt : 1 < k := lt_of_lt_of_le Nat.one_lt_two (two_le_treeDepth U r)
  set B := branchFactor n U r k 1
  set x := nFloor n U r k 2
  set d_next := delta n U r k 2
  have hB_cast : ((2 : ℝ) ^ (cP).branchBits 1) = (B : ℝ) := by
    rw [canonicalSchedule_branchBits h]
    exact (Nat.cast_pow 2 _).symm
  rw [hB_cast] at hb_lo hb_hi
  obtain ⟨hμ_lo, hμ_hi, hμ_le_2x⟩ := lvl1_reduced_mean_bounds h m hm_lo hm_hi
  have hx_ge : 256 ^ 9 ≤ x := canonical_nFloor_ge_pow_256 h h1lt
  have hd_next_ge : 256 ^ 6 ≤ d_next := by
    dsimp only [d_next, delta]
    rw [Nat.le_nthRoot_iff (by decide)]
    calc (256 ^ 6) ^ 3 = (256 ^ 9) ^ 2 := by decide
      _ ≤ x ^ 2 := Nat.pow_le_pow_left hx_ge 2
  have hm_pos : 1 ≤ m := by
    have hlow : (cP).nLow 1 = (cP).nFloor 1 - (cP).delta 1 := by
      dsimp only [TreeSchedule.nLow]
      rw [ite_eq_right (by decide : 1 ≠ 0)]
    have hy1 : 1 ≤ (cP).nFloor 1 :=
      (cP).nFloor_pos 1 (Nat.one_le_of_lt (cP).two_le_depth)
    have h6d := (canonical_delta_one_and_nFloor_one h).2.1
    omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := by
    dsimp only [B, branchFactor]
    positivity
  have hμ_pos : 0 < (m : ℝ) / (B : ℝ) := by positivity
  have hx2_lt : (x : ℝ) ^ 2 ≤ ((d_next : ℝ) + 1) ^ 3 := by
    exact_mod_cast (Nat.lt_pow_nthRoot_add_one (by decide) (x ^ 2)).le
  have hdev_le : ((1 : ℝ) / 5) * ((m : ℝ) / (B : ℝ)) ^ ((2 : ℝ) / 3) ≤
      ((2 : ℝ) / 5) * ((d_next : ℝ) + 1) := by
    have hrpow := rpow_two_thirds_le_two_mul_succ hμ_pos hμ_le_2x hx2_lt
    linarith
  have hd_big : (100 : ℝ) ≤ (d_next : ℝ) := by
    exact_mod_cast (le_trans (by decide : 100 ≤ 256 ^ 6) hd_next_ge)
  have hd_le_x : d_next ≤ x := by
    have := two_mul_delta_le_nFloor_of_eight_le (le_trans (by decide) hx_ge)
    omega
  have hnl2 : (cP).nLow 2 = x - d_next := by
    dsimp only [TreeSchedule.nLow]
    rw [ite_eq_right (by decide : 2 ≠ 0), canonicalSchedule_nFloor_eq h 2,
      canonicalSchedule_delta_eq h 2]
  have hnh2 : (cP).nHigh 2 = x + d_next := by
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_right (by decide : 2 ≠ 0), canonicalSchedule_nFloor_eq h 2,
      canonicalSchedule_delta_eq h 2]
  rw [hnl2, hnh2]
  have hlo_r : ((x - d_next : ℕ) : ℝ) ≤ (b_load : ℝ) := by
    rw [Nat.cast_sub hd_le_x]
    linarith
  have hhi_r : (b_load : ℝ) ≤ ((x + d_next : ℕ) : ℝ) := by
    push_cast
    linarith
  exact ⟨by exact_mod_cast hlo_r, by exact_mod_cast hhi_r⟩

private theorem lvl1_reduced_conc_hi :
    2 ^ (cP).branchBits 1 * (150 * FeistelPerm.childRouterHalfInd ((cP).nHigh 1)) ^ 3 ≤
      (cP).nFloor 1 / 2 := by
  set r := redundancyRatio n R
  set k := treeDepth U r
  set s_next := levelScale U r k 2
  have h1lt : 1 < k := lt_of_lt_of_le Nat.one_lt_two (two_le_treeDepth U r)
  have hs_ge : 256 ≤ s_next :=
    le_trans h.redundancyRatio_bounds.1
      (r_le_levelScale (by decide : 1 ≤ 2) h.four_mul_redundancyRatio_le_log_univ)
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have hid_le : idBits n U r k 1 ≤ 148 * s_next := by
    have := idBits_pred_le_mul_levelScale h.redundancyRatio_bounds.1 (by decide : 2 ≤ 2) h1lt
      (hT_pos 1 h1lt.le) (hT_le 1 h1lt.le)
    simpa only [Nat.add_sub_cancel] using this
  have h1lt_d : 1 < (cP).depth := by
    rw [canonicalSchedule_depth]
    exact h1lt
  have hy1 : 1 ≤ nFloor n U r k 1 := by
    rw [← canonicalSchedule_nFloor_eq h 1]
    exact (cP).nFloor_pos 1 h1lt_d.le
  have hd1_le : 2 * delta n U r k 1 ≤ nFloor n U r k 1 :=
    two_mul_delta_le_nFloor_of_eight_le
      (le_trans (by decide : 8 ≤ 256 ^ 9) (canonical_nFloor_ge_pow_256 h h1lt.le))
  have hnh_le_2y : max ((cP).nHigh 1) 2 ≤ 2 * max (nFloor n U r k 1) 1 := by
    have hnh_eq : (cP).nHigh 1 = nFloor n U r k 1 + delta n U r k 1 := by
      dsimp only [TreeSchedule.nHigh]
      rw [ite_eq_right (by decide : 1 ≠ 0), canonicalSchedule_nFloor_eq h 1,
        canonicalSchedule_delta_eq h 1]
    rw [hnh_eq, max_eq_left hy1]
    omega
  have hcl_le : 4 * Nat.clog 2 (max ((cP).nHigh 1) 2) ≤ idBits n U r k 1 := by
    have := Nat.clog_mono_right 2 hnh_le_2y
    dsimp only [idBits]
    omega
  set m_hi := FeistelPerm.childRouterHalfInd ((cP).nHigh 1)
  have hm_le : m_hi ≤ 112 * s_next := by
    dsimp only [m_hi]
    rw [FeistelPerm.childRouterHalfInd_eq]
    omega
  have hcube_s : 2 * (150 * m_hi) ^ 3 ≤ s_next ^ 9 := by
    have h150 : 150 * m_hi ≤ 16800 * s_next := by omega
    have hcoeff : 2 * 16800 ^ 3 ≤ 256 ^ 6 := by decide
    have hs6 : 256 ^ 6 ≤ s_next ^ 6 := Nat.pow_le_pow_left hs_ge 6
    calc 2 * (150 * m_hi) ^ 3 ≤ 2 * (16800 * s_next) ^ 3 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h150 3)
      _ = (2 * 16800 ^ 3) * s_next ^ 3 := by ring
      _ ≤ s_next ^ 6 * s_next ^ 3 := Nat.mul_le_mul_right _ (hcoeff.trans hs6)
      _ = s_next ^ 9 := (Nat.pow_add s_next 6 3).symm
  obtain ⟨hlo_next, _⟩ := targetSize_le_nFloor_and_lt (hT_pos 2 h1lt) (hT_le 2 h1lt)
  rw [targetSize_eq_levelScale_pow (by decide : 1 ≤ 2)] at hlo_next
  have h2mul : 2 * (2 ^ (cP).branchBits 1 * (150 * m_hi) ^ 3) ≤ (cP).nFloor 1 := by
    calc 2 * (2 ^ (cP).branchBits 1 * (150 * m_hi) ^ 3)
        = 2 ^ (cP).branchBits 1 * (2 * (150 * m_hi) ^ 3) := by ring
      _ ≤ 2 ^ (cP).branchBits 1 * s_next ^ 9 := Nat.mul_le_mul_left _ hcube_s
      _ ≤ 2 ^ (cP).branchBits 1 * nFloor n U r k 2 := Nat.mul_le_mul_left _ hlo_next
      _ ≤ (cP).nFloor 1 := by
          have hstep := (cP).nFloor_step_le 1 h1lt_d
          rw [canonicalSchedule_nFloor_eq h 2] at hstep
          exact hstep
  omega

private theorem lvl1_doubleTab_code_le (cardS : ℕ)
    (hle_nlow : cardS ≤ (cP).nLow 1) (hdt : (cP).usesDoubleTabRouter 1) :
    let c := FeistelPerm.childRouterChars (cP).epsInv
    let q := FeistelPerm.childRouterRep (cP).epsInv (cP).alphaInv
    let b := FeistelPerm.childRouterCharBits c ((cP).routerRightUniv 1)
    4 * cardS * doubleTabCodeBound c (2 * q * c) q (2 * FeistelPerm.childRouterHalfInd cardS) ≤
      2 ^ ((q - 1) * b) := by
  intro c q b
  have hcr := canonicalSchedule_concentrationReady h
  have h1lt : 1 < (cP).depth := lt_of_lt_of_le Nat.one_lt_two (cP).two_le_depth
  have hcard_dom : (cP).nLow 1 ≤
      Fintype.card (Fin (2 ^ (cP).branchBits 1) × Fin ((cP).routerRightUniv 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    dsimp only [TreeSchedule.routerRightUniv]
    rw [ite_eq_right (by decide : 1 ≠ 0), ← Nat.pow_add,
      Nat.add_sub_of_le (((cP).idBits_step_le 1 le_rfl h1lt).trans' (Nat.le_add_right _ _))]
    exact (Nat.sub_le _ _).trans
      ((Nat.le_add_right _ _).trans ((cP).nHigh_le_two_pow_idBits 1 le_rfl h1lt.le))
  obtain ⟨S_ref, _, hS_ref_card⟩ := Finset.exists_subset_card_eq hcard_dom
  have hthresh_ref : FeistelPerm.childRouterThreshold (cP).epsInv (cP).alphaInv ≤ #S_ref :=
    hS_ref_card.symm ▸
      (hdt : FeistelPerm.childRouterThreshold (cP).epsInv (cP).alphaInv ≤ (cP).nLow 1)
  have hcode_ref :=
    FeistelPerm.childRouter_code_le_of_threshold (hcr.gap_bound 1 h1lt) S_ref hthresh_ref
  have hm_le_ref :
      FeistelPerm.childRouterHalfInd cardS ≤ FeistelPerm.childRouterHalfInd #S_ref := by
    rw [hS_ref_card, FeistelPerm.childRouterHalfInd_eq, FeistelPerm.childRouterHalfInd_eq]
    have hc := Nat.clog_mono_right 2 (max_le_max_right 2 hle_nlow)
    omega
  have hcb_mono : doubleTabCodeBound c (2 * q * c) q (2 * FeistelPerm.childRouterHalfInd cardS) ≤
      doubleTabCodeBound c (2 * q * c) q (2 * FeistelPerm.childRouterHalfInd #S_ref) := by
    dsimp only [doubleTabCodeBound]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left c (Nat.mul_le_mul_left 2 hm_le_ref)) _)) q)
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (hS_ref_card ▸ hle_nlow)) hcb_mono).trans hcode_ref

open scoped Classical in
private theorem dens_routerRound_lvl1_doubleTab_le
    (S : Finset (Fin (2 ^ (cP).branchBits 1) × Fin ((cP).routerRightUniv 1)))
    (hlo : (cP).nLow 1 - 2 * (cP).delta 1 ≤ #S) (hhi : #S ≤ (cP).nHigh 1)
    (hle_nlow : #S ≤ (cP).nLow 1) (h2S : (cP).nFloor 1 ≤ 2 * #S)
    (hconc_hi :
      2 ^ (cP).branchBits 1 * (150 * FeistelPerm.childRouterHalfInd ((cP).nHigh 1)) ^ 3 ≤ #S)
    (hdt : (cP).usesDoubleTabRouter 1) :
    (dens {θ : (cP).RouterSeed 1 | ¬ ∀ b : Fin (2 ^ (cP).branchBits 1),
      (cP).nLow 2 ≤ FeistelPerm.bucketLoad ((cP).routerRound 1 θ) S b ∧
        FeistelPerm.bucketLoad ((cP).routerRound 1 θ) S b ≤ (cP).nHigh 2} : ℝ) ≤
      1 / ((cP).nFloor 1 : ℝ) ^ 2 := by
  have h1lt : 1 < (cP).depth := lt_of_lt_of_le Nat.one_lt_two (cP).two_le_depth
  have hnF_pos : (0 : ℝ) < ((cP).nFloor 1 : ℝ) := Nat.cast_pos.mpr ((cP).nFloor_pos 1 h1lt.le)
  have h4S : ((cP).nFloor 1 : ℝ) ^ 2 ≤ 4 * (#S : ℝ) ^ 2 := by
    exact_mod_cast (by nlinarith : ((cP).nFloor 1) ^ 2 ≤ 4 * #S ^ 2)
  rw [← Fintype.dens_filter_comp_equiv ((cP).routerSeedDoubleTabEquiv hdt)]
  set c := FeistelPerm.childRouterChars (cP).epsInv
  set q := FeistelPerm.childRouterRep (cP).epsInv (cP).alphaInv
  set b := FeistelPerm.childRouterCharBits c ((cP).routerRightUniv 1)
  have hc1 : 1 ≤ c := by
    dsimp only [c]
    rw [FeistelPerm.childRouterChars_eq]
    have := le_max_right (cP).epsInv 1
    omega
  have hq1 : 1 ≤ q := by
    dsimp only [q]
    rw [FeistelPerm.childRouterRep_eq]
    omega
  have hT_cb : (cP).routerRightUniv 1 ≤ 2 ^ (c * b) :=
    FeistelPerm.le_two_pow_mul_childRouterCharBits (by omega)
  have hm_mono :
      FeistelPerm.childRouterHalfInd #S ≤ FeistelPerm.childRouterHalfInd ((cP).nHigh 1) := by
    rw [FeistelPerm.childRouterHalfInd_eq, FeistelPerm.childRouterHalfInd_eq]
    have hc := Nat.clog_mono_right 2 (max_le_max_right 2 hhi)
    omega
  have hconc_S : 2 ^ (cP).branchBits 1 * (150 * FeistelPerm.childRouterHalfInd #S) ^ 3 ≤ #S :=
    (Nat.mul_le_mul_left (2 ^ (cP).branchBits 1) (Nat.pow_le_pow_left (by omega) 3)).trans hconc_hi
  have hbase := FeistelPerm.dens_childRouter_bucketLoad_outside_le hc1 hq1 hT_cb S
    (lvl1_doubleTab_code_le h #S hle_nlow hdt) hconc_S
  have hsub : (Finset.univ.filter fun seed : (cP).LargeRouterSeed 1 =>
      ¬ ∀ bucket : Fin (2 ^ (cP).branchBits 1),
        (cP).nLow 2 ≤ FeistelPerm.bucketLoad
          ((cP).routerRound 1 (((cP).routerSeedDoubleTabEquiv hdt) seed)) S bucket ∧
          FeistelPerm.bucketLoad
            ((cP).routerRound 1
              (((cP).routerSeedDoubleTabEquiv hdt) seed)) S bucket ≤ (cP).nHigh 2) ⊆
      Finset.univ.filter fun seed : (cP).LargeRouterSeed 1 =>
        ¬ ∀ bucket : Fin (2 ^ (cP).branchBits 1),
          (#S : ℝ) / (2 ^ (cP).branchBits 1 : ℝ) -
              ((1 : ℝ) / 5) * ((#S : ℝ) / (2 ^ (cP).branchBits 1 : ℝ)) ^ ((2 : ℝ) / 3) ≤
            (FeistelPerm.bucketLoad
              (FeistelPerm.childRouterRound c q b ((cP).branchBits 1) ((cP).routerRightUniv 1) seed)
              S bucket : ℝ) ∧
            (FeistelPerm.bucketLoad
              (FeistelPerm.childRouterRound c q b ((cP).branchBits 1) ((cP).routerRightUniv 1) seed)
              S bucket : ℝ) ≤ (#S : ℝ) / (2 ^ (cP).branchBits 1 : ℝ) +
              ((1 : ℝ) / 5) * ((#S : ℝ) / (2 ^ (cP).branchBits 1 : ℝ)) ^ ((2 : ℝ) / 3) := by
    intro seed hseed
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      TreeSchedule.routerSeedDoubleTabEquiv_apply, TreeSchedule.routerRound_doubleTab] at hseed ⊢
    exact fun hgood => hseed fun bucket =>
      window_contained_lvl1_reduced h #S _ hlo hhi (hgood bucket).1 (hgood bucket).2
  exact ((NNRat.cast_le.mpr (dens_le_dens hsub)).trans hbase).trans
    (one_div_le_one_div_of_le (sq_pos_of_pos hnF_pos) h4S)

private theorem lvl1_trinomial_bound_le (cardS : ℕ)
    (hconc_hi :
      2 ^ (cP).branchBits 1 * (150 * FeistelPerm.childRouterHalfInd ((cP).nHigh 1)) ^ 3 ≤ cardS) :
    let m_hi := FeistelPerm.childRouterHalfInd ((cP).nHigh 1)
    let μ : ℝ := (cardS : ℝ) / (2 ^ (cP).branchBits 1 : ℝ)
    let a : ℝ := ((1 : ℝ) / 5) * μ ^ ((2 : ℝ) / 3)
    1 ≤ m_hi ∧ 2 * (m_hi : ℝ) ≤ 3 * μ ∧ 0 < a ∧ 3 * (m_hi : ℝ) * μ / a ^ 2 ≤ (1 : ℝ) / 2 := by
  intro m_hi μ a
  have hm_eq : m_hi = 3 * Nat.clog 2 (max ((cP).nHigh 1) 2) + 4 :=
    FeistelPerm.childRouterHalfInd_eq ((cP).nHigh 1)
  have hm1 : 1 ≤ m_hi := by omega
  have hS_pos : 1 ≤ cardS :=
    (Nat.mul_pos (Nat.two_pow_pos _) (by positivity : 0 < (150 * m_hi) ^ 3)).trans_le hconc_hi
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    positivity
  let u : ℝ := μ ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hμ_pos _
  have hu3 : u ^ 3 = μ := by
    calc u ^ 3 = (μ ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := (Real.rpow_natCast u 3).symm
      _ = μ ^ ((1 : ℝ) / 3 * 3) := (Real.rpow_mul hμ_pos.le _ _).symm
      _ = μ := by norm_num
  have hu2 : μ ^ ((2 : ℝ) / 3) = u ^ 2 := by
    calc μ ^ ((2 : ℝ) / 3) = μ ^ (((1 : ℝ) / 3) * 2) := by ring_nf
      _ = u ^ (2 : ℝ) := Real.rpow_mul hμ_pos.le _ _
      _ = u ^ 2 := Real.rpow_natCast u 2
  have h150 : 150 * (m_hi : ℝ) ≤ u := by
    refine (pow_le_pow_iff_left₀ (by positivity) hu_pos.le (by decide : 3 ≠ 0)).mp ?_
    rw [hu3]
    dsimp only [μ]
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hconc_hi
  have ha_pos : 0 < a := by
    dsimp only [a]
    positivity
  have hu150 : (150 : ℝ) ≤ u := by
    have hm1_r : (1 : ℝ) ≤ (m_hi : ℝ) := by exact_mod_cast hm1
    linarith
  have hmμ : 2 * (m_hi : ℝ) ≤ 3 * μ := by
    calc 2 * (m_hi : ℝ) ≤ 2 * u := by linarith
      _ ≤ 3 * u ^ 3 := by nlinarith [sq_nonneg u]
      _ = 3 * μ := by rw [hu3]
  have hrat : 3 * (m_hi : ℝ) * μ / a ^ 2 ≤ (1 : ℝ) / 2 := by
    have hmul : 6 * (m_hi : ℝ) * μ ≤ a ^ 2 := by
      calc 6 * (m_hi : ℝ) * μ ≤ ((1 : ℝ) / 25) * u ^ 4 := by
            rw [← hu3]
            nlinarith
        _ = a ^ 2 := by
            dsimp only [a]
            rw [hu2]
            ring
    exact (div_le_iff₀ (pow_pos ha_pos 2)).mpr (by linarith)
  exact ⟨hm1, hmμ, ha_pos, hrat⟩

private theorem lvl1_trinomial_pow_le (cardS : ℕ) (hhi : cardS ≤ (cP).nHigh 1)
    (hconc_hi :
      2 ^ (cP).branchBits 1 * (150 * FeistelPerm.childRouterHalfInd ((cP).nHigh 1)) ^ 3 ≤ cardS) :
    let m_hi := FeistelPerm.childRouterHalfInd ((cP).nHigh 1)
    (2 ^ ((cP).branchBits 1 + 1) : ℝ) * ((1 : ℝ) / 2) ^ m_hi ≤ 1 / ((cP).nFloor 1 : ℝ) ^ 2 := by
  intro m_hi
  have h1lt : 1 < (cP).depth := lt_of_lt_of_le Nat.one_lt_two (cP).two_le_depth
  have hnF_pos : (0 : ℝ) < ((cP).nFloor 1 : ℝ) := Nat.cast_pos.mpr ((cP).nFloor_pos 1 h1lt.le)
  let L_hi := Nat.clog 2 (max ((cP).nHigh 1) 2)
  have hm_eq : m_hi = 3 * L_hi + 4 := FeistelPerm.childRouterHalfInd_eq ((cP).nHigh 1)
  have hm1_hi : 1 ≤ m_hi := by omega
  have h2s_le : 2 ^ (cP).branchBits 1 ≤ 2 ^ L_hi := by
    calc 2 ^ (cP).branchBits 1 ≤ 2 ^ (cP).branchBits 1 * (150 * m_hi) ^ 3 :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ cardS := hconc_hi
      _ ≤ max ((cP).nHigh 1) 2 := hhi.trans (le_max_left _ 2)
      _ ≤ 2 ^ L_hi := Nat.le_pow_clog Nat.one_lt_two _
  have hnF_le : (cP).nFloor 1 ≤ 2 ^ L_hi := by
    have hnF_hi : (cP).nFloor 1 ≤ (cP).nHigh 1 := by
      dsimp only [TreeSchedule.nHigh]
      rw [ite_eq_right (by decide : 1 ≠ 0)]
      omega
    exact (hnF_hi.trans (le_max_left _ 2)).trans (Nat.le_pow_clog Nat.one_lt_two _)
  have hpow_nat : 2 ^ ((cP).branchBits 1 + 1) * ((cP).nFloor 1) ^ 2 ≤ 2 ^ m_hi := by
    calc 2 ^ ((cP).branchBits 1 + 1) * ((cP).nFloor 1) ^ 2
        = 2 * 2 ^ (cP).branchBits 1 * ((cP).nFloor 1) ^ 2 := by rw [Nat.pow_succ']
      _ ≤ 2 * 2 ^ L_hi * (2 ^ L_hi) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2s_le) (Nat.pow_le_pow_left hnF_le 2)
      _ = 2 ^ (3 * L_hi + 1) := by
          rw [← Nat.pow_mul, ← Nat.pow_succ', ← Nat.pow_add]
          congr 1
          omega
      _ ≤ 2 ^ m_hi := Nat.pow_le_pow_right Nat.two_pos (by omega)
  rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hnF_pos), one_mul]
  exact_mod_cast hpow_nat

open scoped Classical in
private theorem dens_routerRound_lvl1_trinomial_le
    (S : Finset (Fin (2 ^ (cP).branchBits 1) × Fin ((cP).routerRightUniv 1)))
    (hlo : (cP).nLow 1 - 2 * (cP).delta 1 ≤ #S) (hhi : #S ≤ (cP).nHigh 1)
    (hconc_hi :
      2 ^ (cP).branchBits 1 * (150 * FeistelPerm.childRouterHalfInd ((cP).nHigh 1)) ^ 3 ≤ #S)
    (hdt : ¬ (cP).usesDoubleTabRouter 1) :
    (dens {θ : (cP).RouterSeed 1 | ¬ ∀ b : Fin (2 ^ (cP).branchBits 1),
      (cP).nLow 2 ≤ FeistelPerm.bucketLoad ((cP).routerRound 1 θ) S b ∧
        FeistelPerm.bucketLoad ((cP).routerRound 1 θ) S b ≤ (cP).nHigh 2} : ℝ) ≤
      1 / ((cP).nFloor 1 : ℝ) ^ 2 := by
  let s := (cP).branchBits 1
  let T := (cP).routerRightUniv 1
  let μ : ℝ := (#S : ℝ) / (2 ^ s : ℝ)
  let a : ℝ := ((1 : ℝ) / 5) * μ ^ ((2 : ℝ) / 3)
  let m_hi := FeistelPerm.childRouterHalfInd ((cP).nHigh 1)
  obtain ⟨hm1, hmμ, ha_pos, hrat⟩ := lvl1_trinomial_bound_le h #S hconc_hi
  have hpow_real := lvl1_trinomial_pow_le h #S hhi hconc_hi
  rw [← Fintype.dens_filter_comp_equiv ((cP).routerSeedTrinomialEquiv hdt)]
  have hkw : IsKWiseIndependentHash (2 * m_hi)
      (trinomialPolyHash (trinomialStep T s) (2 * m_hi) T s) :=
    isKWiseIndependentHash_trinomialPolyHash (le_two_pow_trinomialDeg T s) (le_trinomialDeg T s)
  have hsub : (Finset.univ.filter fun seed : (cP).SmallRouterSeed 1 =>
      ¬ ∀ bucket : Fin (2 ^ s),
        (cP).nLow 2 ≤ FeistelPerm.bucketLoad
          ((cP).routerRound 1 (((cP).routerSeedTrinomialEquiv hdt) seed)) S bucket ∧
          FeistelPerm.bucketLoad
            ((cP).routerRound 1
              (((cP).routerSeedTrinomialEquiv hdt) seed)) S bucket ≤ (cP).nHigh 2) ⊆
      Finset.univ.filter fun seed : (cP).SmallRouterSeed 1 => ∃ bucket : Fin (2 ^ s),
        a ≤ |(FeistelPerm.bucketLoad
          (trinomialPolyHash (trinomialStep T s) (2 * m_hi) T s seed) S bucket : ℝ) - μ| := by
    intro seed hseed
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      TreeSchedule.routerSeedTrinomialEquiv_apply, TreeSchedule.routerRound_trinomial] at hseed ⊢
    by_contra hno
    simp only [not_exists, not_le] at hno
    exact hseed fun b => by
      have hb := abs_lt.mp (hno b)
      dsimp only [μ, a, s, T, m_hi] at hb
      exact window_contained_lvl1_reduced h #S _ hlo hhi (by linarith [hb.1]) (by linarith [hb.2])
  have htail := FeistelPerm.dens_exists_bucketLoad_sub_ge_le hm1 hkw S hmμ ha_pos
  exact (((NNRat.cast_le.mpr (dens_le_dens hsub)).trans htail).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat m_hi)
      (by positivity))).trans hpow_real

open scoped Classical in
private theorem dens_routerRound_lvl1_reduced_le
    (S : Finset (Fin (2 ^ (cP).branchBits 1) × Fin ((cP).routerRightUniv 1)))
    (hlo : (cP).nLow 1 - 2 * (cP).delta 1 ≤ #S) (hhi : #S ≤ (cP).nHigh 1) :
    (dens {θ : (cP).RouterSeed 1 | ¬ ∀ b : Fin (2 ^ (cP).branchBits 1),
      (cP).nLow 2 ≤ FeistelPerm.bucketLoad ((cP).routerRound 1 θ) S b ∧
        FeistelPerm.bucketLoad ((cP).routerRound 1 θ) S b ≤ (cP).nHigh 2} : ℝ) ≤
      1 / ((cP).nFloor 1 : ℝ) ^ 2 := by
  have hcr := canonicalSchedule_concentrationReady h
  have h1lt : 1 < (cP).depth := lt_of_lt_of_le Nat.one_lt_two (cP).two_le_depth
  by_cases hstd : (cP).nLow 1 ≤ #S
  · exact (cP).dens_routerRound_outside_bounds_le hcr h1lt S hstd hhi
  · have hle_nlow : #S ≤ (cP).nLow 1 := (not_le.mp hstd).le
    have hnl : (cP).nLow 1 = (cP).nFloor 1 - (cP).delta 1 := by
      dsimp only [TreeSchedule.nLow]
      rw [ite_eq_right (by decide : 1 ≠ 0)]
    have h6d := (canonical_delta_one_and_nFloor_one h).2.1
    have h2S : (cP).nFloor 1 ≤ 2 * #S := by
      rw [hnl] at hlo
      omega
    have hconc_hi :
        2 ^ (cP).branchBits 1 * (150 * FeistelPerm.childRouterHalfInd ((cP).nHigh 1)) ^ 3 ≤ #S := by
      have hdiv := lvl1_reduced_conc_hi h
      omega
    by_cases hdt : (cP).usesDoubleTabRouter 1
    · exact dens_routerRound_lvl1_doubleTab_le h S hlo hhi hle_nlow h2S hconc_hi hdt
    · exact dens_routerRound_lvl1_trinomial_le h S hlo hhi hconc_hi hdt

open scoped Classical in
/-- Level-`1` node-seed failure density is at most `3 / (nFloor 1) ^ 2` on
`[nLow 1 - 2*Δ₁, nHigh 1]`. -/
theorem dens_not_isGoodNodeSeed_lvl1_reduced_le (S : Finset ((cP).PrimId 1))
    (hlo : (cP).nLow 1 - 2 * (cP).delta 1 ≤ #S) (hhi : #S ≤ (cP).nHigh 1) :
    (dens {g : (cP).NodeSeed 1 | ¬ (cP).IsGoodNodeSeed 1 g S} : ℝ) ≤
      3 / ((cP).nFloor 1 : ℝ) ^ 2 := by
  have hcr := canonicalSchedule_concentrationReady h
  have h1lt : 1 < (cP).depth := lt_of_lt_of_le Nat.one_lt_two (cP).two_le_depth
  let S0 : Finset (Fin (2 ^ (cP).idBits 1) × Fin ((cP).idCompRightUniv 1)) := S
  have hid_le := FeistelPerm.dens_not_injOn_idCompressorHead_le_two_div_sq S0 hhi
    ((cP).nFloor_pos 1 h1lt.le) (hcr.id_collision_bound 1 le_rfl h1lt.le)
  rw [← Fintype.dens_filter_comp_equiv ((cP).nodeSeedInnerEquiv h1lt)]
  have hsL : (cP).branchBits 1 ≤ (cP).idBits 1 := by
    have := (cP).idBits_step_le 1 le_rfl h1lt
    omega
  have hprod := dens_prod_le_add_of_good
    (good := fun idS : FeistelPerm.IdCompressorSeed ((cP).idBits 1) ((cP).idCompRightUniv 1) =>
      Set.InjOn (FeistelPerm.idCompressorHead ((cP).idBits 1) ((cP).idCompRightUniv 1) idS)
        (S0 : Set (Fin (2 ^ (cP).idBits 1) × Fin ((cP).idCompRightUniv 1))))
    (bad := fun p : FeistelPerm.IdCompressorSeed ((cP).idBits 1) ((cP).idCompRightUniv 1) ×
        (cP).RouterSeed 1 =>
      ¬ (cP).IsGoodNodeSeed 1 (.inner h1lt p.1 p.2) S)
    (δ := 2 / ((cP).nFloor 1 : ℝ) ^ 2) (p := 1 / ((cP).nFloor 1 : ℝ) ^ 2)
    hid_le (by
      have := (cP).nFloor_pos 1 h1lt.le
      positivity)
    (fun idS hinj => by
      let S_id := (S0.image
        (FeistelPerm.idCompressorHead ((cP).idBits 1) ((cP).idCompRightUniv 1) idS)).map
        (FeistelPerm.bitDomainEquiv hsL).toEmbedding
      have hcard_id : #S_id = #S := (Finset.card_map _).trans (Finset.card_image_of_injOn hinj)
      have hsub_r : (Finset.univ.filter fun r : (cP).RouterSeed 1 =>
          ¬ (cP).IsGoodNodeSeed 1 (.inner h1lt idS r) S) ⊆
          Finset.univ.filter fun r : (cP).RouterSeed 1 =>
            ¬ ∀ b : Fin (2 ^ (cP).branchBits 1),
              (cP).nLow 2 ≤ FeistelPerm.bucketLoad ((cP).routerRound 1 r) S_id b ∧
                FeistelPerm.bucketLoad ((cP).routerRound 1 r) S_id b ≤ (cP).nHigh 2 := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          TreeSchedule.IsGoodNodeSeed] at hr ⊢
        exact fun hall => hr ⟨hinj, hall⟩
      exact (NNRat.cast_le.mpr (dens_le_dens hsub_r)).trans
        (dens_routerRound_lvl1_reduced_le h S_id (hcard_id.symm ▸ hlo) (hcard_id.symm ▸ hhi)))
  have hsub_in : (Finset.univ.filter
      fun p : FeistelPerm.IdCompressorSeed ((cP).idBits 1) ((cP).idCompRightUniv 1) ×
          (cP).RouterSeed 1 =>
        ¬ (cP).IsGoodNodeSeed 1 (((cP).nodeSeedInnerEquiv h1lt) p) S) ⊆
      Finset.univ.filter
        fun p : FeistelPerm.IdCompressorSeed ((cP).idBits 1) ((cP).idCompRightUniv 1) ×
          (cP).RouterSeed 1 =>
          ¬ (cP).IsGoodNodeSeed 1 (.inner h1lt p.1 p.2) S := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      TreeSchedule.nodeSeedInnerEquiv_apply] at hp ⊢
    exact hp
  calc (dens _ : ℝ)
      ≤ _ := NNRat.cast_le.mpr (dens_le_dens hsub_in)
    _ ≤ 2 / ((cP).nFloor 1 : ℝ) ^ 2 + 1 / ((cP).nFloor 1 : ℝ) ^ 2 := hprod
    _ = 3 / ((cP).nFloor 1 : ℝ) ^ 2 := by ring

open scoped Classical in
/-- At least half of all `NodeSeed 1` seeds satisfy `IsGoodNodeSeed 1 · S` on the reduced window. -/
theorem card_le_two_mul_card_isGoodNodeSeed_lvl1_reduced (S : Finset ((cP).PrimId 1))
    (hlo : (cP).nLow 1 - 2 * (cP).delta 1 ≤ #S) (hhi : #S ≤ (cP).nHigh 1) :
    Fintype.card ((cP).NodeSeed 1) ≤ 2 * #{g : (cP).NodeSeed 1 | (cP).IsGoodNodeSeed 1 g S} := by
  let G := Finset.univ.filter fun g : (cP).NodeSeed 1 => (cP).IsGoodNodeSeed 1 g S
  let B := Finset.univ.filter fun g : (cP).NodeSeed 1 => ¬ (cP).IsGoodNodeSeed 1 g S
  have hun : G ∪ B = Finset.univ := by
    ext g
    simp only [G, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint G B := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hsum : #G + #B = Fintype.card ((cP).NodeSeed 1) := by
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ]
  have hdens := dens_not_isGoodNodeSeed_lvl1_reduced_le h S hlo hhi
  have hn6 := (canonicalSchedule_concentrationReady h).six_le_nFloor 1
    (Nat.one_le_of_lt (cP).two_le_depth)
  have hsq : (6 : ℝ) ≤ ((cP).nFloor 1 : ℝ) ^ 2 := by
    have : 6 ≤ ((cP).nFloor 1) ^ 2 := by nlinarith
    exact_mod_cast this
  have hhalf : (dens {g : (cP).NodeSeed 1 | ¬ (cP).IsGoodNodeSeed 1 g S} : ℝ) ≤ 1 / 2 :=
    hdens.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith)
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast] at hhalf
  have hcard_pos : (0 : ℝ) < (Fintype.card ((cP).NodeSeed 1) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hB_r : 2 * (#B : ℝ) ≤ (Fintype.card ((cP).NodeSeed 1) : ℝ) := by
    rw [div_le_div_iff₀ hcard_pos (by norm_num)] at hhalf
    linarith
  have hB_nat : 2 * #B ≤ Fintype.card ((cP).NodeSeed 1) := by exact_mod_cast hB_r
  dsimp only [G] at hsum
  omega

end ReducedLvl1

end CanonicalBridge

/-! ## Section 3: Scheme-Independent Waiting-List Tracking (`WaitEntries`) -/

section WaitTracking

/-- Non-dependent waiting-list snapshot mapping `(ℓ, u)` to raw `(id_cur, id_prev)` pairs. -/
abbrev WaitEntries : Type := ℕ → ℕ → List (ℕ × ℕ)

/-- Filter out all waiting-list entries with first coordinate `k` at `(L, u)`. -/
@[expose] def removeRawWait (we : WaitEntries) (L u k : ℕ) : WaitEntries := fun ℓ v =>
  if ℓ = L ∧ v = u then (we ℓ v).filter (·.1 != k) else we ℓ v

variable (P : TreeSchedule)

/-- Non-dependent waiting-list snapshot extracted from a pure `TreeState`. -/
@[expose] def waitEntriesOf (st : P.TreeState) : WaitEntries := fun ℓ u =>
  if h : 2 ≤ ℓ ∧ ℓ ≤ P.depth ∧ u < P.numNodes ℓ then
    let ⟨h2, hℓ, hu⟩ := h
    (st.nodeWait ℓ h2 hℓ ⟨u, hu⟩).entries.map fun p => (p.1.val, p.2.val)
  else []

variable (g : P.SeedAssignment) (we : WaitEntries)

/-- Leaf storage domain recovered purely from `(g, S, we)` without `scheme`. -/
@[expose] noncomputable def leafDomOfWaitEntries (S : Finset (Fin P.paddedUniv))
    (u : Fin (P.numNodes P.depth)) : Finset (Fin (2 ^ P.idBits P.depth)) :=
  ((g.activeAt S P.depth le_rfl u).image
    (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl)).filter fun id =>
    !(we P.depth u.val).any (·.1 == id.val)

/-- Storage level of `x` recovered purely from `(g, we)` without `scheme`. -/
@[expose] noncomputable def storeLvlOfWaitEntries (x : Fin P.paddedUniv) : ℕ :=
  1 + ((Finset.Icc 2 P.depth).filter fun m =>
    if hm : 2 ≤ m ∧ m ≤ P.depth then
      !(we m (g.nodeAt m hm.2 x).val).any (·.1 == (g.idAt m (by omega) hm.2 x).val)
    else false).card

/-- Scheme-independent waiting-list transition for `normalInsertFresh`. -/
@[expose] noncomputable def stepWaitNormalInsert (x : Fin P.paddedUniv) : WaitEntries := fun ℓ u =>
  if h : 2 ≤ ℓ ∧ ℓ ≤ P.depth ∧ u < P.numNodes ℓ then
    let ⟨_, hℓ, _⟩ := h
    if u = (g.nodeAt ℓ hℓ x).val then
      ((g.idAt ℓ (by omega) hℓ x).val, (g.idAt (ℓ - 1) (by omega) (by omega) x).val) :: we ℓ u
    else we ℓ u
  else []

/-- Scheme-independent waiting-list transition for `deleteAndGetQuotient` at `(m, u, zId)`. -/
@[expose] def stepWaitDeleteAt : ℕ → ℕ → ℕ → WaitEntries
  | 0, _, _ => we
  | 1, _, _ => we
  | m + 2, u, zId => if hu : u < P.numNodes (m + 2) then
      let up := (P.parentNode (m + 1) ⟨u, hu⟩).val
      match (we (m + 2) u).find? (·.1 == zId) with
      | some (_, zp) => removeRawWait (stepWaitDeleteAt (m + 1) up zp) (m + 2) u zId
      | none => match we (m + 2) u with
        | [] => we
        | (yc, yp) :: _ => removeRawWait (stepWaitDeleteAt (m + 1) up yp) (m + 2) u yc
    else we

variable {P} {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}

private theorem mem_waitDom_iff_any {I_cur I_prev cap : ℕ}
    (wl : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur)) :
    k ∈ wl.dom ↔ (wl.entries.map fun p => (p.1.val, p.2.val)).any (·.1 == k.val) = true := by
  rw [wl.mem_dom_iff, List.any_eq_true]
  simp only [List.mem_map, Prod.exists, beq_iff_eq]
  constructor
  · rintro ⟨a, b, hp, rfl⟩
    exact ⟨a.val, b.val, ⟨a, b, hp, rfl⟩, rfl⟩
  · rintro ⟨_, _, ⟨a, b, hp, hpair⟩, hk⟩
    exact ⟨a, b, hp, Fin.ext ((congrArg Prod.fst hpair).trans hk)⟩

private theorem find?_waitListRaw {I_cur I_prev cap : ℕ}
    (wl : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur)) :
    (wl.entries.map fun p => (p.1.val, p.2.val)).find? (·.1 == k.val) =
      (wl.lookup k).map fun prev => (k.val, prev.val) := by
  rw [wl.lookup_eq_find?]
  induction wl.entries with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases he : hd.1 = k
    · subst he
      simp
    · have h1 : (hd.1.val == k.val) = false :=
        beq_eq_false_iff_ne.mpr fun hv => he (Fin.ext hv)
      have h2 : (hd.1 == k) = false := beq_eq_false_iff_ne.mpr he
      simp [h1, h2, ih]

private theorem waitEntriesOf_removeWaitAtNode (st' : P.TreeState)
    {L : ℕ} (h2L : 2 ≤ L) (hL : L ≤ P.depth) (u : Fin (P.numNodes L))
    (k : Fin (2 ^ P.idBits L)) :
    waitEntriesOf P (st'.removeWaitAtNode L h2L hL u k) =
      removeRawWait (waitEntriesOf P st') L u.val k.val := by
  funext ℓ v
  dsimp only [waitEntriesOf, removeRawWait]
  by_cases hc : 2 ≤ ℓ ∧ ℓ ≤ P.depth ∧ v < P.numNodes ℓ
  · rw [dite_eq_left hc]
    by_cases hlv : ℓ = L ∧ v = u.val
    · rcases hlv with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, dite_eq_left hc]
      rw [st'.nodeWait_removeWaitAtNode_same h2L hL u k, WaitingList.entries_remove,
        List.filter_map]
      rfl
    · rw [ite_eq_right hlv, dite_eq_left hc]
      rw [st'.nodeWait_removeWaitAtNode_other h2L hL u k hc.1 hc.2.1 ⟨v, hc.2.2⟩
        fun he => by
          subst he
          intro hfin
          exact hlv ⟨rfl, congrArg Fin.val hfin⟩]
  · rw [dite_eq_right hc]
    split_ifs <;> rfl

private theorem stepWaitDeleteAt_higher (we' : WaitEntries) :
    ∀ (ℓ u zId j v : ℕ), ℓ < j → stepWaitDeleteAt P we' ℓ u zId j v = we' j v
  | 0, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _ => rfl
  | m + 2, u, zId, j, v, hlt => by
    dsimp only [stepWaitDeleteAt]
    by_cases hu : u < P.numNodes (m + 2)
    · rw [dite_eq_left hu]
      cases hfd : (we' (m + 2) u).find? (·.1 == zId) with
      | some p =>
        dsimp only [removeRawWait]
        rw [ite_eq_right (by omega : ¬(j = m + 2 ∧ v = u))]
        exact stepWaitDeleteAt_higher we' (m + 1) _ _ j v (by omega)
      | none =>
        cases hcur : we' (m + 2) u with
        | nil => rfl
        | cons hd tl =>
          dsimp only [removeRawWait]
          rw [ite_eq_right (by omega : ¬(j = m + 2 ∧ v = u))]
          exact stepWaitDeleteAt_higher we' (m + 1) _ _ j v (by omega)
    · rw [dite_eq_right hu]

private theorem nodeDom_deleteAndGetQuotient_of_lt (st' : P.TreeState)
    {ℓ j : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (zId : Fin (2 ^ P.idBits ℓ)) (h1j : 1 ≤ j) (hj : j ≤ P.depth) (hlt : ℓ < j)
    (v : Fin (P.numNodes j)) :
    (st'.deleteAndGetQuotient scheme ℓ h1 hℓ u zId).1.nodeDom j h1j hj v =
      st'.nodeDom j h1j hj v := by
  have hunt := st'.deleteAndGetQuotient_untouched scheme ℓ h1 hℓ u zId
  have h2j : 2 ≤ j := by omega
  by_cases hjd : j < P.depth
  · rw [TreeSchedule.TreeState.nodeDom_inner _ h1j h2j hjd hj,
      TreeSchedule.TreeState.nodeDom_inner _ h1j h2j hjd hj,
      hunt.2.1 h2j hjd v (fun hle => by omega)]
  · obtain rfl : j = P.depth := by omega
    rw [TreeSchedule.TreeState.nodeDom_depth, TreeSchedule.TreeState.nodeDom_depth, hunt.2.2 hlt]

/-- Overwriting a key preserves `waitEntriesOf`. -/
theorem waitEntriesOf_rawOverwrite (st : P.TreeState) (x : Fin P.paddedUniv)
    (v : Fin P.valBound) :
    waitEntriesOf P (st.rawOverwrite scheme x v) = waitEntriesOf P st := by
  funext ℓ u
  dsimp only [waitEntriesOf]
  split_ifs with hc
  · rw [st.nodeWait_rawOverwrite scheme x v hc.1 hc.2.1 ⟨u, hc.2.2⟩]
  · rfl

section WaitWF

variable {st : P.TreeState} {d : P.PaddedDict} {sl : Fin P.paddedUniv → ℕ}
  (hwf : st.WellFormedPadded scheme d sl)
include hwf

local notation "wSt" => waitEntriesOf P st
local notation "Sd" => P.paddedDom d

/-- Under `WellFormedPadded`, every leaf domain equals `leafDomOfWaitEntries`. -/
theorem leafDom_eq_of_wellFormedPadded (u : Fin (P.numNodes P.depth)) :
    (st.leaves u).dom = leafDomOfWaitEntries P st.seeds wSt Sd u := by
  have h2d : 2 ≤ P.depth := P.two_le_depth
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt h2d
  have hnd : (st.leaves u).dom = st.nodeDom P.depth h1d le_rfl u :=
    (st.nodeDom_depth h1d le_rfl u).symm
  have hwe_u : wSt P.depth u.val =
      (st.nodeWait P.depth h2d le_rfl u).entries.map fun p => (p.1.val, p.2.val) := by
    dsimp only [waitEntriesOf]
    rw [dite_eq_left ⟨h2d, le_rfl, u.isLt⟩]
  have hinj := st.seeds.injOn_idAt_activeAt hwf.goodSeeds h1d le_rfl u
  rw [hnd, hwf.dom_eq P.depth h1d le_rfl u]
  dsimp only [leafDomOfWaitEntries]
  rw [hwe_u]
  ext id
  simp only [Finset.mem_filter, Finset.mem_image, Bool.not_eq_true']
  constructor
  · rintro ⟨x, ⟨hx_a, hx_sl⟩, rfl⟩
    refine ⟨⟨x, hx_a, rfl⟩, ?_⟩
    by_contra hne
    have htr : ((st.nodeWait P.depth h2d le_rfl u).entries.map fun p => (p.1.val, p.2.val)).any
        (·.1 == (st.seeds.idAt P.depth h1d le_rfl x).val) = true := by
      cases hmv : ((st.nodeWait P.depth h2d le_rfl u).entries.map fun p => (p.1.val, p.2.val)).any
          (·.1 == (st.seeds.idAt P.depth h1d le_rfl x).val) with
      | true => rfl
      | false => exact absurd hmv hne
    have hmw := (mem_waitDom_iff_any (st.nodeWait P.depth h2d le_rfl u) _).mpr htr
    rw [hwf.wait_dom_eq P.depth h2d le_rfl u] at hmw
    rcases Finset.mem_image.mp hmw with ⟨y, hy_f, hy_eq⟩
    rcases Finset.mem_filter.mp hy_f with ⟨hy_a, hy_sl⟩
    have hxy := hinj hy_a hx_a hy_eq
    subst hxy
    omega
  · rintro ⟨⟨x, hx_a, rfl⟩, hmf⟩
    have hx_S : x ∈ Sd := (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx_a).1
    have hbd := hwf.storeLvl_bounds x hx_S
    refine ⟨x, ⟨hx_a, ?_⟩, rfl⟩
    by_contra hne
    have hlt : sl x < P.depth := by omega
    have hmw : st.seeds.idAt P.depth h1d le_rfl x ∈ (st.nodeWait P.depth h2d le_rfl u).dom := by
      rw [hwf.wait_dom_eq P.depth h2d le_rfl u]
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx_a, hlt⟩, rfl⟩
    have htr := (mem_waitDom_iff_any (st.nodeWait P.depth h2d le_rfl u) _).mp hmw
    rw [hmf] at htr
    cases htr

private theorem storeLvl_filter_eq_Icc {x : Fin P.paddedUniv} (hx : x ∈ Sd) :
    ((Finset.Icc 2 P.depth).filter fun m =>
      if hm : 2 ≤ m ∧ m ≤ P.depth then
        !(wSt m (st.seeds.nodeAt m hm.2 x).val).any
          (·.1 == (st.seeds.idAt m (by omega) hm.2 x).val)
      else false) = Finset.Icc 2 (sl x) := by
  have hbd := hwf.storeLvl_bounds x hx
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h2m, hmd⟩, hcond⟩
    rw [dite_eq_left ⟨h2m, hmd⟩] at hcond
    have hmf : (wSt m (st.seeds.nodeAt m hmd x).val).any
        (·.1 == (st.seeds.idAt m (by omega) hmd x).val) = false := by
      simpa using hcond
    refine ⟨h2m, ?_⟩
    by_contra hgt
    have hlt : sl x < m := by omega
    have hxa : x ∈ st.seeds.activeAt Sd m hmd (st.seeds.nodeAt m hmd x) :=
      TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hx, rfl⟩
    have hmw : st.seeds.idAt m (by omega) hmd x ∈
        (st.nodeWait m h2m hmd (st.seeds.nodeAt m hmd x)).dom := by
      rw [hwf.wait_dom_eq m h2m hmd _]
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxa, hlt⟩, rfl⟩
    have hwe_m : wSt m (st.seeds.nodeAt m hmd x).val =
        (st.nodeWait m h2m hmd (st.seeds.nodeAt m hmd x)).entries.map
          fun p => (p.1.val, p.2.val) := by
      dsimp only [waitEntriesOf]
      exact dite_eq_left ⟨h2m, hmd, (st.seeds.nodeAt m hmd x).isLt⟩
    have htr := (mem_waitDom_iff_any (st.nodeWait m h2m hmd _) _).mp hmw
    rw [← hwe_m, hmf] at htr
    cases htr
  · rintro ⟨h2m, hmsl⟩
    have hmd : m ≤ P.depth := hmsl.trans hbd.2
    refine ⟨⟨h2m, hmd⟩, ?_⟩
    rw [dite_eq_left ⟨h2m, hmd⟩]
    have hwe_m : wSt m (st.seeds.nodeAt m hmd x).val =
        (st.nodeWait m h2m hmd (st.seeds.nodeAt m hmd x)).entries.map
          fun p => (p.1.val, p.2.val) := by
      dsimp only [waitEntriesOf]
      exact dite_eq_left ⟨h2m, hmd, (st.seeds.nodeAt m hmd x).isLt⟩
    have hnot : st.seeds.idAt m (by omega) hmd x ∉
        (st.nodeWait m h2m hmd (st.seeds.nodeAt m hmd x)).dom := by
      intro hmw
      rw [hwf.wait_dom_eq m h2m hmd _] at hmw
      rcases Finset.mem_image.mp hmw with ⟨y, hy_f, hy_eq⟩
      rcases Finset.mem_filter.mp hy_f with ⟨hy_a, hy_sl⟩
      have hxa : x ∈ st.seeds.activeAt Sd m hmd (st.seeds.nodeAt m hmd x) :=
        TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hx, rfl⟩
      have hinj :=
        st.seeds.injOn_idAt_activeAt hwf.goodSeeds (by omega) hmd (st.seeds.nodeAt m hmd x)
      have hxy := hinj hy_a hxa hy_eq
      subst hxy
      omega
    have hmf : ((st.nodeWait m h2m hmd (st.seeds.nodeAt m hmd x)).entries.map
        fun p => (p.1.val, p.2.val)).any
        (·.1 == (st.seeds.idAt m (by omega) hmd x).val) = false := by
      cases hmv : ((st.nodeWait m h2m hmd (st.seeds.nodeAt m hmd x)).entries.map
          fun p => (p.1.val, p.2.val)).any
          (·.1 == (st.seeds.idAt m (by omega) hmd x).val) with
      | false => rfl
      | true => exact absurd ((mem_waitDom_iff_any _ _).mpr hmv) hnot
    simp [hwe_m, hmf]

/-- Under `WellFormedPadded`, `sl x` equals `storeLvlOfWaitEntries` for every `x ∈ Sd`. -/
theorem storeLvl_eq_of_waitEntries {x : Fin P.paddedUniv} (hx : x ∈ Sd) :
    sl x = storeLvlOfWaitEntries P st.seeds wSt x := by
  have hbd := hwf.storeLvl_bounds x hx
  dsimp only [storeLvlOfWaitEntries]
  rw [storeLvl_filter_eq_Icc hwf hx, Nat.card_Icc]
  omega

/-- Exact `waitEntriesOf` transition for `normalInsertFresh`. -/
theorem waitEntriesOf_normalInsertFresh (x : Fin P.paddedUniv) (v : Fin P.valBound) (hf : x ∉ Sd)
    (hg' : st.seeds.AllGoodSeeds (Insert.insert x Sd)) :
    waitEntriesOf P (st.normalInsertFresh hwf x v hf hg') =
      stepWaitNormalInsert P st.seeds wSt x := by
  funext ℓ u
  dsimp only [waitEntriesOf, stepWaitNormalInsert]
  split_ifs with hc hu
  · have hu_fin : (⟨u, hc.2.2⟩ : Fin (P.numNodes ℓ)) = st.seeds.nodeAt ℓ hc.2.1 x := Fin.ext hu
    rw [hu_fin, st.nodeWait_normalInsertFresh_self_entries hwf x v hf hg' hc.1 hc.2.1]
    rfl
  · have hu_ne : (⟨u, hc.2.2⟩ : Fin (P.numNodes ℓ)) ≠ st.seeds.nodeAt ℓ hc.2.1 x :=
      fun he => hu (congrArg Fin.val he)
    rw [st.nodeWait_normalInsertFresh_of_ne hwf x v hf hg' hc.1 hc.2.1 hu_ne]
  · rfl

private theorem delete_none_pop_facts {m : ℕ} (h1 : 1 ≤ m + 2) (h2 : 2 ≤ m + 2)
    (h1p : 1 ≤ m + 1) (hltp : m + 1 < P.depth) (hℓ : m + 2 ≤ P.depth)
    (u : Fin (P.numNodes (m + 2))) (z : Fin P.paddedUniv)
    (hz : z ∈ st.seeds.activeAt Sd (m + 2) hℓ u) (hsl : sl z ≤ m + 2)
    (hlk : (st.nodeWait (m + 2) h2 hℓ u).lookup (st.seeds.idAt (m + 2) h1 hℓ z) = none)
    (hne : (st.nodeWait (m + 2) h2 hℓ u).dom.Nonempty)
    {hd : Fin (2 ^ P.idBits (m + 2)) × Fin (2 ^ P.idBits (m + 1))}
    {tl : List (Fin (2 ^ P.idBits (m + 2)) × Fin (2 ^ P.idBits (m + 1)))}
    (hent : (st.nodeWait (m + 2) h2 hℓ u).entries = hd :: tl) :
    let wl := st.nodeWait (m + 2) h2 hℓ u
    let zId := st.seeds.idAt (m + 2) h1 hℓ z
    wl.pop hne = (hd, wl.remove hd.1) ∧
    (∃ y ∈ st.seeds.activeAt Sd (m + 1) hltp.le (P.parentNode (m + 1) u),
      sl y ≤ m + 1 ∧ hd.2 = st.seeds.idAt (m + 1) h1p hltp.le y) ∧
    zId ∈ st.nodeDom (m + 2) h1 hℓ u ∧
    hd.1 ∉ (st.nodeDom (m + 2) h1 hℓ u).erase zId := by
  let wl := st.nodeWait (m + 2) h2 hℓ u
  let zId := st.seeds.idAt (m + 2) h1 hℓ z
  have hinj := st.seeds.injOn_idAt_activeAt hwf.goodSeeds h1 hℓ u
  have hent' : wl.entries = hd :: tl := hent
  have hpop_eq : wl.pop hne = (hd, wl.remove hd.1) := by
    rw [wl.pop_eq_head_remove hne]
    simp only [hent', List.head_cons]
  have hhd_eq : (wl.pop hne).1 = hd := congrArg Prod.fst hpop_eq
  have hy_dom : hd.1 ∈ wl.dom := by
    have := wl.pop_fst_mem_dom hne
    dsimp only [WaitingList.popEntry] at this
    rwa [hhd_eq] at this
  have hy_lk : wl.lookup hd.1 = some hd.2 := by
    have := wl.lookup_pop_fst hne
    dsimp only [WaitingList.popEntry] at this
    rwa [hhd_eq] at this
  rw [hwf.wait_dom_eq (m + 2) h2 hℓ u] at hy_dom
  rcases Finset.mem_image.mp hy_dom with ⟨y, hy_f, hy_id⟩
  rcases Finset.mem_filter.mp hy_f with ⟨hy_a, hy_sl⟩
  have hy_lk_exp := hwf.wait_lookup_eq (m + 2) h2 hℓ u y hy_a hy_sl
  change wl.lookup (st.seeds.idAt (m + 2) h1 hℓ y) = _ at hy_lk_exp
  rw [hy_id, hy_lk] at hy_lk_exp
  have hy_prev_id : hd.2 = st.seeds.idAt (m + 1) h1p hltp.le y := Option.some.inj hy_lk_exp
  have hy_prev_a : y ∈ st.seeds.activeAt Sd (m + 1) hltp.le (P.parentNode (m + 1) u) := by
    obtain ⟨hy_S, hyn⟩ := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hy_a
    refine TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hy_S, ?_⟩
    rw [← hyn, st.seeds.parentNode_nodeAt hltp y]
  have hz_eq_lvl : sl z = m + 2 := by
    by_contra hne_l
    have hlt_l : sl z < m + 2 := by omega
    have hmw : zId ∈ wl.dom := by
      rw [hwf.wait_dom_eq (m + 2) h2 hℓ u]
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hlt_l⟩, rfl⟩
    have his := (wl.isSome_lookup_iff zId).mpr hmw
    rw [hlk] at his
    cases his
  have hold0 : zId ∈ st.nodeDom (m + 2) h1 hℓ u := by
    rw [hwf.dom_eq (m + 2) h1 hℓ u]
    exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hz_eq_lvl⟩, rfl⟩
  have hnew0 : hd.1 ∉ (st.nodeDom (m + 2) h1 hℓ u).erase zId := by
    intro hm
    have hm' := Finset.mem_of_mem_erase hm
    rw [hwf.dom_eq (m + 2) h1 hℓ u] at hm'
    rcases Finset.mem_image.mp hm' with ⟨y', hy'_f, hy'_eq⟩
    rcases Finset.mem_filter.mp hy'_f with ⟨hy'_a, hy'_sl⟩
    have hyy' := hinj hy'_a hy_a (hy'_eq.trans hy_id.symm)
    subst hyy'
    omega
  exact ⟨hpop_eq, ⟨y, hy_prev_a, by omega, hy_prev_id⟩, hold0, hnew0⟩

private theorem waitEntriesOf_delete_none_nonempty {m : ℕ} (h1 : 1 ≤ m + 2) (h2 : 2 ≤ m + 2)
    (h1p : 1 ≤ m + 1) (hltp : m + 1 < P.depth) (hℓ : m + 2 ≤ P.depth)
    (u : Fin (P.numNodes (m + 2))) (z : Fin P.paddedUniv)
    (hz : z ∈ st.seeds.activeAt Sd (m + 2) hℓ u) (hsl : sl z ≤ m + 2)
    (hlk : (st.nodeWait (m + 2) h2 hℓ u).lookup (st.seeds.idAt (m + 2) h1 hℓ z) = none)
    (hne : (st.nodeWait (m + 2) h2 hℓ u).dom.Nonempty)
    (ih : ∀ (u' : Fin (P.numNodes (m + 1))) (z' : Fin P.paddedUniv),
      z' ∈ st.seeds.activeAt Sd (m + 1) hltp.le u' → sl z' ≤ m + 1 →
      waitEntriesOf P (st.deleteAndGetQuotient scheme (m + 1) h1p hltp.le u'
        (st.seeds.idAt (m + 1) h1p hltp.le z')).1 =
        stepWaitDeleteAt P wSt (m + 1) u'.val
          (st.seeds.idAt (m + 1) h1p hltp.le z').val) :
    let popRes := (st.nodeWait (m + 2) h2 hℓ u).pop hne
    let res := st.deleteAndGetQuotient scheme (m + 1) h1p hltp.le
      (P.parentNode (m + 1) u) popRes.1.2
    let y_quot := (st.seeds.stepCoordEquiv h1p hltp
      (P.parentNode (m + 1) u, popRes.1.2, res.2.1)).2.2
    waitEntriesOf P (res.1.replaceAtNode scheme (m + 2) h2 hℓ u popRes.2
        (st.seeds.idAt (m + 2) h1 hℓ z) popRes.1.1 (y_quot, res.2.2)) =
      match (st.nodeWait (m + 2) h2 hℓ u).entries.map fun p => (p.1.val, p.2.val) with
      | [] => wSt
      | (yc, yp) :: _ =>
        removeRawWait (stepWaitDeleteAt P wSt (m + 1) (P.parentNode (m + 1) u).val yp)
          (m + 2) u.val yc := by
  let wl := st.nodeWait (m + 2) h2 hℓ u
  let zId := st.seeds.idAt (m + 2) h1 hℓ z
  have hne_e : wl.entries ≠ [] := mt wl.entries_eq_nil_iff_dom_empty.mp hne.ne_empty
  cases hent : wl.entries with
  | nil => exact absurd hent hne_e
  | cons hd tl =>
    obtain ⟨hpop_eq, ⟨y, hy_prev_a, hy_sl, hy_prev_id⟩, hold0, hnew0⟩ :=
      delete_none_pop_facts hwf h1 h2 h1p hltp hℓ u z hz hsl hlk hne hent
    have hih := ih (P.parentNode (m + 1) u) y hy_prev_a hy_sl
    rw [← hy_prev_id] at hih
    have hdom_pres := nodeDom_deleteAndGetQuotient_of_lt (scheme := scheme) st h1p hltp.le
      (P.parentNode (m + 1) u) hd.2 h1 hℓ (Nat.lt_succ_self _) u
    rw [List.map_cons]
    dsimp only
    rw [congrArg Prod.fst hpop_eq, congrArg Prod.snd hpop_eq]
    funext ℓ' v'
    dsimp only [waitEntriesOf, removeRawWait]
    by_cases hc : 2 ≤ ℓ' ∧ ℓ' ≤ P.depth ∧ v' < P.numNodes ℓ'
    · rw [dite_eq_left hc]
      by_cases hlv : ℓ' = m + 2 ∧ v' = u.val
      · rcases hlv with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl⟩,
          TreeSchedule.TreeState.nodeWait_replaceAtNode_same scheme _ h1 h2 hℓ u
            (wl.remove hd.1) zId hd.1 _ (hdom_pres.symm ▸ hold0) (hdom_pres.symm ▸ hnew0),
          WaitingList.entries_remove,
          stepWaitDeleteAt_higher _ (m + 1) _ _ (m + 2) u.val (by omega)]
        dsimp only [waitEntriesOf]
        rw [dite_eq_left ⟨h2, hℓ, u.isLt⟩, List.filter_map]
        rfl
      · rw [ite_eq_right hlv,
          TreeSchedule.TreeState.nodeWait_replaceAtNode_other scheme _ h2 hℓ u _ _ _ _
            hc.1 hc.2.1 ⟨v', hc.2.2⟩
            fun he => by
              subst he
              intro hfin
              exact hlv ⟨rfl, congrArg Fin.val hfin⟩]
        have := congrFun (congrFun hih ℓ') v'
        dsimp only [waitEntriesOf] at this
        rwa [dite_eq_left hc] at this
    · rw [dite_eq_right hc]
      split_ifs with hlv
      · exfalso
        rcases hlv with ⟨rfl, rfl⟩
        exact hc ⟨h2, hℓ, u.isLt⟩
      · have := congrFun (congrFun hih ℓ') v'
        dsimp only [waitEntriesOf] at this
        rwa [dite_eq_right hc] at this

/-- Exact scheme-independent `waitEntriesOf` transition for `deleteAndGetQuotient`. -/
theorem waitEntriesOf_deleteAndGetQuotient (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) (z : Fin P.paddedUniv)
    (hz : z ∈ st.seeds.activeAt Sd ℓ hℓ u) (hsl : sl z ≤ ℓ) :
    let id := st.seeds.idAt ℓ h1 hℓ z
    waitEntriesOf P (st.deleteAndGetQuotient scheme ℓ h1 hℓ u id).1 =
      stepWaitDeleteAt P wSt ℓ u.val id.val := by
  induction ℓ generalizing z with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      dsimp only [stepWaitDeleteAt]
      rw [st.deleteAndGetQuotient_one scheme h1 hℓ u]
      funext ℓ' v'
      dsimp only [waitEntriesOf]
      split_ifs with hc
      · rw [st.nodeWait_updateRoot u _ hc.1 hc.2.1 ⟨v', hc.2.2⟩]
      · rfl
    | succ m =>
      have h2 : 2 ≤ m + 2 := by omega
      have h1p : 1 ≤ m + 1 := by omega
      have hltp : m + 1 < P.depth := by omega
      let zId := st.seeds.idAt (m + 2) h1 hℓ z
      let wl := st.nodeWait (m + 2) h2 hℓ u
      have hinj := st.seeds.injOn_idAt_activeAt hwf.goodSeeds h1 hℓ u
      have hwe_u : wSt (m + 2) u.val = wl.entries.map fun p => (p.1.val, p.2.val) := by
        dsimp only [waitEntriesOf]
        exact dite_eq_left ⟨h2, hℓ, u.isLt⟩
      dsimp only
      rw [st.deleteAndGetQuotient_succ_succ scheme m h1 hℓ u zId]
      dsimp only [stepWaitDeleteAt]
      rw [dite_eq_left u.isLt, hwe_u, find?_waitListRaw wl zId]
      cases hlk : wl.lookup zId with
      | some zPrev =>
        have hz_dom : zId ∈ wl.dom := (wl.isSome_lookup_iff zId).mp (by
          rw [hlk]
          rfl)
        rw [hwf.wait_dom_eq (m + 2) h2 hℓ u] at hz_dom
        rcases Finset.mem_image.mp hz_dom with ⟨z', hz'_f, hz'_eq⟩
        rcases Finset.mem_filter.mp hz'_f with ⟨hz'_a, hz'_sl⟩
        have hzz' : z' = z := hinj hz'_a hz hz'_eq
        subst hzz'
        have hlk_exp := hwf.wait_lookup_eq (m + 2) h2 hℓ u z' hz hz'_sl
        change wl.lookup zId = _ at hlk_exp
        rw [hlk] at hlk_exp
        have hzPrev_eq : zPrev = st.seeds.idAt (m + 1) h1p hltp.le z' := Option.some.inj hlk_exp
        have hz_prev_a : z' ∈ st.seeds.activeAt Sd (m + 1) hltp.le (P.parentNode (m + 1) u) := by
          obtain ⟨hz_S, hzn⟩ := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hz
          refine TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hz_S, ?_⟩
          rw [← hzn, st.seeds.parentNode_nodeAt hltp z']
        dsimp only [Option.map_some]
        rw [hzPrev_eq, waitEntriesOf_removeWaitAtNode _ h2 hℓ u zId,
          ih h1p hltp.le (P.parentNode (m + 1) u) z' hz_prev_a (by omega)]
      | none =>
        dsimp only [Option.map_none]
        by_cases hne : wl.dom.Nonempty
        · rw [dite_eq_left hne]
          exact waitEntriesOf_delete_none_nonempty hwf h1 h2 h1p hltp hℓ u z hz hsl hlk hne
            fun u' z' hz' hsl' => ih h1p hltp.le u' z' hz' hsl'
        · rw [dite_eq_right hne]
          rw [wl.entries_eq_nil_iff_dom_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)]
          rfl

/-- Exact scheme-independent `waitEntriesOf` transition for `normalDeleteMem`. -/
theorem waitEntriesOf_normalDeleteMem {z : Fin P.paddedUniv} (hz : z ∈ Sd) :
    waitEntriesOf P (st.normalDeleteMem scheme z) = stepWaitDeleteAt P wSt P.depth
      (st.seeds.nodeAt P.depth le_rfl z).val
      (st.seeds.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl z).val := by
  rw [st.normalDeleteMem_eq scheme z]
  exact waitEntriesOf_deleteAndGetQuotient hwf P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl
    (st.seeds.nodeAt P.depth le_rfl z) z
    (TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hz, rfl⟩)
    (hwf.storeLvl_bounds z hz).2

end WaitWF

end WaitTracking

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
