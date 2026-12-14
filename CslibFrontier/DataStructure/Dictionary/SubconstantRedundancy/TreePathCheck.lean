/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeModel
import Mathlib.Tactic.Ring

/-!
# Pure Path-Goodness Equivalences and Budget Bounds for Subconstant-Redundancy Path Checks

This module is an **intermediate pure-model step toward `#5349`** providing exact node-by-node
characterizations of `TreeSchedule.TreeState.hasBadSeedOn` under single-key padded deletions and
fresh insertions, forward propagation of `(nodeAt, idAt)` equality, quadratic backward-walk budget
bounds, and query/waiting-list witness lemmas for
Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei Zhou,
*Dynamic Dictionary with Subconstant Wasted Bits per Key*
([LiLiangYuZhou2024, Section 5]; [arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1)).

## Main results

* `PathCheck.nodeIdAt_eq_of_eq_above`: forward propagation of `(nodeAt, idAt)` equality across
  levels `1 ≤ j ≤ k ≤ depth`.
* `PathCheck.hasBadSeedOn_delete_zero_iff`: root-level equivalence for `hasBadSeedOn` on
  `(paddedDom d).erase z`.
* `PathCheck.hasBadSeedOn_delete_mid_iff`: inner-level (`1 ≤ ℓ < depth`) equivalence for
  `hasBadSeedOn` on `(paddedDom d).erase z`.
* `PathCheck.not_hasBadSeedOn_delete_depth`: leaf-level `hasBadSeedOn` never holds under
  single-key deletion.
* `PathCheck.hasBadSeedOn_insert_zero_iff`: root-level equivalence for `hasBadSeedOn` on
  `insert x (paddedDom d)`.
* `PathCheck.hasBadSeedOn_insert_pos_iff`: positive-level (`1 ≤ ℓ ≤ depth`) equivalence for
  `hasBadSeedOn` on `insert x (paddedDom d)` via ID collision and waiting-list capacity checks.
* `PathCheck.sq_diff_le_nFloor`: `(depth - ℓ₀ + 1) ^ 2 ≤ nFloor ℓ₀` on `canonicalSchedule h`.
* `PathCheck.idBits_le_one`: descending ID-width bound `P.idBits m ≤ P.idBits 1` for
  `1 ≤ m ≤ P.depth`.
* `PathCheck.exists_active_of_nodeQuery_some`: active-key witness extracted from
  `nodeQuery _ = some _`.
* `PathCheck.exists_active_of_waitLookup_some`: active-key witness extracted from
  `(nodeWait _).lookup _ = some _`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy.PathCheck

open Cslib.DataStructure.Dictionary
open Finset

/-! ## Section 1: Pure Path-Goodness Equivalences -/

section PureMath

variable {P : TreeSchedule}

private theorem nodeIdAt_succ_of_eq (seeds : P.SeedAssignment) {m : ℕ} (h1 : 1 ≤ m)
    (hm : m < P.depth) {x y : Fin P.paddedUniv}
    (hnode : seeds.nodeAt m hm.le y = seeds.nodeAt m hm.le x)
    (hid : seeds.idAt m h1 hm.le y = seeds.idAt m h1 hm.le x) :
    seeds.nodeAt (m + 1) hm y = seeds.nodeAt (m + 1) hm x ∧
    seeds.idAt (m + 1) (by omega) hm y = seeds.idAt (m + 1) (by omega) hm x := by
  have h1y := congrArg (fun e : Fin P.paddedUniv ≃ P.LevelCoord (m + 1) => e y)
    (seeds.levelCoordEquiv_succ h1 hm)
  have h1x := congrArg (fun e : Fin P.paddedUniv ≃ P.LevelCoord (m + 1) => e x)
    (seeds.levelCoordEquiv_succ h1 hm)
  simp only [Equiv.trans_apply, seeds.stepCoordEquiv_apply,
    seeds.levelCoordEquiv_node] at h1y h1x
  have hid' : (seeds.levelCoordEquiv m h1 hm.le y).id =
      (seeds.levelCoordEquiv m h1 hm.le x).id := hid
  have hnode_next : (seeds.levelCoordEquiv (m + 1) (by omega) hm y).node =
      (seeds.levelCoordEquiv (m + 1) (by omega) hm x).node := by
    rw [h1y, h1x, hnode, hid']
  have hid_next : seeds.idAt (m + 1) (by omega) hm y =
      seeds.idAt (m + 1) (by omega) hm x := by
    dsimp only [TreeSchedule.SeedAssignment.idAt]
    rw [h1y, h1x, hnode, hid']
  rw [← seeds.levelCoordEquiv_node (by omega) hm y,
    ← seeds.levelCoordEquiv_node (by omega) hm x]
  exact ⟨hnode_next, hid_next⟩

/-- Multi-step forward propagation of `(nodeAt, idAt)` equality for `1 ≤ j ≤ k ≤ depth`. -/
theorem nodeIdAt_eq_of_eq_above (seeds : P.SeedAssignment) {j k : ℕ} (h1j : 1 ≤ j)
    (hjk : j ≤ k) (hk : k ≤ P.depth) {x y : Fin P.paddedUniv}
    (hnode : seeds.nodeAt j (hjk.trans hk) y = seeds.nodeAt j (hjk.trans hk) x)
    (hid : seeds.idAt j h1j (hjk.trans hk) y = seeds.idAt j h1j (hjk.trans hk) x) :
    seeds.nodeAt k hk y = seeds.nodeAt k hk x ∧
    seeds.idAt k (by omega) hk y = seeds.idAt k (by omega) hk x := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction t with
  | zero => exact ⟨hnode, hid⟩
  | succ t ih =>
    have hlt : j + t < P.depth := by omega
    have hprev := ih (by omega) hlt.le hnode hid
    exact nodeIdAt_succ_of_eq seeds (by omega) hlt hprev.1 hprev.2

private theorem bucketLoad_zero_eq_card_activeAt (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (u₀ : Fin (P.numNodes 0)) {r₀ : P.RouterSeed 0}
    (hs0 : seeds.seed 0 (Nat.zero_le _) u₀ = .top r₀)
    (b : Fin (2 ^ P.branchBits 0)) :
    let h0lt : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
    FeistelPerm.bucketLoad (P.routerRound 0 r₀) (seeds.primSetAt S 0 (Nat.zero_le _) u₀) b =
      #(seeds.activeAt S 1 h0lt (P.childNodeEquiv 0 (u₀, b))) := by
  have hs0' : seeds.seed 0 (Nat.zero_le _) (P.parentNode 0 (P.childNodeEquiv 0 (u₀, b))) =
      .top r₀ := by
    rw [P.parentNode_childNodeEquiv]
    exact hs0
  have hcard := (seeds.card_activeAt_one_eq_bucketLoad S (P.childNodeEquiv 0 (u₀, b)) hs0').symm
  rw [P.parentNode_childNodeEquiv, P.childBranch_childNodeEquiv] at hcard
  exact hcard

private theorem bucketLoad_succ_eq_card_activeAt (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) {k : ℕ} (hk : k + 1 < P.depth)
    (u_m : Fin (P.numNodes (k + 1)))
    (idS : FeistelPerm.IdCompressorSeed (P.idBits (k + 1)) (P.idCompRightUniv (k + 1)))
    (r_m : P.RouterSeed (k + 1))
    (hseed : seeds.seed (k + 1) hk.le u_m = .inner hk idS r_m)
    (hinj : Set.InjOn (seeds.idAt (k + 1) (Nat.succ_pos k) hk.le)
      (seeds.activeAt S (k + 1) hk.le u_m))
    (b : Fin (2 ^ P.branchBits (k + 1))) :
    have hsL : P.branchBits (k + 1) ≤ P.idBits (k + 1) := by
      have := P.idBits_step_le (k + 1) (Nat.succ_pos k) hk
      omega
    let S_id := ((seeds.primSetAt S (k + 1) hk.le u_m).image
      (FeistelPerm.idCompressorHead (P.idBits (k + 1)) (P.idCompRightUniv (k + 1)) idS)).map
      (FeistelPerm.bitDomainEquiv hsL).toEmbedding
    FeistelPerm.bucketLoad (P.routerRound (k + 1) r_m) S_id b =
      #(seeds.activeAt S (k + 2) hk (P.childNodeEquiv (k + 1) (u_m, b))) := by
  intro hsL S_id
  let u_next := P.childNodeEquiv (k + 1) (u_m, b)
  have hsm : seeds.seed (k + 1) hk.le (P.parentNode (k + 1) u_next) = .inner hk idS r_m := by
    rwa [P.parentNode_childNodeEquiv]
  have hinj' : Set.InjOn (seeds.idAt (k + 1) (Nat.succ_pos k) hk.le)
      (seeds.activeAt S (k + 1) hk.le (P.parentNode (k + 1) u_next)) := by
    rwa [P.parentNode_childNodeEquiv]
  have hcard := (seeds.card_activeAt_succ_succ_eq_bucketLoad S hk u_next hinj' hsm hsL).symm
  rw [P.parentNode_childNodeEquiv, P.childBranch_childNodeEquiv] at hcard
  exact hcard

private theorem card_activeAt_erase_eq (seeds : P.SeedAssignment)
    {S : Finset (Fin P.paddedUniv)} {z : Fin P.paddedUniv} (hz : z ∈ S)
    {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    #(seeds.activeAt (S.erase z) ℓ hℓ u) =
      if u = seeds.nodeAt ℓ hℓ z then #(seeds.activeAt S ℓ hℓ u) - 1
      else #(seeds.activeAt S ℓ hℓ u) := by
  rw [TreeSchedule.SeedAssignment.activeAt, TreeSchedule.SeedAssignment.activeAt, filter_erase]
  by_cases hu : u = seeds.nodeAt ℓ hℓ z
  · subst hu
    have hz' : z ∈ {x ∈ S | seeds.nodeAt ℓ hℓ x = seeds.nodeAt ℓ hℓ z} := mem_filter.mpr ⟨hz, rfl⟩
    rw [ite_eq_left rfl, card_erase_of_mem hz']
  · rw [ite_eq_right hu, erase_eq_of_notMem]
    intro hm
    exact hu (mem_filter.mp hm).2.symm

private theorem card_activeAt_insert_eq (seeds : P.SeedAssignment)
    {S : Finset (Fin P.paddedUniv)} {x : Fin P.paddedUniv} (hx : x ∉ S)
    {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    #(seeds.activeAt (insert x S) ℓ hℓ u) =
      if u = seeds.nodeAt ℓ hℓ x then #(seeds.activeAt S ℓ hℓ u) + 1
      else #(seeds.activeAt S ℓ hℓ u) := by
  by_cases hu : u = seeds.nodeAt ℓ hℓ x
  · subst hu
    rw [ite_eq_left rfl]
    have heq : seeds.activeAt (insert x S) ℓ hℓ (seeds.nodeAt ℓ hℓ x) =
        insert x (seeds.activeAt S ℓ hℓ (seeds.nodeAt ℓ hℓ x)) := by
      ext y
      simp only [TreeSchedule.SeedAssignment.mem_activeAt_iff, mem_insert]
      exact ⟨fun ⟨h, hn⟩ => h.elim Or.inl (fun hy => Or.inr ⟨hy, hn⟩),
        fun h => h.elim (fun hy => ⟨Or.inl hy, hy ▸ rfl⟩) (fun ⟨hy, hn⟩ => ⟨Or.inr hy, hn⟩)⟩
    have hnot : x ∉ seeds.activeAt S ℓ hℓ (seeds.nodeAt ℓ hℓ x) := fun hm =>
      hx (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hm).1
    rw [heq, card_insert_of_notMem hnot]
  · rw [ite_eq_right hu]
    congr 1
    ext y
    simp only [TreeSchedule.SeedAssignment.mem_activeAt_iff, mem_insert]
    exact ⟨fun ⟨h, hn⟩ => ⟨h.resolve_left (fun heq => hu (heq ▸ hn).symm), hn⟩,
      fun ⟨hy, hn⟩ => ⟨Or.inr hy, hn⟩⟩

private theorem hasBadSeedOn_iff_of_changed {seeds : P.SeedAssignment}
    {S S' : Finset (Fin P.paddedUniv)} (hgood : seeds.AllGoodSeeds S) {k : Fin P.paddedUniv}
    (hdiff : ∀ y, (y ∈ S' ↔ y ∈ S) ∨ y = k) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) :
    TreeSchedule.TreeState.hasBadSeedOn seeds S' ℓ ↔
      ¬ P.IsGoodNodeSeed ℓ (seeds.seed ℓ hℓ (seeds.nodeAt ℓ hℓ k))
          (seeds.primSetAt S' ℓ hℓ (seeds.nodeAt ℓ hℓ k)) :=
  ⟨fun ⟨hℓ', _, hw⟩ => TreeSchedule.TreeState.not_isGoodNodeSeed_at_changed hgood hdiff hℓ' hw,
   fun hbad => ⟨hℓ, seeds.nodeAt ℓ hℓ k, hbad⟩⟩

private theorem childNodeEquiv_nodeAt_childBranch (seeds : P.SeedAssignment) {m : ℕ}
    (hm : m + 1 ≤ P.depth) (z : Fin P.paddedUniv) :
    P.childNodeEquiv m (seeds.nodeAt m (Nat.le_of_succ_le hm) z,
      P.childBranch m (seeds.nodeAt (m + 1) hm z)) = seeds.nodeAt (m + 1) hm z := by
  rw [← seeds.parentNode_nodeAt hm z]
  exact P.childNodeEquiv_parent_branch m _

private theorem hasBadSeedOn_zero_iff_bounds (seeds : P.SeedAssignment)
    (S' : Finset (Fin P.paddedUniv)) (u₀ : Fin (P.numNodes 0)) :
    TreeSchedule.TreeState.hasBadSeedOn seeds S' 0 ↔
      ¬ ∀ b : Fin (2 ^ P.branchBits 0),
          P.nLow 1 ≤ #(seeds.activeAt S' 1 (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
            (P.childNodeEquiv 0 (u₀, b))) ∧
          #(seeds.activeAt S' 1 (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
            (P.childNodeEquiv 0 (u₀, b))) ≤ P.nHigh 1 := by
  rcases hs0 : seeds.seed 0 (Nat.zero_le _) u₀ with ⟨r₀⟩
  refine ⟨?_, fun hnot => ⟨Nat.zero_le _, u₀, ?_⟩⟩
  · rintro ⟨_, w, hbad⟩ hall
    rw [Subsingleton.elim w u₀, hs0] at hbad
    apply hbad
    intro b
    rw [bucketLoad_zero_eq_card_activeAt seeds S' u₀ hs0 b]
    exact hall b
  · rw [hs0]
    intro hall
    apply hnot
    intro b
    rw [← bucketLoad_zero_eq_card_activeAt seeds S' u₀ hs0 b]
    exact hall b

private theorem root_activeAt_one_eq
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) (z : Fin P.paddedUniv)
    (h0lt : 0 < P.depth) (h1d : 1 ≤ P.depth) :
    (st.roots (st.seeds.nodeAt 1 h1d z)).table.tableMeta.dom.card +
        P.branchFactor 1 * P.nLow 2 =
      #(st.seeds.activeAt (P.paddedDom d) 1 h0lt (st.seeds.nodeAt 1 h0lt z)) ∧
      P.nLow 1 ≤ #(st.seeds.activeAt (P.paddedDom d) 1 h0lt (st.seeds.nodeAt 1 h0lt z)) ∧
      #(st.seeds.activeAt (P.paddedDom d) 1 h0lt (st.seeds.nodeAt 1 h0lt z)) ≤ P.nHigh 1 :=
  ⟨TreeSchedule.TreeState.card_root_dom_add_eq hwf (st.seeds.nodeAt 1 h1d z),
   st.seeds.load_bounds_of_allGoodSeeds hwf.goodSeeds (ℓ := 1) h0lt _⟩

private theorem hasBadSeedOn_zero_iff_of_delta
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) (z : Fin P.paddedUniv)
    (S' : Finset (Fin P.paddedUniv)) (f : ℕ → ℕ)
    (hcard : ∀ u₁ : Fin (P.numNodes 1),
      #(st.seeds.activeAt S' 1 (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth) u₁) =
        if u₁ = st.seeds.nodeAt 1 (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth) z then
          f (#(st.seeds.activeAt (P.paddedDom d) 1
            (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth) u₁))
        else #(st.seeds.activeAt (P.paddedDom d) 1
          (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth) u₁)) :
    TreeSchedule.TreeState.hasBadSeedOn st.seeds S' 0 ↔
      ¬ (P.nLow 1 ≤ f (#(st.seeds.activeAt (P.paddedDom d) 1
          (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
          (st.seeds.nodeAt 1 (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth) z))) ∧
        f (#(st.seeds.activeAt (P.paddedDom d) 1
          (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
          (st.seeds.nodeAt 1 (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth) z))) ≤
          P.nHigh 1) := by
  have h0lt : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
  set u₀ := st.seeds.nodeAt 0 (Nat.zero_le _) z
  rw [hasBadSeedOn_zero_iff_bounds st.seeds S' u₀]
  constructor
  · intro hnot ⟨hlo, hhi⟩
    apply hnot
    intro b
    rw [hcard]
    split_ifs with hb
    · rw [hb]
      exact ⟨hlo, hhi⟩
    · exact st.seeds.load_bounds_of_allGoodSeeds hwf.goodSeeds (ℓ := 1) h0lt _
  · intro hbad hall
    apply hbad
    have hbd := hall (P.childBranch 0 (st.seeds.nodeAt 1 h0lt z))
    rwa [childNodeEquiv_nodeAt_childBranch st.seeds h0lt z, hcard, ite_eq_left rfl] at hbd

/-- Exact root-level characterization of `hasBadSeedOn` on a single-key deletion
`S' = (paddedDom d).erase z`: fails iff root table `u₁ = nodeAt 1 z` has minimum count
`nLow 1 - B_1 * nLow 2`. -/
theorem hasBadSeedOn_delete_zero_iff
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {z : Fin P.paddedUniv}
    (hz : z ∈ P.paddedDom d) :
    TreeSchedule.TreeState.hasBadSeedOn st.seeds ((P.paddedDom d).erase z) 0 ↔
      (st.roots (st.seeds.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) z)).table.tableMeta.dom.card
        + P.branchFactor 1 * P.nLow 2 = P.nLow 1 := by
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have h0lt : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
  obtain ⟨hcard_z, hlo_z, hhi_z⟩ := root_activeAt_one_eq hwf z h0lt h1d
  rw [hasBadSeedOn_zero_iff_of_delta hwf z ((P.paddedDom d).erase z) (· - 1)
    (fun u₁ => card_activeAt_erase_eq st.seeds hz (ℓ := 1) h0lt u₁)]
  have hpos := P.nLow_pos h1d
  omega

private theorem nodeWait_dom_card_and_bounds
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {k : ℕ} (hlt : k + 1 < P.depth)
    (z : Fin P.paddedUniv) :
    (st.nodeWait (k + 2) (by omega) hlt (st.seeds.nodeAt (k + 2) hlt z)).dom.card =
        #(st.seeds.activeAt (P.paddedDom d) (k + 2) hlt (st.seeds.nodeAt (k + 2) hlt z)) -
          P.nLow (k + 2) ∧
      P.nLow (k + 2) ≤
        #(st.seeds.activeAt (P.paddedDom d) (k + 2) hlt (st.seeds.nodeAt (k + 2) hlt z)) ∧
      #(st.seeds.activeAt (P.paddedDom d) (k + 2) hlt (st.seeds.nodeAt (k + 2) hlt z)) ≤
        P.nHigh (k + 2) :=
  ⟨TreeSchedule.TreeState.card_nodeWait_dom_eq hwf (by omega) hlt _,
   st.seeds.load_bounds_of_allGoodSeeds hwf.goodSeeds (ℓ := k + 2) hlt _⟩

/-- For `1 ≤ ℓ < depth`, `hasBadSeedOn st.seeds ((paddedDom d).erase z) ℓ` holds iff the waiting
list at `(ℓ + 1, nodeAt (ℓ + 1) z)` is empty (`card = 0`). -/
theorem hasBadSeedOn_delete_mid_iff
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {z : Fin P.paddedUniv}
    (hz : z ∈ P.paddedDom d) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hlt : ℓ < P.depth) :
    TreeSchedule.TreeState.hasBadSeedOn st.seeds ((P.paddedDom d).erase z) ℓ ↔
      (st.nodeWait (ℓ + 1) (by omega) hlt (st.seeds.nodeAt (ℓ + 1) hlt z)).dom.card = 0 := by
  set S := P.paddedDom d
  set S' := S.erase z
  have hdiff : ∀ y, (y ∈ S' ↔ y ∈ S) ∨ y = z := fun y =>
    if hy : y = z then Or.inr hy else Or.inl (by rw [mem_erase, and_iff_right hy])
  rw [hasBadSeedOn_iff_of_changed hwf.goodSeeds hdiff hlt.le]
  set uℓ := st.seeds.nodeAt ℓ hlt.le z
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, (Nat.sub_add_cancel h1).symm⟩
  have hgood_cur := hwf.goodSeeds.2 (k + 1) hlt.le uℓ
  have hact_sub : st.seeds.activeAt S' (k + 1) hlt.le uℓ ⊆
      st.seeds.activeAt S (k + 1) hlt.le uℓ := by
    rw [TreeSchedule.SeedAssignment.activeAt, TreeSchedule.SeedAssignment.activeAt, filter_erase]
    exact erase_subset _ _
  have hsub_prim : st.seeds.primSetAt S' (k + 1) hlt.le uℓ ⊆
      st.seeds.primSetAt S (k + 1) hlt.le uℓ := Finset.image_subset_image hact_sub
  have hinj_sub : Set.InjOn (st.seeds.idAt (k + 1) h1 hlt.le)
      (st.seeds.activeAt S' (k + 1) hlt.le uℓ) :=
    (st.seeds.injOn_idAt_activeAt hwf.goodSeeds h1 hlt.le uℓ).mono (Finset.coe_subset.mpr hact_sub)
  rcases hseed : st.seeds.seed (k + 1) hlt.le uℓ with _ | ⟨_, idS, r_m⟩ | ⟨hge, _⟩
  · have hgood_s : P.IsGoodNodeSeed (k + 1) (.inner hlt idS r_m)
        (st.seeds.primSetAt S (k + 1) hlt.le uℓ) := hseed ▸ hgood_cur
    have hinj_head := hgood_s.1.mono (Finset.coe_subset.mpr hsub_prim)
    set c_z := #(st.seeds.activeAt (P.paddedDom d) (k + 2) hlt (st.seeds.nodeAt (k + 2) hlt z))
    obtain ⟨hwc, hlo_z, hhi_z⟩ := nodeWait_dom_card_and_bounds hwf hlt z
    rw [hwc]
    constructor
    · intro hbad
      by_contra hne
      apply hbad
      refine ⟨hinj_head, fun b => ?_⟩
      dsimp only
      rw [bucketLoad_succ_eq_card_activeAt st.seeds S' hlt uℓ idS r_m hseed hinj_sub b,
        card_activeAt_erase_eq st.seeds hz (ℓ := k + 2) hlt]
      split_ifs with hb
      · have hcb : #(st.seeds.activeAt S (k + 2) hlt (P.childNodeEquiv (k + 1) (uℓ, b))) =
            c_z := by rw [hb]
        rw [hcb]
        exact ⟨by omega, by omega⟩
      · exact st.seeds.load_bounds_of_allGoodSeeds hwf.goodSeeds (ℓ := k + 2) hlt _
    · intro hzero hok
      let bz := P.childBranch (k + 1) (st.seeds.nodeAt (k + 2) hlt z)
      have hbd := (hok.2 bz).1
      rw [bucketLoad_succ_eq_card_activeAt st.seeds S' hlt uℓ idS r_m hseed hinj_sub bz,
        childNodeEquiv_nodeAt_childBranch st.seeds hlt z,
        card_activeAt_erase_eq st.seeds hz (ℓ := k + 2) hlt, ite_eq_left rfl] at hbd
      have hpos : 1 ≤ P.nLow (k + 2) := P.nLow_pos hlt
      have hbd' : P.nLow (k + 2) ≤ c_z - 1 := hbd
      omega
  · exact False.elim (hge hlt)

/-- At the leaf level `ℓ = depth`, `hasBadSeedOn` never holds under single-key deletion. -/
theorem not_hasBadSeedOn_delete_depth {seeds : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} (hgood : seeds.AllGoodSeeds S) (z : Fin P.paddedUniv) :
    ¬ TreeSchedule.TreeState.hasBadSeedOn seeds (S.erase z) P.depth := by
  rintro ⟨hd, w, hbad⟩
  apply hbad
  have hcur := hgood.2 P.depth hd w
  have hsub : seeds.primSetAt (S.erase z) P.depth hd w ⊆ seeds.primSetAt S P.depth hd w := by
    refine Finset.image_subset_image ?_
    rw [TreeSchedule.SeedAssignment.activeAt, TreeSchedule.SeedAssignment.activeAt, filter_erase]
    exact erase_subset _ _
  have hleaf : ∀ (m : ℕ) (he : m = P.depth) (g : P.NodeSeed m)
      (A B : Finset (P.PrimId m)), A ⊆ B → P.IsGoodNodeSeed m g B → P.IsGoodNodeSeed m g A := by
    intro m he g A B hAB hgB
    rcases m with _ | _
    · have := P.two_le_depth
      omega
    · rcases g with ⟨hlt', _, _⟩ | ⟨_, _⟩
      · exact False.elim (by omega)
      · exact hgB.mono (Finset.coe_subset.mpr hAB)
  exact hleaf P.depth rfl _ _ _ hsub hcur

/-- Exact `ℓ = 0` check for fresh insertion `S' = insert x (paddedDom d)`: `hasBadSeedOn 0` holds
iff the root table at `u₁ = nodeAt 1 x` is already at capacity `P.tableCap 1`. -/
theorem hasBadSeedOn_insert_zero_iff
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {x : Fin P.paddedUniv}
    (hx : x ∉ P.paddedDom d) :
    TreeSchedule.TreeState.hasBadSeedOn st.seeds (insert x (P.paddedDom d)) 0 ↔
      (st.roots (st.seeds.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) x)).table.tableMeta.dom.card
        = P.tableCap 1 := by
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have h0lt : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
  obtain ⟨hcard_x, hlo_x, hhi_x⟩ := root_activeAt_one_eq hwf x h0lt h1d
  have htc_eq : P.tableCap 1 = P.nHigh 1 - P.branchFactor 1 * P.nLow 2 := rfl
  rw [hasBadSeedOn_zero_iff_of_delta hwf x (insert x (P.paddedDom d)) (· + 1)
    (fun u₁ => card_activeAt_insert_eq st.seeds hx (ℓ := 1) h0lt u₁)]
  omega

private theorem idInj_insert_iff {seeds : P.SeedAssignment} {S : Finset (Fin P.paddedUniv)}
    (hgood : seeds.AllGoodSeeds S) {x : Fin P.paddedUniv} (hx : x ∉ S)
    {k : ℕ} (hk : k + 1 ≤ P.depth)
    (hinj_prim : Set.InjOn (fun y => (seeds.primCoordAt (k + 1) hk y).2)
      (seeds.activeAt (insert x S) (k + 1) hk (seeds.nodeAt (k + 1) hk x))) :
    let uℓ := seeds.nodeAt (k + 1) hk x
    let idS := P.idSeedOfNodeSeed (seeds.seed (k + 1) hk uℓ)
    Set.InjOn
      (FeistelPerm.idCompressorHead (P.idBits (k + 1)) (P.idCompRightUniv (k + 1)) idS)
      (seeds.primSetAt (insert x S) (k + 1) hk uℓ : Set (P.PrimId (k + 1))) ↔
      ¬ ∃ y ∈ seeds.activeAt S (k + 1) hk uℓ,
          seeds.idAt (k + 1) (Nat.succ_pos k) hk y =
            seeds.idAt (k + 1) (Nat.succ_pos k) hk x := by
  intro uℓ idS
  have hhead_eq : ∀ y : Fin P.paddedUniv, seeds.nodeAt (k + 1) hk y = uℓ →
      FeistelPerm.idCompressorHead (P.idBits (k + 1)) (P.idCompRightUniv (k + 1)) idS
        (seeds.primCoordAt (k + 1) hk y).2 =
        seeds.idAt (k + 1) (Nat.succ_pos k) hk y := fun y hny => by
    rw [seeds.idAt_succ_eq_idCompressorHead hk y, hny]
  have hinj_old := seeds.injOn_idAt_activeAt hgood (Nat.succ_pos k) hk uℓ
  have hmem (z : Fin P.paddedUniv) (hz : z ∈ S) (hnz : seeds.nodeAt (k + 1) hk z = uℓ) :
      z ∈ seeds.activeAt S (k + 1) hk uℓ :=
    TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hz, hnz⟩
  constructor
  · rintro hinj ⟨y, hy, hid⟩
    obtain ⟨hyS, hy_u⟩ := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hy
    have hyS' : y ∈ seeds.activeAt (insert x S) (k + 1) hk uℓ :=
      TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨mem_insert_of_mem hyS, hy_u⟩
    have hxS' : x ∈ seeds.activeAt (insert x S) (k + 1) hk uℓ :=
      TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨mem_insert_self x S, rfl⟩
    exact hx (hinj_prim hyS' hxS'
      (hinj (mem_image_of_mem _ hyS') (mem_image_of_mem _ hxS')
        (by rw [hhead_eq y hy_u, hhead_eq x rfl, hid])) ▸ hyS)
  · intro hno p hp q hq hpq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨haS, hna⟩ := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp ha
    obtain ⟨hbS, hnb⟩ := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hb
    rw [hhead_eq a hna, hhead_eq b hnb] at hpq
    rcases mem_insert.mp haS with rfl | haS'
    · exact (mem_insert.mp hbS).elim (fun hb_eq => hb_eq ▸ rfl)
        (fun hbS' => False.elim (hno ⟨b, hmem b hbS' hnb, hpq.symm⟩))
    · exact (mem_insert.mp hbS).elim
        (fun hb_eq => False.elim (hno ⟨a, hmem a haS' hna, by rw [← hb_eq, hpq]⟩))
        (fun hbS' => congrArg (fun z => (seeds.primCoordAt (k + 1) hk z).2)
          (hinj_old (hmem a haS' hna) (hmem b hbS' hnb) hpq))

private theorem hasBadSeedOn_insert_inner_iff
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {x : Fin P.paddedUniv}
    (hx : x ∉ P.paddedDom d) {k : ℕ} (hlt : k + 1 < P.depth)
    {idS : FeistelPerm.IdCompressorSeed (P.idBits (k + 1)) (P.idCompRightUniv (k + 1))}
    {r_m : P.RouterSeed (k + 1)}
    (hseed : st.seeds.seed (k + 1) hlt.le (st.seeds.nodeAt (k + 1) hlt.le x) =
      .inner hlt idS r_m)
    (hinj_prim : Set.InjOn (fun y => (st.seeds.primCoordAt (k + 1) hlt.le y).2)
      (st.seeds.activeAt (insert x (P.paddedDom d)) (k + 1) hlt.le
        (st.seeds.nodeAt (k + 1) hlt.le x)))
    (hid_iff : Set.InjOn
      (FeistelPerm.idCompressorHead (P.idBits (k + 1)) (P.idCompRightUniv (k + 1)) idS)
      (st.seeds.primSetAt (insert x (P.paddedDom d)) (k + 1) hlt.le
        (st.seeds.nodeAt (k + 1) hlt.le x) : Set (P.PrimId (k + 1))) ↔
      ¬ ∃ y ∈ st.seeds.activeAt (P.paddedDom d) (k + 1) hlt.le
          (st.seeds.nodeAt (k + 1) hlt.le x),
        st.seeds.idAt (k + 1) (Nat.succ_pos k) hlt.le y =
          st.seeds.idAt (k + 1) (Nat.succ_pos k) hlt.le x) :
    P.IsGoodNodeSeed (k + 1) (.inner hlt idS r_m)
        (st.seeds.primSetAt (insert x (P.paddedDom d)) (k + 1) hlt.le
          (st.seeds.nodeAt (k + 1) hlt.le x)) ↔
      (¬ ∃ y ∈ st.seeds.activeAt (P.paddedDom d) (k + 1) hlt.le
          (st.seeds.nodeAt (k + 1) hlt.le x),
        st.seeds.idAt (k + 1) (Nat.succ_pos k) hlt.le y =
          st.seeds.idAt (k + 1) (Nat.succ_pos k) hlt.le x) ∧
      (st.nodeWait (k + 2) (by omega) hlt
        (st.seeds.nodeAt (k + 2) hlt x)).dom.card ≠ P.waitCap (k + 2) := by
  set S := P.paddedDom d
  set S' := insert x S
  set uℓ := st.seeds.nodeAt (k + 1) hlt.le x
  have hdiff_cap : P.nHigh (k + 2) - P.nLow (k + 2) = P.waitCap (k + 2) :=
    P.nHigh_sub_nLow (by omega) hlt
  set c_x := #(st.seeds.activeAt (P.paddedDom d) (k + 2) hlt (st.seeds.nodeAt (k + 2) hlt x))
  obtain ⟨hwc, hlo_x, hhi_x⟩ := nodeWait_dom_card_and_bounds hwf hlt x
  have hinj_of_head
      (hinj_h : Set.InjOn _ (st.seeds.primSetAt S' (k + 1) hlt.le uℓ : Set (P.PrimId (k + 1)))) :
      Set.InjOn (st.seeds.idAt (k + 1) (Nat.succ_pos k) hlt.le)
        (st.seeds.activeAt S' (k + 1) hlt.le uℓ) := fun a ha b hb hab => by
    rw [st.seeds.idAt_succ_eq_idCompressorHead hlt.le a,
      st.seeds.idAt_succ_eq_idCompressorHead hlt.le b,
      (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp ha).2,
      (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hb).2, hseed] at hab
    exact hinj_prim ha hb (hinj_h (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) hab)
  constructor
  · rintro ⟨hinj_h, hbl⟩
    refine ⟨hid_iff.mp hinj_h, ?_⟩
    have hbeq := bucketLoad_succ_eq_card_activeAt st.seeds S' hlt uℓ idS r_m hseed
      (hinj_of_head hinj_h) (P.childBranch (k + 1) (st.seeds.nodeAt (k + 2) hlt x))
    have htop := (hbl (P.childBranch (k + 1) (st.seeds.nodeAt (k + 2) hlt x))).2
    rw [hbeq, childNodeEquiv_nodeAt_childBranch st.seeds hlt x,
      card_activeAt_insert_eq st.seeds hx (ℓ := k + 2) hlt, ite_eq_left rfl] at htop
    have htop' : c_x + 1 ≤ P.nHigh (k + 2) := htop
    omega
  · rintro ⟨hno, hne⟩
    refine ⟨hid_iff.mpr hno, fun b => ?_⟩
    dsimp only
    rw [bucketLoad_succ_eq_card_activeAt st.seeds S' hlt uℓ idS r_m hseed
      (hinj_of_head (hid_iff.mpr hno)) b,
      card_activeAt_insert_eq st.seeds hx (ℓ := k + 2) hlt]
    split_ifs with hb
    · rw [show #(st.seeds.activeAt S (k + 2) hlt (P.childNodeEquiv (k + 1) (uℓ, b))) = c_x by
        rw [hb]]
      exact ⟨by omega, by omega⟩
    · exact st.seeds.load_bounds_of_allGoodSeeds hwf.goodSeeds (ℓ := k + 2) hlt _

/-- Exact characterization of `hasBadSeedOn` at `1 ≤ ℓ ≤ depth` on fresh insertion `insert x S`,
given that `seeds` is good at all lower levels `j < ℓ`. -/
theorem hasBadSeedOn_insert_pos_iff
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {x : Fin P.paddedUniv}
    (hx : x ∉ P.paddedDom d)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (hprev : ∀ j < ℓ, ¬ TreeSchedule.TreeState.hasBadSeedOn st.seeds (insert x (P.paddedDom d)) j) :
    TreeSchedule.TreeState.hasBadSeedOn st.seeds (insert x (P.paddedDom d)) ℓ ↔
      (∃ y ∈ st.seeds.activeAt (P.paddedDom d) ℓ hℓ (st.seeds.nodeAt ℓ hℓ x),
        st.seeds.idAt ℓ h1 hℓ y = st.seeds.idAt ℓ h1 hℓ x) ∨
      (∃ hlt : ℓ < P.depth,
        (st.nodeWait (ℓ + 1) (by omega) hlt (st.seeds.nodeAt (ℓ + 1) hlt x)).dom.card =
          P.waitCap (ℓ + 1)) := by
  set S := P.paddedDom d
  set S' := insert x S
  rw [hasBadSeedOn_iff_of_changed hwf.goodSeeds
    (fun y => if hy : y = x then Or.inr hy else Or.inl (by rw [mem_insert, or_iff_right hy])) hℓ]
  set uℓ := st.seeds.nodeAt ℓ hℓ x
  have hanc : ∀ j (hj : j < ℓ),
      P.IsGoodNodeSeed j (st.seeds.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le uℓ))
        (st.seeds.primSetAt S' j (hj.le.trans hℓ) (P.ancestorAt hj.le uℓ)) := fun j hj =>
    Classical.byContradiction fun hbad => hprev j hj ⟨hj.le.trans hℓ, P.ancestorAt hj.le uℓ, hbad⟩
  have hinj_prim := st.seeds.injOn_primCoordAt_of_ancestorsGood S' ℓ hℓ uℓ hanc
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, (Nat.sub_add_cancel h1).symm⟩
  have hid_iff := idInj_insert_iff hwf.goodSeeds hx hℓ hinj_prim
  dsimp only at hid_iff
  by_cases hlt : k + 1 < P.depth
  · rcases hseed : st.seeds.seed (k + 1) hℓ uℓ with _ | ⟨_, idS, r_m⟩ | ⟨hge, _⟩
    · rw [hseed] at hid_iff
      rw [hasBadSeedOn_insert_inner_iff hwf hx hlt hseed hinj_prim hid_iff,
        not_and_or, not_not, ne_eq, not_not]
      exact ⟨Or.imp_right fun h => ⟨hlt, h⟩, Or.imp_right fun ⟨_, h⟩ => h⟩
    · exact False.elim (hge hlt)
  · rcases hseed : st.seeds.seed (k + 1) hℓ uℓ with _ | ⟨hlt', _, _⟩ | ⟨hge, idS⟩
    · exact False.elim (hlt hlt')
    · rw [hseed] at hid_iff
      dsimp only [TreeSchedule.idSeedOfNodeSeed] at hid_iff
      rw [show P.IsGoodNodeSeed (k + 1) (.leaf hge idS) (st.seeds.primSetAt S' (k + 1) hℓ uℓ) ↔ _
        from hid_iff, not_not]
      exact ⟨Or.inl, fun h => h.elim id (fun ⟨hlt', _⟩ => False.elim (hlt hlt'))⟩

end PureMath

/-! ## Section 2: Budget Bounds and Query-Witness Lemmas -/

section Helpers

/-- Unconditional exponential budget lemma: across `canonicalSchedule h`,
`(depth - ℓ₀ + 1) ^ 2 ≤ nFloor ℓ₀` for every `ℓ₀ ≤ depth`. Absorbs the entire quadratic backward
collision walk on the rare slow path into the single-node rehash charge at `ℓ₀`. -/
theorem sq_diff_le_nFloor {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ : ℕ}
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) :
    ((canonicalSchedule h).depth - ℓ₀ + 1) ^ 2 ≤ (canonicalSchedule h).nFloor ℓ₀ := by
  let P := canonicalSchedule h
  have hstep : ∀ j < P.depth, 2 * P.nFloor (j + 1) ≤ P.nFloor j := fun j hj =>
    (Nat.mul_le_mul_right _ (by
      simpa only [pow_one] using Nat.pow_le_pow_right Nat.two_pos (P.branchBits_pos j hj))).trans
      (P.nFloor_step_le j hj)
  have hbase : 4 ≤ P.nFloor P.depth := by
    have h256 := canonical_nFloor_ge_pow_256 h (ℓ := treeDepth U (redundancyRatio n R)) le_rfl
    have hnf_eq : P.nFloor P.depth =
        nFloor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R))
          (treeDepth U (redundancyRatio n R)) := by
      have hd : P.depth = treeDepth U (redundancyRatio n R) := canonicalSchedule_depth h
      dsimp only [P] at hd ⊢
      rw [canonicalSchedule_nFloor_eq h, hd]
    rw [hnf_eq]
    exact (by decide : 4 ≤ 256 ^ 9).trans h256
  set t := P.depth - ℓ₀
  have hpow : ∀ (t ℓ : ℕ), ℓ + t = P.depth → 4 * 2 ^ t ≤ P.nFloor ℓ := by
    intro t
    induction t with
    | zero =>
      intro ℓ hsum
      obtain rfl : ℓ = P.depth := by omega
      simpa only [pow_zero, mul_one] using hbase
    | succ t ih =>
      intro ℓ hsum
      have hlt : ℓ < P.depth := by omega
      calc 4 * 2 ^ (t + 1) = 2 * (4 * 2 ^ t) := by ring
        _ ≤ 2 * P.nFloor (ℓ + 1) := Nat.mul_le_mul_left 2 (ih (ℓ + 1) (by omega))
        _ ≤ P.nFloor ℓ := hstep ℓ hlt
  have hsq : ∀ t : ℕ, (t + 1) ^ 2 ≤ 4 * 2 ^ t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      rcases t with _ | _ | t'
      · decide
      · decide
      · have hmul : (t' + 4) ^ 2 ≤ 2 * (t' + 3) ^ 2 := by
          have h1 : (t' + 4) ^ 2 = t' * t' + 8 * t' + 16 := by ring
          have h2 : 2 * (t' + 3) ^ 2 = 2 * (t' * t') + 12 * t' + 18 := by ring
          omega
        change (t' + 4) ^ 2 ≤ 4 * 2 ^ (t' + 3)
        calc (t' + 4) ^ 2 ≤ 2 * (t' + 3) ^ 2 := hmul
          _ ≤ 2 * (4 * 2 ^ (t' + 2)) := Nat.mul_le_mul_left 2 ih
          _ = 4 * 2 ^ (t' + 3) := by ring
  have hℓ₀' : ℓ₀ ≤ P.depth := hℓ₀
  exact (hsq t).trans (hpow t ℓ₀ (by omega))

/-- For any schedule `P` and level `1 ≤ m ≤ depth`, `P.idBits m ≤ P.idBits 1`. -/
theorem idBits_le_one {P : TreeSchedule} {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ P.depth) :
    P.idBits m ≤ P.idBits 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
  have haux : ∀ k, 1 + k ≤ P.depth → P.idBits (1 + k) ≤ P.idBits 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact le_rfl
    | succ k ih =>
      intro hkd
      have hlt : 1 + k < P.depth := by omega
      have hstep := P.idBits_step_le (1 + k) (by omega) hlt
      exact (by omega : P.idBits (1 + k + 1) ≤ P.idBits (1 + k)).trans (ih (by omega))
  rw [hk]
  exact haux k (by omega)

/-- If `st.nodeQuery scheme m h1 hm u k = some (q, v)`, then there is an active key
`y ∈ activeAt (paddedDom d) m u` stored at level `m` with `idAt m y = k` and `quotAt m y = q`. -/
theorem exists_active_of_nodeQuery_some {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ P.depth) (u : Fin (P.numNodes m))
    {k : Fin (2 ^ P.idBits m)} {q : Fin (P.quotUniv m)} {v : Fin P.valBound}
    (hq : st.nodeQuery scheme m h1 hm u k = some (q, v)) :
    ∃ y ∈ st.seeds.activeAt (P.paddedDom d) m hm u,
      storeLvl y = m ∧
      st.seeds.idAt m h1 hm y = k ∧
      st.seeds.quotAt m h1 hm y = q := by
  have hk_mem : k ∈ st.nodeDom m h1 hm u := by
    by_contra hnot
    have hnone := st.nodeQuery_eq_none_of_notMem scheme h1 hm u hnot
    rw [hnone] at hq
    cases hq
  rw [hwf.dom_eq m h1 hm u, Finset.mem_image] at hk_mem
  obtain ⟨y, hy_f, hy_id⟩ := hk_mem
  obtain ⟨hy_act, hy_sl⟩ := Finset.mem_filter.mp hy_f
  have hy_in := (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hy_act).1
  have hy_u := (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hy_act).2
  obtain ⟨vy, hdy⟩ := Option.isSome_iff_exists.mp ((P.mem_paddedDom_iff d y).mp hy_in)
  have hqy := hwf.query_eq_of_storeLvl m h1 hm u y vy hdy hy_u hy_sl
  rw [hy_id, hq] at hqy
  exact ⟨y, hy_act, hy_sl, hy_id, (congrArg Prod.fst (Option.some.inj hqy)).symm⟩

/-- If `(st.nodeWait m h2 hm u).lookup k = some _`, then there is an active key
`y ∈ activeAt (paddedDom d) m u` with `storeLvl y < m` and `idAt m y = k`. -/
theorem exists_active_of_waitLookup_some {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    {m : ℕ} (h2 : 2 ≤ m) (hm : m ≤ P.depth) (u : Fin (P.numNodes m))
    {k : Fin (2 ^ P.idBits m)} {prev : Fin (2 ^ P.idBits (m - 1))}
    (hlk : (st.nodeWait m h2 hm u).lookup k = some prev) :
    ∃ y ∈ st.seeds.activeAt (P.paddedDom d) m hm u,
      storeLvl y < m ∧ st.seeds.idAt m (by omega) hm y = k := by
  have hk_dom : k ∈ (st.nodeWait m h2 hm u).dom := by
    rw [WaitingList.mem_dom_iff]
    exact List.mem_map.mpr ⟨(k, prev),
      ((st.nodeWait m h2 hm u).lookup_eq_some_iff k prev).mp hlk, rfl⟩
  rw [hwf.wait_dom_eq m h2 hm u, Finset.mem_image] at hk_dom
  obtain ⟨y, hy_f, hy_id⟩ := hk_dom
  obtain ⟨hy_act, hy_sl⟩ := Finset.mem_filter.mp hy_f
  exact ⟨y, hy_act, hy_sl, hy_id⟩

end Helpers

section NonVacuity

private theorem validRegime_witness :
    ValidRegime (thresholdN 1 1 ^ 2) 1 (thresholdN 1 1) (2 ^ (thresholdLogN 1 1 - 2)) 1 1 1 1 where
  p_min_pos := le_rfl
  q_min_pos := le_rfl
  q_max_pos := le_rfl
  val_pos := le_rfl
  n_ge_threshold := le_rfl
  univ_lower := by rw [pow_one]
  univ_upper := by rw [pow_one]
  redundancy_pos := Nat.two_pow_pos _
  redundancy_le := by
    rw [thresholdN_eq]
    exact Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le _ _)
  redundancy_lower := by
    have h4 := ValidRegime.four_le_thresholdLogN 1 1
    have hpoly := poly_le_thresholdLogN 1 1
    have htn : thresholdN 1 1 = 2 ^ thresholdLogN 1 1 := thresholdN_eq 1 1
    have htn_ne : thresholdN 1 1 ≠ 0 := htn ▸ (Nat.two_pow_pos _).ne'
    have hlog : thresholdLogN 1 1 ≤ Nat.log 2 (thresholdN 1 1) :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two htn_ne).mpr htn.symm.le
    have hmul : 2 ^ (thresholdLogN 1 1 - 2) * 4 = thresholdN 1 1 := by
      rw [htn, show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have h4pow : 4 ^ 10 ≤ thresholdLogN 1 1 :=
      (by decide : 4 ^ 10 ≤ 2560000 * (max 1 1 + 1 + 4) ^ 4).trans hpoly
    calc (thresholdN 1 1) ^ 10
        = (2 ^ (thresholdLogN 1 1 - 2) * 4) ^ 10 := by rw [hmul]
      _ = (2 ^ (thresholdLogN 1 1 - 2)) ^ 10 * 4 ^ 10 := Nat.mul_pow _ _ _
      _ ≤ (2 ^ (thresholdLogN 1 1 - 2)) ^ 10 * Nat.log 2 (thresholdN 1 1) :=
          Nat.mul_le_mul_left _ (h4pow.trans hlog)

private example :
    let P := canonicalSchedule validRegime_witness
    let scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth) :=
      fun _ => Equiv.refl _
    (P.depth ^ 2 ≤ P.nFloor 1) ∧
    (P.idBits P.depth ≤ P.idBits 1) ∧
    (∃ (st : P.TreeState) (d : P.PaddedDict) (sl : Fin P.paddedUniv → ℕ)
      (z : Fin P.paddedUniv),
      st.WellFormedPadded scheme d sl ∧ z ∈ P.paddedDom d ∧
      ¬ TreeSchedule.TreeState.hasBadSeedOn st.seeds ((P.paddedDom d).erase z) P.depth) ∧
    (∃ (st₁ : P.TreeState) (d₁ : P.PaddedDict) (sl₁ : Fin P.paddedUniv → ℕ)
      (x : Fin P.paddedUniv),
      st₁.WellFormedPadded scheme d₁ sl₁ ∧ x ∉ P.paddedDom d₁) := by
  intro P scheme
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hcr := canonicalSchedule_concentrationReady validRegime_witness
  have hsq : P.depth ^ 2 ≤ P.nFloor 1 := by
    have hs := sq_diff_le_nFloor validRegime_witness h1d
    rwa [show P.depth - 1 + 1 = P.depth by omega] at hs
  have hid : P.idBits P.depth ≤ P.idBits 1 := idBits_le_one h1d le_rfl
  let d₀ := P.initPaddedDict
  let z := P.sentinelKey ⟨0, Nat.lt_of_lt_of_le (by decide) P.two_le_cap⟩
  have hm₀ := P.matchesExternal_initPaddedDict
  have hz₀ : z ∈ P.paddedDom d₀ :=
    (hm₀.sentinelKey_mem_paddedDom_iff _).mpr (Nat.zero_lt_of_lt P.two_le_cap)
  have hcard₀ : #(P.paddedDom d₀) = P.cap := by
    rw [P.paddedDom_initPaddedDict, card_map, card_univ, Fintype.card_fin]
  have hvb₀ : P.nLow 0 ≤ #(P.paddedDom d₀) ∧ #(P.paddedDom d₀) ≤ P.nHigh 0 := by
    rw [hcard₀, P.nLow_zero_eq, P.nHigh_zero_eq]
    have := P.two_le_cap
    exact ⟨by omega, le_rfl⟩
  obtain ⟨s₀, hs₀⟩ := P.exists_allGoodSeeds hcr hvb₀
  let d₁ := Function.update d₀ z none
  have hdom₁ : P.paddedDom d₁ = (P.paddedDom d₀).erase z := P.paddedDom_update_none d₀ z
  have hvb₁ : P.nLow 0 ≤ #(P.paddedDom d₁) ∧ #(P.paddedDom d₁) ≤ P.nHigh 0 := by
    rw [hdom₁]
    exact P.card_erase_bounds_of_eq_cap hz₀ hcard₀
  obtain ⟨s₁, hs₁⟩ := P.exists_allGoodSeeds hcr hvb₁
  have hwf₀ := P.wellFormedPadded_buildTreeFromSeeds scheme d₀ P.cap s₀ hs₀
  have hwf₁ := P.wellFormedPadded_buildTreeFromSeeds scheme d₁ (P.cap - 1) s₁ hs₁
  have hz₁ : z ∉ P.paddedDom d₁ := by
    rw [hdom₁]
    exact notMem_erase z _
  exact ⟨hsq, hid,
    ⟨_, d₀, _, z, hwf₀, hz₀, not_hasBadSeedOn_delete_depth hwf₀.goodSeeds z⟩,
    ⟨_, d₁, _, z, hwf₁, hz₁⟩⟩

end NonVacuity

end Cslib.DataStructure.Dictionary.SubconstantRedundancy.PathCheck
