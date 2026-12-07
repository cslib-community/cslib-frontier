/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Layout
import CslibFrontier.Tactic.Realize

/-!
# Internal SWAR B+-Tree Slice Parameter Bounds and Frame Helpers

Internal bit-width bounds (`validSubtree_root_bounds_gen`, `validSubtree_root_bounds`,
`descendToLeaf_leaf`) and tail-node preservation (`btreeInsert_nodes_eq_of_ge_alloc`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

theorem validWhpProg_wordDeleteAtGenProg {w F : ℕ} {s : Memory.State}
    (d : (ℕ × ℕ) × ℕ) : ValidProg w F s (wordDeleteAtGenProg d) :=
  validProg_pure _

theorem validWhpProg_splitFullNodeGenProg {w F : ℕ} {s : Memory.State}
    (d : WhpCoreParams × (ℕ × (ℕ × ℕ))) : ValidProg w F s (splitFullNodeGenProg d) := by
  unfold splitFullNodeGenProg splitFullNodeScalarProg
  simp only [pure_bind, laneGetGenProg_eq_pure]
  split_ifs <;> exact validProg_pure _

theorem descendToLeaf_leaf {isRoot : Bool}
    {fpBits W_val tMin alloc lo hi q fuel : ℕ}
    {nodes : ℕ → BTreeNode} {mapFn : ℕ → Option ℕ} {T : BTreeTree}
    (ht2 : 2 ≤ tMin) (hcap : 2 * tMin < 2 ^ (fpBits + 2))
    (hv : ValidSubtree isRoot fpBits W_val tMin alloc nodes lo hi mapFn T)
    (hhi : hi < 2 ^ fpBits) (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hfuel : T.height ≤ fuel) :
    ∃ cnt loL hiL,
      hiL ≤ hi ∧
      ValidSubtree false fpBits W_val tMin alloc nodes loL hiL mapFn
        (.leaf (descendToLeaf fpBits W_val tMin nodes fuel T.rootIdx q) cnt) := by
  induction T generalizing isRoot lo hi fuel with
  | leaf idx cnt =>
    cases fuel <;>
      exact ⟨cnt, lo, hi, le_rfl, by
        simp only [BTreeTree.rootIdx, descendToLeaf, hv.2.1, metaIsLeaf_mkNodeMeta, ↓reduceIte]
        exact hv⟩
  | branch idx cnt cs ih =>
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 :=
      ⟨fuel - 1, by simp only [BTreeTree.height] at hfuel; omega⟩
    obtain ⟨hr_le, hclo_q, hq_chi, _⟩ := branch_child_routing ht2 hcap hv hhi hqlo hqhi
    obtain ⟨_, hmeta, _, _, _, _, _, hhi_last, hmono, _, _, hht, hcs⟩ := hv
    let r_fin : Fin (cnt + 1) := ⟨swarRank fpBits (2 * tMin) cnt q (nodes idx).keysWord,
      Nat.lt_succ_of_le hr_le⟩
    have hr_root : laneGet W_val (nodes idx).valsWord
        (swarRank fpBits (2 * tMin) cnt q (nodes idx).keysWord) = (cs r_fin).rootIdx :=
      (hcs r_fin).1
    have hdesc_step : descendToLeaf fpBits W_val tMin nodes (fuel' + 1) idx q =
        descendToLeaf fpBits W_val tMin nodes fuel' (cs r_fin).rootIdx q := by
      simp only [descendToLeaf, hmeta, metaIsLeaf_mkNodeMeta, metaCount_mkNodeMeta,
        Bool.false_eq_true, ↓reduceIte, hr_root]
    have hchi_le : childHi (fpBits + 2) hi cnt (nodes idx).keysWord r_fin.val ≤ hi :=
      childHi_le hhi_last.le hmono
    have hfuel_c : (cs r_fin).height ≤ fuel' := by
      rw [BTreeTree.height_branch_of_eq hht, ← hht r_fin] at hfuel
      omega
    obtain ⟨cntL, loL, hiL, hhiL1, hv_leaf⟩ :=
      ih r_fin (hcs r_fin).2 (hchi_le.trans_lt hhi) hclo_q hq_chi hfuel_c
    exact ⟨cntL, loL, hiL, hhiL1.trans hchi_le,
      by dsimp only [BTreeTree.rootIdx]; rwa [hdesc_step]⟩

/-- Packed bit-width and SWAR preconditions at the root of any `ValidSubtree` under scalar
layout parameters. -/
theorem validSubtree_root_bounds_gen {isRoot : Bool}
    {fpBits wValLane tMin wMeta alloc lo hi : ℕ}
    {nodes : ℕ → BTreeNode} {mapFn : ℕ → Option ℕ} {T : BTreeTree}
    (ht1 : 1 ≤ tMin) (hmeta_cap : 4 * tMin ≤ 2 ^ wMeta) (hhi : hi < 2 ^ fpBits)
    (hv : ValidSubtree isRoot fpBits wValLane tMin alloc nodes lo hi mapFn T) :
    let nd := nodes T.rootIdx
    let cnt := metaCount nd.metaWord
    T.rootIdx < alloc ∧
    cnt ≤ 2 * tMin - 1 ∧
    nd.metaWord < 2 ^ wMeta ∧
    nd.keysWord < 2 ^ (cnt * (fpBits + 2)) ∧
    nd.keysWord < 2 ^ (2 * tMin * (fpBits + 2)) ∧
    nd.valsWord < 2 ^ (2 * tMin * wValLane) ∧
    (∀ j < cnt, laneGet (fpBits + 2) nd.keysWord j < 2 ^ fpBits) := by
  have hbits := hv.node_bits_lt ht1 hmeta_cap T.rootIdx T.rootIdx_mem_nodeSet
  cases T with
  | leaf idx c0 =>
    obtain ⟨hidx, hmeta, hc_le, hkw, _, hbounds, _, _⟩ := hv
    simp only [BTreeTree.rootIdx, hmeta, metaCount_mkNodeMeta] at hbits ⊢
    exact ⟨hidx, hc_le, hbits.1, hkw, hbits.2.1, hbits.2.2,
      fun j hj => ((hbounds j hj).2).trans_lt hhi⟩
  | branch idx c0 cs =>
    obtain ⟨hidx, hmeta, hdeg, hc_le, hkw, _, _, hhi_last, hmono, _, _, _, _⟩ := hv
    simp only [BTreeTree.rootIdx, hmeta, metaCount_mkNodeMeta] at hbits ⊢
    refine ⟨hidx, hc_le, hbits.1, hkw, hbits.2.1, hbits.2.2, fun j hj => ?_⟩
    rcases eq_or_lt_of_le (by omega : j ≤ c0 - 1) with rfl | hlt
    · exact hhi_last.trans hhi
    · exact ((hmono j (c0 - 1) hlt (by omega)).trans hhi_last).trans hhi

/-- Packed bit-width and SWAR preconditions at the root of any `ValidSubtree` in the large
regime. -/
theorem validSubtree_root_bounds {isRoot : Bool} {c n_max alloc lo hi : ℕ}
    {nodes : ℕ → BTreeNode} {mapFn : ℕ → Option ℕ} {T : BTreeTree}
    (hth : whpThreshold c ≤ n_max) (hhi : hi < 2 ^ fpBitsWhp n_max)
    (hv : ValidSubtree isRoot (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      alloc nodes lo hi mapFn T) :
    let nd := nodes T.rootIdx
    let cnt := metaCount nd.metaWord
    T.rootIdx < alloc ∧
    cnt ≤ 2 * tMinWhp n_max - 1 ∧
    nd.metaWord < 2 ^ nodeMetaBitsWhp n_max ∧
    nd.keysWord < 2 ^ (cnt * keyLaneBitsWhp n_max) ∧
    nd.keysWord < 2 ^ keysWordBitsWhp n_max ∧
    nd.valsWord < 2 ^ valsWordBitsWhp n_max ∧
    (∀ j < cnt, laneGet (keyLaneBitsWhp n_max) nd.keysWord j < 2 ^ fpBitsWhp n_max) :=
  let ⟨ht3, hmeta_cap, _, _⟩ := (btree_slice_param_bounds hth).1
  validSubtree_root_bounds_gen (by omega) hmeta_cap hhi hv

private theorem validSubtree_root_lt_full {isRoot : Bool} {fp wV t alloc lo hi : ℕ}
    {nodes : ℕ → BTreeNode} {mf : ℕ → Option ℕ} {T : BTreeTree}
    (hv : ValidSubtree isRoot fp wV t alloc nodes lo hi mf T)
    (hne : metaCount (nodes T.rootIdx).metaWord ≠ 2 * t - 1) :
    metaCount (nodes T.rootIdx).metaWord < 2 * t - 1 := by
  cases T with
  | leaf _ _ =>
    have h1 := hv.2.1
    have h2 := hv.2.2.1
    rw [BTreeTree.rootIdx, h1, metaCount_mkNodeMeta] at hne ⊢
    omega
  | branch _ _ _ =>
    have h1 := hv.2.1
    have h2 := hv.2.2.2.1
    rw [BTreeTree.rootIdx, h1, metaCount_mkNodeMeta] at hne ⊢
    omega

private theorem splitFullChild_next_valid {isRoot : Bool}
    {fp wV t idx c0 lo hi : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ}
    {cs : Fin (c0 + 1) → BTreeTree} {r_fin : Fin (c0 + 1)}
    (ht2 : 2 ≤ t)
    (hv : ValidSubtree isRoot fp wV t sl.alloc sl.nodes lo hi mf (.branch idx c0 cs))
    (hfull : metaCount (sl.nodes (cs r_fin).rootIdx).metaWord = 2 * t - 1) :
    let sp := splitFullNode fp wV t (sl.nodes (cs r_fin).rootIdx)
    let nodes3 := Function.update (Function.update (Function.update sl.nodes
      (cs r_fin).rootIdx sp.left) sl.alloc sp.right) idx
      ⟨mkNodeMeta false (c0 + 1),
        wordInsertAt (fp + 2) r_fin.val sp.sep (sl.nodes idx).keysWord,
        wordInsertAt wV (r_fin.val + 1) sl.alloc (sl.nodes idx).valsWord⟩
    (∀ u, sl.alloc + 1 ≤ u → nodes3 u = sl.nodes u) ∧
    ∃ leftT rightT : BTreeTree,
      leftT.rootIdx = (cs r_fin).rootIdx ∧
      rightT.rootIdx = sl.alloc ∧
      metaCount (nodes3 (cs r_fin).rootIdx).metaWord < 2 * t - 1 ∧
      metaCount (nodes3 sl.alloc).metaWord < 2 * t - 1 ∧
      leftT.height = (cs r_fin).height ∧
      rightT.height = (cs r_fin).height ∧
      sp.sep < childHi (fp + 2) hi c0 (sl.nodes idx).keysWord r_fin.val ∧
      ValidSubtree false fp wV t (sl.alloc + 1) nodes3
        (childLo (fp + 2) lo (sl.nodes idx).keysWord r_fin.val) sp.sep mf leftT ∧
      ValidSubtree false fp wV t (sl.alloc + 1) nodes3 (sp.sep + 1)
        (childHi (fp + 2) hi c0 (sl.nodes idx).keysWord r_fin.val) mf rightT := by
  obtain ⟨hidx, _, _, _, _, _, _, _, _, hnot, _, _, hcs⟩ := hv
  have hne_ci : (cs r_fin).rootIdx ≠ idx := fun h => hnot r_fin (h ▸ (cs r_fin).rootIdx_mem_nodeSet)
  have hlt := (hcs r_fin).2.leafCount_le_card_nodeSet.1
  have hchild_lt : (cs r_fin).rootIdx < sl.alloc := hlt _ (cs r_fin).rootIdx_mem_nodeSet
  set sp := splitFullNode fp wV t (sl.nodes (cs r_fin).rootIdx)
  set nodes3 := Function.update (Function.update (Function.update sl.nodes
    (cs r_fin).rootIdx sp.left) sl.alloc sp.right) idx
    ⟨mkNodeMeta false (c0 + 1),
      wordInsertAt (fp + 2) r_fin.val sp.sep (sl.nodes idx).keysWord,
      wordInsertAt wV (r_fin.val + 1) sl.alloc (sl.nodes idx).valsWord⟩
  obtain ⟨leftT, rightT, hrtL, hrtR, hcntL, hcntR, hhtL, hhtR, _, _, _, _, hsep_chi, _, hvL, hvR⟩ :=
    splitFullNode_spec (alloc' := sl.alloc + 1) (nodes' := nodes3)
      (leftIdx := (cs r_fin).rootIdx) (rightIdx := sl.alloc) ht2 (hcs r_fin).2 hfull
      (Nat.le_succ _) (Nat.lt_succ_of_lt hchild_lt) (Nat.lt_succ_self _) hchild_lt.ne
      (by simp [nodes3, sp, Function.update_of_ne hne_ci, Function.update_of_ne hchild_lt.ne])
      (by simp [nodes3, sp, Function.update_of_ne hidx.ne'])
      fun v hv_er => by
        obtain ⟨hne, hm⟩ := mem_erase.mp hv_er
        have hv_lt := hlt v hm
        exact ⟨by simp [nodes3, Function.update_of_ne hv_lt.ne, Function.update_of_ne hne,
          Function.update_of_ne fun h : v = idx => hnot r_fin (h ▸ hm)], hne, hv_lt.ne⟩
  dsimp only [nodes3] at hcntL hcntR
  refine ⟨fun u hu => ?_, leftT, rightT, hrtL, hrtR, by omega, by omega, hhtL, hhtR,
    hsep_chi, hvL, hvR⟩
  simp [Function.update_of_ne (by omega : u ≠ (cs r_fin).rootIdx),
    Function.update_of_ne (by omega : u ≠ sl.alloc), Function.update_of_ne (by omega : u ≠ idx)]

private theorem descendSplitToLeaf_nodes_ge_branch {isRoot : Bool}
    {fp wV t lo hi q f idx c0 : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ}
    {cs : Fin (c0 + 1) → BTreeTree}
    (ht2 : 2 ≤ t) (hcap : 2 * t < 2 ^ (fp + 2))
    (hlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ fp)
    (hv : ValidSubtree isRoot fp wV t sl.alloc sl.nodes lo hi mf (.branch idx c0 cs))
    (hht : (BTreeTree.branch idx c0 cs).height ≤ f + 1)
    (ih : ∀ {isRoot' : Bool} {sl' : BTreeSlice} {lo' hi' : ℕ} {T' : BTreeTree},
      lo' ≤ q → q ≤ hi' → hi' < 2 ^ fp →
      ValidSubtree isRoot' fp wV t sl'.alloc sl'.nodes lo' hi' mf T' →
      metaCount (sl'.nodes T'.rootIdx).metaWord < 2 * t - 1 → T'.height ≤ f →
      let p := descendSplitToLeaf fp wV t f sl' T'.rootIdx q
      sl'.alloc ≤ p.1.alloc ∧ p.2 < p.1.alloc ∧ ∀ u, p.1.alloc ≤ u → p.1.nodes u = sl'.nodes u) :
    let p := descendSplitToLeaf fp wV t (f + 1) sl idx q
    sl.alloc ≤ p.1.alloc ∧ p.2 < p.1.alloc ∧ ∀ u, p.1.alloc ≤ u → p.1.nodes u = sl.nodes u := by
  have hv_orig := hv
  obtain ⟨hr_le, hclo_q, hq_chi, _⟩ := branch_child_routing ht2 hcap hv hhi hlo hqhi
  obtain ⟨_, hmeta, _, _, _, _, _, hhi_last, hmono, _, _, _, hcs⟩ := hv
  have hm_f := hmeta ▸ metaIsLeaf_mkNodeMeta false c0
  have hc_eq : metaCount (sl.nodes idx).metaWord = c0 := by rw [hmeta, metaCount_mkNodeMeta]
  let r_fin : Fin (c0 + 1) := ⟨swarRank fp (2 * t) c0 q (sl.nodes idx).keysWord,
    Nat.lt_succ_of_le hr_le⟩
  have hchi_le := childHi_le (r := r_fin.val) hhi_last.le hmono
  have hchild_ht : (cs r_fin).height ≤ f :=
    Nat.le_of_succ_le_succ ((Nat.succ_le_succ (Finset.le_sup (f := fun i => (cs i).height)
      (mem_univ r_fin))).trans (by simpa [BTreeTree.height, Nat.add_comm] using hht))
  by_cases hfull_c : metaCount (sl.nodes (cs r_fin).rootIdx).metaWord = 2 * t - 1
  · obtain ⟨hmid_eq, leftT, rightT, hrtL, hrtR, hcntL, hcntR, hhtL, hhtR,
          hsep_chi, hvL, hvR⟩ := splitFullChild_next_valid (r_fin := r_fin) ht2 hv_orig hfull_c
    set sp := splitFullNode fp wV t (sl.nodes (cs r_fin).rootIdx)
    let nodes3 := Function.update (Function.update (Function.update sl.nodes
      (cs r_fin).rootIdx sp.left) sl.alloc sp.right) idx
      ⟨mkNodeMeta false (c0 + 1),
        wordInsertAt (fp + 2) r_fin.val sp.sep (sl.nodes idx).keysWord,
        wordInsertAt wV (r_fin.val + 1) sl.alloc (sl.nodes idx).valsWord⟩
    rw [show descendSplitToLeaf fp wV t (f + 1) sl idx q =
        descendSplitToLeaf fp wV t f ⟨sl.alloc + 1, sl.root, nodes3⟩
          (if sp.sep < q then sl.alloc else (cs r_fin).rootIdx) q by
      simp [descendSplitToLeaf, hm_f, hc_eq, (hcs r_fin).1, hfull_c, sp, nodes3, r_fin]]
    split_ifs with hsq
    · have hcntR' : metaCount (nodes3 rightT.rootIdx).metaWord < 2 * t - 1 := hrtR.symm ▸ hcntR
      obtain ⟨ha', hrt', hge'⟩ := ih (sl' := ⟨sl.alloc + 1, sl.root, nodes3⟩)
        (by omega) hq_chi (hchi_le.trans_lt hhi) hvR hcntR' (hhtR.trans_le hchild_ht)
      rw [hrtR] at ha' hrt' hge'
      dsimp only at ha'
      exact ⟨by omega, hrt', fun u hu => (hge' u hu).trans (hmid_eq u (by omega))⟩
    · have hcntL' : metaCount (nodes3 leftT.rootIdx).metaWord < 2 * t - 1 := hrtL.symm ▸ hcntL
      obtain ⟨ha', hrt', hge'⟩ := ih (sl' := ⟨sl.alloc + 1, sl.root, nodes3⟩)
        hclo_q (by omega) (Nat.lt_trans hsep_chi (hchi_le.trans_lt hhi)) hvL hcntL'
        (hhtL.trans_le hchild_ht)
      rw [hrtL] at ha' hrt' hge'
      dsimp only at ha'
      exact ⟨by omega, hrt', fun u hu => (hge' u hu).trans (hmid_eq u (by omega))⟩
  · have hcnt_c := validSubtree_root_lt_full (hcs r_fin).2 hfull_c
    rw [show descendSplitToLeaf fp wV t (f + 1) sl idx q =
        descendSplitToLeaf fp wV t f sl (cs r_fin).rootIdx q by
      simp [descendSplitToLeaf, hm_f, hc_eq, (hcs r_fin).1, hfull_c, r_fin]]
    exact ih hclo_q hq_chi (hchi_le.trans_lt hhi) (hcs r_fin).2 hcnt_c hchild_ht

private theorem descendSplitToLeaf_nodes_ge {isRoot : Bool}
    {fp wV t lo hi q fuel : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree}
    (ht2 : 2 ≤ t) (hcap : 2 * t < 2 ^ (fp + 2))
    (hlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ fp)
    (hv : ValidSubtree isRoot fp wV t sl.alloc sl.nodes lo hi mf T)
    (hnf : metaCount (sl.nodes T.rootIdx).metaWord < 2 * t - 1)
    (hht : T.height ≤ fuel) :
    let p := descendSplitToLeaf fp wV t fuel sl T.rootIdx q
    sl.alloc ≤ p.1.alloc ∧ p.2 < p.1.alloc ∧
    ∀ u, p.1.alloc ≤ u → p.1.nodes u = sl.nodes u := by
  induction fuel generalizing isRoot sl lo hi T with
  | zero =>
    cases T with
    | branch => simp [BTreeTree.height] at hht
    | leaf idx cnt => exact ⟨le_rfl, hv.1, fun _ _ => rfl⟩
  | succ f ih =>
    cases T with
    | leaf idx cnt =>
      dsimp only [BTreeTree.rootIdx]
      simp only [descendSplitToLeaf, hv.2.1, metaIsLeaf_mkNodeMeta, ↓reduceIte]
      exact ⟨le_rfl, hv.1, fun _ _ => trivial⟩
    | branch idx c0 cs =>
      exact descendSplitToLeaf_nodes_ge_branch ht2 hcap hlo hqhi hhi hv hht
        fun h1 h2 h3 h4 h5 h6 => ih h1 h2 h3 h4 h5 h6

private theorem btreeInsert_nodes_eq_nonempty {fp wV t : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ}
    {q val u : ℕ} (ht : 3 ≤ t) (hcap : 2 * t < 2 ^ (fp + 2))
    (ha : 0 < sl.alloc) (halloc_val : sl.alloc + 1 < 2 ^ wV) (hq : q < 2 ^ fp)
    {T : BTreeTree} (hrt : T.rootIdx = sl.root) (hht : T.height < hMaxBTree)
    (hT : ValidSubtree true fp wV t sl.alloc sl.nodes 0 (2 ^ fp - 1) mf T)
    (hu : (btreeInsert fp wV t sl q val).alloc ≤ u) :
    (btreeInsert fp wV t sl q val).nodes u = sl.nodes u := by
  have hne : sl.alloc ≠ 0 := by omega
  have hens : ensureRootSlice sl = sl := by
    unfold ensureRootSlice
    simp [hne]
  obtain ⟨_, _, _, T1, hT1_rt, hT1_nf, hT1_ht, _, hv1⟩ :=
    splitRootIfFull_spec ht ha halloc_val hrt hT
  set sl1 := splitRootIfFull fp wV t sl
  have hroot_lt : sl.root < sl.alloc :=
    hrt ▸ hT.leafCount_le_card_nodeSet.1 T.rootIdx T.rootIdx_mem_nodeSet
  have hsl1_ge : ∀ v, sl1.alloc ≤ v → sl1.nodes v = sl.nodes v := fun v hv_ge => by
    dsimp only [sl1, splitRootIfFull]
    split_ifs with hfull_rt
    · simp only [sl1, splitRootIfFull, hfull_rt, ↓reduceIte] at hv_ge
      dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    · rfl
  have hhi : 2 ^ fp - 1 < 2 ^ fp := Nat.sub_lt (Nat.two_pow_pos _) one_pos
  obtain ⟨ha_desc, hleaf_lt, hdesc_ge⟩ := descendSplitToLeaf_nodes_ge (fuel := hMaxBTree)
    (by omega) hcap (Nat.zero_le q) (by omega) hhi hv1 (by rwa [hT1_rt]) (by omega)
  rw [hT1_rt] at ha_desc hleaf_lt hdesc_ge
  set p := descendSplitToLeaf fp wV t hMaxBTree sl1 sl1.root q
  have hfin_alloc : (finishLeafInsert fp wV t p.1 p.2 q val).alloc = p.1.alloc := by
    simp only [finishLeafInsert]
    split_ifs <;> rfl
  have hpu : p.1.alloc ≤ u := by
    dsimp only [btreeInsert] at hu
    rw [hens] at hu
    change (finishLeafInsert fp wV t p.1 p.2 q val).alloc ≤ u at hu
    rwa [hfin_alloc] at hu
  dsimp only [btreeInsert]
  rw [hens]
  change (finishLeafInsert fp wV t p.1 p.2 q val).nodes u = sl.nodes u
  unfold finishLeafInsert
  dsimp only
  split_ifs
  all_goals
    exact (Function.update_of_ne (by omega : u ≠ p.2) _ p.1.nodes).trans
      ((hdesc_ge u hpu).trans (hsl1_ge u (ha_desc.trans hpu)))

theorem btreeInsert_nodes_eq_of_ge_alloc {fp wV t : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ}
    {q val u : ℕ} (ht : 3 ≤ t) (hcap : 2 * t < 2 ^ (fp + 2))
    (halloc_val : sl.alloc + 1 < 2 ^ wV) (hq : q < 2 ^ fp)
    (hv : BTreeSliceValid fp wV t sl mf)
    (hu : (btreeInsert fp wV t sl q val).alloc ≤ u) :
    (btreeInsert fp wV t sl q val).nodes u = sl.nodes u := by
  rcases hv with ⟨h0, _⟩ | ⟨ha, T, hrt, hht, hT⟩
  · have hne0 : 0 ≠ 2 * t - 1 := by omega
    have hsl1 : splitRootIfFull fp wV t (ensureRootSlice sl) =
        { alloc := 1, root := 0, nodes := Function.update sl.nodes 0 ⟨1, 0, 0⟩ } := by
      simp [ensureRootSlice, splitRootIfFull, h0, mkNodeMeta, metaCount, hne0]
    have hfin_eq : (btreeInsert fp wV t sl q val).alloc = 1 := by
      simp only [btreeInsert, hsl1, hMaxBTree_eq, descendSplitToLeaf, metaIsLeaf,
        Function.update_self, Nat.one_mod, beq_self_eq_true, ↓reduceIte, finishLeafInsert]
      split_ifs <;> rfl
    have h1u : 1 ≤ u := hfin_eq ▸ hu
    simp only [btreeInsert, hsl1, hMaxBTree_eq, descendSplitToLeaf, metaIsLeaf,
      Function.update_self, Nat.one_mod, beq_self_eq_true, ↓reduceIte, finishLeafInsert]
    split_ifs <;> simp [Function.update_of_ne (by omega : u ≠ 0)]
  · exact btreeInsert_nodes_eq_nonempty ht hcap ha halloc_val hq hrt hht hT hu

/-- Write `(alloc, root) = (newA, newR)` for slice `sIdx`. -/
def writeSliceHeaderGenProg :
    ((WhpCoreParams × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | (((cp, base), sIdx), (newA, newR)) => do
    let b ← pure (sIdx / 3)
    let role ← pure (sIdx % 3)
    let idxAlloc ← pure (16 * b + 10 + 2 * role)
    let idxRoot ← pure (16 * b + 11 + 2 * role)
    writePackedGenProg ((((base, wpOffBktMeta cp),
      (wpGlobalPtrBits cp, wpW cp)), idxAlloc), newA)
    writePackedGenProg ((((base, wpOffBktMeta cp),
      (wpGlobalPtrBits cp, wpW cp)), idxRoot), newR)

theorem realizes_writeSliceHeaderGen :
    Realizes .exact writeSliceHeaderGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (((cp, base), sIdx), _) _ => WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp)
      (fun _ _ => 0) := by
  have hwp := realizes_writePackedGen
  realize
  all_goals
    rcases d with ⟨⟨⟨cp, base⟩, sIdx⟩, ⟨newA, newR⟩⟩
    obtain ⟨⟨c, U, V, w₀, n_max, henv, rfl⟩, hsIdx⟩ := h
    have hth := henv.2.2.2.1
    have h16M := sixteen_mul_numBuckets_le_n_max hth
    simp only [wp_large_M hth, wp_large_offBktMeta hth, wp_large_globalPtrBits hth,
      wp_large_w hth] at hsIdx ⊢
    first
    | decide
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by omega)
    | exact henv.bktMeta_safe (by omega)

/-- A slice is represented in `m'` when its header words read from `m'` and its node words read
from `m`, provided `m'` agrees with `m` from `offFbStart` on. -/
private theorem sliceRep_of_frame {base c U V w n_max sIdx : ℕ} {sl : BTreeSlice}
    {m m' : ℕ → ℕ} (hw : 0 < w) (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hout : ∀ a, base + offFbStart c U V w n_max ≤ a → m' a = m a)
    (hA : readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w m'
      (16 * (sIdx / 3) + 10 + 2 * (sIdx % 3)) = sl.alloc)
    (hR : readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w m'
      (16 * (sIdx / 3) + 11 + 2 * (sIdx % 3)) = sl.root)
    (hle : sl.alloc ≤ nSliceWhp n_max)
    (hnodes : ∀ u < sl.alloc,
      let idx := sIdx * nSliceWhp n_max + u
      readPacked (base + offBtMeta c U V w n_max) (nodeMetaBitsWhp n_max) w m idx =
        (sl.nodes u).metaWord ∧
      readPacked (base + offBtKeys c U V w n_max) (keysWordBitsWhp n_max) w m idx =
        (sl.nodes u).keysWord ∧
      readPacked (base + offBtVals c U V w n_max) (valsWordBitsWhp n_max) w m idx =
        (sl.nodes u).valsWord) :
    BTreeSliceMemRep base c U V w n_max sIdx sl m' := by
  have hch := largeOffsetChain c U V w n_max
  refine ⟨hle, hA, hR, fun u hu => ?_⟩
  have hidx : sIdx * nSliceWhp n_max + u < totalBTreeNodesWhp n_max := by
    unfold totalBTreeNodesWhp; exact mul_add_lt_mul_bound hsIdx (hu.trans_le hle)
  obtain ⟨h1, h2, h3⟩ := hnodes u hu
  refine ⟨.trans ?_ h1, .trans ?_ h2, .trans ?_ h3⟩ <;>
    exact readPacked_congr hw (hidx := hidx) fun a ⟨ha, _⟩ => hout a (by omega)

/-- Updating `(alloc, root)` via `writeSliceHeaderGenProg` establishes `BTreeSliceMemRep` at the new
`(newA, newR)` while framing all other slices, other `bktMeta` fields, and non-`bktMeta` words. -/
theorem writeSliceHeaderGenProg_sliceRep {c U V w n_max base sIdx newA newR : ℕ}
    {nodes : ℕ → BTreeNode} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hnewA : newA ≤ nSliceWhp n_max) (hnewR : newR ≤ nSliceWhp n_max)
    (hnodes : ∀ u < newA,
      let idx := sIdx * nSliceWhp n_max + u
      readPacked (base + offBtMeta c U V w n_max) (nodeMetaBitsWhp n_max) w s.mem idx =
        (nodes u).metaWord ∧
      readPacked (base + offBtKeys c U V w n_max) (keysWordBitsWhp n_max) w s.mem idx =
        (nodes u).keysWord ∧
      readPacked (base + offBtVals c U V w n_max) (valsWordBitsWhp n_max) w s.mem idx =
        (nodes u).valsWord) :
    let prog := writeSliceHeaderGenProg
      (((mkWhpCoreParams c U V w n_max, base), sIdx), (newA, newR))
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s = 8 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    BTreeSliceMemRep base c U V w n_max sIdx ⟨newA, newR, nodes⟩ s'.mem ∧
    (∀ sIdx' < 3 * numBucketsWhp n_max, sIdx' ≠ sIdx → ∀ sl',
      BTreeSliceMemRep base c U V w n_max sIdx' sl' s.mem →
      BTreeSliceMemRep base c U V w n_max sIdx' sl' s'.mem) ∧
    (∀ idx < 16 * numBucketsWhp n_max,
      idx ≠ 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3) →
      idx ≠ 16 * (sIdx / 3) + 11 + 2 * (sIdx % 3) →
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx) ∧
    (∀ a, a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a →
      s'.mem a = s.mem a) := by
  have hth := henv.2.2.2.1
  have hw := henv.2.1
  have hoff := largeOffsetChain c U V w n_max
  have hba_le : base + offBktMeta c U V w n_max +
      packedWords (16 * numBucketsWhp n_max) (globalPtrBits n_max) w ≤
      base + largeSpaceWhp c U V w n_max := by omega
  have hgk : globalPtrBits n_max ≤ w := globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1
  have hns_lt := (large_bounds_lt_n_max hth).2.1
  have hA_lt : newA < 2 ^ globalPtrBits n_max := lt_two_pow_globalPtrBits_of_le_n_max (by omega)
  have hR_lt : newR < 2 ^ globalPtrBits n_max := lt_two_pow_globalPtrBits_of_le_n_max (by omega)
  set idxA := 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3)
  set idxR := 16 * (sIdx / 3) + 11 + 2 * (sIdx % 3)
  have hidxA : idxA < 16 * numBucketsWhp n_max := by omega
  have hidxR : idxR < 16 * numBucketsWhp n_max := by omega
  have hAR_ne : idxA ≠ idxR := by omega
  unfold writeSliceHeaderGenProg
  simp only [wp_large_offBktMeta hth, wp_large_globalPtrBits hth, wp_large_w hth, pure_bind]
  set mem₁ := writePacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idxA newA
  set mem₂ := writePacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w mem₁ idxR newR
  have hs'_eq : (Memory.spec 0).clientState s
      (writePackedGenProg
        ((((base, offBktMeta c U V w n_max), (globalPtrBits n_max, w)), idxA), newA) >>=
        fun _ => writePackedGenProg
          ((((base, offBktMeta c U V w n_max), (globalPtrBits n_max, w)), idxR), newR)) =
      { mem := mem₂, frontier := s.frontier } := rfl
  rw [hs'_eq]
  have hout : ∀ a, a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a →
      mem₂ a = s.mem a := fun a ha =>
    (writePacked_outside hw _ hidxR _ (by omega)).trans
      (writePacked_outside hw _ hidxA _ (by omega))
  have hother_bm : ∀ idx < 16 * numBucketsWhp n_max, idx ≠ idxA → idx ≠ idxR →
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w mem₂ idx =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx :=
    fun idx _ h1 h2 =>
      (readPacked_writePacked_of_ne hw mem₁ h2 newR).trans
        (readPacked_writePacked_of_ne hw s.mem h1 newA)
  refine ⟨rfl, rfl,
    validProg_bind (validProg_writePacked hw hgk hidxA hba_le)
      (validProg_writePacked hw hgk hidxR hba_le),
    sliceRep_of_frame (sl := ⟨newA, newR, nodes⟩) hw hsIdx
      (fun a h => hout a (.inr h))
      ((readPacked_writePacked_of_ne hw mem₁ hAR_ne newR).trans
        (readPacked_writePacked_self _ _ _ s.mem idxA hA_lt))
      (readPacked_writePacked_self _ _ _ mem₁ idxR hR_lt) hnewA hnodes,
    fun sIdx' hsIdx' hne sl' hrep' => sliceRep_of_frame hw hsIdx' (fun a h => hout a (.inr h))
      ((hother_bm _ (by omega) (by omega) (by omega)).trans hrep'.2.1)
      ((hother_bm _ (by omega) (by omega) (by omega)).trans hrep'.2.2.1) hrep'.1 hrep'.2.2.2,
    hother_bm, hout⟩

/-- Updating `alloc` alone via `writeSliceAllocGenProg` establishes `BTreeSliceMemRep` at `newA`
while framing all other slices, other `bktMeta` fields, and non-`bktMeta` words. -/
theorem writeSliceAllocGenProg_sliceRep {c U V w n_max base sIdx newA root0 : ℕ}
    {nodes : ℕ → BTreeNode} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hnewA : newA ≤ nSliceWhp n_max)
    (hroot : readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem
      (16 * (sIdx / 3) + 11 + 2 * (sIdx % 3)) = root0)
    (hnodes : ∀ u < newA,
      let idx := sIdx * nSliceWhp n_max + u
      readPacked (base + offBtMeta c U V w n_max) (nodeMetaBitsWhp n_max) w s.mem idx =
        (nodes u).metaWord ∧
      readPacked (base + offBtKeys c U V w n_max) (keysWordBitsWhp n_max) w s.mem idx =
        (nodes u).keysWord ∧
      readPacked (base + offBtVals c U V w n_max) (valsWordBitsWhp n_max) w s.mem idx =
        (nodes u).valsWord) :
    let prog := writeSliceAllocGenProg (((mkWhpCoreParams c U V w n_max, base), sIdx), newA)
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s = 4 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    BTreeSliceMemRep base c U V w n_max sIdx ⟨newA, root0, nodes⟩ s'.mem ∧
    (∀ sIdx' < 3 * numBucketsWhp n_max, sIdx' ≠ sIdx → ∀ sl',
      BTreeSliceMemRep base c U V w n_max sIdx' sl' s.mem →
      BTreeSliceMemRep base c U V w n_max sIdx' sl' s'.mem) ∧
    (∀ idx < 16 * numBucketsWhp n_max,
      idx ≠ 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3) →
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx) ∧
    (∀ a, a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a →
      s'.mem a = s.mem a) := by
  have hth := henv.2.2.2.1
  have hw := henv.2.1
  obtain ⟨hs'_eq, hcost, hvprog⟩ := writeSliceAllocGenProg_spec hth hw henv.2.2.2.2.1
    henv.2.2.2.2.2.1 hsIdx (s := s) (newAlloc := newA)
  dsimp only at hs'_eq hcost hvprog ⊢
  rw [hs'_eq]
  have hoff := largeOffsetChain c U V w n_max
  have hns_lt := (large_bounds_lt_n_max hth).2.1
  have hA_lt : newA < 2 ^ globalPtrBits n_max := lt_two_pow_globalPtrBits_of_le_n_max (by omega)
  set idxA := 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3)
  set idxR := 16 * (sIdx / 3) + 11 + 2 * (sIdx % 3)
  have hidxA : idxA < 16 * numBucketsWhp n_max := by omega
  set mem₁ := writePacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idxA newA
  have hout : ∀ a, a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a →
      mem₁ a = s.mem a := fun a ha =>
    writePacked_outside hw _ hidxA _ (by omega)
  have hother_bm : ∀ idx < 16 * numBucketsWhp n_max, idx ≠ idxA →
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w mem₁ idx =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx :=
    fun idx _ h1 => readPacked_writePacked_of_ne hw s.mem h1 newA
  refine ⟨rfl, hcost, hvprog, sliceRep_of_frame (sl := ⟨newA, root0, nodes⟩) hw hsIdx
      (fun a h => hout a (.inr h))
      (readPacked_writePacked_self _ _ _ s.mem idxA hA_lt)
      ((hother_bm idxR (by omega) (by omega)).trans hroot) hnewA hnodes,
    fun sIdx' hsIdx' hne sl' hrep' => sliceRep_of_frame hw hsIdx' (fun a h => hout a (.inr h))
      ((hother_bm _ (by omega) (by omega)).trans hrep'.2.1)
      ((hother_bm _ (by omega) (by omega)).trans hrep'.2.2.1) hrep'.1 hrep'.2.2.2,
    hother_bm, hout⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
