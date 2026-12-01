/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.OuterEmit
public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.Bridges
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Collect
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith

/-!
# Round Finalization and Full-Round Specifications for `Partition`

Steps toward Theorem 5.8 of [PettieRamachandran2002] (#8624), verifying post-DJP round
finalization (`partRoundFinish_spec`) and full-round dynamic-DJP execution (`partRunRound_spec`)
with explicit `PartitionRoundWitness` guarantees and amortized potential bounds (§3.1, p. 20;
§3.2, pp. 21–22; §5.1, pp. 25–26).

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partRoundFinish_spec`: verifies
  `partRoundFinish` across normal termination (`hitPrev = 0`) and prior-component overlap
  (`hitPrev ≠ 0`), resetting the Soft-Heap handle for the next round.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partRunRound_spec`: full-round specification for
  `partRunRound` constructing a `PartitionRoundWitness` and proving the round amortized bound
  `2465 * remDeg + 295 * (2 * m - itemCount) + 6 * r.numVerts + 19`.

## References

* [S. Pettie and V. Ramachandran, *An Optimal Minimum Spanning Tree
  Algorithm*][PettieRamachandran2002]
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Query.MinimumSpanningForest
open Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap

private theorem shInv_next_round {w ic₀ nc₀ m : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ (2 * m) (4 * m) h roots created s)
    (hnc_le : nc₀ ≤ 2 * ic₀) :
    h.nodeCount ≤ 2 * h.itemCount ∧
    SHInv w h.itemCount h.nodeCount (2 * m) (4 * m)
      ⟨h.itemBase, h.nodeBase, 0, h.itemCount, h.nodeCount, h.rankThreshold⟩
      [] (fun _ => 0) s := by
  have hnc_roots := hinv.nc_roots_le; have hic_le := hinv.ic_le; have hic_max := hinv.ic_max
  have hnc_new : h.nodeCount ≤ 2 * h.itemCount := by omega
  have hcap_new : h.nodeCount + 2 * (2 * m - h.itemCount) ≤ 4 * m := by omega
  exact ⟨hnc_new, shInit_inv hinv.fits16 hinv.wf hic_max hcap_new hinv.item_pool_lt
    hinv.node_pool_lt hinv.pools_disj hinv.fits_fuel⟩

private theorem djp_edge_ne_of_lt {n : ℕ} (D : DynamicDJPTree n) (i j : Fin D.numSteps)
    (hlt : i.val < j.val) : D.edge i ≠ D.edge j := by
  intro hij; have h1 := D.mem_treeVerts_of_edge i
  have h2u := mem_djpVerts_mono D.root D.vOut (by omega : i.val + 1 ≤ j.val) h1.1
  have h2v := mem_djpVerts_mono D.root D.vOut (by omega : i.val + 1 ≤ j.val) h1.2
  rw [hij] at h2u h2v
  rcases D.ends_match j with ⟨_, hv⟩ | ⟨_, hu⟩
  · exact D.vOut_not_mem j (hv ▸ h2v)
  · exact D.vOut_not_mem j (hu ▸ h2u)

private theorem djp_treeEdges_nodup {n : ℕ} (D : DynamicDJPTree n) : D.treeEdges.Nodup := by
  dsimp only [DynamicDJPTree.treeEdges]
  refine (List.nodup_finRange D.numSteps).map_on fun i _ j _ hij => ?_
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact absurd hij (djp_edge_ne_of_lt D i j h)
  · exact Fin.ext h
  · exact absurd hij.symm (djp_edge_ne_of_lt D j i h)

/-- A DJP round meets the dead vertices in no vertex when it stopped without hitting a previous
component, and otherwise in exactly its last vertex. -/
private theorem DjpWitness.card_inter_dead {w n : ℕ} {L : PartLayout w n} {s₀ : Memory.State}
    {dead0 inCur0 edgeState0 : ℕ → ℕ} {cid ic0 nc0 tLen0 : ℕ} {u : Fin n} {a : PartDjpState}
    {s : Memory.State} (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s) :
    (W.D.treeVerts W.D.numSteps ∩ Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)).card =
      if a.hitPrev = 0 then 0 else 1 := by
  split_ifs with hp0
  · refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x hx => ?_)
    rw [Finset.mem_inter, Finset.mem_filter] at hx
    exact hx.2.2 (W.hno_hit hp0 x hx.1)
  · obtain ⟨-, -, h1, hdead⟩ := W.hhit_prev hp0
    refine Finset.card_eq_one.mpr ⟨W.D.vOut ⟨W.D.numSteps - 1, by omega⟩,
      Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun x hx => ?_⟩⟩
    · exact Finset.mem_inter.mpr ⟨mem_djpVerts_mono W.D.root W.D.vOut (by omega)
        (vOut_mem_djpVerts_succ W.D.root W.D.vOut _),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdead h1⟩⟩
    · rw [Finset.mem_inter, Finset.mem_filter] at hx
      exact (W.hstop_dead x hx.1 hx.2.2).2.2.2 h1

/-! ## Public Round Finalization and Full-Round Specifications -/

/-- Specification of `partRoundFinish`: emits component edges `C_i`, collects/emits newly
corrupted edges `M_i`, records `lift_i` and dead vertices, writes round metadata, resets
`firstRoot := 0`, and bounds total emission/collection cost by
`6 * size + 15 * remDegDrop + 20 * (h₀.itemCount - ic0) + 4`. -/
theorem partRoundFinish_spec {w n : ℕ} (L : PartLayout w n) (s₀ : Memory.State)
    (dead0 inCur0 edgeState0 : ℕ → ℕ) (ic0 nc0 tLen0 : ℕ) (u : Fin n)
    (numComps cEdgeLen0 cLiftLen0 mcLen0 tLenOuter : ℕ) (shOuter h₀ : SHHandle)
    (hitPrev size tLen' : ℕ) (s : Memory.State)
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 (numComps + 1) ic0 nc0 tLen0 u
      ⟨0, hitPrev, size, tLen', h₀⟩ s)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem)
    (hdead₀ : ∀ x < n, s₀.mem (L.bufBase + x) = dead0 x)
    (hedge₀ : ∀ i < L.es.length, s₀.mem (L.bufBase + 14 * n + i) = edgeState0 i)
    (hincur₀_ne : ∀ x < n, inCur0 x ≠ numComps + 1)
    (hsimp : ∀ e : Fin L.es.length, (L.es[e.val]'e.isLt).u ≠ (L.es[e.val]'e.isLt).v)
    (hnc : numComps < n) (hnc_le : nc0 ≤ 2 * ic0) (hcl_le : cLiftLen0 + size ≤ 2 * n)
    (hclaimed : cEdgeLen0 + mcLen0 ≤
      (Finset.univ.filter (fun i : Fin L.es.length => edgeState0 i.val ≠ 0)).card) :
    let m := L.es.length
    let d : PartRoundFinishArgs :=
      ⟨L.toEnv, ⟨u.val, numComps, cEdgeLen0, cLiftLen0, mcLen0, tLenOuter, shOuter⟩, nc0,
        ⟨0, hitPrev, size, tLen', h₀⟩⟩
    let prog := partRoundFinish d
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    let hNext : SHHandle :=
      ⟨L.itemBase, L.nodeBase, 0, h₀.itemCount, h₀.nodeCount, partRankThreshold⟩
    let V_i := W.D.treeVerts W.D.numSteps
    let deadSet := Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)
    let lift : Fin size → Fin n := fun k =>
      (djpVertsList W.D)[k.val]'(by rw [djpVertsList_length, ← W.hsize]; exact k.isLt)
    partRoundFinishSafe w d s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    res.u = u.val + 1 ∧ res.numComps = numComps + 1 ∧
    cEdgeLen0 ≤ res.cEdgeLen ∧ res.cLiftLen = cLiftLen0 + size ∧
    mcLen0 ≤ res.mcLen ∧ res.tLen = tLen' ∧ res.sh = hNext ∧
    s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
    (∀ x, s'.mem x ≠ s₀.mem x →
      InSHPool ic0 nc0 (2 * m) (4 * m)
        ⟨L.itemBase, L.nodeBase, 0, ic0, nc0, partRankThreshold⟩ x ∨
      (L.bufBase ≤ x ∧ x < L.bufBase + 4 * n) ∨
      (L.bufBase + 4 * n + cLiftLen0 ≤ x ∧ x < L.bufBase + 4 * n + (cLiftLen0 + size)) ∨
      (L.bufBase + 6 * n + 3 * numComps ≤ x ∧ x < L.bufBase + 6 * n + 3 * (numComps + 1)) ∨
      x = L.bufBase + 9 * n + numComps ∨
      (L.bufBase + 10 * n + 4 * tLen0 ≤ x ∧ x < L.bufBase + 10 * n + 4 * tLen') ∨
      (L.bufBase + 14 * n ≤ x ∧ x < L.bufBase + 14 * n + 2 * m) ∨
      (L.bufBase + 14 * n + 2 * m + 4 * cEdgeLen0 ≤ x ∧
        x < L.bufBase + 14 * n + 2 * m + 4 * res.cEdgeLen) ∨
      (L.bufBase + 14 * n + 6 * m + 4 * mcLen0 ≤ x ∧
        x < L.bufBase + 14 * n + 6 * m + 4 * res.mcLen)) ∧
    hNext.nodeCount ≤ 2 * hNext.itemCount ∧
    SHInv w hNext.itemCount hNext.nodeCount (2 * m) (4 * m) hNext [] (fun _ => 0) s' ∧
    memoryCost prog s ≤ 6 * size + 15 *
      (remDeg n L.offBase s.mem deadSet - remDeg n L.offBase s.mem (deadSet ∪ V_i)) +
      20 * (h₀.itemCount - ic0) + 4 ∧
    16 * (res.mcLen - mcLen0) ≤ h₀.itemCount - ic0 ∧
    (∀ x : Fin n, s'.mem (L.bufBase + x.val) = if x ∈ V_i then 1 else dead0 x.val) ∧
    (∀ k : Fin size, s'.mem (L.bufBase + 4 * n + cLiftLen0 + k.val) = (lift k).val) ∧
    s'.mem (L.bufBase + 6 * n + 3 * numComps) = size ∧
    s'.mem (L.bufBase + 6 * n + 3 * numComps + 1) = res.cEdgeLen - cEdgeLen0 ∧
    s'.mem (L.bufBase + 6 * n + 3 * numComps + 2) = L.bufBase + 14 * n + 2 * m + 4 * cEdgeLen0 ∧
    s'.mem (L.bufBase + 9 * n + numComps) = L.bufBase + 4 * n + cLiftLen0 ∧
    HoldsIndexedEdges (L.bufBase + 10 * n + 4 * tLen0) W.treeIndexed s'.mem ∧
    ∃ (emittedIdx corrEmitted : List (Fin m)) (compLocal : List (IndexedEdge size)),
      emittedIdx.Nodup ∧ corrEmitted.Nodup ∧
      (∀ eIdx : Fin m, eIdx ∈ emittedIdx → eIdx ∉ corrEmitted) ∧
      compLocal.length = res.cEdgeLen - cEdgeLen0 ∧
      corrEmitted.length = res.mcLen - mcLen0 ∧
      HoldsIndexedEdges (L.bufBase + 14 * n + 2 * m + 4 * cEdgeLen0) compLocal s'.mem ∧
      compLocal.map (fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩) =
        emittedIdx.map (fun eIdx => L.es[eIdx.val]'eIdx.isLt) ∧
      HoldsIndexedEdges (L.bufBase + 14 * n + 6 * m + 4 * mcLen0)
        (corrEmitted.map fun eIdx => L.es[eIdx.val]'eIdx.isLt) s'.mem ∧
      (∀ eIdx : Fin m, eIdx ∈ emittedIdx ↔
        edgeState0 eIdx.val = 0 ∧ (L.es[eIdx.val]'eIdx.isLt).u ∈ V_i ∧
          (L.es[eIdx.val]'eIdx.isLt).v ∈ V_i) ∧
      (∀ i < m, s'.mem (L.bufBase + 14 * n + i) =
        if ∃ hlt : i < m, (⟨i, hlt⟩ : Fin m) ∈ emittedIdx then 1
        else if ∃ hlt : i < m, (⟨i, hlt⟩ : Fin m) ∈ corrEmitted then 2
        else edgeState0 i) ∧
      res.cEdgeLen + res.mcLen ≤
        (Finset.univ.filter (fun i : Fin m => s'.mem (L.bufBase + 14 * n + i.val) ≠ 0)).card ∧
      (∀ x : Fin n, s'.mem (L.bufBase + n + x.val) = s.mem (L.bufBase + n + x.val)) ∧
      (hitPrev = 0 → size < L.maxsize → ∀ eIdx : Fin m, edgeState0 eIdx.val = 0 →
        ¬((L.es[eIdx.val]'eIdx.isLt).u ∈ V_i ↔ (L.es[eIdx.val]'eIdx.isLt).v ∉ V_i)) ∧
      (∀ eIdx ∈ corrEmitted, edgeState0 eIdx.val = 0) ∧
      (∀ eIdx : Fin m, edgeState0 eIdx.val = 0 → eIdx ∉ emittedIdx → eIdx ∉ corrEmitted →
        ∀ s_step : Fin W.D.numSteps,
          ((L.es[eIdx.val]'eIdx.isLt).u ∈ W.D.treeVerts s_step.val ↔
            (L.es[eIdx.val]'eIdx.isLt).v ∉ W.D.treeVerts s_step.val) →
          W.D.wPop s_step ≤ (L.es[eIdx.val]'eIdx.isLt).weight) := by
  let d : PartRoundFinishArgs :=
    ⟨L.toEnv, ⟨u.val, numComps, cEdgeLen0, cLiftLen0, mcLen0, tLenOuter, shOuter⟩, nc0,
      ⟨0, hitPrev, size, tLen', h₀⟩⟩
  let V_i := W.D.treeVerts W.D.numSteps
  let lift : Fin size → Fin n := fun k =>
    (djpVertsList W.D)[k.val]'(by rw [djpVertsList_length, ← W.hsize]; exact k.isLt)
  have h16 := L.h16; have hn_pos := L.hn_pos
  have hsz_w : size = W.D.numSteps + 1 := W.hsize
  have hsz_le : size ≤ n := by
    have h := Finset.card_le_univ V_i
    rwa [djpVerts_card W.D W.D.numSteps le_rfl, Fintype.card_fin, ← hsz_w] at h
  -- Stage 1: `partEmitComp` emits the component edges `C_i`.
  have hemit := partEmitComp_spec L s₀ dead0 inCur0 edgeState0 (numComps + 1) ic0 nc0 tLen0 u
    h₀ hitPrev size tLen' s W hcsr₀ hin₀ hedge₀ hincur₀_ne hsimp cEdgeLen0 mcLen0 hclaimed
  dsimp only at hemit
  generalize h_cRes : (Memory.spec 0).clientResult s (partEmitComp
    ⟨⟨L.offBase, L.adjBase, L.edgeBase, L.bufBase, n, L.es.length, numComps + 1⟩,
      hitPrev, size, cEdgeLen0⟩) = cRes at hemit
  generalize h_s1 : (Memory.spec 0).clientState s (partEmitComp
    ⟨⟨L.offBase, L.adjBase, L.edgeBase, L.bufBase, n, L.es.length, numComps + 1⟩,
      hitPrev, size, cEdgeLen0⟩) = s₁ at hemit
  obtain ⟨hsafe1, hvh1, hfr1, hwf1, hmod1, hce1, hcost1, emittedIdx, compLocal,
    hnd_emit, hlen_comp, hhold_comp, hmap_comp, hemit_iff, hest1, hclaim1⟩ := hemit
  have hsh_s1 : SHInv w ic0 nc0 (2 * L.es.length) (4 * L.es.length) h₀ W.roots W.created s₁ :=
    partCongrSh_of_mod_ge L W.hib W.hnb W.hsh hwf1 hfr1 fun x hx => by
      rcases hmod1 x hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hin_s1 : HoldsIndexedEdges L.edgeBase L.es s₁.mem :=
    (partCongrEdges_of_agree_buf L fun x hx => by
      by_contra hne; rcases hmod1 x hne with ⟨_, _⟩ | ⟨_, _⟩ <;> omega).1 (djpWitness_edges W hin₀)
  let edgeState1 : ℕ → ℕ := fun i =>
    if ∃ hlt : i < L.es.length, (⟨i, hlt⟩ : Fin L.es.length) ∈ emittedIdx then 1 else edgeState0 i
  have hclaim1' : cRes.count + mcLen0 ≤
      (Finset.univ.filter (fun i : Fin L.es.length => edgeState1 i.val ≠ 0)).card := by
    have heq : Finset.univ.filter (fun i : Fin L.es.length => edgeState1 i.val ≠ 0) =
        Finset.univ.filter
          (fun i : Fin L.es.length => s₁.mem (L.bufBase + 14 * n + i.val) ≠ 0) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      rw [hest1 i.val i.isLt]
    rw [heq]; exact hclaim1
  -- Stages 2–3: collect the newly corrupted edges `M_i` and emit them.
  have hcorr := partRoundFinish_corr_spec L ic0 nc0 mcLen0 cRes.count h₀ W.roots W.created
    edgeState1 s₁ hsh_s1 (hfr1.trans W.hfr) W.hib W.hnb W.hrt hin_s1 hest1
    (fun p hp => let h := W.hent_prop p hp; ⟨h.choose, h.choose_spec.1⟩) hclaim1'
  dsimp only at hcorr
  generalize h_numCorr : (Memory.spec 0).clientResult s₁
    (shCollectCorrupted (h₀, nc0, L.bufBase + 14 * n + L.es.length, 0, 2 * L.es.length)) =
      numCorr at hcorr
  generalize h_s2 : (Memory.spec 0).clientState s₁
    (shCollectCorrupted (h₀, nc0, L.bufBase + 14 * n + L.es.length, 0, 2 * L.es.length)) =
      s₂ at hcorr
  generalize h_mRes : (Memory.spec 0).clientResult s₂
    (partEmitCorrLoop ⟨⟨L.edgeBase, L.bufBase, n, L.es.length⟩, numCorr, mcLen0⟩) = mRes at hcorr
  generalize h_s3 : (Memory.spec 0).clientState s₂
    (partEmitCorrLoop ⟨⟨L.edgeBase, L.bufBase, n, L.es.length⟩, numCorr, mcLen0⟩) = s₃ at hcorr
  obtain ⟨hsafe2, hvh2, hsafe3, hvh3, hfr3, hwf3, hsh_s3, hmc_ge, hmc_diff, hcost23,
    hmod23, _, corrEmitted, hnd_corr, hlen_corr, hhold_corr, _, hest3, hclaim3,
    hcorr_es0, hcorr_uncorr⟩ := hcorr
  dsimp only [edgeState1] at hest3 hcorr_es0 hcorr_uncorr
  -- Each stage leaves the cells outside its writes unchanged.
  have hs3_agree_1 : ∀ x, ¬((L.bufBase + 14 * n ≤ x ∧ x < L.bufBase + 14 * n + 2 * L.es.length) ∨
      (L.bufBase + 14 * n + 6 * L.es.length + 4 * mcLen0 ≤ x ∧
        x < L.bufBase + 14 * n + 6 * L.es.length + 4 * mRes.count)) →
      s₃.mem x = s₁.mem x := fun x hx => by_contra fun hne => hx (hmod23 x hne)
  have hs1_agree_0 : ∀ x, ¬((L.bufBase + 14 * n ≤ x ∧ x < L.bufBase + 14 * n + L.es.length) ∨
      (L.bufBase + 14 * n + 2 * L.es.length + 4 * cEdgeLen0 ≤ x ∧
        x < L.bufBase + 14 * n + 2 * L.es.length + 4 * cRes.count)) →
      s₁.mem x = s.mem x := fun x hx => by_contra fun hne => hx (hmod1 x hne)
  have hagree_s3_buf4n : ∀ x < L.bufBase + 4 * n, s₃.mem x = s.mem x := fun x hx =>
    (hs3_agree_1 x (by omega)).trans (hs1_agree_0 x (by omega))
  -- Stage 4: `partMarkDeadLoop` records `lift_i` and marks `V_i` dead.
  have hmark := partMarkDeadLoop_spec L size cLiftLen0 lift dead0 s₃ hwf3
    (hfr3.trans (hfr1.trans W.hfr)) hsz_le hcl_le
    (fun k => (hagree_s3_buf4n _ (by omega)).trans (W.hverts_mem k.val k.isLt))
    (fun x hx => (hagree_s3_buf4n _ (by omega)).trans (djpWitness_dead W hdead₀ x hx))
  dsimp only at hmark
  generalize h_lRes : (Memory.spec 0).clientResult s₃
    (partMarkDeadLoop ⟨⟨L.bufBase, n⟩, size, cLiftLen0⟩) = lRes at hmark
  generalize h_s4 : (Memory.spec 0).clientState s₃
    (partMarkDeadLoop ⟨⟨L.bufBase, n⟩, size, cLiftLen0⟩) = s₄ at hmark
  obtain ⟨hsafe4, hvh4, hfr4, hwf4, hmod4, hl_eq, hcost4, hlifts, hdead4⟩ := hmark
  have hverts_mem_iff : ∀ x : Fin n, (∃ k : Fin size, lift k = x) ↔ x ∈ V_i := fun x => by
    constructor
    · rintro ⟨k, rfl⟩; rw [← mem_djpVertsList_iff]
      exact List.getElem_mem (by rw [djpVertsList_length, ← hsz_w]; exact k.isLt)
    · intro hx; rw [← mem_djpVertsList_iff] at hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨k, by rw [hsz_w, ← djpVertsList_length]; exact hk⟩, rfl⟩
  have hdead4' : ∀ x : Fin n, s₄.mem (L.bufBase + x.val) = if x ∈ V_i then 1 else dead0 x.val :=
    fun x => by rw [hdead4 x]; simp only [hverts_mem_iff x]
  have hce_le_m : cRes.count ≤ L.es.length := by
    have := (hclaim1.trans (Finset.card_filter_le _ _)).trans_eq (Finset.card_fin _); omega
  -- Stage 5: `partWriteRoundMeta` writes the round's metadata.
  have hmeta := partWriteRoundMeta_spec L numComps size (cRes.count - cEdgeLen0)
    (L.bufBase + 14 * n + 2 * L.es.length + 4 * cEdgeLen0) (L.bufBase + 4 * n + cLiftLen0) s₄ hwf4
    (hfr4.trans (hfr3.trans (hfr1.trans W.hfr))) hnc (L.hfit_end.of_le (by omega))
    (L.hfit_end.of_le (by omega)) (L.hfit_end.of_le (by omega)) (L.hfit_end.of_le (by omega))
  dsimp only at hmeta
  generalize h_s5 : (Memory.spec 0).clientState s₄ (partWriteRoundMeta
    ⟨L.bufBase, n, numComps, size, cRes.count - cEdgeLen0,
      L.bufBase + 14 * n + 2 * L.es.length + 4 * cEdgeLen0, L.bufBase + 4 * n + cLiftLen0⟩) =
    s₅ at hmeta
  obtain ⟨hsafe5, hvh5, hfr5, hwf5, hmod5, hcost5, hm0, hm1, hm2, hm3⟩ := hmeta
  -- The five stages compose into `partRoundFinish`.
  have hsafe : partRoundFinishSafe w d s := by
    rw [partRoundFinishSafe_def]
    simp only [d, PartLayout.toEnv, h_cRes, h_s1, h_numCorr, h_s2, h_s3, h_s4]
    exact ⟨h16, L.hfit_end.of_le (by have := u.isLt; omega), L.hfit_end.of_le (by omega),
      L.hfit_end.of_le (by omega), hce1, L.hfit_end.of_le (by omega),
      L.hfit_end.of_le (by omega), L.hfit_end.of_le (by omega),
      hsafe1, hsafe2, hsafe3, hsafe4, hsafe5⟩
  have hnext_eq : (⟨h₀.itemBase, h₀.nodeBase, 0, h₀.itemCount, h₀.nodeCount,
      h₀.rankThreshold⟩ : SHHandle) =
      ⟨L.itemBase, L.nodeBase, 0, h₀.itemCount, h₀.nodeCount, partRankThreshold⟩ := by
    rw [W.hib, W.hnb, W.hrt]
  obtain ⟨c, hrun, hc⟩ : ∃ c, FramedTriple w s (partRoundFinish d) c Set.univ
      (fun r t => r = ⟨u.val + 1, numComps + 1, cRes.count, lRes.count, mRes.count, tLen',
        ⟨L.itemBase, L.nodeBase, 0, h₀.itemCount, h₀.nodeCount, partRankThreshold⟩⟩ ∧ t = s₅) ∧
      c ≤ 6 * size + 15 * (remDeg n L.offBase s.mem
        (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)) - remDeg n L.offBase s.mem
          (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ W.D.treeVerts W.D.numSteps)) +
        20 * (h₀.itemCount - ic0) + 4 :=
    ⟨_, by
      rw [partRoundFinish_def]; dsimp only [d, PartLayout.toEnv]
      exact FramedTriple.call_eq (FramedTriple.univ_of_realization hvh1 le_rfl h_cRes h_s1)
        subset_rfl <| FramedTriple.call_eq
        (FramedTriple.univ_of_realization hvh2 le_rfl h_numCorr h_s2) subset_rfl <|
        FramedTriple.call_eq (FramedTriple.univ_of_realization hvh3 le_rfl h_mRes h_s3)
        subset_rfl <| FramedTriple.call_eq
        (FramedTriple.univ_of_realization hvh4 le_rfl h_lRes h_s4) subset_rfl <|
        FramedTriple.call_eq (FramedTriple.univ_of_realization hvh5 le_rfl rfl h_s5)
        subset_rfl <| FramedTriple.pure (c := 0) ⟨by rw [hnext_eq], rfl⟩,
    by
      have : (if hitPrev = 0 then size else size - 1) ≤ size := by split_ifs <;> omega
      omega⟩
  obtain ⟨hvh, hcost, -, hres_eq, hst_eq⟩ := framedTriple_iff_realization.mp hrun
  have hs5_agree_4 : ∀ x, ¬((L.bufBase + 6 * n + 3 * numComps ≤ x ∧
      x < L.bufBase + 6 * n + 3 * (numComps + 1)) ∨ x = L.bufBase + 9 * n + numComps) →
      s₅.mem x = s₄.mem x := fun x hx => by_contra fun hne => hx (hmod5 x hne)
  have hs4_agree_3 : ∀ x, ¬((L.bufBase ≤ x ∧ x < L.bufBase + n) ∨
      (L.bufBase + 4 * n + cLiftLen0 ≤ x ∧ x < L.bufBase + 4 * n + (cLiftLen0 + size))) →
      s₄.mem x = s₃.mem x := fun x hx =>
    by_contra fun hne => hx (by rcases hmod4 x hne with h | h; exacts [.inl h, .inr (by omega)])
  have hagree_s5_s : ∀ x, L.bufBase ≤ x → x < L.bufBase + 14 * n →
      ¬(L.bufBase ≤ x ∧ x < L.bufBase + n) →
      ¬(L.bufBase + 4 * n + cLiftLen0 ≤ x ∧ x < L.bufBase + 4 * n + (cLiftLen0 + size)) →
      ¬(L.bufBase + 6 * n + 3 * numComps ≤ x ∧ x < L.bufBase + 6 * n + 3 * (numComps + 1)) →
      x ≠ L.bufBase + 9 * n + numComps → s₅.mem x = s.mem x := fun x hx1 hx2 h1 h2 h3 h4 =>
    (hs5_agree_4 x fun h => h.elim h3 h4).trans ((hs4_agree_3 x fun h => h.elim h1 h2).trans
      ((hs3_agree_1 x (by omega)).trans (hs1_agree_0 x (by omega))))
  have hmod_all : ∀ x, s₅.mem x ≠ s₀.mem x →
      InSHPool ic0 nc0 (2 * L.es.length) (4 * L.es.length)
        ⟨L.itemBase, L.nodeBase, 0, ic0, nc0, partRankThreshold⟩ x ∨
      (L.bufBase ≤ x ∧ x < L.bufBase + 4 * n) ∨
      (L.bufBase + 4 * n + cLiftLen0 ≤ x ∧ x < L.bufBase + 4 * n + (cLiftLen0 + size)) ∨
      (L.bufBase + 6 * n + 3 * numComps ≤ x ∧ x < L.bufBase + 6 * n + 3 * (numComps + 1)) ∨
      x = L.bufBase + 9 * n + numComps ∨
      (L.bufBase + 10 * n + 4 * tLen0 ≤ x ∧ x < L.bufBase + 10 * n + 4 * tLen') ∨
      (L.bufBase + 14 * n ≤ x ∧ x < L.bufBase + 14 * n + 2 * L.es.length) ∨
      (L.bufBase + 14 * n + 2 * L.es.length + 4 * cEdgeLen0 ≤ x ∧
        x < L.bufBase + 14 * n + 2 * L.es.length + 4 * cRes.count) ∨
      (L.bufBase + 14 * n + 6 * L.es.length + 4 * mcLen0 ≤ x ∧
        x < L.bufBase + 14 * n + 6 * L.es.length + 4 * mRes.count) := fun x hx => by
    by_contra hno
    simp only [not_or] at hno
    obtain ⟨hp, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hno
    exact hx <| (hs5_agree_4 x fun h => h.elim h3 h4).trans <|
      (hs4_agree_3 x fun h => h.elim (fun h' => h1 ⟨h'.1, by omega⟩) h2).trans <|
      (hs3_agree_1 x fun h => h.elim h6 h8).trans <|
      (hs1_agree_0 x fun h => h.elim (fun h' => h6 ⟨h'.1, by omega⟩) h7).trans <|
      W.agree_outside_mod hp (fun h => h1 ⟨by omega, h.2⟩) h5
  -- Edge states and claims after the corrupted-edge pass.
  have hdisj_ec : ∀ eIdx : Fin L.es.length, eIdx ∈ emittedIdx → eIdx ∉ corrEmitted :=
    fun eIdx he hc => by
      have h1 := hcorr_es0 eIdx hc
      rw [ite_eq_left ⟨eIdx.isLt, he⟩] at h1
      omega
  have hest_fn : ∀ i < L.es.length, s₅.mem (L.bufBase + 14 * n + i) =
      if ∃ hlt : i < L.es.length, (⟨i, hlt⟩ : Fin L.es.length) ∈ emittedIdx then 1
      else if ∃ hlt : i < L.es.length, (⟨i, hlt⟩ : Fin L.es.length) ∈ corrEmitted then 2
      else edgeState0 i := fun i hi => by
    rw [hs5_agree_4 _ (by omega), hs4_agree_3 _ (by omega), hest3 i hi]
    by_cases h2 : ∃ hlt : i < L.es.length, (⟨i, hlt⟩ : Fin L.es.length) ∈ corrEmitted
    · have h1 : ¬∃ hlt : i < L.es.length, (⟨i, hlt⟩ : Fin L.es.length) ∈ emittedIdx :=
        fun ⟨hlt, hm⟩ => hdisj_ec ⟨i, hlt⟩ hm h2.choose_spec
      simp only [h2, h1, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
  have hclaim_fn : cRes.count + mRes.count ≤ (Finset.univ.filter
      (fun i : Fin L.es.length => s₅.mem (L.bufBase + 14 * n + i.val) ≠ 0)).card := by
    have hfilt_eq :
        Finset.univ.filter (fun i : Fin L.es.length => s₅.mem (L.bufBase + 14 * n + i.val) ≠ 0) =
        Finset.univ.filter
          (fun i : Fin L.es.length => s₃.mem (L.bufBase + 14 * n + i.val) ≠ 0) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hest_fn i.val i.isLt, hest3 i.val i.isLt]
      split_ifs <;> first | exact Iff.rfl | decide
    rw [hfilt_eq]; exact hclaim3
  have hsh_next := shInv_next_round (partCongrSh_of_mod_ge L W.hib W.hnb hsh_s3 hwf5
    (hfr5.trans hfr4) fun x hx => by
      by_cases hx4 : s₅.mem x = s₄.mem x
      · rcases hmod4 x (hx4 ▸ hx) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      · rcases hmod5 x hx4 with ⟨h1, _⟩ | rfl <;> omega) hnc_le
  rw [hnext_eq] at hsh_next
  dsimp only
  dsimp only [d] at hsafe hvh hres_eq hst_eq hcost
  rw [hres_eq, hst_eq]
  refine ⟨hsafe, hvh, rfl, rfl, hce1, hl_eq, hmc_ge, rfl, rfl,
    hfr5.trans (hfr4.trans (hfr3.trans hfr1)), hwf5, hmod_all, hsh_next.1, hsh_next.2,
    hcost.trans hc, hmc_diff, fun x => by rw [hs5_agree_4 _ (by omega)]; exact hdead4' x,
    fun k => by rw [hs5_agree_4 _ (by omega)]; exact hlifts k, hm0, hm1, hm2, hm3,
    W.htree_mem.congr fun x hx1 hx2 => by
      rw [W.htree_len] at hx2
      have := W.htlen; have := W.htlen_le
      exact hagree_s5_s x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    emittedIdx, corrEmitted, compLocal, hnd_emit, hnd_corr, hdisj_ec, hlen_comp, hlen_corr,
    hhold_comp.congr fun x _ hx2 => by
      rw [hlen_comp] at hx2
      rw [hs5_agree_4 _ (by omega), hs4_agree_3 _ (by omega), hs3_agree_1 _ (by omega)],
    hmap_comp,
    hhold_corr.congr fun x _ hx2 => by
      rw [List.length_map, hlen_corr] at hx2
      rw [hs5_agree_4 _ (by omega), hs4_agree_3 _ (by omega)],
    hemit_iff, hest_fn, hclaim_fn,
    fun x => hagree_s5_s _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun hp hsz eIdx he0 => W.hempty_stop rfl hp hsz eIdx he0,
    fun eIdx hc => by have h1 := hcorr_es0 eIdx hc; split_ifs at h1; exact h1,
    fun eIdx he0 hne_em hne_corr s_step hcross => ?_⟩
  have he1 : (if ∃ hlt : eIdx.val < L.es.length, (⟨eIdx.val, hlt⟩ : Fin L.es.length) ∈ emittedIdx
      then 1 else edgeState0 eIdx.val) = 0 := by
    split_ifs with hm
    · exact absurd hm.choose_spec hne_em
    · exact he0
  rcases W.hcut_cov eIdx he0 (fun ⟨hu, hv⟩ => hne_em ((hemit_iff eIdx).mpr ⟨he0, hu, hv⟩))
    ⟨s_step, hcross⟩ with ⟨p, hp, hpe⟩
  have hle := hcorr_uncorr eIdx he1 hne_corr p hp hpe
  have hlt_p : p.1.val < L.es.length := hpe ▸ eIdx.isLt
  have hkw := W.hwpop_fut s_step p hp ⟨hlt_p, by simpa only [hpe] using hcross⟩
  have hprop := (W.hent_prop p hp).choose_spec
  have he_eq : (W.hent_prop p hp).choose = eIdx := Fin.ext (hprop.1.symm.trans hpe)
  rw [hprop.2.1, he_eq] at hle; omega

/-- Full specification of `partRunRound`: initializes DJP from live vertex `u`, runs `partDjpLoop`,
and finalizes emission via `partRoundFinish`, producing a valid `PartitionRoundWitness` and proving
`memoryCost prog s₀ + 2465 * remDeg' + 295 * (2 * m - ic') ≤ 2465 * remDeg + 295 * (2 * m - ic₀) +
6 * r.numVerts + 19`. -/
theorem partRunRound_spec {w n : ℕ} (L : PartLayout w n) (s₀ : Memory.State)
    (dead0 inCur0 edgeState0 : ℕ → ℕ) (numComps cEdgeLen0 cLiftLen0 mcLen0 tLen0 : ℕ)
    (u : Fin n) (h₀ : SHHandle)
    (hfr₀ : s₀.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hib₀ : h₀.itemBase = L.itemBase) (hnb₀ : h₀.nodeBase = L.nodeBase)
    (hrt₀ : h₀.rankThreshold = partRankThreshold)
    (hnc_le : h₀.nodeCount ≤ 2 * h₀.itemCount)
    (hsh₀ : SHInv w h₀.itemCount h₀.nodeCount (2 * L.es.length) (4 * L.es.length) h₀
      [] (fun _ => 0) s₀)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem)
    (hdead₀ : ∀ x < n, s₀.mem (L.bufBase + x) = dead0 x)
    (hincur₀ : ∀ x < n, s₀.mem (L.bufBase + n + x) = inCur0 x)
    (hincur₀_le : ∀ x < n, inCur0 x ≤ numComps)
    (hu_alive : dead0 u.val = 0)
    (hedge₀ : ∀ i < L.es.length, s₀.mem (L.bufBase + 14 * n + i) = edgeState0 i)
    (hsimp_g : IsSimple (edgeEnds (L.es.map IndexedEdge.toWeighted)))
    (hnc_dead : numComps ≤ (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)).card)
    (htLen_dead : tLen0 ≤ (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)).card)
    (hcl_dead : cLiftLen0 ≤
      (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)).card + numComps)
    (hclaimed : cEdgeLen0 + mcLen0 ≤
      (Finset.univ.filter (fun i : Fin L.es.length => edgeState0 i.val ≠ 0)).card)
    (hcap_rem₀ : h₀.itemCount + remDeg n L.offBase s₀.mem
      (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)) ≤ 2 * L.es.length) :
    let m := L.es.length
    let st0 : PartOuterState := ⟨u.val, numComps, cEdgeLen0, cLiftLen0, mcLen0, tLen0, h₀⟩
    let prog := partRunRound (L.toEnv, st0)
    let res := (Memory.spec 0).clientResult s₀ prog
    let s' := (Memory.spec 0).clientState s₀ prog
    let deadSet := Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)
    partRunRoundSafe w (L.toEnv, st0) s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
    res.u = u.val + 1 ∧ res.numComps = numComps + 1 ∧
    cEdgeLen0 ≤ res.cEdgeLen ∧ mcLen0 ≤ res.mcLen ∧
    s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
    (∀ x, s'.mem x ≠ s₀.mem x →
      InSHPool 0 0 (2 * m) (4 * m)
        ⟨L.itemBase, L.nodeBase, 0, 0, 0, partRankThreshold⟩ x ∨
      (L.bufBase ≤ x ∧ x < L.bufBase + 4 * n) ∨
      (L.bufBase + 4 * n + cLiftLen0 ≤ x ∧ x < L.bufBase + 4 * n + res.cLiftLen) ∨
      (L.bufBase + 6 * n + 3 * numComps ≤ x ∧ x < L.bufBase + 6 * n + 3 * (numComps + 1)) ∨
      x = L.bufBase + 9 * n + numComps ∨
      (L.bufBase + 10 * n + 4 * tLen0 ≤ x ∧ x < L.bufBase + 10 * n + 4 * res.tLen) ∨
      (L.bufBase + 14 * n ≤ x ∧ x < L.bufBase + 14 * n + 2 * m) ∨
      (L.bufBase + 14 * n + 2 * m + 4 * cEdgeLen0 ≤ x ∧
        x < L.bufBase + 14 * n + 2 * m + 4 * res.cEdgeLen) ∨
      (L.bufBase + 14 * n + 6 * m + 4 * mcLen0 ≤ x ∧
        x < L.bufBase + 14 * n + 6 * m + 4 * res.mcLen)) ∧
    res.sh.itemBase = L.itemBase ∧ res.sh.nodeBase = L.nodeBase ∧ res.sh.firstRoot = 0 ∧
    res.sh.rankThreshold = partRankThreshold ∧
    h₀.itemCount ≤ res.sh.itemCount ∧ res.sh.nodeCount ≤ 2 * res.sh.itemCount ∧
    SHInv w res.sh.itemCount res.sh.nodeCount (2 * m) (4 * m) res.sh [] (fun _ => 0) s' ∧
    16 * (res.mcLen - mcLen0) ≤ res.sh.itemCount - h₀.itemCount ∧
    res.cEdgeLen + res.mcLen ≤
      (Finset.univ.filter (fun i : Fin m => s'.mem (L.bufBase + 14 * n + i.val) ≠ 0)).card ∧
    ∃ (r : PartitionRoundWitness n) (emittedIdx corrEmitted : List (Fin m))
        (treeIndexed : List (IndexedEdge n)),
      let deadSet' := Finset.univ.filter (fun x : Fin n => s'.mem (L.bufBase + x.val) ≠ 0)
      res.cLiftLen = cLiftLen0 + r.numVerts ∧
      res.tLen = tLen0 + treeIndexed.length ∧
      treeIndexed.length = r.tree.numSteps ∧
      treeIndexed.map IndexedEdge.toWeighted = r.tree.treeEdges ∧
      (∀ e ∈ treeIndexed, ∃ eIdx : Fin m, e = L.es[eIdx.val] ∧ edgeState0 eIdx.val = 0) ∧
      HoldsIndexedEdges (L.bufBase + 10 * n + 4 * tLen0) treeIndexed s'.mem ∧
      emittedIdx.Nodup ∧ corrEmitted.Nodup ∧
      (∀ eIdx : Fin m, eIdx ∈ emittedIdx → eIdx ∉ corrEmitted) ∧
      r.compLocal.length = res.cEdgeLen - cEdgeLen0 ∧
      corrEmitted.length = res.mcLen - mcLen0 ∧
      r.corrEdges = corrEmitted.map (fun eIdx => L.es[eIdx.val]'eIdx.isLt) ∧
      HoldsIndexedEdges (L.bufBase + 14 * n + 2 * m + 4 * cEdgeLen0) r.compLocal s'.mem ∧
      r.compGlobal = emittedIdx.map (fun eIdx => L.es[eIdx.val]'eIdx.isLt) ∧
      HoldsIndexedEdges (L.bufBase + 14 * n + 6 * m + 4 * mcLen0) r.corrEdges s'.mem ∧
      (∀ k : Fin r.numVerts, s'.mem (L.bufBase + 4 * n + cLiftLen0 + k.val) = (r.lift k).val) ∧
      s'.mem (L.bufBase + 6 * n + 3 * numComps) = r.numVerts ∧
      s'.mem (L.bufBase + 6 * n + 3 * numComps + 1) = r.compLocal.length ∧
      s'.mem (L.bufBase + 6 * n + 3 * numComps + 2) = L.bufBase + 14 * n + 2 * m + 4 * cEdgeLen0 ∧
      s'.mem (L.bufBase + 9 * n + numComps) = L.bufBase + 4 * n + cLiftLen0 ∧
      r.tree.root = u ∧ u ∈ r.verts ∧ r.verts.card = r.numVerts ∧
      1 ≤ r.numVerts ∧ r.numVerts ≤ L.maxsize ∧
      (1 ≤ r.compLocal.length → r.numVerts ≤ 2 * r.compLocal.length) ∧
      Function.Injective r.lift ∧
      IsSimple (edgeEnds (r.compLocal.map IndexedEdge.toWeighted)) ∧
      (∀ e ∈ r.compGlobal, e.u ∈ r.verts ∧ e.v ∈ r.verts) ∧
      r.tree.treeEdges.Subperm (r.compGlobal.map IndexedEdge.toWeighted) ∧
      (∀ x : Fin n, s'.mem (L.bufBase + x.val) = if x ∈ r.verts then 1 else dead0 x.val) ∧
      (∀ x : Fin n, x ∈ r.verts → s'.mem (L.bufBase + n + x.val) = numComps + 1) ∧
      (∀ x : Fin n, x ∉ r.verts → s'.mem (L.bufBase + n + x.val) = inCur0 x.val) ∧
      (∀ i < m, s'.mem (L.bufBase + 14 * n + i) =
        if ∃ hlt : i < m, (⟨i, hlt⟩ : Fin m) ∈ emittedIdx then 1
        else if ∃ hlt : i < m, (⟨i, hlt⟩ : Fin m) ∈ corrEmitted then 2
        else edgeState0 i) ∧
      (∀ eIdx : Fin m, eIdx ∈ emittedIdx ↔
        edgeState0 eIdx.val = 0 ∧ (L.es[eIdx.val]'eIdx.isLt).u ∈ r.verts ∧
          (L.es[eIdx.val]'eIdx.isLt).v ∈ r.verts) ∧
      (∀ eIdx ∈ corrEmitted, edgeState0 eIdx.val = 0) ∧
      res.tLen ≤ deadSet'.card ∧ res.cLiftLen ≤ deadSet'.card + (numComps + 1) ∧
      numComps + 1 ≤ deadSet'.card ∧
      res.sh.itemCount + remDeg n L.offBase s'.mem deadSet' ≤ 2 * m ∧
      (r.verts ∩ deadSet).card ≤ 1 ∧
      (L.maxsize ≤ r.verts.card ∨ (r.verts ∩ deadSet).Nonempty ∨
        (∀ eIdx : Fin m, edgeState0 eIdx.val = 0 →
          ¬((L.es[eIdx.val]'eIdx.isLt).u ∈ r.verts ↔
            (L.es[eIdx.val]'eIdx.isLt).v ∉ r.verts))) ∧
      (∀ eIdx : Fin m, edgeState0 eIdx.val = 0 → eIdx ∉ emittedIdx → eIdx ∉ corrEmitted →
        ∀ s_step : Fin r.tree.numSteps,
          ((L.es[eIdx.val]'eIdx.isLt).u ∈ r.tree.treeVerts s_step.val ↔
            (L.es[eIdx.val]'eIdx.isLt).v ∉ r.tree.treeVerts s_step.val) →
          r.tree.wPop s_step ≤ (L.es[eIdx.val]'eIdx.isLt).weight) ∧
      (∀ x ∈ r.verts, x ∈ deadSet →
        ∃ hpos : 0 < r.tree.numSteps,
          x = r.tree.vOut ⟨r.tree.numSteps - 1, Nat.sub_lt hpos Nat.one_pos⟩) ∧
      memoryCost prog s₀ + 2465 * remDeg n L.offBase s'.mem deadSet' +
        295 * (2 * m - res.sh.itemCount) ≤
        2465 * remDeg n L.offBase s₀.mem deadSet + 295 * (2 * m - h₀.itemCount) +
          6 * r.numVerts + 19 := by
  let st0 : PartOuterState := ⟨u.val, numComps, cEdgeLen0, cLiftLen0, mcLen0, tLen0, h₀⟩
  let deadSet : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)
  have h16 := L.h16; have hn_pos := L.hn_pos
  have hu_not_dead : u ∉ deadSet := by simp [deadSet, hu_alive]
  have hnc : numComps < n :=
    hnc_dead.trans_lt (by simpa using Finset.card_lt_univ_of_notMem hu_not_dead)
  have hincur_ne : ∀ x < n, inCur0 x ≠ numComps + 1 := fun x hx h => by
    have := hincur₀_le x hx; omega
  have hcid_fit : Fits w (numComps + 1) := L.hfit_end.of_le (by omega)
  have hsimp_e : ∀ e : Fin L.es.length, (L.es[e.val]'e.isLt).u ≠ (L.es[e.val]'e.isLt).v :=
    fun e => by
      have hdiag := ((isSimple_iff _).mp hsimp_g).1 ⟨e.val, by simp⟩
      simpa [edgeEnds, IndexedEdge.toWeighted, Sym2.mk_isDiag_iff] using hdiag
  -- Stage 1: `partRoundInit` seeds the DJP tree at `u`.
  have hinit := partRoundInit_spec L dead0 inCur0 edgeState0 (numComps + 1) h₀.itemCount
    h₀.nodeCount tLen0 u h₀ s₀ hfr₀ hib₀ hnb₀ hrt₀ rfl hsh₀ hcsr₀ hin₀ hincur₀
    hincur_ne hcid_fit hu_alive hedge₀ hsimp_e htLen_dead hcap_rem₀
  dsimp only at hinit
  generalize h_h1 : (Memory.spec 0).clientResult s₀
    (partRoundInit ⟨L.toEnv, numComps + 1, u.val, h₀⟩) = h₁ at hinit
  generalize h_s1 : (Memory.spec 0).clientState s₀
    (partRoundInit ⟨L.toEnv, numComps + 1, u.val, h₀⟩) = s₁ at hinit
  obtain ⟨hsafe_in, hvh_in, -, -, W₀, hpot_in⟩ := hinit
  -- Stage 2: `partDjpLoop` grows the tree until it stops (`cont = 0`).
  have hloop := partDjpLoop_spec L s₀ dead0 inCur0 edgeState0 (numComps + 1) h₀.itemCount
    h₀.nodeCount tLen0 u hcsr₀ hin₀ hdead₀ hedge₀ hincur_ne hcid_fit hsimp_e h₁ s₁ W₀
  dsimp only at hloop
  generalize h_st1 : (Memory.spec 0).clientResult s₁
    (partDjpLoop ⟨L.toEnv, numComps + 1, tLen0, h₁⟩) = st1 at hloop
  generalize h_s2 : (Memory.spec 0).clientState s₁
    (partDjpLoop ⟨L.toEnv, numComps + 1, tLen0, h₁⟩) = s₂ at hloop
  obtain ⟨hsafe_lp, hvh_lp, hcont, -, -, W, hpot_lp⟩ := hloop
  obtain ⟨_, hitPrev, size, tLen', h_end⟩ := st1
  dsimp only at hcont; subst hcont
  let V_i := W.D.treeVerts W.D.numSteps
  have hsz : size = W.D.numSteps + 1 := W.hsize
  have hcard_Vi : V_i.card = size := (djpVerts_card W.D W.D.numSteps le_rfl).trans hsz.symm
  have hu_in_Vi : u ∈ V_i := mem_djpVerts_mono W.D.root W.D.vOut (Nat.zero_le _)
    (Finset.mem_singleton.mpr W.hroot.symm)
  -- The round meets the dead set in at most its last vertex, so `deadSet ∪ V_i` counts it.
  have hinter_le : (V_i ∩ deadSet).card ≤ 1 := by
    rw [W.card_inter_dead]; split_ifs <;> omega
  have hunion := Finset.card_union_add_card_inter deadSet V_i
  rw [Finset.inter_comm] at hunion
  have hunion_le : (deadSet ∪ V_i).card ≤ n := by simpa using Finset.card_le_univ (deadSet ∪ V_i)
  have hdead_lt : deadSet.card < (deadSet ∪ V_i).card := Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
      ⟨u, Finset.mem_union_right _ hu_in_Vi, hu_not_dead⟩)
  have hnc_dead' : numComps ≤ deadSet.card := hnc_dead
  have hcl_dead' : cLiftLen0 ≤ deadSet.card + numComps := hcl_dead
  have htl_dead' : tLen' ≤ deadSet.card + W.D.numSteps := W.htlen_dead
  have hcl_le : cLiftLen0 + size ≤ 2 * n := by omega
  -- Stage 3: `partRoundFinish` emits the component and resets the Soft Heap.
  have hfin := partRoundFinish_spec L s₀ dead0 inCur0 edgeState0 h₀.itemCount h₀.nodeCount tLen0 u
    numComps cEdgeLen0 cLiftLen0 mcLen0 tLen0 h₀ h_end hitPrev size tLen' s₂ W hcsr₀ hin₀ hdead₀
    hedge₀ hincur_ne hsimp_e hnc hnc_le hcl_le hclaimed
  dsimp only at hfin
  generalize h_res : (Memory.spec 0).clientResult s₂
    (partRoundFinish ⟨L.toEnv, st0, h₀.nodeCount, ⟨0, hitPrev, size, tLen', h_end⟩⟩) = res at hfin
  generalize h_s3 : (Memory.spec 0).clientState s₂
    (partRoundFinish ⟨L.toEnv, st0, h₀.nodeCount, ⟨0, hitPrev, size, tLen', h_end⟩⟩) = s₃ at hfin
  obtain ⟨hsafe_fn, hvh_fn, hres1, hres21, hce_le, hl_eq, hmc_ge, htl_res, hhn_res,
    hfr_fn, hwf_fn, hmod_fn, hnc_next, hsh_next, hcost_fn, hmc_diff, hdead_fn, hlifts_fn,
    hm0, hm1, hm2, hm3, htree_fn, emittedIdx, corrEmitted, compLocal, hnd_em, hnd_cr, hdisj_ec,
    hlen_cp, hlen_cr, hhold_cp, hmap_cp, hhold_cr, hemit_iff, hest_fn, hclaim_fn,
    hincur_fn, hempty_fn, hcorr_es0, huncorr_fn⟩ := hfin
  -- The three stages compose into `partRunRound`.
  have hsafe : partRunRoundSafe w (L.toEnv, st0) s₀ := by
    rw [partRunRoundSafe_def]; dsimp only [st0]; rw [h_h1, h_s1, h_st1, h_s2]
    exact ⟨h16, hcid_fit, hsafe_in, hsafe_lp, hsafe_fn⟩
  have hrun : FramedTriple w s₀ (partRunRound (L.toEnv, st0))
      (memoryCost (partRoundInit ⟨L.toEnv, numComps + 1, u.val, h₀⟩) s₀ +
        (memoryCost (partDjpLoop ⟨L.toEnv, numComps + 1, tLen0, h₁⟩) s₁ +
          memoryCost (partRoundFinish ⟨L.toEnv, st0, h₀.nodeCount,
            ⟨0, hitPrev, size, tLen', h_end⟩⟩) s₂)) Set.univ fun r t => r = res ∧ t = s₃ := by
    rw [partRunRound_def]; dsimp only [st0]
    exact FramedTriple.call_eq (FramedTriple.univ_of_realization hvh_in le_rfl h_h1 h_s1)
      subset_rfl <| FramedTriple.call_eq
      (FramedTriple.univ_of_realization hvh_lp le_rfl h_st1 h_s2) subset_rfl <|
      FramedTriple.univ_of_realization hvh_fn le_rfl h_res h_s3
  obtain ⟨hvh, hcost, -, hres_eq, hst_eq⟩ := framedTriple_iff_realization.mp hrun
  have hmod_all : ∀ x, s₃.mem x ≠ s₀.mem x →
      InSHPool 0 0 (2 * L.es.length) (4 * L.es.length)
        ⟨L.itemBase, L.nodeBase, 0, 0, 0, partRankThreshold⟩ x ∨ _ := fun x hx =>
    (hmod_fn x hx).imp_left fun hp => by unfold InSHPool at hp ⊢; dsimp only at hp ⊢; omega
  -- The CSR offsets lie below the Soft-Heap pool, so `remDeg` is read off `s₀` throughout.
  have hrem₂ : ∀ S, remDeg n L.offBase s₂.mem S = remDeg n L.offBase s₀.mem S :=
    fun S => remDeg_congr S fun k hk => W.agree_outside_mod
      (fun hp => by have := L.inSHPool_lt_bufBase rfl rfl hp; have := L.csr_lt_itemBase; omega)
      (fun _ => by have := L.csr_lt_itemBase; have := L.hit_nd; have := L.hnd_buf; omega)
      (fun _ => by have := L.csr_lt_itemBase; have := L.hit_nd; have := L.hnd_buf; omega)
  have hrem₃ : ∀ S, remDeg n L.offBase s₃.mem S = remDeg n L.offBase s₀.mem S :=
    fun S => remDeg_congr S fun k hk => by_contra fun hne => by
      have := L.csr_lt_itemBase; have := L.hit_nd; have := L.hnd_buf
      rcases hmod_all _ hne with hp | h
      · have := L.inSHPool_lt_bufBase rfl rfl hp; omega
      · omega
  have hdeadSet' : Finset.univ.filter (fun x : Fin n => s₃.mem (L.bufBase + x.val) ≠ 0) =
      deadSet ∪ V_i := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hdead_fn x]
    by_cases hx : x ∈ V_i <;> simp [hx, V_i, deadSet]
  -- Amortized cost: the round's potential drop pays for the DJP stages, and `partRoundFinish`
  -- is paid by the dropped `remDeg` and the Soft-Heap items it inserted.
  have hcost_total : memoryCost (partRunRound (L.toEnv, st0)) s₀ +
      2465 * remDeg n L.offBase s₀.mem (deadSet ∪ V_i) +
      295 * (2 * L.es.length - h_end.itemCount) ≤
      2465 * remDeg n L.offBase s₀.mem deadSet + 295 * (2 * L.es.length - h₀.itemCount) +
        6 * size + 19 := by
    have hR := remDeg_anti (n := n) (offBase := L.offBase) (mem := s₀.mem)
      (Finset.subset_union_left (s₁ := deadSet) (s₂ := V_i))
    have hic_ge : h₀.itemCount ≤ h_end.itemCount := W.hic_ge
    have hic_le : h_end.itemCount ≤ 2 * L.es.length := W.hic_le
    have hic₀_le : h₀.itemCount ≤ 2 * L.es.length := hsh₀.ic_max
    dsimp only [djpPot] at hpot_in hpot_lp
    dsimp only [deadSet, V_i] at hR ⊢
    simp only [hrem₂, ↓reduceIte, add_zero] at hpot_lp hcost_fn
    rw [← Nat.cast_le (α := ℚ)] at hcost hcost_fn ⊢
    push_cast [hR, hic_ge, hic_le, hic₀_le] at hcost hcost_fn hpot_in hpot_lp ⊢
    linarith only [hcost, hcost_fn, hpot_in, hpot_lp, totalPhi_nonneg partRankThreshold W.roots,
      (Nat.cast_nonneg _ : (0 : ℚ) ≤ (forestItems W.roots).length)]
  have htree_sub : W.D.treeEdges.Subperm
      ((emittedIdx.map fun eIdx => L.es[eIdx.val]'eIdx.isLt).map IndexedEdge.toWeighted) := by
    refine (djp_treeEdges_nodup W.D).subperm fun ew hew => ?_
    obtain ⟨s_step, -, rfl⟩ := List.mem_map.mp hew
    rw [← W.htree_w] at hew
    obtain ⟨ei, hei, hei_w⟩ := List.mem_map.mp hew
    obtain ⟨eIdx, rfl, he0⟩ := W.htree_src ei hei
    have huv := W.D.mem_treeVerts_of_edge s_step; rw [← hei_w] at huv
    have he_em : eIdx ∈ emittedIdx := (hemit_iff eIdx).mpr
      ⟨he0, mem_djpVerts_mono W.D.root W.D.vOut s_step.isLt huv.1,
        mem_djpVerts_mono W.D.root W.D.vOut s_step.isLt huv.2⟩
    exact hei_w ▸ List.mem_map_of_mem (List.mem_map_of_mem he_em)
  have hlen_tree : W.D.numSteps ≤ compLocal.length := by
    have h1 := htree_sub.length_le; have h2 := congrArg List.length hmap_cp
    simp only [DynamicDJPTree.treeEdges, List.length_map, List.length_finRange] at h1 h2; omega
  let r : PartitionRoundWitness n :=
    { tree := W.D, numVerts := size,
      lift := fun k => (djpVertsList W.D)[k.val]'(by rw [djpVertsList_length, ← hsz]; exact k.isLt)
      compLocal := compLocal, corrEdges := corrEmitted.map fun eIdx => L.es[eIdx.val]'eIdx.isLt }
  have hglobal : r.compGlobal = emittedIdx.map (fun eIdx => L.es[eIdx.val]'eIdx.isLt) := hmap_cp
  have hcomp_simp : IsSimple (edgeEnds (r.compLocal.map IndexedEdge.toWeighted)) := by
    refine compactVertices_isSimple (lift := r.lift) hglobal ?_
    rw [isSimple_iff] at hsimp_g ⊢
    refine ⟨fun i => ?_, fun i₁ i₂ hij => ?_⟩
    · have hi : i.val < emittedIdx.length := by simpa using i.isLt
      simpa [edgeEnds, List.getElem_map, IndexedEdge.toWeighted] using
        hsimp_g.1 ⟨(emittedIdx[i.val]'hi).val, by simp⟩
    · have hi1 : i₁.val < emittedIdx.length := by simpa using i₁.isLt
      have hi2 : i₂.val < emittedIdx.length := by simpa using i₂.isLt
      have hsame : edgeEnds (L.es.map IndexedEdge.toWeighted)
            ⟨(emittedIdx[i₁.val]'hi1).val, by simp⟩ =
          edgeEnds (L.es.map IndexedEdge.toWeighted) ⟨(emittedIdx[i₂.val]'hi2).val, by simp⟩ := by
        simpa [edgeEnds, List.getElem_map, IndexedEdge.toWeighted] using hij
      exact Fin.ext (hnd_em.getElem_inj_iff.mp (Fin.ext (by
        simpa using congrArg Fin.val (hsimp_g.2 hsame))))
  dsimp only
  dsimp only [st0] at hsafe hvh hres_eq hst_eq hcost_total
  rw [hres_eq, hst_eq, hhn_res, hl_eq, htl_res, hdeadSet', hrem₃]
  refine ⟨hsafe, hvh, hres1, hres21, hce_le, hmc_ge, hfr_fn.trans (W.hfr.trans hfr₀.symm),
    hwf_fn, hmod_all, rfl, rfl, rfl, rfl, W.hic_ge, hnc_next, hsh_next, hmc_diff, hclaim_fn,
    r, emittedIdx, corrEmitted, W.treeIndexed, rfl, by rw [W.htree_len]; exact W.htlen,
    W.htree_len, W.htree_w, W.htree_src, htree_fn, hnd_em, hnd_cr, hdisj_ec, hlen_cp, hlen_cr,
    rfl, hhold_cp, hglobal, hhold_cr, hlifts_fn, hm0, hm1.trans hlen_cp.symm, hm2, hm3,
    W.hroot, hu_in_Vi, hcard_Vi, show 1 ≤ size by omega, W.hsize_le,
    show 1 ≤ compLocal.length → size ≤ 2 * compLocal.length from fun _ => by omega,
    fun a b hab => Fin.ext ((djpVertsList_nodup W.D).getElem_inj_iff.mp hab),
    hcomp_simp, fun e he => by
      rw [hglobal, List.mem_map] at he; obtain ⟨eIdx, he_in, rfl⟩ := he
      exact ((hemit_iff eIdx).mp he_in).2,
    hglobal ▸ htree_sub, hdead_fn, fun x hx => by rw [hincur_fn x]; exact (W.hincur_in x hx).1,
    fun x hx => by rw [hincur_fn x]; exact W.hincur_out x hx, hest_fn, hemit_iff, hcorr_es0,
    by omega, by omega, by omega, by rw [← hrem₂]; exact W.hcap_rem, hinter_le, ?_, huncorr_fn,
    fun x hx hx_dead => let hsd := W.hstop_dead x hx (Finset.mem_filter.mp hx_dead).2
      ⟨hsd.2.2.1, hsd.2.2.2 hsd.2.2.1⟩, hcost_total⟩
  rcases le_or_gt L.maxsize size with hmax | hmax
  · exact .inl (hmax.trans hcard_Vi.ge)
  by_cases hp0 : hitPrev = 0
  · exact .inr (.inr (hempty_fn hp0 hmax))
  · exact .inr (.inl (Finset.card_pos.mp (show 0 < (V_i ∩ deadSet).card by
      rw [W.card_inter_dead]; simp [hp0])))

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
