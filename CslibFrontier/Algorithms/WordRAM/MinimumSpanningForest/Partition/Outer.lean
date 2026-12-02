/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.OuterRound
public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.Components
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.Perm

/-!
# Outer Loop and Top-Level `Partition` Specification

Steps toward Theorem 5.8 of [PettieRamachandran2002] (#8624), verifying the outer vertex-scan loop
(`partOuterStep` / `partRunOuterLoop`) using a pure `ℕ` amortized potential bound
(`FramedTriple.iterate_state_potential`), the remaining-edge loop (`partRunRemLoop`), and the full
top-level `partitionProg_spec` connecting `partSetup`, `partRunOuterLoop`, `partRunRemLoop`, and
`connectedComponentsProg` to the conglomerate-MSF and decision-tree depth guarantees in
`Partition.Bridges` (§3.1, p. 20; §3.2, pp. 21–22; §5.1, pp. 25–26).

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partitionProg_spec`: full specification of
  `partitionProg` establishing safety, framing below `s.frontier`, `O(m + n)` memory cost
  (`≤ 6000 * (m + n)`), `|M_C| ≤ m / 8`, edge-list partitioning, and the `PartitionRoundWitness`
  and conglomerate invariants consumed by `Partition.Bridges`.

## References

* [S. Pettie and V. Ramachandran, *An Optimal Minimum Spanning Tree
  Algorithm*][PettieRamachandran2002]
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Query.MinimumSpanningForest
open Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap
open PartitionRoundWitness (prevVerts mem_prevVerts)

private theorem list_take_sum_add_le {α : Type*} (f : α → ℕ) (xs : List α) (i : ℕ)
    (hi : i < xs.length) :
    ((xs.take i).map f).sum + f (xs[i]'hi) ≤ (xs.map f).sum := by
  have h := congrArg (fun l => (l.map f).sum) (List.take_append_drop (i + 1) xs)
  simp only [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero] at h
  omega

/-- An index into `l ++ [x]` is an index into `l` or the position of `x`. -/
private theorem getElem_append_singleton_cases {α : Type*} {l : List α} {x : α} {i : ℕ}
    (hi : i < (l ++ [x]).length) :
    (∃ h : i < l.length, (l ++ [x])[i] = l[i]) ∨ (i = l.length ∧ (l ++ [x])[i] = x) := by
  rcases Nat.lt_or_ge i l.length with h | h
  · exact .inl ⟨h, List.getElem_append_left h⟩
  · obtain rfl : i = l.length := by
      simp only [List.length_append, List.length_singleton] at hi; omega
    exact .inr ⟨rfl, by simp⟩

/-- Appending a round leaves the vertices before an existing index unchanged. -/
private theorem prevVerts_append_singleton {n : ℕ} {rounds : List (PartitionRoundWitness n)}
    {r : PartitionRoundWitness n} {i : ℕ} (hi : i ≤ rounds.length) :
    prevVerts (rounds ++ [r]) i = prevVerts rounds i := by
  ext x; simp only [mem_prevVerts]
  refine ⟨fun ⟨j, hji, hx⟩ => ⟨⟨j, by omega⟩, hji,
      by rwa [List.getElem_append_left (by omega)] at hx⟩,
    fun ⟨j, hji, hx⟩ => ⟨⟨j, by simp only [List.length_append]; omega⟩, hji,
      by rwa [List.getElem_append_left j.isLt]⟩⟩

private theorem mem_prevVerts_length {n : ℕ} {rounds : List (PartitionRoundWitness n)}
    {x : Fin n} : x ∈ prevVerts rounds rounds.length ↔ ∃ r ∈ rounds, x ∈ r.verts := by
  simp only [mem_prevVerts, List.mem_iff_getElem]
  exact ⟨fun ⟨j, _, hx⟩ => ⟨_, ⟨j, j.isLt, rfl⟩, hx⟩,
    fun ⟨_, ⟨j, hj, h⟩, hx⟩ => ⟨⟨j, hj⟩, hj, h ▸ hx⟩⟩

/-- Memory region modified by the outer loop: the Soft-Heap pool and workspace buffer. -/
private abbrev outerModSet {w n : ℕ} (L : PartLayout w n) : Set ℕ :=
  {x | InSHPool 0 0 (2 * L.es.length) (4 * L.es.length)
      ⟨L.itemBase, L.nodeBase, 0, 0, 0, partRankThreshold⟩ x ∨
    (L.bufBase ≤ x ∧ x < L.bufBase + (14 * n + 14 * L.es.length))}

/-- Vertices marked dead in the workspace `dead` array of `mem`. -/
private abbrev deadVerts {w n : ℕ} (L : PartLayout w n) (mem : ℕ → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => mem (L.bufBase + x.val) ≠ 0

/-- Input edges whose workspace `edgeState` flag equals `v`, in input order. -/
private abbrev edgeSlice {w n : ℕ} (L : PartLayout w n) (mem : ℕ → ℕ) (v : ℕ) :
    List (IndexedEdge n) :=
  ((List.finRange L.es.length).filter fun i =>
      decide (mem (L.bufBase + 14 * n + i.val) = v)).map fun i => L.es[i.val]'i.isLt

/-- Modifications within `outerModSet L` leave all cells below `L.itemBase` unchanged. -/
private theorem outerModSet_agree_below_itemBase {w n : ℕ} {L : PartLayout w n}
    {s₀ s : Memory.State} (hfr₀ : s₀.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hmod : Memory.Modifies (outerModSet L) s₀ s) :
    ∀ x < L.itemBase, s.mem x = s₀.mem x := fun x hx =>
  have := L.hit_nd; have := L.hnd_buf
  hmod.mem_eq_of_not_mem (by omega) fun hm => hm.elim
    (fun hp => by have := L.inSHPool_lt_bufBase rfl rfl hp; omega) (by omega)

/-- Extending the set of edges carrying flag `v` by a disjoint duplicate-free index list appends
those edges up to permutation. -/
private theorem edgeSlice_perm_append {w n : ℕ} {L : PartLayout w n} {m₁ m₂ : ℕ → ℕ} {v : ℕ}
    {added : List (Fin L.es.length)} (hnd : added.Nodup)
    (hdisj : ∀ i ∈ added, m₁ (L.bufBase + 14 * n + i.val) ≠ v)
    (hiff : ∀ i : Fin L.es.length,
      m₂ (L.bufBase + 14 * n + i.val) = v ↔ m₁ (L.bufBase + 14 * n + i.val) = v ∨ i ∈ added) :
    (edgeSlice L m₁ v ++ added.map fun i => L.es[i.val]'i.isLt).Perm (edgeSlice L m₂ v) := by
  rw [edgeSlice, edgeSlice, ← List.map_append]
  refine ((List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨(List.nodup_finRange _).filter _,
    hnd, fun x hx _ hy h => by subst h; simp [hdisj x hy] at hx⟩)
    ((List.nodup_finRange _).filter _)).mpr fun i => by simp [hiff]).map _

/-- An edge `e` is not internal to round `q` and respects every DJP pop weight along `q`'s tree. -/
private abbrev RoundBorder {n : ℕ} (q : PartitionRoundWitness n) (e : WeightedEdge n ℕ) : Prop :=
  ¬(e.u ∈ q.verts ∧ e.v ∈ q.verts) ∧
  ∀ s_step : Fin q.tree.numSteps,
    (e.u ∈ q.tree.treeVerts s_step.val ↔ e.v ∉ q.tree.treeVerts s_step.val) →
    q.tree.wPop s_step ≤ e.weight

private structure OuterInvWitness {w n : ℕ} (L : PartLayout w n)
    (t : ℕ) (a : PartOuterState) (s : Memory.State) where
  rounds : List (PartitionRoundWitness n)
  treeIndexedAll : List (IndexedEdge n)
  ha_u : a.u = t
  hrounds_len : rounds.length = a.numComps
  hfr : s.frontier = L.bufBase + (14 * n + 14 * L.es.length)
  hhib : a.sh.itemBase = L.itemBase
  hhnb : a.sh.nodeBase = L.nodeBase
  hhrt : a.sh.rankThreshold = partRankThreshold
  hhnc : a.sh.nodeCount ≤ 2 * a.sh.itemCount
  hsh : SHInv w a.sh.itemCount a.sh.nodeCount (2 * L.es.length) (4 * L.es.length) a.sh
    [] (fun _ => 0) s
  hdead_cov : ∀ x < t, s.mem (L.bufBase + x) ≠ 0
  hdead_iff : ∀ x : Fin n, s.mem (L.bufBase + x.val) ≠ 0 ↔ ∃ r ∈ rounds, x ∈ r.verts
  hincur_le : ∀ x < n, s.mem (L.bufBase + n + x) ≤ a.numComps
  hedge_le : ∀ i : Fin L.es.length, s.mem (L.bufBase + 14 * n + i.val) ≤ 2
  hem_perm : (rounds.flatMap PartitionRoundWitness.compGlobal).Perm (edgeSlice L s.mem 1)
  hcr_perm : (rounds.flatMap PartitionRoundWitness.corrEdges).Perm (edgeSlice L s.mem 2)
  hcEdgeLen : a.cEdgeLen = (rounds.map fun r => r.compLocal.length).sum
  hcLiftLen : a.cLiftLen = (rounds.map PartitionRoundWitness.numVerts).sum
  hcl_dead : a.cLiftLen ≤ (deadVerts L s.mem).card + a.numComps
  hnc_dead : a.numComps ≤ (deadVerts L s.mem).card
  hmcLen : a.mcLen = (rounds.flatMap PartitionRoundWitness.corrEdges).length
  hmc_bound : 16 * a.mcLen ≤ a.sh.itemCount
  hmc_mem : HoldsIndexedEdges (L.bufBase + 14 * n + 6 * L.es.length)
    (rounds.flatMap PartitionRoundWitness.corrEdges) s.mem
  htLen : a.tLen = treeIndexedAll.length
  htLen_dead : a.tLen ≤ (deadVerts L s.mem).card
  htree_w : treeIndexedAll.map IndexedEdge.toWeighted =
    rounds.flatMap (fun r => r.tree.treeEdges)
  htree_mem : HoldsIndexedEdges (L.bufBase + 10 * n) treeIndexedAll s.mem
  hcap_rem : a.sh.itemCount + remDeg n L.offBase s.mem (deadVerts L s.mem) ≤ 2 * L.es.length
  hclaim_card : a.cEdgeLen + a.mcLen ≤
    (Finset.univ.filter (fun i : Fin L.es.length => s.mem (L.bufBase + 14 * n + i.val) ≠ 0)).card
  hmeta : ∀ i : Fin rounds.length,
    let r := rounds[i.val]'i.isLt
    let cEdgeBase := s.mem (L.bufBase + 6 * n + 3 * i.val + 2)
    let cLiftBase := s.mem (L.bufBase + 9 * n + i.val)
    s.mem (L.bufBase + 6 * n + 3 * i.val) = r.numVerts ∧
    s.mem (L.bufBase + 6 * n + 3 * i.val + 1) = r.compLocal.length ∧
    cEdgeBase = L.bufBase + 14 * n + 2 * L.es.length +
      4 * ((rounds.take i.val).map fun q => q.compLocal.length).sum ∧
    cLiftBase = L.bufBase + 4 * n +
      ((rounds.take i.val).map PartitionRoundWitness.numVerts).sum ∧
    HoldsIndexedEdges cEdgeBase r.compLocal s.mem ∧
    (∀ k : Fin r.numVerts, s.mem (cLiftBase + k.val) = (r.lift k).val) ∧
    r.verts.card = r.numVerts ∧ 1 ≤ r.numVerts ∧ r.numVerts ≤ L.maxsize ∧
    (1 ≤ r.compLocal.length → r.numVerts ≤ 2 * r.compLocal.length) ∧
    Function.Injective r.lift ∧
    IsSimple (edgeEnds (r.compLocal.map IndexedEdge.toWeighted)) ∧
    (∀ e ∈ r.compGlobal, e.u ∈ r.verts ∧ e.v ∈ r.verts) ∧
    r.tree.treeEdges.Subperm (r.compGlobal.map IndexedEdge.toWeighted) ∧
    (r.verts ∩ prevVerts rounds i.val).card ≤ 1 ∧
    (∀ x ∈ r.verts, x ∈ prevVerts rounds i.val →
      ∃ hpos : 0 < r.tree.numSteps,
        x = r.tree.vOut ⟨r.tree.numSteps - 1, Nat.sub_lt hpos Nat.one_pos⟩)
  hstop : ∀ i : Fin rounds.length,
    L.maxsize ≤ (rounds[i.val]'i.isLt).verts.card ∨
    ((rounds[i.val]'i.isLt).verts ∩ prevVerts rounds i.val).Nonempty ∨
    ((∀ j : Fin rounds.length, j ≠ i →
      ¬((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∧
      ∀ eIdx : Fin L.es.length, s.mem (L.bufBase + 14 * n + eIdx.val) = 0 →
        (L.es[eIdx.val]'eIdx.isLt).u ∉ (rounds[i.val]'i.isLt).verts ∧
        (L.es[eIdx.val]'eIdx.isLt).v ∉ (rounds[i.val]'i.isLt).verts)
  huncorr : ∀ q ∈ rounds, ∀ eIdx : Fin L.es.length, s.mem (L.bufBase + 14 * n + eIdx.val) = 0 →
    RoundBorder q (L.es[eIdx.val]'eIdx.isLt).toWeighted
  huncorr_tree : rounds.Pairwise fun q r => ∀ e ∈ r.tree.treeEdges, RoundBorder q e

private def outerPotFn {w n : ℕ} (L : PartLayout w n) (_k : ℕ) (a : PartOuterState)
    (s : Memory.State) : ℕ :=
  2465 * remDeg n L.offBase s.mem (deadVerts L s.mem) +
    295 * (2 * L.es.length - a.sh.itemCount) +
    6 * (2 * n - a.cLiftLen)

/-- The edge and lift blocks of round `i` end within the prefixes `cEdgeLen` and `cLiftLen`. -/
private theorem outerInv_take_sum_le {w n : ℕ} {L : PartLayout w n} {t : ℕ}
    {a : PartOuterState} {s : Memory.State} (W : OuterInvWitness L t a s)
    (i : Fin W.rounds.length) :
    ((W.rounds.take i.val).map fun q => q.compLocal.length).sum +
        (W.rounds[i.val]'i.isLt).compLocal.length ≤ a.cEdgeLen ∧
      ((W.rounds.take i.val).map PartitionRoundWitness.numVerts).sum +
        (W.rounds[i.val]'i.isLt).numVerts ≤ a.cLiftLen :=
  ⟨W.hcEdgeLen ▸ list_take_sum_add_le _ _ i.val i.isLt,
    W.hcLiftLen ▸ list_take_sum_add_le _ _ i.val i.isLt⟩

private theorem partOuterStep_spec {w n : ℕ} (L : PartLayout w n) (t : ℕ) (ht : t < n)
    (a : PartOuterState) (s : Memory.State) (W : OuterInvWitness L t a s)
    (hcsr : HoldsUndirCSR L.offBase L.adjBase L.es s.mem)
    (hin : HoldsIndexedEdges L.edgeBase L.es s.mem)
    (hsimp_g : IsSimple (edgeEnds (L.es.map IndexedEdge.toWeighted))) :
    partOuterStepSafe w (L.toEnv, a) s ∧
    ∃ c, FramedTriple w s (partOuterStep (L.toEnv, a)) c (outerModSet L) fun a' s' =>
      Nonempty (OuterInvWitness L (t + 1) a' s') ∧
      c + outerPotFn L (t + 1) a' s' ≤ outerPotFn L t a s + 20 := by
  let m := L.es.length
  have h16 := L.h16; have hn_pos := L.hn_pos
  obtain rfl : a.u = t := W.ha_u
  have hdead_lt : L.bufBase + a.u < s.frontier := by rw [W.hfr]; omega
  have ha1_fit : Fits w (a.u + 1) := L.hfit_end.of_le (by omega)
  by_cases hd0 : s.mem (L.bufBase + a.u) = 0
  swap
  · refine ⟨by rw [partOuterStepSafe_def]; exact ⟨h16, ha1_fit, hdead_lt, fun h => absurd h hd0⟩,
      1, ?_⟩
    rw [partOuterStep_def]; dsimp only [PartLayout.toEnv]
    refine FramedTriple.read_bind hdead_lt ?_
    rw [ite_eq_left hd0]
    refine FramedTriple.pure (c := 0) ⟨⟨{ W with
      ha_u := rfl
      hdead_cov := fun x hx => (Nat.lt_succ_iff_lt_or_eq.mp hx).elim (W.hdead_cov x) (· ▸ hd0) }⟩,
      ?_⟩
    dsimp only [outerPotFn]; omega
  have hrun := partRunRound_spec L s (fun x => s.mem (L.bufBase + x))
    (fun x => s.mem (L.bufBase + n + x)) (fun i => s.mem (L.bufBase + 14 * n + i)) a.numComps
    a.cEdgeLen a.cLiftLen a.mcLen a.tLen ⟨a.u, ht⟩ a.sh W.hfr W.hhib W.hhnb W.hhrt W.hhnc W.hsh
    hcsr hin (fun _ _ => rfl) (fun _ _ => rfl) W.hincur_le hd0 (fun _ _ => rfl) hsimp_g
    W.hnc_dead W.htLen_dead W.hcl_dead W.hclaim_card W.hcap_rem
  dsimp only at hrun
  rw [show (⟨a.u, a.numComps, a.cEdgeLen, a.cLiftLen, a.mcLen, a.tLen, a.sh⟩ : PartOuterState) = a
    from rfl] at hrun
  generalize h_a' : (Memory.spec 0).clientResult s (partRunRound (L.toEnv, a)) = a' at hrun
  generalize h_s' : (Memory.spec 0).clientState s (partRunRound (L.toEnv, a)) = s' at hrun
  rcases hrun with ⟨hsafe_r, hvh_r, ha'1, ha'21, ha'ce, ha'mc, hs'_fr, -, hmod_r,
    hib', hnb', -, hrt', hic_ge', hnc', hsh', hmc_diff', hclaim',
    r, emittedIdx, corrEmitted, treeIndexed, hl_eq, htl_eq, -, htr_w, htr_src, htr_mem,
    hnd_em, hnd_cr, hdisj_ec, hcp_len, hcr_len, hcr_eq, hcp_mem, hcg_eq, hcr_mem, hlifts,
    hm0, hm1, hm2, hm3, hr_root, hu_in_r, hr_card, hnv_pos, hnv_max, hnv_2c, hlift_inj, hcp_simp,
    hcg_verts, htr_sub, hdead_fn, hincur_in, hincur_out, hest_fn, hemit_iff, hcr_es0,
    htlen_dead', hcl_dead', hnc_dead', hcap_rem', hdead_inter, hstop_r, huncorr_r, hstop_prev_r,
    hcost_r⟩
  have hdead_card_le := (Finset.card_filter_le Finset.univ
    fun x : Fin n => s'.mem (L.bufBase + x.val) ≠ 0).trans_eq (Finset.card_fin n)
  have hm_card_le : a'.cEdgeLen + a'.mcLen ≤ m :=
    (hclaim'.trans (Finset.card_filter_le _ _)).trans_eq (Finset.card_fin _)
  have hmod_step : ∀ x, s'.mem x ≠ s.mem x → x ∈ outerModSet L := fun x hne => by
    rcases hmod_r x hne with h | h | h | h | h | h | h | h | h
    · exact .inl h
    all_goals right; region_prune; omega
  -- Cells of earlier rounds' records are untouched by this round.
  have h_s'_agree : ∀ x,
      ((L.bufBase + 4 * n ≤ x ∧ x < L.bufBase + 4 * n + a.cLiftLen) ∨
       (L.bufBase + 6 * n ≤ x ∧ x < L.bufBase + 6 * n + 3 * a.numComps) ∨
       (L.bufBase + 9 * n ≤ x ∧ x < L.bufBase + 9 * n + a.numComps) ∨
       (L.bufBase + 10 * n ≤ x ∧ x < L.bufBase + 10 * n + 4 * a.tLen) ∨
       (L.bufBase + 14 * n + 2 * m ≤ x ∧ x < L.bufBase + 14 * n + 2 * m + 4 * a.cEdgeLen) ∨
       (L.bufBase + 14 * n + 6 * m ≤ x ∧ x < L.bufBase + 14 * n + 6 * m + 4 * a.mcLen)) →
      s'.mem x = s.mem x := fun x hx => by
    by_contra hne
    rcases hmod_r x hne with hp | h | h | h | h | h | h | h | h
    · have := L.inSHPool_lt_bufBase rfl rfl hp; region_prune; omega
    all_goals region_prune; omega
  have hed_eq : ∀ i : Fin m,
      (s'.mem (L.bufBase + 14 * n + i.val) = 1 ↔
        s.mem (L.bufBase + 14 * n + i.val) = 1 ∨ i ∈ emittedIdx) ∧
      (s'.mem (L.bufBase + 14 * n + i.val) = 2 ↔
        s.mem (L.bufBase + 14 * n + i.val) = 2 ∨ i ∈ corrEmitted) ∧
      (s'.mem (L.bufBase + 14 * n + i.val) = 0 →
        s.mem (L.bufBase + 14 * n + i.val) = 0 ∧ i ∉ emittedIdx ∧ i ∉ corrEmitted) ∧
      s'.mem (L.bufBase + 14 * n + i.val) ≤ 2 := fun i => by
    have he : s'.mem (L.bufBase + 14 * n + i.val) =
        if i ∈ emittedIdx then 1 else if i ∈ corrEmitted then 2
        else s.mem (L.bufBase + 14 * n + i.val) := by
      simp [hest_fn i i.isLt, show i.val < L.es.length from i.isLt]
    rw [he]; split_ifs with h1 h2
    · have := ((hemit_iff i).mp h1).1; simp [h1, hdisj_ec i h1]; omega
    · have := hcr_es0 i h2; simp [h1, h2]; omega
    · exact ⟨by simp [h1], by simp [h2], fun h0 => ⟨h0, h1, h2⟩, W.hedge_le i⟩
  have hprev_dead : prevVerts W.rounds W.rounds.length = deadVerts L s.mem := by
    ext x; simp [mem_prevVerts_length, deadVerts, W.hdead_iff]
  have htr_unclaimed : ∀ e ∈ r.tree.treeEdges,
      ∃ eIdx : Fin m, (L.es[eIdx.val]'eIdx.isLt).toWeighted = e ∧
        s.mem (L.bufBase + 14 * n + eIdx.val) = 0 := fun e he => by
    rw [← htr_w, List.mem_map] at he
    obtain ⟨ei, hei, rfl⟩ := he
    obtain ⟨eIdx, rfl, he0⟩ := htr_src ei hei
    exact ⟨eIdx, rfl, he0⟩
  have W' : OuterInvWitness L (a.u + 1) a' s' :=
    { rounds := W.rounds ++ [r]
      treeIndexedAll := W.treeIndexedAll ++ treeIndexed
      ha_u := ha'1
      hrounds_len := by simp [W.hrounds_len, ha'21]
      hfr := hs'_fr.trans W.hfr
      hhib := hib'
      hhnb := hnb'
      hhrt := hrt'
      hhnc := hnc'
      hsh := hsh'
      hdead_cov := fun x hx => by
        rw [hdead_fn ⟨x, by omega⟩]; split_ifs with hr
        · exact one_ne_zero
        · exact (Nat.lt_succ_iff_lt_or_eq.mp hx).elim (W.hdead_cov x)
            fun h => absurd (h ▸ hu_in_r) hr
      hdead_iff := fun x => by
        rw [hdead_fn x]; by_cases hx : x ∈ r.verts <;> simp [hx, W.hdead_iff]
      hincur_le := fun x hx => by
        by_cases hr : (⟨x, hx⟩ : Fin n) ∈ r.verts
        · rw [hincur_in ⟨x, hx⟩ hr, ha'21]
        · rw [hincur_out ⟨x, hx⟩ hr, ha'21]; exact (W.hincur_le x hx).trans (Nat.le_succ _)
      hedge_le := fun i => (hed_eq i).2.2.2
      hem_perm := by
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hcg_eq]
        exact (W.hem_perm.append_right _).trans <| edgeSlice_perm_append hnd_em
          (fun i hi => by have := ((hemit_iff i).mp hi).1; omega) fun i => (hed_eq i).1
      hcr_perm := by
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hcr_eq]
        exact (W.hcr_perm.append_right _).trans <| edgeSlice_perm_append hnd_cr
          (fun i hi => by have := hcr_es0 i hi; omega) fun i => (hed_eq i).2.1
      hcEdgeLen := by simp [← W.hcEdgeLen, hcp_len]; omega
      hcLiftLen := by simp [← W.hcLiftLen, hl_eq]
      hcl_dead := ha'21 ▸ hcl_dead'
      hnc_dead := ha'21 ▸ hnc_dead'
      hmcLen := by simp [← W.hmcLen, hcr_eq, hcr_len]; omega
      hmc_bound := by have := W.hmc_bound; omega
      hmc_mem := by
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact holdsIndexedEdges_append
          (W.hmc_mem.congr fun x hx1 hx2 => h_s'_agree x (by rw [← W.hmcLen] at hx2; omega))
          (W.hmcLen ▸ hcr_mem)
      htLen := by simp [← W.htLen, htl_eq]
      htLen_dead := htlen_dead'
      htree_w := by simp [W.htree_w, htr_w]
      htree_mem := holdsIndexedEdges_append
        (W.htree_mem.congr fun x hx1 hx2 => h_s'_agree x (by rw [← W.htLen] at hx2; omega))
        (W.htLen ▸ htr_mem)
      hcap_rem := hcap_rem'
      hclaim_card := hclaim'
      hmeta := fun i => by
        rcases getElem_append_singleton_cases i.isLt with ⟨hi_old, hget⟩ | ⟨hi_eq, hget⟩
        · obtain ⟨hm_0, hm_1, hm_2, hm_3, hm_ce, hm_cl, hrest⟩ := W.hmeta ⟨i.val, hi_old⟩
          obtain ⟨hce_sum, hcl_sum⟩ := outerInv_take_sum_le W ⟨i.val, hi_old⟩
          have hi_a : i.val < a.numComps := W.hrounds_len ▸ hi_old
          dsimp only at hm_0 hm_1 hm_2 hm_3 hm_ce hm_cl hce_sum hcl_sum ⊢
          rw [hget, List.take_append_of_le_length hi_old.le, prevVerts_append_singleton hi_old.le,
            h_s'_agree (L.bufBase + 6 * n + 3 * i.val) (by omega),
            h_s'_agree (L.bufBase + 6 * n + 3 * i.val + 1) (by omega),
            h_s'_agree (L.bufBase + 6 * n + 3 * i.val + 2) (by omega),
            h_s'_agree (L.bufBase + 9 * n + i.val) (by omega)]
          exact ⟨hm_0, hm_1, hm_2, hm_3, hm_ce.congr fun x hx1 hx2 => h_s'_agree x (by omega),
            fun k => (h_s'_agree _ (by have := k.isLt; omega)).trans (hm_cl k), hrest⟩
        · dsimp only
          rw [hget, hi_eq, List.take_append_of_le_length le_rfl, List.take_length,
            prevVerts_append_singleton le_rfl, hprev_dead, W.hrounds_len, hm0, hm1, hm2, hm3,
            ← W.hcEdgeLen, ← W.hcLiftLen]
          exact ⟨rfl, rfl, rfl, rfl, hcp_mem, hlifts, hr_card, hnv_pos, hnv_max, hnv_2c,
            hlift_inj, hcp_simp, hcg_verts, htr_sub, hdead_inter, hstop_prev_r⟩
      hstop := fun i => by
        rcases getElem_append_singleton_cases i.isLt with ⟨hi_old, hget⟩ | ⟨hi_eq, hget⟩
        · rcases W.hstop ⟨i.val, hi_old⟩ with h1 | h2 | ⟨hisol, hed⟩
          · exact .inl (by rwa [hget])
          · exact .inr (.inl (by rwa [hget, prevVerts_append_singleton hi_old.le]))
          · refine .inr (.inr ⟨fun j hne => ?_, fun eIdx he1 => by
              rw [hget]; exact hed eIdx ((hed_eq eIdx).2.2.1 he1).1⟩)
            rw [hget]
            rcases getElem_append_singleton_cases j.isLt with ⟨hj_old, hget_j⟩ | ⟨-, hget_j⟩
            · rw [hget_j]
              exact hisol ⟨j.val, hj_old⟩ fun h => hne (Fin.ext (Fin.mk.inj_iff.mp h))
            · rw [hget_j]
              rintro ⟨x, hx⟩
              rw [Finset.mem_inter] at hx
              have hx2 := (mem_djpVertsList_iff r.tree x).mpr hx.2
              simp only [djpVertsList, List.mem_cons, List.mem_map, List.mem_finRange,
                true_and] at hx2
              rcases hx2 with rfl | ⟨k, rfl⟩
              · exact (W.hdead_iff ⟨a.u, ht⟩).mpr ⟨_, List.getElem_mem hi_old, hr_root ▸ hx.1⟩ hd0
              · obtain ⟨eIdx, he_eq, he0⟩ :=
                  htr_unclaimed _ (List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩)
                rcases r.tree.ends_match k with ⟨_, h⟩ | ⟨_, h⟩
                · exact (hed eIdx he0).2 ((show (L.es[eIdx.val]'eIdx.isLt).v = _ from
                    (congrArg WeightedEdge.v he_eq).trans h) ▸ hx.1)
                · exact (hed eIdx he0).1 ((show (L.es[eIdx.val]'eIdx.isLt).u = _ from
                    (congrArg WeightedEdge.u he_eq).trans h) ▸ hx.1)
        · rw [hget]
          by_cases hnon : (r.verts ∩ deadVerts L s.mem).Nonempty
          · exact .inr (.inl (by rwa [hi_eq, prevVerts_append_singleton le_rfl, hprev_dead]))
          · rcases hstop_r with hsz | hnon2 | hem
            · exact .inl hsz
            · exact absurd hnon2 hnon
            refine .inr (.inr ⟨fun j hne ⟨x, hx⟩ => ?_, fun eIdx he1 => ?_⟩)
            · have hj_lt : j.val < W.rounds.length := by
                have := j.isLt; simp only [List.length_append, List.length_singleton] at this
                have : j.val ≠ i.val := fun h => hne (Fin.ext h); omega
              rw [Finset.mem_inter, List.getElem_append_left hj_lt] at hx
              exact hnon ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (W.hdead_iff x).mpr ⟨_, List.getElem_mem hj_lt, hx.2⟩⟩⟩⟩
            · obtain ⟨he0, hne_em, -⟩ := (hed_eq eIdx).2.2.1 he1
              have hiff := hem eIdx he0
              have hnot := fun hu hv => hne_em ((hemit_iff eIdx).mpr ⟨he0, hu, hv⟩)
              exact ⟨fun hu => hiff (iff_of_true hu (hnot hu)),
                fun hv => hiff (iff_of_false (hnot · hv) (not_not.mpr hv))⟩
      huncorr := fun q hq eIdx he1 => by
        obtain ⟨he0, hne_em, hne_cr⟩ := (hed_eq eIdx).2.2.1 he1
        rcases List.mem_append.mp hq with hq | hq
        · exact W.huncorr q hq eIdx he0
        · rw [List.mem_singleton.mp hq]
          exact ⟨fun ⟨hu, hv⟩ => hne_em ((hemit_iff eIdx).mpr ⟨he0, hu, hv⟩),
            huncorr_r eIdx he0 hne_em hne_cr⟩
      huncorr_tree := List.pairwise_append.mpr ⟨W.huncorr_tree, List.pairwise_singleton _ _,
        fun q hq _ hr' e he => by
          obtain rfl := List.mem_singleton.mp hr'
          obtain ⟨eIdx, rfl, he0⟩ := htr_unclaimed e he
          exact W.huncorr q hq eIdx he0⟩ }
  -- Amortized cost: the round is paid by the drop of `remDeg` and of the free Soft-Heap items.
  have hdeadSet' : deadVerts L s'.mem = deadVerts L s.mem ∪ r.verts := by
    ext x; by_cases hx : x ∈ r.verts <;> simp [hdead_fn x, hx, deadVerts]
  have hft_r := FramedTriple.of_realization (S := outerModSet L) hvh_r (h_s' ▸ hs'_fr)
    (fun x hx => hmod_step x (h_s' ▸ hx))
  refine ⟨by rw [partOuterStepSafe_def]; exact ⟨h16, ha1_fit, hdead_lt, fun _ => hsafe_r⟩,
    memoryCost (partRunRound (L.toEnv, a)) s + 1, ?_⟩
  rw [partOuterStep_def]; dsimp only [PartLayout.toEnv]
  refine FramedTriple.read_bind hdead_lt ?_
  rw [ite_eq_right (not_not.2 hd0)]
  refine hft_r.mono le_rfl fun _ _ ⟨hr, hs⟩ => ?_
  rw [hr, hs, h_a', h_s']
  refine ⟨⟨W'⟩, ?_⟩
  have := (Finset.card_le_univ (deadVerts L s.mem)).trans_eq (Finset.card_fin n)
  have := W.hcl_dead; have := W.hnc_dead; have := W.hsh.ic_max; have := hsh'.ic_max
  dsimp only [outerPotFn, PartLayout.toEnv, deadVerts] at hdeadSet' hcost_r ⊢
  rw [hdeadSet'] at hcost_r ⊢
  dsimp only [deadVerts] at *
  omega

private theorem partRunOuterLoop_spec {w n : ℕ} (L : PartLayout w n) (s₀ : Memory.State)
    (hfr₀ : s₀.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hsh₀ : SHInv w 0 0 (2 * L.es.length) (4 * L.es.length)
      ⟨L.itemBase, L.nodeBase, 0, 0, 0, partRankThreshold⟩ [] (fun _ => 0) s₀)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem)
    (hz1 : ∀ j < 2 * n, s₀.mem (L.bufBase + j) = 0)
    (hz2 : ∀ j < L.es.length, s₀.mem (L.bufBase + 14 * n + j) = 0)
    (hsimp_g : IsSimple (edgeEnds (L.es.map IndexedEdge.toWeighted))) :
    let d : PartSetupResult := ⟨L.toEnv, ⟨L.itemBase, L.nodeBase, 0, 0, 0, partRankThreshold⟩⟩
    partRunOuterLoopSafe w d s₀ ∧
    FramedTriple w s₀ (partRunOuterLoop d) (5520 * L.es.length + 32 * n) (outerModSet L)
      fun res s' => Nonempty (OuterInvWitness L n res s') := by
  let h₀ : SHHandle := ⟨L.itemBase, L.nodeBase, 0, 0, 0, partRankThreshold⟩
  let st₀ : PartOuterState := ⟨0, 0, 0, 0, 0, 0, h₀⟩
  have hrem0 : remDeg n L.offBase s₀.mem (deadVerts L s₀.mem) = 2 * L.es.length := by
    have h0 : deadVerts L s₀.mem = ∅ := by ext x; simp [deadVerts, hz1 x.val (by omega)]
    rw [h0]; exact remDeg_empty hcsr₀
  let W₀ : OuterInvWitness L 0 st₀ s₀ :=
    { rounds := []
      treeIndexedAll := []
      ha_u := rfl
      hrounds_len := rfl
      hfr := hfr₀
      hhib := rfl
      hhnb := rfl
      hhrt := rfl
      hhnc := le_rfl
      hsh := hsh₀
      hdead_cov := fun _ hx => absurd hx (Nat.not_lt_zero _)
      hdead_iff := fun x => by simp [hz1 x.val (by omega)]
      hincur_le := fun x hx => (show s₀.mem (L.bufBase + n + x) = 0 by
        rw [Nat.add_assoc]; exact hz1 _ (by omega)).le
      hedge_le := fun i => by simp [hz2 i i.isLt]
      hem_perm := by simp [edgeSlice, hz2]
      hcr_perm := by simp [edgeSlice, hz2]
      hcEdgeLen := rfl
      hcLiftLen := rfl
      hcl_dead := Nat.zero_le _
      hnc_dead := Nat.zero_le _
      hmcLen := rfl
      hmc_bound := le_rfl
      hmc_mem := fun _ hi => by simp at hi
      htLen := rfl
      htLen_dead := Nat.zero_le _
      htree_w := rfl
      htree_mem := fun _ hi => by simp at hi
      hcap_rem := by dsimp only [st₀, h₀]; rw [zero_add, hrem0]
      hclaim_card := Nat.zero_le _
      hmeta := fun i => i.elim0
      hstop := fun i => i.elim0
      huncorr := fun _ h => absurd h List.not_mem_nil
      huncorr_tree := List.Pairwise.nil }
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate_state_potential (w := w) (s := s₀)
    (body := partOuterStep) (safe := partOuterStepSafe) (d := L.toEnv) (n := n) (B := 20)
    (a₀ := st₀) (S := outerModSet L) (outerPotFn L)
    (fun k a s => Nonempty (OuterInvWitness L k a s)) ⟨W₀⟩
    (fun k hk a s ⟨W⟩ hmod =>
      have hcongr := L.congr_below_itemBase (outerModSet_agree_below_itemBase hfr₀ hmod)
      partOuterStep_spec L k hk a s W (hcongr.2 hcsr₀) (hcongr.1 hin₀) hsimp_g)
    fun _ _ h _ => h
  have hprog : partRunOuterLoop ⟨L.toEnv, h₀⟩ = iterate partOuterStep L.toEnv n st₀ :=
    partRunOuterLoop_def _
  rw [← hprog] at hft
  exact ⟨by rw [partRunOuterLoopSafe_def]; exact ⟨L.h16, hsafe⟩,
    hft.mono (by dsimp only [outerPotFn, st₀, h₀]; rw [hrem0]; omega) fun _ _ => id⟩

private theorem partRunRemLoop_spec {w n : ℕ} (L : PartLayout w n) (s₀ : Memory.State)
    (hwf₀ : Memory.WellFormed w s₀)
    (hfr₀ : s₀.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem) :
    let m := L.es.length
    let d : PartEdgeBufEnv := ⟨L.edgeBase, L.bufBase, n, m⟩
    partRunRemLoopSafe w d s₀ ∧
    FramedTriple w s₀ (partRunRemLoop d) (10 * m)
      (Set.Ico (L.bufBase + 14 * n + 10 * m) (L.bufBase + 14 * n + 14 * m))
      fun res s' =>
        res.count = (edgeSlice L s₀.mem 0).length ∧ s'.frontier = s₀.frontier ∧
        Memory.WellFormed w s' ∧
        HoldsIndexedEdges (L.bufBase + 14 * n + 10 * m) (edgeSlice L s₀.mem 0) s'.mem := by
  have h16 := L.h16; have hn_pos := L.hn_pos
  let m := L.es.length
  let slice (k : ℕ) : List (IndexedEdge n) :=
    (((List.finRange m).take k).filter fun i =>
      decide (s₀.mem (L.bufBase + 14 * n + i.val) = 0)).map fun i => L.es[i.val]'i.isLt
  dsimp only
  rw [partRunRemLoopSafe_def, partRunRemLoop_def]
  exact (Memory.FramedTriple.iterate (w := w) (s := s₀) (body := partEmitRemStep)
    (safe := partEmitRemStepSafe) (d := ⟨L.edgeBase, L.bufBase, n, m⟩) (n := m) (a₀ := ⟨0, 0⟩)
    (c := 10) (S := Set.Ico (L.bufBase + 14 * n + 10 * m) (L.bufBase + 14 * n + 14 * m))
    (fun k a t => a.idx = k ∧ a.count = (slice k).length ∧ t.frontier = s₀.frontier ∧
      Memory.WellFormed w t ∧ HoldsIndexedEdges (L.bufBase + 14 * n + 10 * m) (slice k) t.mem)
    ⟨rfl, rfl, rfl, hwf₀, fun _ hi => by simp [slice] at hi⟩
    (fun k hk a t ⟨ha1, hlen, hfr, hwf, hhold⟩ ⟨_, hframe⟩ => by
      subst ha1
      have hcnt_le : a.count ≤ a.idx := by
        rw [hlen, List.length_map]
        exact (List.length_filter_le _ _).trans (List.length_take_le a.idx _)
      have hst := hframe (L.bufBase + 14 * n + a.idx) (by omega) (by region_omega)
      have := L.edge_lt_itemBase; have := L.hit_nd; have := L.hnd_buf
      obtain ⟨hsafe_cp, hvh_cp, _, hfr_cp, hwf_cp, hmod_cp, hval_cp⟩ :=
        partCopyIndexedEdge_spec (srcBase := L.edgeBase) (dstBase := L.bufBase + 14 * n + 10 * m)
          (srcIdx := a.idx) (dstIdx := a.count) h16 hwf
          (by rw [hfr, hfr₀]; omega) (by rw [hfr, hfr₀]; omega)
      have hft_cp := FramedTriple.of_realization
        (S := Set.Ico (L.bufBase + 14 * n + 10 * m + 4 * a.count)
          (L.bufBase + 14 * n + 10 * m + 4 * a.count + 4))
        hvh_cp hfr_cp fun x hx => by_contra fun h => hx (hmod_cp x h)
      refine ⟨by
        rw [partEmitRemStepSafe_def]; dsimp only
        exact ⟨h16, L.hfit_end.of_le (by omega), L.hfit_end.of_le (by omega),
          L.hfit_end.of_le (by omega), by omega, fun _ => hsafe_cp⟩, ?_⟩
      rw [partEmitRemStep_def]; framed_triple
      · rename_i hed0; rw [hst] at hed0
        have hsucc : slice (a.idx + 1) = slice a.idx ++ [L.es[a.idx]'hk] := by
          simp [slice, List.take_add_one, hk, hed0]
        refine ⟨rfl, by rw [hsucc]; simp [hlen], hfr_cp.trans hfr, hwf_cp, ?_⟩
        rw [hsucc]
        refine holdsIndexedEdges_append (hhold.congr fun x hx1 hx2 => hmod_cp x (by omega))
          fun i hi => ?_
        obtain rfl : i = 0 := by simpa using hi
        have he_s := (hin₀.congr fun x _ _ => hframe x (by omega) (by region_omega)) a.idx hk
        rw [← hlen]
        simpa [hval_cp.1, hval_cp.2.1, hval_cp.2.2.1, hval_cp.2.2.2] using he_s
      · rename_i hed0; rw [hst] at hed0
        have hsucc : slice (a.idx + 1) = slice a.idx := by simp [slice, List.take_add_one, hk, hed0]
        exact ⟨rfl, by rw [hsucc, hlen], hfr, hwf, hsucc.symm ▸ hhold⟩)
    fun _ _ ⟨_, hlen, hfr, hwf, hhold⟩ _ => by
      have hm_eq : slice m = edgeSlice L s₀.mem 0 := by
        simp [slice, edgeSlice, m, List.take_of_length_le]
      exact ⟨hm_eq ▸ hlen, hfr, hwf, hm_eq ▸ hhold⟩).imp_left (⟨h16, ·⟩)

/-- Full specification of `partitionProg` (step toward Theorem 5.8 of [PettieRamachandran2002]
#8624), specializing [PettieRamachandran2002] §3.2 (Fig. 2, p. 21) `Partition(G, t, ε)` with
target component size `t = maxsize` and fixed `ε = 1 / 16` (`partRankThreshold = 8`, yielding
at most `m / 8 = 2 * ε * m` corrupted edges), plus materialization of remaining edges and
conglomerate labels via `connectedComponentsProg`. Proves native safety (`partitionProgSafe`),
`ValidHistory`, `Memory.WellFormed`, frame preservation below `s.frontier`, `O(m + n)` cost
(`≤ 6000 * (m + n)`), `|M_C| ≤ m / 8`, `H_rem.Subperm es`, edge partition
`((rounds.flatMap compGlobal) ++ H_rem ++ (rounds.flatMap corrEdges)).Perm es`, conglomerate
labeling matching the DJP tree forest, and per-round structural invariants. -/
theorem partitionProg_spec {w n edgeBase maxsize : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State} (h16 : Fits w 16) (hwf : Memory.WellFormed w s) (hmax_pos : 1 ≤ maxsize)
    (hin : HoldsIndexedEdges edgeBase es s.mem) (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + 1100 * (es.length + n + 1)))
    (hsimp : IsSimple (edgeEnds (es.map IndexedEdge.toWeighted))) :
    let prog := partitionProg ⟨n, es.length, edgeBase, maxsize⟩
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    partitionProgSafe w ⟨n, es.length, edgeBase, maxsize⟩ s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w s' ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    s.frontier ≤ s'.frontier ∧
    s'.frontier ≤ s.frontier + 72 * (es.length + n + 1) ∧
    memoryCost prog s ≤ 6000 * (es.length + n) ∧
    res.numComps ≤ n ∧
    res.mcLen ≤ es.length / 8 ∧
    res.hRemLen ≤ es.length ∧
    res.nConglom ≤ n ∧
    res.compMetaBase + 3 * res.numComps ≤ s'.frontier ∧
    res.liftMetaBase + res.numComps ≤ s'.frontier ∧
    res.mcBase + 4 * res.mcLen ≤ s'.frontier ∧
    res.hRemBase + 4 * res.hRemLen ≤ s'.frontier ∧
    res.conglomBase + n ≤ s'.frontier ∧
    (n ≠ 0 → s.frontier ≤ res.compMetaBase ∧ s.frontier ≤ res.liftMetaBase ∧
      s.frontier ≤ res.mcBase ∧ s.frontier ≤ res.hRemBase ∧ s.frontier ≤ res.conglomBase) ∧
    ∃ (rounds : List (PartitionRoundWitness n)) (H_rem : List (IndexedEdge n))
        (conglomFn : Fin n → Fin res.nConglom),
      rounds.length = res.numComps ∧
      H_rem.length = res.hRemLen ∧
      H_rem.Subperm es ∧
      ((rounds.flatMap PartitionRoundWitness.compGlobal) ++ H_rem ++
        (rounds.flatMap PartitionRoundWitness.corrEdges)).Perm es ∧
      (rounds.flatMap PartitionRoundWitness.corrEdges).length = res.mcLen ∧
      HoldsIndexedEdges res.mcBase (rounds.flatMap PartitionRoundWitness.corrEdges) s'.mem ∧
      HoldsIndexedEdges res.hRemBase H_rem s'.mem ∧
      (∀ u : Fin n, s'.mem (res.conglomBase + u.val) = (conglomFn u).val) ∧
      Function.Surjective conglomFn ∧
      (∀ x y : Fin n, conglomFn x = conglomFn y ↔
        (edgePartition (rounds.flatMap fun r => r.tree.treeEdges)).rel x y = true) ∧
      (∀ x : Fin n, ∃ r ∈ rounds, x ∈ r.verts) ∧
      PartitionRoundMeta maxsize res.compMetaBase res.liftMetaBase rounds s'.mem ∧
      (∀ i : Fin rounds.length,
        let r := rounds[i.val]'i.isLt
        let cEdgeBase := s'.mem (res.compMetaBase + 3 * i.val + 2)
        let cLiftBase := s'.mem (res.liftMetaBase + i.val)
        cEdgeBase + 4 * r.compLocal.length ≤ s'.frontier ∧
        cLiftBase + r.numVerts ≤ s'.frontier ∧
        (s.frontier ≤ cEdgeBase ∧ s.frontier ≤ cLiftBase) ∧
        r.verts.card = r.numVerts ∧ 1 ≤ r.numVerts ∧
        r.tree.treeEdges.Subperm (r.compGlobal.map IndexedEdge.toWeighted)) ∧
      (∀ i : Fin rounds.length,
        maxsize ≤ (rounds[i.val]'i.isLt).verts.card ∨
        (∃ j : Fin rounds.length, j.val < i.val ∧
          ((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∨
        ((∀ j : Fin rounds.length, j ≠ i →
          ¬((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∧
          ∀ e ∈ H_rem, e.u ∉ (rounds[i.val]'i.isLt).verts ∧
            e.v ∉ (rounds[i.val]'i.isLt).verts)) ∧
      (∀ i : Fin rounds.length, ∀ e ∈ H_rem,
        ¬(e.u ∈ (rounds[i.val]'i.isLt).verts ∧ e.v ∈ (rounds[i.val]'i.isLt).verts) ∧
        ∀ s_step : Fin (rounds[i.val]'i.isLt).tree.numSteps,
          (e.u ∈ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val ↔
            e.v ∉ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val) →
          (rounds[i.val]'i.isLt).tree.wPop s_step ≤ e.weight) ∧
      (∀ i : Fin rounds.length, ∀ x ∈ (rounds[i.val]'i.isLt).verts,
        x ∈ (Finset.univ.filter fun j : Fin rounds.length =>
          j.val < i.val).biUnion (fun j => (rounds[j.val]'j.isLt).verts) →
        ∃ hpos : 0 < (rounds[i.val]'i.isLt).tree.numSteps,
          x = (rounds[i.val]'i.isLt).tree.vOut
            ⟨(rounds[i.val]'i.isLt).tree.numSteps - 1, Nat.sub_lt hpos Nat.one_pos⟩) ∧
      (∀ i j : Fin rounds.length, i.val < j.val →
        ∀ e ∈ (rounds[j.val]'j.isLt).tree.treeEdges,
          ∀ s_step : Fin (rounds[i.val]'i.isLt).tree.numSteps,
            (e.u ∈ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val ↔
              e.v ∉ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val) →
            (rounds[i.val]'i.isLt).tree.wPop s_step ≤ e.weight) := by
  by_cases hn0 : n = 0
  · subst hn0
    obtain rfl : es = [] := List.eq_nil_iff_forall_not_mem.mpr fun e _ => Fin.elim0 e.u
    have hprog : ∀ m, partitionProg ⟨0, m, edgeBase, maxsize⟩ = pure ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ :=
      fun _ => by rw [partitionProg_def]; simp only [↓reduceIte]
    dsimp only
    rw [hprog, StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure,
      memoryCost_pure, partitionProgSafe_def]
    refine ⟨⟨h16, fun h => absurd rfl h⟩, validHistory_pure w s _, hwf, fun _ _ => rfl, ?_⟩
    simpa using ⟨fun _ hi => by simp at hi, fun y => y.elim0,
      by constructor <;> exact fun i => i.elim0⟩
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  -- Stage 1: `partSetup` builds the CSR, the Soft-Heap pool and the zeroed workspace.
  have hsetup := partSetup_spec h16 hwf hn_pos hmax_pos hin hin_lt hfit
  dsimp only at hsetup
  generalize h_setup : (Memory.spec 0).clientResult s
    (partSetup ⟨n, es.length, edgeBase, maxsize⟩) = setup at hsetup
  generalize h_s1 : (Memory.spec 0).clientState s
    (partSetup ⟨n, es.length, edgeBase, maxsize⟩) = s₁ at hsetup
  obtain ⟨env, sh⟩ := setup
  dsimp only at hsetup
  obtain ⟨hsafe1, hvh1, hcost1, -, -, -, -, hs_bb, hs_h, hs1_fr, -, hfr1_mem, hin1, hcsr1,
    hsh1, hz1, hz2, L, hL_env, rfl, rfl, rfl, -, -, hL_it, hL_nd, -, hL_init⟩ := hsetup
  subst hL_env
  obtain rfl : sh = ⟨L.itemBase, L.nodeBase, 0, 0, 0, partRankThreshold⟩ := by
    rw [hs_h, hL_it, hL_nd]
  dsimp only [PartLayout.toEnv] at hs_bb hs1_fr
  have hft1 := FramedTriple.univ_of_realization hvh1 hcost1 h_setup h_s1
  -- Stage 2: the outer vertex scan runs the rounds.
  obtain ⟨hsafe2, houter⟩ := partRunOuterLoop_spec L s₁ hs1_fr hsh1 hcsr1 hin1 hz1 hz2 hsimp
  obtain ⟨res, s₂, h_res, h_s2, hft2, hmod2, ⟨W⟩⟩ := houter.exists_eq
  -- Stage 3: the remaining (unclaimed) edges are collected.
  have hs2_agree := outerModSet_agree_below_itemBase hs1_fr hmod2
  obtain ⟨hsafe3, hrem⟩ :=
    partRunRemLoop_spec L s₂ W.hsh.wf W.hfr ((L.congr_below_itemBase hs2_agree).1 hin1)
  obtain ⟨hRem, s₃, h_hRem, h_s3, hft3, hmod3, hhRem_len, hs3_fr, hwf3, hhold_rem⟩ := hrem.exists_eq
  have hdead_le_n := (Finset.card_le_univ (deadVerts L s₂.mem)).trans_eq (Finset.card_fin n)
  have htl := W.htLen; have hfr2 := W.hfr
  have htl_le_n : res.tLen ≤ n := W.htLen_dead.trans hdead_le_n
  have hs3_agree_pre : ∀ a < L.bufBase + 14 * n + 10 * L.es.length, s₃.mem a = s₂.mem a :=
    fun a ha => hmod3.mem_eq_of_not_mem (by omega) (by region_omega)
  have htree_s3 : HoldsIndexedEdges (L.bufBase + 10 * n) W.treeIndexedAll s₃.mem :=
    W.htree_mem.congr fun x _ _ => hs3_agree_pre x (by omega)
  -- Stage 4: `connectedComponentsProg` labels the conglomerates of the round trees.
  have hcc := connectedComponentsProg_spec h16 hwf3 htree_s3 (by omega)
    (L.hfit_end.of_le (by omega))
  rw [← W.htLen] at hcc
  obtain ⟨cc, s₄, h_cc, h_s4, hft4, hmod4,
    hcc1, hcc2, hs4_fr, hwf4, hcc_lt, hcc_surj, hcc_rel, -⟩ := hcc.exists_eq
  -- The four stages compose into `partitionProg`.
  have hrun : FramedTriple w s (partitionProg ⟨n, L.es.length, L.edgeBase, L.maxsize⟩)
      (6000 * (L.es.length + n)) Set.univ fun r t =>
        r = ⟨res.numComps, L.bufBase + 6 * n, L.bufBase + 9 * n,
          L.bufBase + 14 * n + 6 * L.es.length, res.mcLen, L.bufBase + 14 * n + 10 * L.es.length,
          hRem.count, cc.compBase, cc.numComps⟩ ∧ t = s₄ := by
    rw [partitionProg_def, ite_eq_right hn0]
    dsimp only [PartLayout.toEnv] at hft2 ⊢
    framed_triple
  obtain ⟨hvh, hcost, -, hres_eq, hst_eq⟩ := framedTriple_iff_realization.mp hrun
  have hsafe : partitionProgSafe w ⟨n, L.es.length, L.edgeBase, L.maxsize⟩ s := by
    rw [partitionProgSafe_def]
    refine ⟨h16, fun _ => ?_⟩
    dsimp only; rw [h_setup, h_s1, h_res, h_s2]
    dsimp only [PartLayout.toEnv]; rw [h_s3]
    refine ⟨L.hfit_end.of_le (by omega), hsafe1, hsafe2, hsafe3,
      by omega, L.hfit_end.of_le (by omega), fun j hj => ?_⟩
    have hj_t : j < W.treeIndexedAll.length := htl ▸ hj
    have hej := htree_s3 j hj_t
    exact ⟨hej.1 ▸ (W.treeIndexedAll[j]'hj_t).u.isLt, hej.2.1 ▸ (W.treeIndexedAll[j]'hj_t).v.isLt⟩
  let conglomFn : Fin n → Fin cc.numComps := fun u => ⟨s₄.mem (cc.compBase + u.val), hcc_lt u⟩
  have hs_le_it : s.frontier ≤ L.itemBase := by
    have := L.hoff_ge; have := L.hoff_adj; have := L.hadj_it; omega
  have hs4_agree_buf : ∀ a < L.bufBase + (14 * n + 14 * L.es.length), s₄.mem a = s₃.mem a :=
    fun a ha => hmod4.mem_eq_of_not_mem (by omega) (Set.notMem_empty a)
  have hs42 : ∀ a < L.bufBase + 14 * n + 10 * L.es.length, s₄.mem a = s₂.mem a :=
    fun a ha => (hs4_agree_buf a (by omega)).trans (hs3_agree_pre a ha)
  have hframe_s4 : ∀ a < s.frontier, s₄.mem a = s.mem a := fun a ha =>
    (hs42 a (by have := L.hit_nd; have := L.hnd_buf; omega)).trans
      ((hs2_agree a (by omega)).trans (hfr1_mem a ha))
  let H_rem : List (IndexedEdge n) := edgeSlice L s₂.mem 0
  have hH_rem_mem : ∀ e ∈ H_rem,
      ∃ eIdx : Fin L.es.length, s₂.mem (L.bufBase + 14 * n + eIdx.val) = 0 ∧
        L.es[eIdx.val]'eIdx.isLt = e := fun e he => by
    simpa [H_rem, edgeSlice] using he
  have hperm_fin := List.flatMap_filter_key_perm (keys := [1, 0, 2])
    (xs := List.finRange L.es.length) (fun i => s₂.mem (L.bufBase + 14 * n + i.val))
    (by decide) fun i _ => by have := W.hedge_le i; simp; omega
  have hperm_es : ((W.rounds.flatMap PartitionRoundWitness.compGlobal) ++ H_rem ++
      (W.rounds.flatMap PartitionRoundWitness.corrEdges)).Perm L.es := by
    refine ((W.hem_perm.append_right H_rem).append W.hcr_perm).trans ?_
    simpa [H_rem, edgeSlice, ← List.map_append, List.append_assoc, ← List.ofFn_eq_map,
      List.ofFn_getElem] using hperm_fin.map fun i => L.es[i.val]'i.isLt
  have hhRem_le : hRem.count ≤ L.es.length := by
    rw [hhRem_len, edgeSlice, List.length_map]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have hmc_le := W.hmc_bound; have hcap := W.hcap_rem; have hnc := W.hnc_dead
  have hce_le := (W.hclaim_card.trans (Finset.card_filter_le _ _)).trans_eq (Finset.card_fin _)
  have hcl := W.hcl_dead; have hrl := W.hrounds_len; have hmc_len := W.hmcLen
  dsimp only
  rw [hres_eq, hst_eq, hs4_fr, hs3_fr, W.hfr]
  dsimp only
  refine ⟨hsafe, hvh, hwf4, hframe_s4, by omega, by omega, hcost, by omega, by omega, hhRem_le,
    hcc2, by omega, by omega, by omega, by omega, by omega, fun _ => by omega,
    W.rounds, H_rem, conglomFn, W.hrounds_len, hhRem_len.symm,
    hperm_es.subperm_left.mp (List.infix_append _ _ _).sublist.subperm, hperm_es, hmc_len.symm,
    W.hmc_mem.congr fun x hx1 hx2 => hs42 x (by omega),
    hhold_rem.congr fun x _ hx2 => hs4_agree_buf x (by rw [← hhRem_len] at hx2; omega),
    fun _ => rfl, fun c => (hcc_surj c).imp fun _ hu => Fin.ext hu,
    fun x y => by simpa [conglomFn, Fin.ext_iff, W.htree_w] using hcc_rel x y,
    fun x => (W.hdead_iff x).mp (W.hdead_cov x.val x.isLt), ?_, fun i => ?_, fun i => ?_,
    fun i e he => ?_,
    (fun i => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsp⟩ := W.hmeta i; exact hsp),
    fun i j hij e he =>
      (List.pairwise_iff_getElem.mp W.huncorr_tree i j i.isLt j.isLt hij e he).2⟩
  · refine (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;>
        obtain ⟨h0, h1, _, _, h2, h3, _, _, h4, h5, h6, h7, h8, _, h9, _⟩ := W.hmeta i <;>
        assumption : PartitionRoundMeta L.maxsize (L.bufBase + 6 * n) (L.bufBase + 9 * n)
          W.rounds s₂.mem).congr hs42 (by omega) (by omega) fun i => by
      obtain ⟨_, _, hm2, hm3, _⟩ := W.hmeta i
      obtain ⟨hce_sum, hcl_sum⟩ := outerInv_take_sum_le W i
      dsimp only; rw [hm2, hm3]; exact ⟨by omega, by omega⟩
  · obtain ⟨_, _, hm2, hm3, _, _, hvc, hp1, _, _, _, _, _, hts, _⟩ := W.hmeta i
    obtain ⟨hce_sum, hcl_sum⟩ := outerInv_take_sum_le W i
    have hi_n : i.val < n := by have := i.isLt; omega
    rw [hs42 _ (by omega), hs42 _ (by omega), hm2, hm3]
    exact ⟨by omega, by omega, ⟨by omega, by omega⟩, hvc, hp1, hts⟩
  · refine (W.hstop i).imp_right (Or.imp ?_ (.imp_right ?_))
    · rintro ⟨x, hx⟩
      rw [Finset.mem_inter, mem_prevVerts] at hx
      obtain ⟨hxi, j, hji, hxj⟩ := hx
      exact ⟨j, hji, x, Finset.mem_inter.mpr ⟨hxi, hxj⟩⟩
    · intro h3b e he
      obtain ⟨eIdx, he0, rfl⟩ := hH_rem_mem e he
      exact h3b eIdx he0
  · obtain ⟨eIdx, he0, rfl⟩ := hH_rem_mem e he
    exact W.huncorr _ (List.getElem_mem _) eIdx he0

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
