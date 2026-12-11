/-
Copyright (c) 2026 vvauted, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.TreeInv

/-!
# Fredman–Tarjan Tree-Completion Bridge and Phase-Invariant Advancement

Verifies the pure memory-bridge structure `FTRunTreeBridge` and the phase-invariant initialization,
advancement, and extraction theorems (`FTPhaseInv.init`, `ftRunTree_phase_next`,
`ftRunTree_mem_bridge`, `ftRunTree_sel_buf_s4`, `FTPhaseInv.to_phase_out`) separating tree-level
phase maintenance from the imperative tree runner in `DenseCase.Scan`.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.FTRunTreeBridge`: memory and
  supervertex bridge across tree growth, sparse Fibonacci-heap reset, and tree finalization.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.ftRunTree_phase_next`: advances
  `FTPhaseInv` from cursor `t` to `t + 1`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.ftRunTree_mem_bridge`: composes
  framing across growth, reset, and `ftFinishTree`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.FTPhaseInv.init`,
  `FTPhaseInv.to_phase_out`: initializes and extracts the phase-level MSF forest and supervertex
  map.
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.PriorityQueue Cslib.DataStructure.PriorityQueue.FibonacciHeap
open Cslib.DataStructure.PriorityQueue.FibonacciHeap.Native
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.WordRAM.MinimumSpanningForest
open Cslib.Query.MinimumSpanningForest

/-! ## Tree-Completion Bridge and `FTPhaseInv` Advancement -/

/-- Memory and supervertex bridge connecting tree-start state `s`, post-growth state `s₂`, and
post-reset/finish state `s₄` of `ftRunTree`. -/
structure FTRunTreeBridge {n : ℕ} (ctx : FTCtx) (t : Fin n) (nComp : ℕ)
    (res : FTGrowState) (res_fin : ℕ × ℕ) (s s₂ s₄ : Memory.State) : Prop where
  /-- Output pair `(nComp', selLen')` matches the merge/new-component rule. -/
  hres_fin_eq : res_fin = (if res.jn < t.val then nComp else nComp + 1, res.selLen)
  /-- Supervertex entry `sup[t]` matches the merge/new-component rule. -/
  hsup_fin_eq : s₄.mem (ctx.auxBase + 2 * n + t.val) =
    if res.jn < t.val then s.mem (ctx.auxBase + 2 * n + res.jn) else nComp
  /-- Tree labels `tr` in `s₄` match `s₂`. -/
  htr_s4 : ∀ v : Fin n, s₄.mem (ctx.auxBase + v.val) = s₂.mem (ctx.auxBase + v.val)
  /-- Earlier supervertex entries `sup[k]` (`k ≠ t`) match `s`. -/
  hsup_old_s4 : ∀ k < n, k ≠ t.val →
    s₄.mem (ctx.auxBase + 2 * n + k) = s.mem (ctx.auxBase + 2 * n + k)
  /-- Previously visited vertices keep their `tr` labels from `s` into `s₂`. -/
  hV_sub_s2 : ∀ v ∈ visitedSet ctx.auxBase n t.val s.mem,
    s₂.mem (ctx.auxBase + v.val) = s.mem (ctx.auxBase + v.val)
  /-- Updated visited set at `t + 1` equals `visitedSet(t) ∪ trSet(t)`. -/
  hV'_eq : visitedSet ctx.auxBase n (t.val + 1) s₄.mem =
    visitedSet ctx.auxBase n t.val s.mem ∪ trSet ctx.auxBase n t s₂.mem
  /-- Prior visited set and new tree set are disjoint. -/
  hdisj_VA : Disjoint (visitedSet ctx.auxBase n t.val s.mem) (trSet ctx.auxBase n t s₂.mem)

/-- Previously visited vertices keep their `sup[tr[v]]` label in `s₄`. -/
theorem ftRunTree_sup_t_le {n : ℕ} {ctx : FTCtx} {t : Fin n} {nComp : ℕ}
    {res : FTGrowState} {res_fin : ℕ × ℕ} {s s₂ s₄ : Memory.State}
    (hb : FTRunTreeBridge ctx t nComp res res_fin s s₂ s₄)
    {v : Fin n} (hv : v ∈ visitedSet ctx.auxBase n t.val s.mem) :
    s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + v.val)) =
      s.mem (ctx.auxBase + 2 * n + s.mem (ctx.auxBase + v.val)) := by
  have hv_lt : s.mem (ctx.auxBase + v.val) < t.val := mem_visitedSet.mp hv
  rw [hb.htr_s4 v, hb.hV_sub_s2 v hv]
  exact hb.hsup_old_s4 _ (hv_lt.trans t.isLt) hv_lt.ne

/-- Every vertex in the new tree `trSet` gets `sup[t]` in `s₄`. -/
theorem ftRunTree_sup_A_eq {n : ℕ} {ctx : FTCtx} {t : Fin n} {nComp : ℕ}
    {res : FTGrowState} {res_fin : ℕ × ℕ} {s s₂ s₄ : Memory.State}
    (hb : FTRunTreeBridge ctx t nComp res res_fin s s₂ s₄)
    {u : Fin n} (huA : u ∈ trSet ctx.auxBase n t s₂.mem) :
    s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + u.val)) =
      (if res.jn < t.val then s.mem (ctx.auxBase + 2 * n + res.jn) else nComp) := by
  rw [hb.htr_s4 u, mem_trSet.mp huA, hb.hsup_fin_eq]

/-- Connectivity characterization after `ftRunTree` when tree `t` forms a new component
(`jn = n`). -/
theorem ftRunTree_phase_rel_newComp {n : ℕ} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {t : Fin n} {nComp selLen0 : ℕ} {selIdxs0 selTree_bw : List (Fin es.length)}
    {res : FTGrowState} {res_fin : ℕ × ℕ} {s s₂ s₄ : Memory.State}
    (hphase : FTPhaseInv ctx es t.val nComp selLen0 (selLen0 + selIdxs0.length) selIdxs0 s.mem)
    (hb : FTRunTreeBridge ctx t nComp res res_fin s s₂ s₄)
    (hjn_eq : res.jn = n)
    (htree_A : ∀ idx ∈ selTree_bw,
      es[idx.val].u ∈ trSet ctx.auxBase n t s₂.mem ∧ es[idx.val].v ∈ trSet ctx.auxBase n t s₂.mem)
    (hA_conn : ∀ x' ∈ trSet ctx.auxBase n t s₂.mem, ∀ y' ∈ trSet ctx.auxBase n t s₂.mem,
      (edgePartition (((selIdxs0 ++ selTree_bw).map fun i => es[i.val]).map
        IndexedEdge.toWeighted)).rel x' y' = true) :
    ∀ x ∈ visitedSet ctx.auxBase n (t.val + 1) s₄.mem,
    ∀ y ∈ visitedSet ctx.auxBase n (t.val + 1) s₄.mem,
      s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + x.val)) =
          s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + y.val)) ↔
      (edgePartition (((selIdxs0 ++ selTree_bw).map fun i => es[i.val]).map
        IndexedEdge.toWeighted)).rel x y = true := by
  let A := trSet ctx.auxBase n t s₂.mem
  let V := visitedSet ctx.auxBase n t.val s.mem
  let F := (selIdxs0.map fun i => es[i.val]).map IndexedEdge.toWeighted
  let G := (selTree_bw.map fun i => es[i.val]).map IndexedEdge.toWeighted
  have hF_V : ∀ e ∈ F, e.u ∈ V ∧ e.v ∈ V := mem_weighted_of_idxs hphase.hsel_verts
  have hG_A : ∀ e ∈ G, e.u ∈ A ∧ e.v ∈ A := mem_weighted_of_idxs htree_A
  have hFG_eq : (((selIdxs0 ++ selTree_bw).map fun i => es[i.val]).map
      IndexedEdge.toWeighted) = F ++ G := by
    simp only [F, G, List.map_append]
  have hVA : ∀ a ∈ V, ∀ b ∈ A,
      s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + a.val)) =
        s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + b.val)) ↔
      (edgePartition (F ++ G)).rel a b = true := fun a haV b hbA => by
    have hb_sup : s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + b.val)) = nComp :=
      (ftRunTree_sup_A_eq hb hbA).trans (ite_eq_right (by omega))
    have ha_sup_lt : s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + a.val)) < nComp :=
      ftRunTree_sup_t_le hb haV ▸ hphase.hsup_range a haV
    have hfalse := (edgePartition_append_disjoint_false F G V A hb.hdisj_VA hF_V hG_A haV hbA).1
    rw [hfalse]
    exact ⟨fun heq => by omega, fun h => absurd h (by decide)⟩
  intro x hx y hy
  rw [hb.hV'_eq, Finset.mem_union] at hx hy
  rcases hx with hxV | hxA <;> rcases hy with hyV | hyA
  · rw [ftRunTree_sup_t_le hb hxV, ftRunTree_sup_t_le hb hyV, hphase.hcomp_rel x hxV y hyV, hFG_eq]
    exact ⟨edgePartition_mono_subperm (List.sublist_append_left F G).subperm,
      fun h => (eqvGen_append_disjoint_left F G V A hb.hdisj_VA hF_V hG_A hxV h).2⟩
  · rw [hFG_eq]
    exact hVA x hxV y hyA
  · rw [hFG_eq]
    have h := hVA y hyV x hxA
    exact ⟨fun he => (edgePartition _).symm (h.mp he.symm),
      fun hr => (h.mpr ((edgePartition _).symm hr)).symm⟩
  · rw [hb.htr_s4 x, hb.htr_s4 y, mem_trSet.mp hxA, mem_trSet.mp hyA]
    exact ⟨fun _ => hA_conn x hxA y hyA, fun _ => rfl⟩

/-- Connectivity characterization after `ftRunTree` when tree `t` merges into an earlier tree
`res.jn < t` via its final edge `eIdx`. -/
theorem ftRunTree_phase_rel_merge {n : ℕ} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {t y0 u0 : Fin n} {nComp selLen0 : ℕ} {selIdxs0 selTree_bw : List (Fin es.length)}
    {eIdx : Fin es.length} {res : FTGrowState} {res_fin : ℕ × ℕ} {s s₂ s₄ : Memory.State}
    (hphase : FTPhaseInv ctx es t.val nComp selLen0 (selLen0 + selIdxs0.length) selIdxs0 s.mem)
    (hb : FTRunTreeBridge ctx t nComp res res_fin s s₂ s₄)
    (hjn : res.jn < t.val) (hne : selTree_bw ≠ []) (hlast : selTree_bw.getLast? = some eIdx)
    (htree₀_A : ∀ idx ∈ selTree_bw.dropLast,
      es[idx.val].u ∈ trSet ctx.auxBase n t s₂.mem ∧ es[idx.val].v ∈ trSet ctx.auxBase n t s₂.mem)
    (hA_conn₀ : ∀ x' ∈ trSet ctx.auxBase n t s₂.mem, ∀ y' ∈ trSet ctx.auxBase n t s₂.mem,
      (edgePartition (((selIdxs0 ++ selTree_bw.dropLast).map fun i => es[i.val]).map
        IndexedEdge.toWeighted)).rel x' y' = true)
    (hu0A : u0 ∈ trSet ctx.auxBase n t s₂.mem) (hy0_jn : s.mem (ctx.auxBase + y0.val) = res.jn)
    (heIdx : (es[eIdx.val].u = u0 ∧ es[eIdx.val].v = y0) ∨
      (es[eIdx.val].v = u0 ∧ es[eIdx.val].u = y0)) :
    ∀ x ∈ visitedSet ctx.auxBase n (t.val + 1) s₄.mem,
    ∀ y ∈ visitedSet ctx.auxBase n (t.val + 1) s₄.mem,
      s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + x.val)) =
          s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + y.val)) ↔
      (edgePartition (((selIdxs0 ++ selTree_bw).map fun i => es[i.val]).map
        IndexedEdge.toWeighted)).rel x y = true := by
  let A := trSet ctx.auxBase n t s₂.mem
  let V := visitedSet ctx.auxBase n t.val s.mem
  let F := (selIdxs0.map fun i => es[i.val]).map IndexedEdge.toWeighted
  have hF_V : ∀ e ∈ F, e.u ∈ V ∧ e.v ∈ V := mem_weighted_of_idxs hphase.hsel_verts
  obtain ⟨selTree₀, rfl⟩ : ∃ selTree₀, selTree_bw = selTree₀ ++ [eIdx] :=
    ⟨selTree_bw.dropLast, by
      have hg := (List.getLast_eq_iff_getLast?_eq_some hne).mpr hlast
      simpa only [hg] using (List.dropLast_append_getLast hne).symm⟩
  simp only [List.dropLast_concat] at htree₀_A hA_conn₀
  let G₀ := (selTree₀.map fun i => es[i.val]).map IndexedEdge.toWeighted
  have hG₀_A : ∀ e ∈ G₀, e.u ∈ A ∧ e.v ∈ A := mem_weighted_of_idxs htree₀_A
  have hW_eq : (((selIdxs0 ++ (selTree₀ ++ [eIdx])).map fun i => es[i.val]).map
      IndexedEdge.toWeighted) = (F ++ G₀) ++ [es[eIdx.val].toWeighted] := by
    rw [← List.append_assoc]
    simp only [F, G₀, List.map_append, List.map_singleton]
  have hy0_V : y0 ∈ V := mem_visitedSet.mpr (hy0_jn ▸ hjn)
  have hdisj_fg : ∀ {v a : Fin n}, v ∈ V → a ∈ A →
      (edgePartition (F ++ G₀)).rel v a = false ∧ (edgePartition (F ++ G₀)).rel a v = false :=
    fun hv ha => edgePartition_append_disjoint_false F G₀ V A hb.hdisj_VA hF_V hG₀_A hv ha
  have hrel_V : ∀ a ∈ V, ∀ b ∈ V,
      (edgePartition ((F ++ G₀) ++ [es[eIdx.val].toWeighted])).rel a b = true ↔
      (edgePartition F).rel a b = true := fun a ha b hbV => by
    rw [edgePartition_append_undir _ _ heIdx, (hdisj_fg ha hu0A).1, (hdisj_fg hbV hu0A).2]
    simp only [Bool.false_eq_true, false_and, and_false, or_false]
    exact ⟨fun h => (eqvGen_append_disjoint_left F G₀ V A hb.hdisj_VA hF_V hG₀_A ha h).2,
      edgePartition_mono_subperm (List.sublist_append_left F G₀).subperm⟩
  have hrel_AV : ∀ x ∈ A, ∀ b ∈ V,
      (edgePartition ((F ++ G₀) ++ [es[eIdx.val].toWeighted])).rel x b = true ↔
      (edgePartition F).rel y0 b = true := fun x hxA b hbV => by
    have hxu : (edgePartition (F ++ G₀)).rel x u0 = true := by
      simpa only [F, G₀, List.map_append] using hA_conn₀ x hxA u0 hu0A
    rw [edgePartition_append_undir _ _ heIdx, (hdisj_fg hbV hxA).2, (hdisj_fg hy0_V hxA).2, hxu]
    simp only [Bool.false_eq_true, false_or, true_and, false_and, or_false]
    exact ⟨fun h => (eqvGen_append_disjoint_left F G₀ V A hb.hdisj_VA hF_V hG₀_A hy0_V h).2,
      edgePartition_mono_subperm (List.sublist_append_left F G₀).subperm⟩
  have hsup_A_y0 : ∀ x ∈ A,
      s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + x.val)) =
      s.mem (ctx.auxBase + 2 * n + s.mem (ctx.auxBase + y0.val)) := fun x hxA => by
    rw [ftRunTree_sup_A_eq hb hxA, ite_eq_left hjn, hy0_jn]
  intro x hx y hy
  rw [hb.hV'_eq, Finset.mem_union] at hx hy
  rcases hx with hxV | hxA <;> rcases hy with hyV | hyA
  · rw [ftRunTree_sup_t_le hb hxV, ftRunTree_sup_t_le hb hyV, hphase.hcomp_rel x hxV y hyV, hW_eq]
    exact (hrel_V x hxV y hyV).symm
  · have h : s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + y.val)) =
        s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + x.val)) ↔
        (edgePartition (((selIdxs0 ++ (selTree₀ ++ [eIdx])).map fun i => es[i.val]).map
          IndexedEdge.toWeighted)).rel y x = true := by
      rw [hsup_A_y0 y hyA, ftRunTree_sup_t_le hb hxV, hphase.hcomp_rel y0 hy0_V x hxV, hW_eq]
      exact (hrel_AV y hyA x hxV).symm
    exact ⟨fun he => (edgePartition _).symm (h.mp he.symm),
      fun hr => (h.mpr ((edgePartition _).symm hr)).symm⟩
  · rw [hsup_A_y0 x hxA, ftRunTree_sup_t_le hb hyV, hphase.hcomp_rel y0 hy0_V y hyV, hW_eq]
    exact (hrel_AV x hxA y hyV).symm
  · rw [hb.htr_s4 x, hb.htr_s4 y, mem_trSet.mp hxA, mem_trSet.mp hyA, hW_eq]
    exact ⟨fun _ => edgePartition_mono_subperm (List.sublist_append_left (F ++ G₀) _).subperm
      (by simpa only [F, G₀, List.map_append] using hA_conn₀ x hxA y hyA), fun _ => rfl⟩

/-- Preserves `FTPhaseInv.hcomp_rel` across a completed `ftRunTree`. -/
theorem ftRunTree_phase_rel {w n K : ℕ} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {t : Fin n} {nComp selLen0 : ℕ} {selIdxs0 selTree_bw : List (Fin es.length)}
    {scanned_bw : Finset (Fin n)} {res : FTGrowState} {res_fin : ℕ × ℕ}
    {s s₂ s₄ : Memory.State} {hn : Fits w n} {hK : Fits w K}
    (hphase : FTPhaseInv ctx es t.val nComp selLen0 (selLen0 + selIdxs0.length) selIdxs0 s.mem)
    (hgrow₂ : FTGrowInv hn hK ctx es t nComp selLen0 selIdxs0 s selTree_bw scanned_bw res s₂)
    (hstop_bw : res.go ≠ 1) (hb : FTRunTreeBridge ctx t nComp res res_fin s s₂ s₄) :
    ∀ x ∈ visitedSet ctx.auxBase n (t.val + 1) s₄.mem,
    ∀ y ∈ visitedSet ctx.auxBase n (t.val + 1) s₄.mem,
      s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + x.val)) =
          s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + y.val)) ↔
      (edgePartition (((selIdxs0 ++ selTree_bw).map fun i => es[i.val]).map
        IndexedEdge.toWeighted)).rel x y = true := by
  have hgo := hgrow₂.hgo
  rw [ite_eq_right hstop_bw] at hgo
  rcases hgo with ⟨_, ⟨hjn_eq, htree_A, hA_conn, _⟩ |
    ⟨hjn, hne, eIdx, hlast, htree₀_A, hA_conn₀, _, _, hu0A, hy0_jn, heIdx⟩⟩
  · exact ftRunTree_phase_rel_newComp hphase hb hjn_eq htree_A hA_conn
  · exact ftRunTree_phase_rel_merge hphase hb hjn hne hlast htree₀_A hA_conn₀ hu0A hy0_jn heIdx

/-- Preserves `FTPhaseInv.hcomp_deg` across a completed `ftRunTree`. -/
theorem ftRunTree_phase_deg {w n K : ℕ} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {t : Fin n} {nComp selLen0 : ℕ} {selIdxs0 selTree_bw : List (Fin es.length)}
    {scanned_bw : Finset (Fin n)} {res : FTGrowState} {res_fin : ℕ × ℕ}
    {s s₂ s₄ : Memory.State} {hn : Fits w n} {hK : Fits w K}
    (hphase : FTPhaseInv ctx es t.val nComp selLen0 (selLen0 + selIdxs0.length) selIdxs0 s.mem)
    (hgrow₂ : FTGrowInv hn hK ctx es t nComp selLen0 selIdxs0 s selTree_bw scanned_bw res s₂)
    (hstop_bw : res.go ≠ 1) (hb : FTRunTreeBridge ctx t nComp res res_fin s s₂ s₄) :
    ∀ c : Fin res_fin.1,
      (∃ v ∈ visitedSet ctx.auxBase n (t.val + 1) s₄.mem,
        s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + v.val)) = c.val) ∧
      ((∀ e ∈ es,
          (e.u ∈ visitedSet ctx.auxBase n (t.val + 1) s₄.mem ∧
            s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + e.u.val)) = c.val) ↔
          (e.v ∈ visitedSet ctx.auxBase n (t.val + 1) s₄.mem ∧
            s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + e.v.val)) = c.val)) ∨
        ∃ A Z : Finset (Fin n),
          A ⊆ visitedSet ctx.auxBase n (t.val + 1) s₄.mem ∧
          (∀ u ∈ A, s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + u.val)) = c.val) ∧
          ctx.thresh + 1 ≤ Z.card ∧
          ∀ z ∈ Z, z ∉ A ∧
            ∃ e ∈ es, (e.u ∈ A ∧ e.v = z) ∨ (e.v ∈ A ∧ e.u = z)) := by
  let A := trSet ctx.auxBase n t s₂.mem
  let V := visitedSet ctx.auxBase n t.val s.mem
  let V' := visitedSet ctx.auxBase n (t.val + 1) s₄.mem
  have hgo := hgrow₂.hgo
  rw [ite_eq_right hstop_bw] at hgo
  intro c
  by_cases hc_old : c.val < nComp
  · obtain ⟨⟨v0, hv0V, hv0_eq⟩, hc0_deg⟩ := hphase.hcomp_deg ⟨c.val, hc_old⟩
    refine ⟨⟨v0, hb.hV'_eq ▸ Finset.mem_union_left _ hv0V,
      (ftRunTree_sup_t_le hb hv0V).trans hv0_eq⟩, ?_⟩
    rcases hc0_deg with hcl_old | ⟨Ac, Zc, hAcV, hAc_eq, hZc_card, hZc_nbr⟩
    · refine .inl fun e he => ?_
      have hnot_A : ∀ u ∈ A,
          s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + u.val)) ≠ c.val := by
        intro u huA heq_c
        rw [ftRunTree_sup_A_eq hb huA] at heq_c
        rcases hgo with ⟨_, ⟨hjn_eq, _⟩ | ⟨hjn, _, eIdx, _, _, _, y0, u0, hu0A, hy0_jn, heIdx⟩⟩
        · rw [ite_eq_right (by rw [hjn_eq]; exact Nat.not_lt.mpr t.isLt.le)] at heq_c
          omega
        · rw [ite_eq_left hjn] at heq_c
          have hy0 : y0 ∈ V ∧ s.mem (ctx.auxBase + 2 * n + s.mem (ctx.auxBase + y0.val)) = c.val :=
            ⟨mem_visitedSet.mpr (hy0_jn ▸ hjn), hy0_jn.symm ▸ heq_c⟩
          have hcl := hcl_old es[eIdx.val] (List.getElem_mem eIdx.isLt)
          rcases heIdx with ⟨hu_e, hv_e⟩ | ⟨hv_e, hu_e⟩
          · exact Finset.disjoint_left.mp hb.hdisj_VA (hu_e ▸ (hcl.mpr (hv_e ▸ hy0)).1) hu0A
          · exact Finset.disjoint_left.mp hb.hdisj_VA (hv_e ▸ (hcl.mp (hu_e ▸ hy0)).1) hu0A
      have hv_old : ∀ u : Fin n, (u ∈ V' ∧
          s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + u.val)) = c.val) ↔
          (u ∈ V ∧ s.mem (ctx.auxBase + 2 * n + s.mem (ctx.auxBase + u.val)) = c.val) := fun u => by
        dsimp only [V', V, A]
        rw [hb.hV'_eq, Finset.mem_union]
        exact ⟨fun ⟨hu, h⟩ => hu.elim (fun huV => ⟨huV, (ftRunTree_sup_t_le hb huV).symm.trans h⟩)
            (fun huA => absurd h (hnot_A _ huA)),
          fun ⟨huV, h⟩ => ⟨.inl huV, (ftRunTree_sup_t_le hb huV).trans h⟩⟩
      exact (hv_old e.u).trans ((hcl_old e he).trans (hv_old e.v).symm)
    · exact .inr ⟨Ac, Zc, hAcV.trans (hb.hV'_eq ▸ Finset.subset_union_left),
        fun u hu => (ftRunTree_sup_t_le hb (hAcV hu)).trans (hAc_eq u hu), hZc_card, hZc_nbr⟩
  · rcases hgo with ⟨_, ⟨hjn_eq, _, _, hclosed_or_Z⟩ | ⟨hjn_lt, _⟩⟩
    · have hjn_nlt : ¬res.jn < t.val := by
        rw [hjn_eq]
        exact Nat.not_lt.mpr t.isLt.le
      have hc_eq : c.val = nComp := by
        have hlt : c.val < nComp + 1 :=
          lt_of_lt_of_eq c.isLt (by rw [hb.hres_fin_eq]; dsimp only; exact ite_eq_right hjn_nlt)
        omega
      have hsupA : ∀ u ∈ A, s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + u.val)) = c.val :=
        fun u hu => (ftRunTree_sup_A_eq hb hu).trans (by rw [ite_eq_right hjn_nlt, hc_eq])
      refine ⟨⟨t, hb.hV'_eq ▸ Finset.mem_union_right _ hgrow₂.ht_tr, hsupA t hgrow₂.ht_tr⟩, ?_⟩
      rcases hclosed_or_Z with hcl_A | ⟨Z, hZc, hZnbr⟩
      · refine .inl fun e he => ?_
        have hv_new : ∀ u : Fin n, (u ∈ V' ∧
            s₄.mem (ctx.auxBase + 2 * n + s₄.mem (ctx.auxBase + u.val)) = c.val) ↔ u ∈ A :=
          fun u => by
          dsimp only [V', V, A]
          rw [hb.hV'_eq, Finset.mem_union]
          exact ⟨fun ⟨hu, h⟩ => hu.elim (fun huV => by
              have := hphase.hsup_range _ huV
              rw [ftRunTree_sup_t_le hb huV] at h
              omega) id,
            fun huA => ⟨.inr huA, hsupA u huA⟩⟩
        exact (hv_new e.u).trans ((hcl_A e he).trans (hv_new e.v).symm)
      · exact .inr ⟨A, Z, hb.hV'_eq ▸ Finset.subset_union_right, hsupA, hZc, hZnbr⟩
    · have hlt : c.val < nComp :=
        lt_of_lt_of_eq c.isLt (by rw [hb.hres_fin_eq]; dsimp only; exact ite_eq_left hjn_lt)
      omega

/-- Advances `FTPhaseInv` from cursor `t` to `t + 1` after a completed `ftRunTree`. -/
theorem ftRunTree_phase_next {w n K : ℕ} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {t : Fin n} {nComp selLen0 : ℕ} {selIdxs0 selTree_bw : List (Fin es.length)}
    {scanned_bw : Finset (Fin n)} {res : FTGrowState} {res_fin : ℕ × ℕ}
    {s s₂ s₄ : Memory.State} {hn : Fits w n} {hK : Fits w K}
    (hphase : FTPhaseInv ctx es t.val nComp selLen0 (selLen0 + selIdxs0.length) selIdxs0 s.mem)
    (hgrow₂ : FTGrowInv hn hK ctx es t nComp selLen0 selIdxs0 s selTree_bw scanned_bw res s₂)
    (hstop_bw : res.go ≠ 1) (hb : FTRunTreeBridge ctx t nComp res res_fin s s₂ s₄)
    (hsel_buf_s4 : ∀ j (hj : j < (selIdxs0 ++ selTree_bw).length),
      s₄.mem (ctx.selBufBase + selLen0 + j) = es[(selIdxs0 ++ selTree_bw)[j].val].id) :
    FTPhaseInv ctx es (t.val + 1) res_fin.1 selLen0 res_fin.2 (selIdxs0 ++ selTree_bw) s₄.mem := by
  have hgo0 : res.go = 0 := hgrow₂.hgo_bin.resolve_right hstop_bw
  have hcard_V' : (visitedSet ctx.auxBase n (t.val + 1) s₄.mem).card =
      (visitedSet ctx.auxBase n t.val s.mem).card + (trSet ctx.auxBase n t s₂.mem).card := by
    rw [hb.hV'_eq, Finset.card_union_of_disjoint hb.hdisj_VA]
  refine ⟨fun v => by
      rw [hb.htr_s4 v]
      rcases hgrow₂.hbound v with _ | _ | h <;> [left; left; right] <;> omega,
    fun v hv => ?_, by rw [hb.hres_fin_eq]; have := hphase.hncomp_le; split_ifs <;> omega,
    by rw [hb.hres_fin_eq]; exact hgrow₂.hsel_len, ?_, hgrow₂.hsel_nd,
    fun idx hidx => hb.hV'_eq ▸ hgrow₂.hsel_verts idx hidx,
    hgrow₂.hacyclic, hgrow₂.hext, hsel_buf_s4, fun v hv => ?_,
    ftRunTree_phase_rel hphase hgrow₂ hstop_bw hb,
    ftRunTree_phase_deg hphase hgrow₂ hstop_bw hb⟩
  · by_cases hvt : v.val < t.val
    · have hvV := mem_visitedSet.mpr (hphase.hprev_vis v hvt)
      rw [hb.htr_s4 v, hb.hV_sub_s2 v hvV]
      exact (hphase.hprev_vis v hvt).trans (Nat.lt_succ_self _)
    · have hveq : v = t := Fin.ext (by omega)
      rw [hb.htr_s4 v, hveq, mem_trSet.mp hgrow₂.ht_tr]
      exact Nat.lt_succ_self _
  · rw [hb.hres_fin_eq, hcard_V']
    have := hgrow₂.hsel_card
    split_ifs at * <;> omega
  · rw [hb.hV'_eq, Finset.mem_union] at hv
    rcases hv with hvV | hvA
    · rw [ftRunTree_sup_t_le hb hvV, hb.hres_fin_eq]
      have := hphase.hsup_range v hvV
      split_ifs <;> omega
    · rw [ftRunTree_sup_A_eq hb hvA, hb.hres_fin_eq]
      by_cases hjn : res.jn < t.val
      · rw [ite_eq_left hjn, ite_eq_left hjn]
        have hgo := hgrow₂.hgo
        rw [ite_eq_right hstop_bw] at hgo
        rcases hgo with ⟨_, ⟨hjn_n, _⟩ | ⟨_, _, _, _, _, _, y0, _, _, hy0_jn, _⟩⟩
        · omega
        · exact hy0_jn ▸ hphase.hsup_range y0 (mem_visitedSet.mpr (hy0_jn ▸ hjn))
      · rw [ite_eq_right hjn, ite_eq_right hjn]
        omega

/-- Composes framing across tree growth, sparse Fibonacci heap reset, and `ftFinishTree` to build
`FTRunTreeBridge` and verify that the reset heap remains empty with zero potential. -/
theorem ftRunTree_mem_bridge {w n K mRef : ℕ} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {t : Fin n} {nComp selLen0 : ℕ} {selIdxs0 selTree_bw : List (Fin es.length)}
    {scanned_bw : Finset (Fin n)} {res : FTGrowState} {res_fin : ℕ × ℕ}
    {s s₂ s₃ s₄ : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s)
    (hgrow₂ : FTGrowInv hs.hn hs.hK ctx es t nComp selLen0 selIdxs0 s selTree_bw scanned_bw res s₂)
    (hwf₃ : Memory.WellFormed w s₃)
    (hmod_rst : ∀ a, a ∉ footprint n ctx.fhBase → s₃.mem a = s₂.mem a)
    (hinv₃ : (framed hs.hn hs.hK ctx.fhBase).inv s₃)
    (hemp₃ : (framed hs.hn hs.hK ctx.fhBase).abs s₃ = IndexedMinPQ.empty n)
    (hpot₃ : potential n ((layout n ctx.fhBase).abs s₃) = 0)
    (hfr₄ : s₄.frontier = s₃.frontier)
    (hmod_fin : ∀ a, a ≠ ctx.auxBase + 2 * n + t.val → s₄.mem a = s₃.mem a)
    (hres_fin_eq : res_fin = (if res.jn < t.val then nComp else nComp + 1, res.selLen))
    (hsup_fin_eq : s₄.mem (ctx.auxBase + 2 * n + t.val) =
      if res.jn < t.val then s₃.mem (ctx.auxBase + 2 * n + res.jn) else nComp) :
    (∀ a, a ∉ footprint n ctx.fhBase →
      (a < ctx.auxBase ∨ ctx.auxBase + 2 * n ≤ a) →
      (a < ctx.auxBase + 2 * n + t.val ∨ ctx.auxBase + 2 * n + t.val + 1 ≤ a) →
      (a < ctx.auxBase + 4 * n ∨ ctx.auxBase + 5 * n ≤ a) →
      (a < ctx.selBufBase + selLen0 ∨ ctx.selBufBase + selLen0 + n ≤ a) →
      s₄.mem a = s.mem a) ∧
    (framed hs.hn hs.hK ctx.fhBase).inv s₄ ∧
    (framed hs.hn hs.hK ctx.fhBase).abs s₄ = IndexedMinPQ.empty n ∧
    potential n ((layout n ctx.fhBase).abs s₄) = 0 ∧
    FTRunTreeBridge ctx t nComp res res_fin s s₂ s₄ := by
  have hmod_s4 : ∀ a, a ∉ footprint n ctx.fhBase → (a < ctx.auxBase ∨ ctx.auxBase + 2 * n ≤ a) →
      (a < ctx.auxBase + 2 * n + t.val ∨ ctx.auxBase + 2 * n + t.val + 1 ≤ a) →
      (a < ctx.auxBase + 4 * n ∨ ctx.auxBase + 5 * n ≤ a) →
      (a < ctx.selBufBase + selLen0 ∨ ctx.selBufBase + selLen0 + n ≤ a) →
      s₄.mem a = s.mem a := fun a hfp h1 h2 h3 h4 => by
    rw [hmod_fin a (by rcases h2 with h2 | h2 <;> omega), hmod_rst a hfp, hgrow₂.hmod a (by
      simp only [growMod, not_or]
      refine ⟨hfp, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
        [rcases h1 with _ | _; rcases h3 with _ | _; rcases h4 with _ | _] <;> omega)]
  have htr_s4 : ∀ v : Fin n, s₄.mem (ctx.auxBase + v.val) = s₂.mem (ctx.auxBase + v.val) :=
    fun v => by
      rw [hmod_fin _ (by have := v.isLt; omega), hmod_rst _ (hs.aux_not_fp (by omega))]
  have hsup_s3_s : ∀ k < n, s₃.mem (ctx.auxBase + 2 * n + k) = s.mem (ctx.auxBase + 2 * n + k) :=
    fun k hk => by
      rw [hmod_rst _ (hs.aux_not_fp (by omega)), hgrow₂.hmod _ (by
        simp only [growMod, not_or]
        exact ⟨hs.aux_not_fp (by omega), fun _ => by omega, fun _ => by omega,
          fun _ => hs.aux_ne_sel (a := ctx.auxBase + 2 * n + k)
            (by omega) (by omega) (by omega) (by omega) rfl⟩)]
  obtain ⟨hinv₄, habs₄, hpot₄⟩ := framed_preserved_ne hinv₃ hwf₃
    (hs.aux_not_fp (by omega)) hfr₄ hmod_fin
  have hV_sub_s2 : ∀ v ∈ visitedSet ctx.auxBase n t.val s.mem,
      s₂.mem (ctx.auxBase + v.val) = s.mem (ctx.auxBase + v.val) := fun v hv => by
    have hv_lt := mem_visitedSet.mp hv
    rcases hgrow₂.htr_rel v with h | ⟨h, _⟩
    · exact h
    · omega
  have hV'_eq : visitedSet ctx.auxBase n (t.val + 1) s₄.mem =
      visitedSet ctx.auxBase n t.val s.mem ∪ trSet ctx.auxBase n t s₂.mem := by
    ext v
    simp only [mem_visitedSet, mem_trSet, Finset.mem_union, htr_s4 v]
    rcases hgrow₂.htr_rel v with h | ⟨h1, h2⟩ <;> omega
  have hdisj_VA : Disjoint (visitedSet ctx.auxBase n t.val s.mem) (trSet ctx.auxBase n t s₂.mem) :=
    Finset.disjoint_left.mpr fun v hvV hvA => by
      have := hV_sub_s2 v hvV
      rw [mem_visitedSet] at hvV
      rw [mem_trSet] at hvA
      omega
  refine ⟨hmod_s4, hinv₄, habs₄.trans hemp₃, hpot₄.trans hpot₃,
    ⟨hres_fin_eq, ?_, htr_s4, fun k hk hne => hmod_s4 _ (hs.aux_not_fp (by omega))
        (.inr (by omega)) (by omega) (.inl (by omega))
        (by rcases hs.selDisjAux with hd | hd <;> [right; left] <;> omega),
      hV_sub_s2, hV'_eq, hdisj_VA⟩⟩
  rw [hsup_fin_eq]
  by_cases hjn : res.jn < t.val
  · rw [ite_eq_left hjn, ite_eq_left hjn, hsup_s3_s res.jn (hjn.trans t.isLt)]
  · rw [ite_eq_right hjn, ite_eq_right hjn]

/-- Combines prior-tree and current-tree selection-buffer entries into `s₄`. -/
theorem ftRunTree_sel_buf_s4 {w n K mRef : ℕ} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {t : Fin n} {nComp selLen0 : ℕ} {selIdxs0 selTree_bw : List (Fin es.length)}
    {scanned_bw : Finset (Fin n)} {res : FTGrowState} {s s₂ s₃ s₄ : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s)
    (hphase : FTPhaseInv ctx es t.val nComp selLen0 (selLen0 + selIdxs0.length) selIdxs0 s.mem)
    (hgrow₂ : FTGrowInv hs.hn hs.hK ctx es t nComp selLen0 selIdxs0 s selTree_bw scanned_bw res s₂)
    (hmod_rst : ∀ a, a ∉ footprint n ctx.fhBase → s₃.mem a = s₂.mem a)
    (hmod_fin : ∀ a, a ≠ ctx.auxBase + 2 * n + t.val → s₄.mem a = s₃.mem a) :
    ∀ j (hj : j < (selIdxs0 ++ selTree_bw).length),
      s₄.mem (ctx.selBufBase + selLen0 + j) = es[(selIdxs0 ++ selTree_bw)[j].val].id := by
  intro j hj
  have hj_n : j < n := by
    have hac := hgrow₂.hacyclic.length_le_pred (Nat.zero_lt_of_lt t.isLt)
    simp only [List.length_map] at hac
    omega
  have hs4_s2 : s₄.mem (ctx.selBufBase + selLen0 + j) = s₂.mem (ctx.selBufBase + selLen0 + j) :=
    (hmod_fin _ (hs.aux_ne_sel (by omega) (by omega) (by omega) (by omega)).symm).trans
      (hmod_rst _ (hs.sel_not_fp (by omega) (by omega)))
  rw [hs4_s2]
  by_cases hj0 : j < selIdxs0.length
  · rw [congrArg (fun idx : Fin es.length => es[idx.val].id) (List.getElem_append_left hj0),
      hgrow₂.hmod _ (by
        simp only [growMod, not_or]
        exact ⟨hs.sel_not_fp (by omega) (by omega),
          fun _ => hs.aux_ne_sel (a := ctx.selBufBase + selLen0 + j)
            (by omega) (by omega) (by omega) (by omega) rfl,
          fun _ => hs.aux_ne_sel (a := ctx.selBufBase + selLen0 + j)
            (by omega) (by omega) (by omega) (by omega) rfl,
          fun _ => by omega⟩)]
    exact hphase.hsel_buf j hj0
  · rw [congrArg (fun idx : Fin es.length => es[idx.val].id)
      (List.getElem_append_right (Nat.not_lt.mp hj0))]
    have hj_t : j - selIdxs0.length < selTree_bw.length := by
      simp only [List.length_append] at hj
      omega
    simpa only [show ctx.selBufBase + selLen0 + selIdxs0.length + (j - selIdxs0.length) =
      ctx.selBufBase + selLen0 + j by omega] using hgrow₂.hsel_buf (j - selIdxs0.length) hj_t

/-- Initial `FTPhaseInv` at cursor `sLim = 0` once `tr[v] = n` for all `v < n`. -/
theorem FTPhaseInv.init {n selLen0 : ℕ} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {mem : ℕ → ℕ} (htr : ∀ v : Fin n, mem (ctx.auxBase + v.val) = n) :
    FTPhaseInv ctx es 0 0 selLen0 selLen0 [] mem := by
  have hvis0 : visitedSet ctx.auxBase n 0 mem = ∅ := by
    ext v
    simp [mem_visitedSet]
  refine ⟨fun v => Or.inr (htr v), fun _ hv => absurd hv (by omega), le_rfl, rfl,
    by rw [hvis0]; simp, List.nodup_nil, fun _ h => by simp at h, by simp [isAcyclic_nil],
    exists_extend_isMinSpanningForest_of_subperm_msfEdges (es.map IndexedEdge.toWeighted) []
      List.nil_subperm,
    fun _ hj => by simp at hj, fun _ hv => by rw [hvis0] at hv; simp at hv,
    fun _ hx => by rw [hvis0] at hx; simp at hx, fun c => absurd c.isLt (by omega)⟩

/-- Extracts the phase-level MSF forest and supervertex map from a completed `FTPhaseInv` at
cursor `sLim = n` together with the materialized `comp[u] = sup[tr[u]]` array. -/
theorem FTPhaseInv.to_phase_out {n nComp selLen0 selLen compBase : ℕ} {ctx : FTCtx}
    {es : List (IndexedEdge n)} {sel : List (Fin es.length)} {m₂ m₃ : ℕ → ℕ}
    (hn1 : 1 ≤ n) (hph : FTPhaseInv ctx es n nComp selLen0 selLen sel m₂)
    (hcomp : ∀ u < n, m₃ (compBase + u) = m₂ (ctx.auxBase + 2 * n + m₂ (ctx.auxBase + u)))
    (hsel_m3 : ∀ j < sel.length,
      m₃ (ctx.selBufBase + selLen0 + j) = m₂ (ctx.selBufBase + selLen0 + j)) :
    1 ≤ nComp ∧ nComp ≤ n ∧
    ∃ (selEs : List (IndexedEdge n)) (compFn : Fin n → Fin nComp),
      selEs.Subperm es ∧
      selLen = selLen0 + selEs.length ∧
      selEs.length + nComp = n ∧
      (∀ j (hj : j < selEs.length), m₃ (ctx.selBufBase + selLen0 + j) = selEs[j].id) ∧
      IsAcyclic (selEs.map IndexedEdge.toWeighted) ∧
      (∃ F_ext : List (WeightedEdge n ℕ),
        IsMinSpanningForest (es.map IndexedEdge.toWeighted)
          (selEs.map IndexedEdge.toWeighted ++ F_ext)) ∧
      Function.Surjective compFn ∧
      (∀ u : Fin n, m₃ (compBase + u.val) = (compFn u).val) ∧
      (∀ x y : Fin n, compFn x = compFn y ↔
        (edgePartition (selEs.map IndexedEdge.toWeighted)).rel x y = true) ∧
      (∀ c : Fin nComp,
        (∀ e ∈ es, compFn e.u = c ↔ compFn e.v = c) ∨
        ∃ A Z : Finset (Fin n),
          (∀ u ∈ A, compFn u = c) ∧
          ctx.thresh + 1 ≤ Z.card ∧
          ∀ z ∈ Z, z ∉ A ∧ ∃ e ∈ es, (e.u ∈ A ∧ e.v = z) ∨ (e.v ∈ A ∧ e.u = z)) := by
  have hvis_univ : visitedSet ctx.auxBase n n m₂ = Finset.univ := by
    ext v
    simp only [mem_visitedSet, Finset.mem_univ, iff_true]
    exact hph.hprev_vis v v.isLt
  have hcard : sel.length + nComp = n := by
    simpa only [hvis_univ, Finset.card_univ, Fintype.card_fin] using hph.hsel_card
  have hnc_pos : 1 ≤ nComp := by
    by_contra h0
    have := hph.hacyclic.length_le_pred hn1
    simp only [List.length_map] at this
    omega
  let selEs := sel.map (fun i => es[i.val])
  let compFn : Fin n → Fin nComp := fun u =>
    ⟨m₃ (compBase + u.val), by
      rw [hcomp u.val u.isLt]
      exact hph.hsup_range u (by rw [hvis_univ]; exact Finset.mem_univ u)⟩
  have hcomp_eq : ∀ u : Fin n, (compFn u).val =
      m₂ (ctx.auxBase + 2 * n + m₂ (ctx.auxBase + u.val)) := fun u => hcomp u.val u.isLt
  refine ⟨hnc_pos, hph.hncomp_le, selEs, compFn, selIdxs_subperm_es hph.hsel_nd,
    by simpa only [selEs, List.length_map] using hph.hsel_len,
    by simpa only [selEs, List.length_map] using hcard, fun j hj => ?_, hph.hacyclic, hph.hext,
    fun c => ?_, fun _ => rfl, fun x y => ?_, fun c => ?_⟩
  · have hj' : j < sel.length := by simpa only [selEs, List.length_map] using hj
    rw [hsel_m3 j hj']
    simpa only [selEs, List.getElem_map] using hph.hsel_buf j hj'
  · obtain ⟨⟨v, _, hv_eq⟩, _⟩ := hph.hcomp_deg c
    exact ⟨v, Fin.ext ((hcomp_eq v).trans hv_eq)⟩
  · rw [Fin.ext_iff, hcomp_eq x, hcomp_eq y]
    exact hph.hcomp_rel x (by rw [hvis_univ]; exact Finset.mem_univ x)
      y (by rw [hvis_univ]; exact Finset.mem_univ y)
  · obtain ⟨_, hcl | ⟨A, Z, _, hA, hZc, hZn⟩⟩ := hph.hcomp_deg c
    · left
      intro e he
      have h1 := hcl e he
      simp only [hvis_univ, Finset.mem_univ, true_and, Fin.ext_iff, hcomp_eq] at h1 ⊢
      exact h1
    · exact .inr ⟨A, Z, fun u hu => Fin.ext ((hcomp_eq u).trans (hA u hu)), hZc, hZn⟩

end Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase
