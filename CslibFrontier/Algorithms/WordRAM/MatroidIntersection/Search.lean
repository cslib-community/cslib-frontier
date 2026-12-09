/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matroid.Intersection.Solver
public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Core
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.BfsSemantics
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Bounds
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Searching a dense matroid exchange graph

The source/sink sets are represented by arcs from a fresh source and to a fresh sink.
All exchange arcs have unit capacity. Dense residual BFS on the zero flow therefore reads
the original graph. Its physical memory layout contains the row-major adjacency matrix,
a zero flow matrix, and distance and predecessor arrays.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.WordRAM.EdmondsKarp

/-- A dense unit-capacity network for multi-source/multi-target search. The first two
vertices are the added source and sink. The original vertices follow in index order. -/
@[expose] def searchNetwork {n : ℕ} (T : ExchTables (Fin n)) : Network (Fin (2 + n)) where
  s := Fin.castAdd n 0
  t := Fin.castAdd n 1
  cap u v := match finSumFinEquiv.symm u, finSumFinEquiv.symm v with
    | .inl a, .inr j => if a = 0 then (T.src j).toNat else 0
    | .inr i, .inl a => if a = 1 then (T.tgt i).toNat else 0
    | .inr i, .inr j => (T.arc i j).toNat
    | .inl _, .inl _ => 0

private theorem searchNetwork_cap_le_one {n : ℕ} (T : ExchTables (Fin n))
    (u v : Fin (2 + n)) : (searchNetwork T).cap u v ≤ 1 := by
  unfold searchNetwork
  dsimp only
  split <;> try split_ifs
  all_goals first | exact Bool.toNat_le _ | decide

open Cslib.Reachability in
/-- A walk through the exchange tables is a chain of positive residual arcs in the zero-flow
network after adding its virtual source and sink. -/
theorem isSrcTgtWalk_iff_searchNetwork_chain {n : ℕ} (T : ExchTables (Fin n)) (p : List (Fin n)) :
    let N := searchNetwork T
    let f := Network.Flow.zero N
    IsSrcTgtWalk (List.finRange n) T.arc T.src T.tgt p ↔
      (N.s :: (p.map (Fin.natAdd 2) ++ [N.t])).IsChain (fun a b => 0 < f.resCap a b) := by
  intro N f
  cases p with
  | nil => simp [IsSrcTgtWalk, N, f, Network.Flow.resCap, searchNetwork]
  | cons a l =>
    simp only [List.map_cons, List.cons_append, List.isChain_cons_cons]
    rw [← List.cons_append, ← List.map_cons, List.isChain_append, List.isChain_map]
    rw [List.getLast?_map, List.getLast?_eq_some_getLast (List.cons_ne_nil a l)]
    simp [IsSrcTgtWalk, IsWalk, N, f, Network.Flow.resCap,
      searchNetwork, Nat.pos_iff_ne_zero]
    tauto

private theorem unreachable_of_separator {n : ℕ} {T : ExchTables (Fin n)} {R : List (Fin n)}
    (hs : Cslib.Reachability.IsSrcTgtSeparator (List.finRange n) T.arc T.src T.tgt R) :
    let N := searchNetwork T
    ¬(Network.Flow.zero N).ResReachable N.s N.t := by
  let N := searchNetwork T
  let f := Network.Flow.zero N
  let inside (u : Fin (2 + n)) : Prop :=
    match finSumFinEquiv.symm u with
    | .inl a => a = 0
    | .inr v => v ∈ R
  obtain ⟨_, hstart, hclosed, hend⟩ := hs
  have step {u v : Fin (2 + n)} (hu : inside u) (ha : 0 < f.resCap u v) : inside v := by
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective u
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective v
    cases a with
    | inl a =>
      cases b with
      | inl b => simp [f, N, Network.Flow.resCap, searchNetwork] at ha
      | inr v =>
        have h : a = 0 := by simpa [inside] using hu
        subst a
        simp only [inside, Equiv.symm_apply_apply]
        apply hstart _ (by simp)
        simpa [f, N, Network.Flow.resCap, searchNetwork, Nat.pos_iff_ne_zero] using ha
    | inr u =>
      have hu' : u ∈ R := by simpa [inside] using hu
      cases b with
      | inl b => simp [f, N, Network.Flow.resCap, searchNetwork, hend u hu'] at ha
      | inr v =>
        simp only [inside, Equiv.symm_apply_apply]
        apply hclosed _ hu' _ (by simp)
        simpa [f, N, Network.Flow.resCap, searchNetwork, Nat.pos_iff_ne_zero] using ha
  have hin {v} (h : f.ResReachable N.s v) : inside v := by
    induction h with
    | refl => simp [inside, N, searchNetwork]
    | tail _ ha ih => exact step ih ha
  change ¬f.ResReachable N.s N.t
  intro h
  have bad := hin h
  simp [inside, N, searchNetwork] at bad

/-- The added sink is within finite BFS distance precisely when the verified exchange search
finds an augmenting walk. This also covers an empty candidate set and single-vertex walks. -/
theorem searchNetwork_dist_lt_iff {n : ℕ} (T : ExchTables (Fin n)) :
    let N := searchNetwork T
    (Network.Flow.zero N).resDist N.t < 2 + n ↔ (exchSearch (List.finRange n) T).isLeft := by
  let N := searchNetwork T
  change (Network.Flow.zero N).resDist N.t < 2 + n ↔ _
  have hdist := (Network.Flow.zero N).resDist_lt_card_iff_resReachable N.t
  rw [Fintype.card_fin] at hdist
  rw [hdist]
  rcases h : exchSearch (List.finRange n) T with p | R
  · have hp := Cslib.Reachability.isShortestSrcTgtWalk_of_findWalk_eq_inl h
    have hc := (isSrcTgtWalk_iff_searchNetwork_chain T p).mp hp.1
    exact ⟨fun _ => rfl, fun _ => reflTransGen_of_pathArcs rfl
      (List.getLast?_eq_some_iff.mpr ⟨N.s :: _, rfl⟩)
      (List.isChain_iff_forall_mem_consecutivePairs.mp hc)⟩
  · have hs := Cslib.Reachability.isSrcTgtSeparator_of_findWalk_eq_inr h
    simp [N, unreachable_of_separator hs]

/-- One standard-basis RAM subroutine, independent of the word width and the input graph,
searches a prepared dense exchange graph in quadratic time. The matrix, zero flow and scratch
area occupy separate blocks. Distances use the vertex count as the unreachable sentinel;
each reachable non-source vertex has a predecessor one layer closer on a positive-capacity arc. -/
theorem exists_search_code :
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin 5 ↪ Fin r) (code : Code .standard r),
      0 < C ∧ (∀ i, src i ≠ frontier) ∧
      ∀ {n w : ℕ} (T : ExchTables (Fin n)) (mb sb : ℕ) (x : Data r),
        let N := searchNetwork T
        let f := Network.Flow.zero N
        let c : Ctx := ⟨2 + n, mb, sb, 1⟩
        x.Bounded w → x.regs ∘ src = WordEncoding.encode (c, N.s.val) →
        CtxFits w c → sb + ekScratch (2 + n) ≤ x.regs frontier →
        (∀ u v, x.mem (mb + u.val * (2 + n) + v.val) = N.cap u v) →
        (∀ u v : Fin (2 + n), x.mem (sb + u.val * (2 + n) + v.val) = 0) →
        ∃ y, ExecWithin w code x y (C * ((2 + n) + 1) ^ 2) ∧
          (∀ a, a < distAddr c 0 ∨ predAddr c c.n ≤ a → y.mem a = x.mem a) ∧
          (∀ v, y.mem (distAddr c v.val) = f.resDist v) ∧
          (y.mem (distAddr c N.t.val) < 2 + n ↔ (exchSearch (List.finRange n) T).isLeft) ∧
          ∀ v, 0 < f.resDist v → f.resDist v < 2 + n →
            ∃ u, y.mem (predAddr c v.val) = u.val ∧
              f.resDist u + 1 = f.resDist v ∧ 0 < N.cap u v := by
  obtain ⟨k, C, emit, h⟩ := Internal.bfsProg_realizes
  obtain ⟨r, fr, src, tmp, hd, hf, hs⟩ := exists_standardPlacement 5 0 k
  refine ⟨r, 9 * (C + 1), fr, src, (emit fr src tmp).mapSimulates .exactStandard,
    by positivity, hs, ?_⟩
  intro n w T mb sb x N f c hx harg hc hfr hmat hzero
  let st := memoryState fr x
  have hv := Internal.validHistory_bfsProg (d := (c, N.s.val)) hc N.s.isLt
    ⟨wellFormed_memoryState hx, hfr⟩
  obtain ⟨y, hy, hstate, _, _⟩ := (h fr src tmp tmp.injective hd hf hs).2 w (c, N.s.val) x hx harg
    ⟨hc, N.s.isLt⟩ hv
  have hmem := congrArg Memory.State.mem hstate
  rw [clientState_width] at hmem
  have hW : Internal.MatLoaded (2 + n) mb N.cap st := hmat
  have hF : Internal.FlowStored sb f st := hzero
  obtain ⟨_, hdist, hpred⟩ :=
    Internal.bfsProg_spec (src := N.s) (snk := N.t) (searchNetwork_cap_le_one T) hc.1 hW f hF
  change y.mem = _ at hmem
  refine ⟨y, (hy.mapSimulates .exactStandard).mono ?_,
    fun a ha => (congrFun hmem a).trans
      (Internal.preservesAt_bfsProg (d := (c, N.s.val)) N.s.isLt ha st),
    fun v => (congrFun hmem _).trans (hdist v), ?_, ?_⟩
  · have hb := Internal.memoryCost_bfsProg_le (c, N.s.val) st
    have hpos : 1 ≤ ((2 + n) + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    dsimp only at hy ⊢
    calc
      _ ≤ C * (8 * ((2 + n) + 1) ^ 2 + 1) := Nat.mul_le_mul_left _ (by
        change memoryCost _ st + 0 + 1 ≤ _
        simpa [c] using hb)
      _ ≤ 9 * (C + 1) * ((2 + n) + 1) ^ 2 := by nlinarith
  · rw [(congrFun hmem _).trans (hdist N.t)]
    exact searchNetwork_dist_lt_iff T
  · intro v hv hl
    obtain ⟨u, hu, hd, hc⟩ := hpred v hv hl
    exact ⟨u, (congrFun hmem _).trans hu, hd, by simpa [f, Network.Flow.resCap] using hc⟩

end Cslib.Algorithms.WordRAM.MatroidIntersection
