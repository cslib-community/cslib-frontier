/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.Scan
public import CslibFrontier.Foundations.Data.Nat.IterLog
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Ring

/-!
# Fredman–Tarjan Bounded-Heap Phase Driver and Phase-Rank Decrease

Implements and verifies a single bounded-heap contraction phase step (`ftPhaseProg`) and its
`Nat.iterClogBeta` phase-rank decrease (`ftPhase_rank_lt_of_shrink`) atop `DenseCase/Scan`,
formalizing the inner phase of `[FredmanTarjan1987]` (Section 3, "Minimum Spanning Trees",
pp. 605–607) as structured for `[PettieRamachandran2002]` (Section 3.4, `DenseCase`) toward
issue `#8624`.

## Source Mapping and Single-Phase Scope

* **Single-phase scope (`#8624`)**: `ftPhaseProg` implements one bounded-heap contraction phase
  from a caller-supplied `HoldsIndexedEdges` and `HoldsUndirCSR` layout; inter-phase contraction,
  deduplication, isolated-vertex compaction, and the full multi-phase `O(m β(m, n))` `DenseCase`
  driver compose with `GraphOps.{Components, Dedup}` in follow-up modules under `#8624`.
* **Parameters, model, and multigraphs**: `mRef` supplies the outer reference edge count with
  word-safe clamped heap-size threshold `min n (2 ^ ((2 * mRef) / n))` (`memoryCost` bounded by
  `234 * es.length + 156 * n + 184 * mRef + 7` and uniform `Program .standard` register work at
  most `(2 * mRef) / n + 2`), and `es : List (IndexedEdge n)` admits disconnected multigraphs
  with self-loops, parallel edges, and duplicate `ℕ` weights.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.ftPhaseProg`: full bounded-heap
  contraction phase as a `Memory.Prog FTPhaseOut`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.ftPhaseProgSafe`: word-width safety
  precondition for `ftPhaseProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.ftPhaseRank`: potential rank
  `Nat.iterClogBeta ((2 * mRef) / nCur) nCur` measuring remaining contraction phases.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.realizes_ftPhaseProg`: `Realizes .exact`
  witness with `work ≤ (2 * args.mRef) / args.n + 2`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.ftPhaseProg_spec`: correctness,
  framing, and `memoryCost ≤ 234 * es.length + 156 * n + 184 * mRef + 7`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.ftPhase_rank_lt_of_shrink`: strict
  phase-rank drop across surviving non-isolated supervertices.

## References

* `[FredmanTarjan1987]`: Michael L. Fredman and Robert Endre Tarjan, "Fibonacci Heaps and Their Uses
  in Improved Network Optimization Algorithms", *JACM* 34(3), 1987, Section 3 ("Minimum Spanning
  Trees"), pp. 605–607.
* `[PettieRamachandran2002]`: Seth Pettie and Vijaya Ramachandran, "An Optimal Minimum Spanning
  Tree Algorithm", *JACM* 49(1), 2002, Section 3.4 (`DenseCase`).
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.PriorityQueue Cslib.DataStructure.PriorityQueue.FibonacciHeap
open Cslib.DataStructure.PriorityQueue.FibonacciHeap.Native
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.WordRAM.MinimumSpanningForest
open Cslib.Query.MinimumSpanningForest

/-! ## Private Inner Driver Sub-Programs and Word-Encoded Arguments -/

private structure FTAuxEnv where
  auxBase : ℕ
  n : ℕ

private word_enc_structure encFTAuxEnv : FTAuxEnv where
  auxBase : wordWords,
  n : wordWords

private instance : WordEncoding FTAuxEnv := ⟨2, encFTAuxEnv⟩

private structure FTPhaseIterAcc where
  sLim : ℕ
  nComp : ℕ
  selLen : ℕ

private word_enc_structure encFTPhaseIterAcc : FTPhaseIterAcc where
  sLim : wordWords,
  nComp : wordWords,
  selLen : wordWords

private instance : WordEncoding FTPhaseIterAcc := ⟨3, encFTPhaseIterAcc⟩

private structure FTPhaseBodyArgs where
  ctx : FTCtx
  selLen : ℕ

private word_enc_structure encFTPhaseBodyArgs : FTPhaseBodyArgs where
  ctx : encFTCtx,
  selLen : wordWords

private instance : WordEncoding FTPhaseBodyArgs := ⟨10, encFTPhaseBodyArgs⟩

private def ftInitTrStep (d : FTAuxEnv × ℕ) : Memory.Prog ℕ := do
  Memory.write (d.1.auxBase + d.2) d.1.n
  pure (d.2 + 1)

private def ftInitTrStepSafe (w : ℕ) (d : FTAuxEnv × ℕ) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (d.1.auxBase + d.1.n) ∧ Fits w d.1.n ∧ Fits w (d.2 + 1) ∧
    d.1.auxBase + d.2 < s.frontier

private theorem realizes_ftInitTrStep : Realizes .exact
    ftInitTrStep (appendWords encFTAuxEnv wordWords) wordWords ftInitTrStepSafe
    (fun _ _ => 0) := by
  unfold ftInitTrStep
  realize
  all_goals
    rcases h with ⟨h16, haux, hn, hs1, hfr⟩
    have hfront := hmem.frontier_fits
    fits

private def ftTreeStep (d : FTCtx × FTPhaseIterAcc) : Memory.Prog FTPhaseIterAcc := do
  let trS ← Memory.read (d.1.auxBase + d.2.sLim)
  if trS < d.1.n then
    pure ⟨d.2.sLim + 1, d.2.nComp, d.2.selLen⟩
  else do
    let res ← ftRunTree ⟨d.1, d.2.sLim, d.2.nComp, d.2.selLen⟩
    pure ⟨d.2.sLim + 1, res.1, res.2⟩

private def ftTreeStepSafe (w : ℕ) (d : FTCtx × FTPhaseIterAcc) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (d.1.auxBase + 5 * d.1.n) ∧ Fits w (d.2.sLim + 1) ∧
    d.2.sLim < d.1.n ∧ d.1.auxBase + 5 * d.1.n ≤ s.frontier ∧
    (¬(s.mem (d.1.auxBase + d.2.sLim) < d.1.n) →
      ftRunTreeSafe w ⟨d.1, d.2.sLim, d.2.nComp, d.2.selLen⟩ s)

private theorem realizes_ftTreeStep : Realizes .exact
    ftTreeStep (appendWords encFTCtx encFTPhaseIterAcc) encFTPhaseIterAcc
    ftTreeStepSafe (fun _ _ => 0) := by
  unfold ftTreeStep
  realize [realizes_ftRunTree]
  all_goals
    rcases h with ⟨h16, haux, hs1, hs, haux_fr, hrun⟩
    have hfront := hmem.frontier_fits
    first
    | exact hrun (by assumption)
    | fits

private def ftWriteCompStep (d : FTAuxEnv × ℕ) : Memory.Prog ℕ := do
  let trV ← Memory.read (d.1.auxBase + d.2)
  let supV ← Memory.read (d.1.auxBase + 2 * d.1.n + trV)
  Memory.write (d.1.auxBase + 3 * d.1.n + d.2) supV
  pure (d.2 + 1)

private def ftWriteCompStepSafe (w : ℕ) (d : FTAuxEnv × ℕ) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (d.1.auxBase + 4 * d.1.n) ∧ Fits w (d.2 + 1) ∧
    d.2 < d.1.n ∧ d.1.auxBase + 4 * d.1.n ≤ s.frontier ∧ s.mem (d.1.auxBase + d.2) < d.1.n

private theorem realizes_ftWriteCompStep : Realizes .exact
    ftWriteCompStep (appendWords encFTAuxEnv wordWords) wordWords ftWriteCompStepSafe
    (fun _ _ => 0) := by
  unfold ftWriteCompStep
  realize
  all_goals
    rcases h with ⟨h16, haux, hv1, hv, hfr, htr⟩
    have hfront := hmem.frontier_fits
    fits

private def ftPhaseBody (d : FTPhaseBodyArgs) : Memory.Prog FTPhaseOut := do
  let _ ← iterate ftInitTrStep ⟨d.ctx.auxBase, d.ctx.n⟩ d.ctx.n 0
  let res ← iterate ftTreeStep d.ctx d.ctx.n ⟨0, 0, d.selLen⟩
  let _ ← iterate ftWriteCompStep ⟨d.ctx.auxBase, d.ctx.n⟩ d.ctx.n 0
  pure ⟨res.nComp, d.ctx.auxBase + 3 * d.ctx.n, res.selLen⟩

private def ftPhaseBodySafe (w : ℕ) (d : FTPhaseBodyArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (d.ctx.auxBase + 4 * d.ctx.n) ∧ Fits w (d.ctx.n + 1) ∧ Fits w d.selLen ∧
    iterationSafe ftInitTrStep ftInitTrStepSafe w ⟨d.ctx.auxBase, d.ctx.n⟩ d.ctx.n 0 s ∧
    let s₁ := (Memory.spec 0).clientState s
      (iterate ftInitTrStep ⟨d.ctx.auxBase, d.ctx.n⟩ d.ctx.n 0)
    iterationSafe ftTreeStep ftTreeStepSafe w d.ctx d.ctx.n ⟨0, 0, d.selLen⟩ s₁ ∧
    let s₂ := (Memory.spec 0).clientState s₁
      (iterate ftTreeStep d.ctx d.ctx.n ⟨0, 0, d.selLen⟩)
    iterationSafe ftWriteCompStep ftWriteCompStepSafe w ⟨d.ctx.auxBase, d.ctx.n⟩ d.ctx.n 0 s₂

private theorem realizes_ftPhaseBody : Realizes .exact
    ftPhaseBody WordEncoding.encode WordEncoding.encode ftPhaseBodySafe (fun _ _ => 0) := by
  unfold ftPhaseBody
  realize [realizes_ftInitTrStep, realizes_ftTreeStep, realizes_ftWriteCompStep]
  all_goals
    rcases h with ⟨h16, haux, hn1, hsl, hi1, hi2, hi3⟩
    first
    | exact iterationSafe_imp hi1 (fun _ => rfl) (fun _ _ hs => hs)
    | exact iterationSafe_imp hi2 (fun _ => rfl) (fun _ _ hs => hs)
    | exact iterationSafe_imp hi3 (fun _ => rfl) (fun _ _ hs => hs)
    | fits

/-! ## Public Phase Program and Realization -/

/-- Allocates heap and scratch space, computes `K_p`, and runs the bounded-heap contraction
phase for `args`, returning `FTPhaseOut` (`nComp`, `compBase`, `selLen'`). -/
def ftPhaseProg (args : FTPhaseArgs) : Memory.Prog FTPhaseOut := do
  let fhBase ← allocProg args.n
  let auxBase ← Memory.alloc (5 * args.n)
  let thresh ← (fun d : ℕ × ℕ => computeThreshProg d.1 d.2) (args.n, args.mRef)
  ftPhaseBody ⟨⟨args.n, args.m, args.edgeBase, args.offBase, args.adjBase,
    fhBase, auxBase, args.selBufBase, thresh⟩, args.selLen⟩

/-- Native safety domain for `ftPhaseProg`. -/
def ftPhaseProgSafe (w : ℕ) (args : FTPhaseArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (s.frontier + (14 * args.n + 5)) ∧
    let fhBase := (Memory.spec 0).clientResult s (allocProg args.n)
    let s₁ := (Memory.spec 0).clientState s (allocProg args.n)
    let auxBase := (Memory.spec 0).clientResult s₁ (Memory.alloc (5 * args.n))
    let s₂ := (Memory.spec 0).clientState s₁ (Memory.alloc (5 * args.n))
    computeThreshProgSafe w (args.n, args.mRef) s₂ ∧
    let thresh := (Memory.spec 0).clientResult s₂ (computeThreshProg args.n args.mRef)
    let s₃ := (Memory.spec 0).clientState s₂ (computeThreshProg args.n args.mRef)
    ftPhaseBodySafe w ⟨⟨args.n, args.m, args.edgeBase, args.offBase, args.adjBase,
      fhBase, auxBase, args.selBufBase, thresh⟩, args.selLen⟩ s₃

/-- Uniform exact-basis realization of `ftPhaseProg` (`work ≤ (2 * args.mRef) / args.n + 2`). -/
theorem realizes_ftPhaseProg : Realizes .exact
    ftPhaseProg WordEncoding.encode WordEncoding.encode ftPhaseProgSafe
    (fun args _ => (2 * args.mRef) / args.n + 2) := by
  realize [realizes_allocProg, realizes_computeThreshProg, realizes_ftPhaseBody]
  all_goals
    rcases h with ⟨_, hfr, hct, hbody⟩
    dsimp only at hct hbody
    first
    | exact hfr.of_le (by omega)
    | exact hct
    | exact hbody

/-! ## Sub-Program Specifications -/

/-- The cells a phase may change: the Fibonacci heap block, the auxiliary block and the reserved
slice of the selection buffer. -/
@[region_simps] private def ftWorkSet (n selLen0 : ℕ) (ctx : FTCtx) : Set ℕ :=
  Set.Ico ctx.fhBase (ctx.fhBase + (9 * n + 5)) ∪ Set.Ico ctx.auxBase (ctx.auxBase + 5 * n) ∪
    Set.Ico (ctx.selBufBase + selLen0) (ctx.selBufBase + selLen0 + n)

/-- `FTStatic` survives a run that changes only the phase work cells. -/
private theorem FTStatic.of_modifies {w n K mRef selLen0 : ℕ} {ctx : FTCtx}
    {es : List (IndexedEdge n)} {s s' : Memory.State} (hs : FTStatic w n K mRef selLen0 ctx es s)
    (hm : Memory.Modifies (ftWorkSet n selLen0 ctx) s s') :
    FTStatic w n K mRef selLen0 ctx es s' := by
  have := hs.edgeLtFh; have := hs.offLtFh; have := hs.adjLtFh; have := hs.fhLtAux
  have := hs.edgeFr; have := hs.offFr; have := hs.adjFr
  have := hs.selDisjEdge; have := hs.selDisjOff; have := hs.selDisjAdj
  exact hs.of_step hm.1 fun a ha => hm.2 a (by omega) (by region_omega)

/-- A root already in an earlier tree: the phase invariant advances past it unchanged, and the
phase potential releases the root's scan credit of `8`. -/
private theorem FTPhaseInv.succ_of_visited {n mRef k nComp selLen0 selLen : ℕ} {ctx : FTCtx}
    {es : List (IndexedEdge n)} {selIdxs : List (Fin es.length)} {mem : ℕ → ℕ} (hk : k < n)
    (hph : FTPhaseInv ctx es k nComp selLen0 selLen selIdxs mem)
    (hvis : mem (ctx.auxBase + k) < n) :
    FTPhaseInv ctx es (k + 1) nComp selLen0 selLen selIdxs mem ∧
      phasePot ctx n mRef (k + 1) mem + 8 = phasePot ctx n mRef k mem := by
  have hlt : mem (ctx.auxBase + k) < k := by
    have := hph.hbound ⟨k, hk⟩; dsimp only at this; omega
  have hvis_eq : visitedSet ctx.auxBase n (k + 1) mem = visitedSet ctx.auxBase n k mem := by
    ext v; simp only [mem_visitedSet]; rcases hph.hbound v with h | h <;> omega
  refine ⟨{ hph with
    hbound := fun v => (hph.hbound v).imp_left (·.trans (Nat.lt_succ_self _))
    hprev_vis := fun v hv => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
      · exact (hph.hprev_vis v hv).trans (Nat.lt_succ_self _)
      · rw [hv]; exact hlt.trans (Nat.lt_succ_self _)
    hncomp_le := hph.hncomp_le.trans (Nat.le_succ _)
    hsel_card := hvis_eq ▸ hph.hsel_card
    hsel_verts := hvis_eq ▸ hph.hsel_verts
    hsup_range := hvis_eq ▸ hph.hsup_range
    hcomp_rel := hvis_eq ▸ hph.hcomp_rel
    hcomp_deg := hvis_eq ▸ hph.hcomp_deg }, ?_⟩
  simp only [phasePot_eq, ← mem_visitedSet, hvis_eq]
  omega

/-- Invariant of the tree-growing stage of a phase started at `s₀`, after the roots below `k`: the
accumulator's cursor is `k`, the frontier is unchanged, only the phase work cells changed, the
Fibonacci heap is empty with zero potential, and the phase invariant holds. -/
private def FTTreeLoopInv (w n K selLen0 : ℕ) (hn : Fits w n) (hK : Fits w K) (ctx : FTCtx)
    (es : List (IndexedEdge n)) (s₀ : Memory.State) (k : ℕ) (acc : FTPhaseIterAcc)
    (t : Memory.State) : Prop :=
  acc.sLim = k ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
    Memory.Modifies (ftWorkSet n selLen0 ctx) s₀ t ∧
    (framed hn hK ctx.fhBase).inv t ∧ (framed hn hK ctx.fhBase).abs t = IndexedMinPQ.empty n ∧
    potential n ((layout n ctx.fhBase).abs t) = 0 ∧
    ∃ selIdxs, FTPhaseInv ctx es k acc.nComp selLen0 acc.selLen selIdxs t.mem

/-- One root of the tree-growing stage: a root already in an earlier tree is skipped, and an
unvisited root grows a new tree (`ftRunTree_spec`). The step pays for itself from the phase
potential. -/
private theorem ftTreeStep_spec {w n K mRef selLen0 k : ℕ} {ctx : FTCtx}
    {es : List (IndexedEdge n)} {s₀ t : Memory.State} {acc : FTPhaseIterAcc}
    (hs : FTStatic w n K mRef selLen0 ctx es s₀) (hk : k < ctx.n)
    (h : FTTreeLoopInv w n K selLen0 hs.hn hs.hK ctx es s₀ k acc t) :
    ftTreeStepSafe w (ctx, acc) t ∧ ∃ c, FramedTriple w t (ftTreeStep (ctx, acc)) c
      (ftWorkSet n selLen0 ctx) fun acc' t' =>
        FTTreeLoopInv w n K selLen0 hs.hn hs.hK ctx es s₀ (k + 1) acc' t' ∧
        c + phasePot ctx n mRef (k + 1) t'.mem ≤ phasePot ctx n mRef k t.mem := by
  rcases acc with ⟨sLim, nComp, selLen⟩
  obtain ⟨hk_eq, htfr, htwf, htmod, hinv, hemp, hpot, sel, hph⟩ := h
  dsimp only at hk_eq hph
  subst sLim
  obtain rfl := hph.hsel_len
  have hcn := hs.cn
  have ht := hs.of_modifies htmod
  have := ht.auxFr; have := ht.fitAux; have := ht.fit16
  have hread : ∀ {c} {Q : FTPhaseIterAcc → Memory.State → Prop},
      FramedTriple w t (if t.mem (ctx.auxBase + k) < ctx.n then
          pure ⟨k + 1, nComp, selLen0 + sel.length⟩
        else ftRunTree ⟨ctx, k, nComp, selLen0 + sel.length⟩ >>= fun res =>
          pure ⟨k + 1, res.1, res.2⟩) c (ftWorkSet n selLen0 ctx) Q →
      FramedTriple w t (ftTreeStep (ctx, ⟨k, nComp, selLen0 + sel.length⟩)) (c + 1)
        (ftWorkSet n selLen0 ctx) Q :=
    fun h => .read_bind (by region_omega) h
  have hsafe : (¬t.mem (ctx.auxBase + k) < ctx.n →
      ftRunTreeSafe w ⟨ctx, k, nComp, selLen0 + sel.length⟩ t) →
      ftTreeStepSafe w (ctx, ⟨k, nComp, selLen0 + sel.length⟩) t :=
    fun h => ⟨by assumption, by region_omega, by region_omega, hk, by region_omega, h⟩
  by_cases hvis : t.mem (ctx.auxBase + k) < n
  · obtain ⟨hph', hpot'⟩ := hph.succ_of_visited (mRef := mRef) (hcn ▸ hk) hvis
    refine ⟨hsafe fun h => absurd (hcn ▸ hvis) h, _, hread (c := 0) ?_⟩
    rw [ite_eq_left (hcn ▸ hvis)]
    exact .pure ⟨⟨rfl, htfr, htwf, htmod, hinv, hemp, hpot, sel, hph'⟩, by omega⟩
  · have htr : t.mem (ctx.auxBase + k) = n := by
      have := hph.hbound ⟨k, hcn ▸ hk⟩; dsimp only at this; omega
    have hrt := ftRunTree_spec ht htwf (t := ⟨k, hcn ▸ hk⟩) htr hinv hemp hpot hph
    dsimp only at hrt
    obtain ⟨hsafe_rt, hv_rt, hfr_rt, hwf_rt, hmod_rt, hinv', hemp', hpot', ⟨sel', hph'⟩, hcost⟩ :=
      hrt
    have hm_rt : ∀ a, ((Memory.spec 0).clientState t
        (ftRunTree ⟨ctx, k, nComp, selLen0 + sel.length⟩)).mem a ≠ t.mem a →
        a ∈ ftWorkSet n selLen0 ctx := fun a ha => by_contra fun haS => ha (hmod_rt a
          (by simp only [footprint, Finset.mem_Ico]; region_omega) (by region_omega)
          (by region_omega) (by region_omega) (by region_omega))
    have hft_rt := FramedTriple.of_realization hv_rt hfr_rt hm_rt
    refine ⟨hsafe fun _ => hsafe_rt, _, hread (by
      rw [ite_eq_right (hcn ▸ hvis)]
      exact .call_eq hft_rt subset_rfl (.pure (c := 0) ⟨⟨rfl, hfr_rt.trans htfr, hwf_rt,
        htmod.trans ⟨hfr_rt.ge, fun a _ ha => by_contra fun hne => ha (hm_rt a hne)⟩,
        hinv', hemp', hpot', sel', hph'⟩, by have := hcn ▸ hk; simp only [phasePot_eq]; omega⟩))⟩

/-- The phase body on a prepared workspace: mark every vertex as outside all trees, grow a tree from
every root not yet in one, and write the supervertex map `comp`. -/
private theorem ftPhaseBody_spec {w n K mRef selLen0 : ℕ} {ctx : FTCtx}
    {es : List (IndexedEdge n)} {s : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s) (hwf : Memory.WellFormed w s)
    (hn1 : 1 ≤ n)
    (hfh_inv : (framed hs.hn hs.hK ctx.fhBase).inv s)
    (hfh_empty : (framed hs.hn hs.hK ctx.fhBase).abs s = IndexedMinPQ.empty n)
    (hfh_pot : potential n ((layout n ctx.fhBase).abs s) = 0) :
    ftPhaseBodySafe w ⟨ctx, selLen0⟩ s ∧
    FramedTriple w s (ftPhaseBody ⟨ctx, selLen0⟩)
      (234 * es.length + 142 * n + 92 * (n * ((2 * mRef) / n))) (ftWorkSet n selLen0 ctx)
      fun res s' => s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
    res.compBase = ctx.auxBase + 3 * n ∧
    1 ≤ res.nComp ∧ res.nComp ≤ n ∧
    ∃ (selEs : List (IndexedEdge n)) (compFn : Fin n → Fin res.nComp),
      selEs.Subperm es ∧
      res.selLen = selLen0 + selEs.length ∧
      selEs.length + res.nComp = n ∧
      (∀ j (hj : j < selEs.length), s'.mem (ctx.selBufBase + selLen0 + j) = selEs[j].id) ∧
      IsAcyclic (selEs.map IndexedEdge.toWeighted) ∧
      (∃ F_ext : List (WeightedEdge n ℕ),
        IsMinSpanningForest (es.map IndexedEdge.toWeighted)
          (selEs.map IndexedEdge.toWeighted ++ F_ext)) ∧
      Function.Surjective compFn ∧
      (∀ u : Fin n, s'.mem (res.compBase + u.val) = (compFn u).val) ∧
      (∀ x y : Fin n, compFn x = compFn y ↔
        (edgePartition (selEs.map IndexedEdge.toWeighted)).rel x y = true) ∧
      (∀ c : Fin res.nComp,
        (∀ e ∈ es, compFn e.u = c ↔ compFn e.v = c) ∨
        ∃ A Z : Finset (Fin n),
          (∀ u ∈ A, compFn u = c) ∧
          ctx.thresh + 1 ≤ Z.card ∧
          ∀ z ∈ Z, z ∉ A ∧ ∃ e ∈ es, (e.u ∈ A ∧ e.v = z) ∨ (e.v ∈ A ∧ e.u = z)) := by
  have hcn := hs.cn; have h16 := hs.fit16; have hn := hs.hn
  have := hs.auxFr; have := hs.fitAux; have := hs.fhLtAux; have := hs.selFr
  have := hs.selDisjAux; have := hs.fitSel
  -- Stage 1: no vertex lies in a tree yet (`tr[v] = n`).
  obtain ⟨hsafe₁, hft₁⟩ := FramedTriple.iterate (c := 1) (body := ftInitTrStep)
    (safe := ftInitTrStepSafe) (d := (⟨ctx.auxBase, ctx.n⟩ : FTAuxEnv)) (n := ctx.n) (a₀ := 0)
    (S := Set.Ico ctx.auxBase (ctx.auxBase + n))
    (Q := fun _ t => t.frontier = s.frontier ∧ ∀ i < n, t.mem (ctx.auxBase + i) = n)
    (fun k a t => a = k ∧ t.frontier = s.frontier ∧ ∀ i < k, t.mem (ctx.auxBase + i) = n)
    ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk a t ⟨ha, htfr, hdone⟩ _ => by
      subst ha
      refine ⟨⟨h16, by region_omega, by region_omega, by region_omega, by region_omega⟩, ?_⟩
      unfold ftInitTrStep
      framed_walk
      exact ⟨rfl, htfr, Nat.forall_lt_succ_right.2
        ⟨fun i hi => by update_simp; exact hdone i hi, by update_simp; exact hcn⟩⟩)
    fun _ t ⟨_, hfr, h⟩ _ => ⟨hfr, hcn ▸ h⟩
  obtain ⟨_, s₁, -, hs₁, h₁, hmod₁, ⟨hfr₁, htr₁⟩, hwf₁⟩ := (hft₁.wellFormed hwf).exists_eq
  obtain ⟨hinv₁, habs₁, hpot₁⟩ := framed_preserved (s' := s₁) hfh_inv
    (fun a ha => by
      simp only [footprint, Finset.mem_Ico] at ha
      exact hmod₁.2 a (by omega) (by region_omega))
    hmod₁.1 (hfr₁ ▸ hwf.frontier_fits)
  have hs₁' := hs.of_modifies (hmod₁.mono (by region_omega))
  have hphase₀ : FTPhaseInv ctx es 0 0 selLen0 selLen0 [] s₁.mem := by
    have hvis0 : visitedSet ctx.auxBase n 0 s₁.mem = ∅ := by ext v; simp [mem_visitedSet]
    refine ⟨fun v => Or.inr (htr₁ v.val v.isLt), fun _ hv => absurd hv (by omega),
      le_rfl, rfl, by rw [hvis0]; simp, List.nodup_nil, fun _ h => by simp at h,
      by simp [isAcyclic_nil],
      exists_extend_isMinSpanningForest_of_subperm_msfEdges
        (es.map IndexedEdge.toWeighted) [] List.nil_subperm,
      fun _ hj => by simp at hj,
      fun _ hv => by rw [hvis0] at hv; simp at hv,
      fun _ hx => by rw [hvis0] at hx; simp at hx,
      fun c => absurd c.isLt (by omega)⟩
  -- Stage 2: grow a tree from every root not yet in a tree.
  obtain ⟨hsafe₂, hv₂, hc₂, hmod₂, hinv₂⟩ :=
    iterate_potential_spec ftTreeStep ftTreeStepSafe w ctx 0 ctx.n
    (FTTreeLoopInv w n K selLen0 hs.hn hs.hK ctx es s₁) (fun k _ t => phasePot ctx n mRef k t.mem)
    (ftWorkSet n selLen0 ctx) (fun k hk acc t h => by
      obtain ⟨hsafe, c, hft⟩ := ftTreeStep_spec hs₁' hk h
      obtain ⟨hv, hc, hm, hinv, hpot⟩ := framedTriple_iff_realization.mp hft
      exact ⟨hsafe, hv, by omega, hm, hinv⟩)
    ⟨0, 0, selLen0⟩ s₁ ⟨rfl, rfl, hwf₁, .refl _ _, hinv₁, habs₁.trans hfh_empty,
      hpot₁.trans hfh_pot, [], hphase₀⟩
  have hft₂ : FramedTriple w s₁ (iterate ftTreeStep ctx ctx.n ⟨0, 0, selLen0⟩)
      (phasePot ctx n mRef 0 s₁.mem) (ftWorkSet n selLen0 ctx)
      (FTTreeLoopInv w n K selLen0 hs.hn hs.hK ctx es s₁ ctx.n) :=
    framedTriple_iff_realization.mpr ⟨hv₂, by omega, hmod₂, hinv₂⟩
  obtain ⟨res₂, s₂, -, hs₂, h₂, -, -, hfr₂, hwf₂, hmod₂, -, -, -, sel, hphF⟩ := hft₂.exists_eq
  have hvis_univ : visitedSet ctx.auxBase n ctx.n s₂.mem = Finset.univ := by
    ext v; simp only [mem_visitedSet, Finset.mem_univ, iff_true]
    exact hphF.hprev_vis v (hcn ▸ v.isLt)
  have htr₂ : ∀ i < n, s₂.mem (ctx.auxBase + i) < n := fun i hi => by
    have := hphF.hprev_vis ⟨i, hi⟩ (by omega); dsimp only at this; omega
  -- Stage 3: write each vertex's supervertex label `comp[v] = sup[tr[v]]`.
  obtain ⟨hsafe₃, hft₃⟩ := FramedTriple.iterate (c := 3) (body := ftWriteCompStep)
    (safe := ftWriteCompStepSafe) (d := (⟨ctx.auxBase, ctx.n⟩ : FTAuxEnv)) (n := ctx.n) (a₀ := 0)
    (S := Set.Ico (ctx.auxBase + 3 * n) (ctx.auxBase + 4 * n))
    (Q := fun _ t => t.frontier = s₂.frontier ∧ ∀ i < n, t.mem (ctx.auxBase + 3 * n + i) =
      s₂.mem (ctx.auxBase + 2 * n + s₂.mem (ctx.auxBase + i)))
    (fun k a t => a = k ∧ t.frontier = s₂.frontier ∧ ∀ i < k,
      t.mem (ctx.auxBase + 3 * n + i) = s₂.mem (ctx.auxBase + 2 * n + s₂.mem (ctx.auxBase + i)))
    ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk a t ⟨ha, htfr, hdone⟩ hm => by
      subst ha
      have htr : t.mem (ctx.auxBase + a) = s₂.mem (ctx.auxBase + a) :=
        hm.2 _ (by omega) (by region_omega)
      have htr_lt := htr₂ a (by omega)
      have hsup : t.mem (ctx.auxBase + 2 * ctx.n + t.mem (ctx.auxBase + a)) =
          s₂.mem (ctx.auxBase + 2 * n + s₂.mem (ctx.auxBase + a)) := by
        rw [htr, hcn]; exact hm.2 _ (by omega) (by region_omega)
      refine ⟨⟨h16, by region_omega, by region_omega, hk, by region_omega, by dsimp only; omega⟩,
        ?_⟩
      unfold ftWriteCompStep
      framed_walk
      · rw [hsup]; exact hwf₂.mem_fits _
      refine ⟨rfl, htfr, Nat.forall_lt_succ_right.2 ⟨fun i hi => ?_, ?_⟩⟩
      · update_simp; exact hdone i hi
      · update_simp; exact hsup)
    fun _ t ⟨_, hfr, h⟩ _ => ⟨hfr, hcn ▸ h⟩
  obtain ⟨_, s₃, -, -, h₃, hmod₃, ⟨hfr₃, hcomp⟩, hwf₃⟩ := (hft₃.wellFormed hwf₂).exists_eq
  -- Compose the three stages.
  have hpot0 := phasePot_zero_le (mRef := mRef) hs₁'.hcsr
  have hcard : sel.length + res₂.nComp = n := by
    simpa only [hvis_univ, Finset.card_univ, Fintype.card_fin] using hphF.hsel_card
  have hnc_pos : 1 ≤ res₂.nComp := by
    by_contra h0
    have := hphF.hacyclic.length_le_pred hn1
    simp only [List.length_map] at this
    omega
  refine ⟨by
    dsimp only [ftPhaseBodySafe]; rw [hs₁, hs₂]
    exact ⟨h16, by region_omega, by region_omega, by region_omega, hsafe₁, hsafe₂, hsafe₃⟩, ?_⟩
  unfold ftPhaseBody
  framed_walk
  let selEs := sel.map (fun i => es[i.val])
  let compFn : Fin n → Fin res₂.nComp := fun u =>
    ⟨s₃.mem (ctx.auxBase + 3 * n + u.val), by
      rw [hcomp u.val u.isLt]
      exact hphF.hsup_range u (by rw [hvis_univ]; exact Finset.mem_univ u)⟩
  have hcomp_eq : ∀ u : Fin n, (compFn u).val =
      s₂.mem (ctx.auxBase + 2 * n + s₂.mem (ctx.auxBase + u.val)) := fun u => hcomp u.val u.isLt
  have := hphF.hncomp_le
  refine ⟨by omega, hwf₃, by dsimp only; rw [hcn], hnc_pos, by dsimp only; omega, selEs, compFn,
    selIdxs_subperm_es hphF.hsel_nd,
    by simpa only [selEs, List.length_map] using hphF.hsel_len,
    by simpa only [selEs, List.length_map] using hcard, fun j hj => ?_, hphF.hacyclic, hphF.hext,
    fun c => ?_, fun u => by rw [hcn], fun x y => ?_, fun c => ?_⟩
  · have hj' : j < sel.length := by simpa only [selEs, List.length_map] using hj
    rw [hmod₃.2 _ (by omega) (by region_omega)]
    simpa only [selEs, List.getElem_map] using hphF.hsel_buf j hj'
  · obtain ⟨⟨v, _, hv_eq⟩, _⟩ := hphF.hcomp_deg c
    exact ⟨v, Fin.ext ((hcomp_eq v).trans hv_eq)⟩
  · rw [Fin.ext_iff, hcomp_eq x, hcomp_eq y]
    exact hphF.hcomp_rel x (by rw [hvis_univ]; exact Finset.mem_univ x)
      y (by rw [hvis_univ]; exact Finset.mem_univ y)
  · obtain ⟨_, hcl | ⟨A, Z, _, hA, hZc, hZn⟩⟩ := hphF.hcomp_deg c
    · left; intro e he
      have h1 := hcl e he
      simp only [hvis_univ, Finset.mem_univ, true_and, Fin.ext_iff, hcomp_eq] at h1 ⊢
      exact h1
    · exact .inr ⟨A, Z, fun u hu => Fin.ext ((hcomp_eq u).trans (hA u hu)), hZc, hZn⟩

/-! ## Public Phase Specification and Phase-Rank Decrease -/

/-- Specification of `ftPhaseProg`: executes one Fredman–Tarjan bounded-heap phase on an active
graph `es`, producing `FTPhaseOut` (`nComp`, `compBase`, `selLen'`) with `1 ≤ nComp ≤ n`, acyclic
selected edges extending to a minimum spanning forest of `es`, supervertex map `comp`, and
Fredman–Tarjan degree/closed-component witness, in memory cost
`≤ 234 * es.length + 156 * n + 184 * mRef + 7`. -/
theorem ftPhaseProg_spec {w n mRef : ℕ} {es : List (IndexedEdge n)}
    {edgeBase offBase adjBase selBufBase selLen0 : ℕ} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hn1 : 1 ≤ n)
    (hfit_mRef : Fits w (2 * mRef + 1))
    (hfit_fr : Fits w (s.frontier + (14 * n + 5)))
    (hoff_fr : offBase + n + 1 ≤ s.frontier)
    (hadj_fr : adjBase + 4 * es.length ≤ s.frontier)
    (hedge_fr : edgeBase + 4 * es.length ≤ s.frontier)
    (hsel_fr : selBufBase + selLen0 + n ≤ s.frontier)
    (hsel_disj_edge : selBufBase + selLen0 + n ≤ edgeBase ∨
      edgeBase + 4 * es.length ≤ selBufBase + selLen0)
    (hsel_disj_off : selBufBase + selLen0 + n ≤ offBase ∨
      offBase + n + 1 ≤ selBufBase + selLen0)
    (hsel_disj_adj : selBufBase + selLen0 + n ≤ adjBase ∨
      adjBase + 4 * es.length ≤ selBufBase + selLen0)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hcsr : HoldsUndirCSR offBase adjBase es s.mem) :
    let args : FTPhaseArgs :=
      ⟨n, es.length, mRef, edgeBase, offBase, adjBase, selBufBase, selLen0⟩
    let prog := ftPhaseProg args
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    ftPhaseProgSafe w args s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    s'.frontier = s.frontier + (14 * n + 5) ∧
    Memory.WellFormed w s' ∧
    (∀ a < s.frontier,
      (a < selBufBase + selLen0 ∨ selBufBase + selLen0 + n ≤ a) → s'.mem a = s.mem a) ∧
    res.compBase + n ≤ s'.frontier ∧
    1 ≤ res.nComp ∧ res.nComp ≤ n ∧
    (∃ (selEs : List (IndexedEdge n)) (compFn : Fin n → Fin res.nComp),
      selEs.Subperm es ∧
      res.selLen = selLen0 + selEs.length ∧
      selEs.length + res.nComp = n ∧
      (∀ j (hj : j < selEs.length), s'.mem (selBufBase + selLen0 + j) = selEs[j].id) ∧
      IsAcyclic (selEs.map IndexedEdge.toWeighted) ∧
      (∃ F_ext : List (WeightedEdge n ℕ),
        IsMinSpanningForest (es.map IndexedEdge.toWeighted)
          (selEs.map IndexedEdge.toWeighted ++ F_ext)) ∧
      Function.Surjective compFn ∧
      (∀ u : Fin n, s'.mem (res.compBase + u.val) = (compFn u).val) ∧
      (∀ x y : Fin n, compFn x = compFn y ↔
        (edgePartition (selEs.map IndexedEdge.toWeighted)).rel x y = true) ∧
      (∀ c : Fin res.nComp,
        (∀ e ∈ es, compFn e.u = c ↔ compFn e.v = c) ∨
        ∃ A Z : Finset (Fin n),
          (∀ u ∈ A, compFn u = c) ∧
          min n (2 ^ ((2 * mRef) / n)) + 1 ≤ Z.card ∧
          ∀ z ∈ Z, z ∉ A ∧ ∃ e ∈ es, (e.u ∈ A ∧ e.v = z) ∨ (e.v ∈ A ∧ e.u = z))) ∧
    memoryCost prog s ≤ 234 * es.length + 156 * n + 184 * mRef + 7 := by
  let K : ℕ := (es.map IndexedEdge.weight).foldr max 0
  have hK_es : ∀ e ∈ es, e.weight ≤ K := fun e he =>
    List.le_max_of_le' 0 (List.mem_map_of_mem (f := IndexedEdge.weight) he) le_rfl
  have hK : Fits w K := by
    have hm : K ∈ 0 :: es.map IndexedEdge.weight := by
      dsimp only [K]
      rw [List.foldr_eq_foldl]
      exact List.max_mem (l := 0 :: es.map IndexedEdge.weight) (List.cons_ne_nil _ _)
    rcases List.mem_cons.mp hm with hzero | hm
    · rw [hzero]
      exact h16.of_le (Nat.zero_le _)
    · obtain ⟨e, he, hweight⟩ := List.mem_map.mp hm
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      rw [← hweight, ← (hin i hi).2.2.1]
      exact hwf.mem_fits _
  have hfit_2m : Fits w (2 * es.length + 1) := by
    by_cases hm0 : es.length = 0
    · rw [hm0]; exact h16.of_le (by omega)
    · exact hwf.frontier_fits.of_le (by omega)
  have hfit_sel : Fits w (selLen0 + n + 1) := hfit_fr.of_le (by omega)
  have hn : Fits w n := hfit_fr.of_le (by omega)
  have hmul_div : n * ((2 * mRef) / n) ≤ 2 * mRef := Nat.mul_div_le (2 * mRef) n
  -- The heap block at `s.frontier`, then the auxiliary block, then the threshold.
  let s₁ : Memory.State := ⟨clear s.mem s.frontier (9 * n + 5), s.frontier + (9 * n + 5)⟩
  let s₂ : Memory.State := ⟨clear s₁.mem s₁.frontier (5 * n), s₁.frontier + 5 * n⟩
  have hfr₁ : s₁.frontier = s.frontier + (9 * n + 5) := rfl
  have hfr₂ : s₂.frontier = s₁.frontier + 5 * n := rfl
  have hmem₂ : ∀ a < s.frontier, s₂.mem a = s.mem a := fun a ha =>
    (clear_of_not_owns (by simp only [Block.Owns]; omega)).trans
      (clear_of_not_owns (by simp only [Block.Owns]; omega))
  have hwf₂ : Memory.WellFormed w s₂ := wellFormed_clientState (s := s₁)
    (wellFormed_clientState hwf (validHistory_alloc (hfit_fr.of_le (by omega))))
    (validHistory_alloc (hfit_fr.of_le (by omega)))
  obtain ⟨hinv₁, hemp₁⟩ := framed_alloc hn hK s
  have hpot₁ : potential n ((layout n s.frontier).abs s₁) = 0 := by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := allocProg_spec hwf hn hK (hfit_fr.of_le (by omega))
    exact h
  obtain ⟨hinv₂, habs₂, hpot₂⟩ := framed_preserved (s' := s₂) hinv₁
    (fun a ha => clear_of_not_owns (by
      simp only [footprint, Finset.mem_Ico] at ha; simp only [Block.Owns]; omega))
    (by dsimp only; omega) (hfit_fr.of_le (by omega))
  obtain ⟨hsafe_ct, hv_ct, hs_ct, hthresh, -, -, hc_ct⟩ :=
    computeThreshProg_spec (s := s₂) hfit_mRef (hfit_fr.of_le (by omega)) hn1
  have hft_ct := FramedTriple.of_readOnly hv_ct hs_ct rfl hc_ct.le
  let ctx : FTCtx := ⟨n, es.length, edgeBase, offBase, adjBase, s.frontier, s₁.frontier,
    selBufBase, (Memory.spec 0).clientResult s₂ (computeThreshProg n mRef)⟩
  have hs_ctx : FTStatic w n K mRef selLen0 ctx es s₂ :=
    { fit16 := h16, cn := rfl, cm := rfl, hn := hn, hK := hK, fit2m := hfit_2m, fitSel := hfit_sel
      fitFh := by region_omega, fitAux := by region_omega, fitOff := by region_omega
      fitAdj := by region_omega, fitEdge := by region_omega
      offFr := by region_omega, adjFr := by region_omega, edgeFr := by region_omega
      auxFr := by region_omega, selFr := by region_omega, fhLtAux := by region_omega
      edgeLtFh := hedge_fr, offLtFh := hoff_fr, adjLtFh := hadj_fr
      selDisjFh := Or.inl hsel_fr, selDisjAux := Or.inl (by region_omega)
      selDisjEdge := hsel_disj_edge, selDisjOff := hsel_disj_off, selDisjAdj := hsel_disj_adj
      hin := hin.congr fun a _ ha => hmem₂ a (by region_omega)
      hcsr := hcsr.congr (fun a _ ha => hmem₂ a (by region_omega))
        (fun a _ ha => hmem₂ a (by region_omega))
      hKes := hK_es
      threshLe := by dsimp only [ctx]; rw [hthresh]; exact min_le_right _ _ }
  obtain ⟨hsafe_b, hft_b⟩ :=
    ftPhaseBody_spec hs_ctx hwf₂ hn1 hinv₂ (habs₂.trans hemp₁) (hpot₂.trans hpot₁)
  obtain ⟨resB, s₄, -, -, hB, -, hfr₄, hwf₄, hcompBase, hnc1, hnc_le, hsel⟩ := hft_b.exists_eq
  let args : FTPhaseArgs := ⟨n, es.length, mRef, edgeBase, offBase, adjBase, selBufBase, selLen0⟩
  have hft : FramedTriple w s (ftPhaseProg args) (234 * es.length + 156 * n + 184 * mRef + 7)
      (ftWorkSet n selLen0 ctx) fun r t => r = resB ∧ t = s₄ := by
    unfold ftPhaseProg allocProg
    dsimp only [args]
    framed_triple
  obtain ⟨hv, hc, hmod, hres, hst⟩ := framedTriple_iff_realization.mp hft
  refine ⟨⟨h16, hfit_fr, hsafe_ct, ?_⟩, hv, ?_⟩
  · change ftPhaseBodySafe w ⟨ctx, selLen0⟩
      ((Memory.spec 0).clientState s₂ (computeThreshProg n mRef))
    rw [hs_ct]; exact hsafe_b
  rw [hres, hst]
  simp only [ctx, hthresh] at hsel
  exact ⟨by omega, hwf₄, fun a ha hd => (hst ▸ hmod).2 a ha (by region_omega),
    by rw [hcompBase]; region_omega, hnc1, hnc_le, hsel, hc⟩

/-- Bounded-heap phase rank `β(m_ref, n_p) = Nat.iterClogBeta ((2 * m_ref) / n_p) n_p`
(and `0` when `n_p = 0`). -/
@[expose] def ftPhaseRank (mRef nCur : ℕ) : ℕ :=
  if nCur = 0 then 0 else Nat.iterClogBeta ((2 * mRef) / nCur) nCur

/-- Strictly decreasing phase rank whenever a phase produces `nOut ≤ nComp ≤ n` surviving
non-isolated vertices (`hnoniso`) atop loop-free deduplicated contracted edges `esDedup`. -/
theorem ftPhase_rank_lt_of_shrink {n nComp nOut mRef : ℕ}
    {es : List (IndexedEdge n)} {compFn : Fin n → Fin nComp}
    {esCon esDedup : List (IndexedEdge nComp)}
    {lift : Fin nOut → Fin nComp} {esOut : List (IndexedEdge nOut)}
    (hn1 : 1 ≤ n) (hm_le : es.length ≤ mRef) (hno : nOut ≤ nComp) (hnc : nComp ≤ n)
    (hdeg : ∀ c : Fin nComp,
      (∀ e ∈ es, compFn e.u = c ↔ compFn e.v = c) ∨
      ∃ A Z : Finset (Fin n),
        (∀ u ∈ A, compFn u = c) ∧
        min n (2 ^ ((2 * mRef) / n)) + 1 ≤ Z.card ∧
        ∀ z ∈ Z, z ∉ A ∧ ∃ e ∈ es, (e.u ∈ A ∧ e.v = z) ∨ (e.v ∈ A ∧ e.u = z))
    (hes_con : es.map (fun e => ⟨compFn e.u, compFn e.v, e.weight, e.id⟩) = esCon)
    (hdedup_sub : esDedup.Subperm esCon)
    (hdedup_noloop : ∀ e ∈ esDedup, e.u ≠ e.v)
    (hlift_inj : Function.Injective lift)
    (hes_out : esOut.map (fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩) = esDedup)
    (hnoniso : ∀ y : Fin nOut, ∃ e ∈ esOut, e.u = y ∨ e.v = y) :
    nOut ≤ n ∧ ftPhaseRank mRef nOut < ftPhaseRank mRef n := by
  have hn_le : nOut ≤ n := hno.trans hnc
  refine ⟨hn_le, ?_⟩
  dsimp only [ftPhaseRank]
  rw [ite_eq_right (Nat.ne_of_gt hn1)]
  by_cases hn0 : nOut = 0
  · rw [ite_eq_left hn0]
    exact Nat.one_le_iterClogBeta ((2 * mRef) / n) n
  rw [ite_eq_right hn0]
  have hnOut1 : 1 ≤ nOut := Nat.pos_of_ne_zero hn0
  have hmul := surviving_vertices_mul_thresh_le hdeg hes_con hdedup_sub hdedup_noloop hlift_inj
    hes_out hnoniso
  have hthresh_lt_n : 2 ^ ((2 * mRef) / n) < n := by
    let y0 : Fin nOut := ⟨0, hnOut1⟩
    obtain ⟨Ay, Zy, hAy, hZy_card, hZy_nbr⟩ :=
      exists_cut_witness_of_nonisolated hdeg hes_con hdedup_sub hdedup_noloop hes_out
        (hnoniso y0)
    have hAy_ne : Ay.Nonempty := by
      by_cases h0 : Ay.Nonempty
      · exact h0
      · rw [Finset.not_nonempty_iff_eq_empty] at h0
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) hZy_card)
        obtain ⟨_, _, _, (⟨hw, _⟩ | ⟨hw, _⟩)⟩ := hZy_nbr z hz <;> simp [h0] at hw
    have hdisj_AZ : Disjoint Ay Zy := Finset.disjoint_left.mpr fun z hzA hzZ =>
      (hZy_nbr z hzZ).1 hzA
    have hsum_AZ : Ay.card + Zy.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj_AZ]
      exact (Finset.card_le_univ _).trans (by simp)
    have hAy_pos : 1 ≤ Ay.card := Finset.card_pos.mpr hAy_ne
    by_contra hge
    have hmin_eq : min n (2 ^ ((2 * mRef) / n)) = n := min_eq_left (Nat.not_lt.mp hge)
    rw [hmin_eq] at hZy_card
    omega
  have hmin_eq : min n (2 ^ ((2 * mRef) / n)) = 2 ^ ((2 * mRef) / n) :=
    min_eq_right hthresh_lt_n.le
  rw [hmin_eq] at hmul
  have hmul_ref : nOut * (2 ^ ((2 * mRef) / n) + 1) ≤ 2 * mRef := hmul.trans (by omega)
  exact Nat.iterClogBeta_div_lt_of_mul_le hnOut1 hn_le hthresh_lt_n hmul_ref

end Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase
