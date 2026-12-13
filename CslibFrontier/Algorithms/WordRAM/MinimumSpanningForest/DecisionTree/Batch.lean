/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DecisionTree.Eval
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.Compaction
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Choose.Two
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp

/-!
# Batch Component Compaction, Decision-Tree Evaluation, and Lifting on the Word RAM

Implements `evalDecisionTreeBatchProg` as a step toward Theorem 5.8 of [PettieRamachandran2002]
(`Section 4.1, p. 23; Section 5.1, pp. 25–26`, Corollary 5.6 and Theorem 5.8, `#8624`) for
batch-evaluating a precomputed optimal MSF decision tree stored in `HoldsDTTable` across `k`
uncompacted simple components `C_0..C_{k-1}` in `Fin n` (each touching at most `r0` vertices),
using a single `O(n)`-initialized shared `vertMap`, a single shared `r0.choose 2`-word `slotMap`
scratch buffer (`evalDecisionTreeWithSlotMapProg`), and `O(v_i)` rollback via `activeVerts` to
return a compacted `GraphSlice` in `O(n + ∑ m_i + ∑ optDepth C_i + k)` total time and
`O(n + r0 + r0.choose 2 + ∑ m_i)` words.

Reuses `evalDecisionTreeWithSlotMapProg` / `evalDecisionTreeWithSlotMapProg_spec` from
`DecisionTree.Eval`, `compactVertices_isSimple` / `compactVertices_isMinSpanningForest` from
`GraphOps.Compaction`, `fillConstProg` / `fillConstProg_spec` from `Realization.ArrayFill`,
`word_enc_structure` encodings, and the `Memory.FramedTriple` loop and call rules of
`Realization.FramedLoop` (`FramedTriple.iterate`, `FramedTriple.iterate_potential`, `framed_walk`).

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DTBatchArgs`: input arguments (`tableBase`,
  `r0`, `numVerts`, `numComps`, `compMetaBase`) encoded via `word_enc_structure`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.evalDecisionTreeBatchProg`: Word-RAM batch
  compaction, evaluation, reset, and lifting program returning a `GraphSlice`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.evalDecisionTreeBatchProgSafe`: native
  word-width safety predicate for `evalDecisionTreeBatchProg`.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_evalDecisionTreeBatchProg`: uniform
  `Realizes .exact` certificate with `work = 0`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.evalDecisionTreeBatchProg_spec`:
  `Memory.FramedTriple` specification producing `IsMinSpanningForest` sublists `Fs` packed
  contiguously as a `GraphSlice` preserving all cells below `s.frontier`, within space
  `n + r0 + r0.choose 2 + 9 * ∑ m_i` and time `≤ 47 * (n + ∑ m_i + ∑ optDepth C_i + k + 1)`.

## References

* [PettieRamachandran2002] Seth Pettie and Vijaya Ramachandran, *An Optimal Minimum Spanning Tree
  Algorithm*, Journal of the ACM 49(1), 16–34, 2002.
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Query.MinimumSpanningForest

/-! ## Section 1: Batch Programs, `word_enc_structure` Encodings, and Realization -/

private structure DTMapVertArgs where
  vertMap : ℕ
  activeVerts : ℕ
  n : ℕ
  u : ℕ
  vCount : ℕ
  deriving DecidableEq

private word_enc_structure encDTMapVertArgs : DTMapVertArgs where
  vertMap : wordWords,
  activeVerts : wordWords,
  n : wordWords,
  u : wordWords,
  vCount : wordWords

private instance : WordEncoding DTMapVertArgs := ⟨5, encDTMapVertArgs⟩

private structure DTWriteCompArgs where
  edgeBase : ℕ
  compEdges : ℕ
  idx : ℕ
  mu : ℕ
  mv : ℕ
  deriving DecidableEq

private word_enc_structure encDTWriteCompArgs : DTWriteCompArgs where
  edgeBase : wordWords,
  compEdges : wordWords,
  idx : wordWords,
  mu : wordWords,
  mv : wordWords

private instance : WordEncoding DTWriteCompArgs := ⟨5, encDTWriteCompArgs⟩

private structure DTCompactEnv where
  edgeBase : ℕ
  compEdges : ℕ
  vertMap : ℕ
  activeVerts : ℕ
  n : ℕ
  deriving DecidableEq

private word_enc_structure encDTCompactEnv : DTCompactEnv where
  edgeBase : wordWords,
  compEdges : wordWords,
  vertMap : wordWords,
  activeVerts : wordWords,
  n : wordWords

private instance : WordEncoding DTCompactEnv := ⟨5, encDTCompactEnv⟩

private structure DTResetEnv where
  activeVerts : ℕ
  vertMap : ℕ
  n : ℕ
  deriving DecidableEq

private word_enc_structure encDTResetEnv : DTResetEnv where
  activeVerts : wordWords,
  vertMap : wordWords,
  n : wordWords

private instance : WordEncoding DTResetEnv := ⟨3, encDTResetEnv⟩

private structure DTLiftEnv where
  outBase : ℕ
  activeVerts : ℕ
  deriving DecidableEq

private word_enc_structure encDTLiftEnv : DTLiftEnv where
  outBase : wordWords,
  activeVerts : wordWords

private instance : WordEncoding DTLiftEnv := ⟨2, encDTLiftEnv⟩

private structure DTLiftEvalArgs where
  tableBase : ℕ
  vCount : ℕ
  m : ℕ
  compEdges : ℕ
  outBase : ℕ
  activeVerts : ℕ
  slotMap : ℕ
  compIdx : ℕ
  outCnt : ℕ
  deriving DecidableEq

private word_enc_structure encDTLiftEvalArgs : DTLiftEvalArgs where
  tableBase : wordWords,
  vCount : wordWords,
  m : wordWords,
  compEdges : wordWords,
  outBase : wordWords,
  activeVerts : wordWords,
  slotMap : wordWords,
  compIdx : wordWords,
  outCnt : wordWords

private instance : WordEncoding DTLiftEvalArgs := ⟨9, encDTLiftEvalArgs⟩

private structure DTBatchEnv where
  tableBase : ℕ
  numVerts : ℕ
  compMetaBase : ℕ
  vertMap : ℕ
  activeVerts : ℕ
  slotMap : ℕ
  outBase : ℕ
  deriving DecidableEq

private word_enc_structure encDTBatchEnv : DTBatchEnv where
  tableBase : wordWords,
  numVerts : wordWords,
  compMetaBase : wordWords,
  vertMap : wordWords,
  activeVerts : wordWords,
  slotMap : wordWords,
  outBase : wordWords

private instance : WordEncoding DTBatchEnv := ⟨7, encDTBatchEnv⟩

/-- Input arguments for `evalDecisionTreeBatchProg`. -/
structure DTBatchArgs where
  /-- Base of precomputed DT lookup table. -/
  tableBase : ℕ
  /-- Vertex-count upper bound `r0` per component. -/
  r0 : ℕ
  /-- Outer vertex count `n`. -/
  numVerts : ℕ
  /-- Number of components `k`. -/
  numComps : ℕ
  /-- Base of stride-2 component metadata `(edgeBase_i, m_i)`. -/
  compMetaBase : ℕ
  deriving DecidableEq

/-- Faithful five-word encoding of `DTBatchArgs` as
`[tableBase, r0, numVerts, numComps, compMetaBase]`. -/
word_enc_structure encDTBatchArgs : DTBatchArgs where
  tableBase : wordWords,
  r0 : wordWords,
  numVerts : wordWords,
  numComps : wordWords,
  compMetaBase : wordWords

/-- Registered `WordEncoding` instance for `DTBatchArgs`. -/
instance : WordEncoding DTBatchArgs := ⟨5, encDTBatchArgs⟩

private def dtBatchSumBody (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let m ← Memory.read (x.1.1 + 2 * x.1.2 + 1)
  pure (x.2 + m)

private def dtBatchSumBodySafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (x.2 + s.mem (x.1.1 + 2 * x.1.2 + 1))

private theorem realizes_dtBatchSumLoop : Realizes .exact
    (fun ((compMetaBase, n), init) => forRangeFoldProg dtBatchSumBody compMetaBase n init)
    WordEncoding.encode WordEncoding.encode
    (fun w ((compMetaBase, n), init) s =>
      forRangeFoldSafe dtBatchSumBody dtBatchSumBodySafe w compMetaBase n init s)
    (fun _ _ => 0) :=
  realizes_forRangeFoldProg
    (by
      unfold dtBatchSumBody
      realize with hv
      all_goals
        obtain ⟨h16, hacc⟩ := h
        rcases hv with ⟨h1, _⟩
        dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.valid] at h1
        fits [hmem.frontier_fits])
    fun _ _ => by rw [dtBatchSumBody, memoryCost_bind']; exact Nat.le_add_right 1 _

private def dtFillConst (p : ℕ × ℕ) : Memory.Prog Unit :=
  fillConstProg (Prod.fst p) (Prod.snd p) (Prod.snd p)

private theorem realizes_dtFillConst : Realizes .exact
    dtFillConst WordEncoding.encode WordEncoding.encode
    (fun w p s => Fits w 16 ∧ Prod.fst p + Prod.snd p ≤ s.frontier) (fun _ _ => 0) := by
  unfold dtFillConst
  realize [realizes_fillConstProg]
  obtain ⟨_, hb⟩ := h
  exact hb

private def dtMapVertex (d : DTMapVertArgs) : Memory.Prog (ℕ × ℕ) := do
  let cur ← Memory.read (d.vertMap + d.u)
  if cur = d.n then
    Memory.write (d.vertMap + d.u) d.vCount
    Memory.write (d.activeVerts + d.vCount) d.u
    pure (d.vCount, d.vCount + 1)
  else
    pure (cur, d.vCount)

private def dtMapVertexSafe (w : ℕ) (d : DTMapVertArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (d.vCount + 1) ∧
  (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dtMapVertex d))

private theorem realizes_dtMapVertex : Realizes .exact
    dtMapVertex (WordEncoding.encode (α := DTMapVertArgs)) (WordEncoding.encode (α := ℕ × ℕ))
    dtMapVertexSafe (fun _ _ => 0) := by
  unfold dtMapVertex
  realize
  all_goals
    obtain ⟨h16, hv1, hv⟩ := h
    dsimp only [dtMapVertex, StateTransitionSpec.clientHistory] at hv
    by_cases h0 : s.mem (d.vertMap + d.u) = d.n <;>
      simp only [h0, ↓reduceIte, StateTransitionSpec.runClient_lift_bind',
        StateTransitionSpec.validHistory_cons, StateTransitionSpec.stepFn, Memory.read,
        Memory.write, Memory.step_read, Memory.step_write, Memory.valid] at hv <;>
      fits

private def dtWriteCompEdge (d : DTWriteCompArgs) : Memory.Prog Unit := do
  let wt ← Memory.read (d.edgeBase + 4 * d.idx + 2)
  let eid ← Memory.read (d.edgeBase + 4 * d.idx + 3)
  Memory.write (d.compEdges + 4 * d.idx) d.mu
  Memory.write (d.compEdges + 4 * d.idx + 1) d.mv
  Memory.write (d.compEdges + 4 * d.idx + 2) wt
  Memory.write (d.compEdges + 4 * d.idx + 3) eid

private def dtWriteCompEdgeSafe (w : ℕ) (d : DTWriteCompArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧
  (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dtWriteCompEdge d))

private theorem realizes_dtWriteCompEdge : Realizes .exact
    dtWriteCompEdge (WordEncoding.encode (α := DTWriteCompArgs)) (WordEncoding.encode (α := Unit))
    dtWriteCompEdgeSafe (fun _ _ => 0) := by
  unfold dtWriteCompEdge
  realize
  all_goals
    obtain ⟨h16, hv⟩ := h
    dsimp only [dtWriteCompEdge, StateTransitionSpec.clientHistory] at hv
    simp only [StateTransitionSpec.runClient_lift_bind', StateTransitionSpec.validHistory_cons,
      StateTransitionSpec.stepFn, Memory.read, Memory.write, Memory.step_read, Memory.step_write,
      Memory.valid] at hv
    fits

private def dtCompactEdgeBody : (DTCompactEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, k), acc) => do
    let u ← Memory.read (env.edgeBase + 4 * k)
    let v ← Memory.read (env.edgeBase + 4 * k + 1)
    let ru ← dtMapVertex ⟨env.vertMap, env.activeVerts, env.n, u, acc⟩
    let rv ← dtMapVertex ⟨env.vertMap, env.activeVerts, env.n, v, ru.2⟩
    dtWriteCompEdge ⟨env.edgeBase, env.compEdges, k, ru.1, rv.1⟩
    pure rv.2

private def dtCompactEdgeBodySafe (w : ℕ) : (DTCompactEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, k), acc), s =>
    let u := s.mem (env.edgeBase + 4 * k)
    let v := s.mem (env.edgeBase + 4 * k + 1)
    let a1 : DTMapVertArgs := ⟨env.vertMap, env.activeVerts, env.n, u, acc⟩
    let ru := (Memory.spec 0).clientResult s (dtMapVertex a1)
    let s1 := (Memory.spec 0).clientState s (dtMapVertex a1)
    let a2 : DTMapVertArgs := ⟨env.vertMap, env.activeVerts, env.n, v, ru.2⟩
    let rv := (Memory.spec 0).clientResult s1 (dtMapVertex a2)
    let s2 := (Memory.spec 0).clientState s1 (dtMapVertex a2)
    Fits w 16 ∧ dtMapVertexSafe w a1 s ∧ dtMapVertexSafe w a2 s1 ∧
    dtWriteCompEdgeSafe w ⟨env.edgeBase, env.compEdges, k, ru.1, rv.1⟩ s2

private theorem realizes_dtCompactEdgeLoop : Realizes .exact
    (fun ((env, n), init) => forRangeFoldProg dtCompactEdgeBody env n init)
    WordEncoding.encode WordEncoding.encode
    (fun w ((env, n), init) s =>
      forRangeFoldSafe dtCompactEdgeBody dtCompactEdgeBodySafe w env n init s)
    (fun _ _ => 0) :=
  realizes_forRangeFoldProg
    (by
      unfold dtCompactEdgeBody
      realize [realizes_dtMapVertex, realizes_dtWriteCompEdge] with hv
      all_goals
        rcases d with ⟨⟨env, k⟩, acc⟩
        obtain ⟨h16, hm1, hm2, hwr⟩ := h
        rcases hv with ⟨h1, h2, _⟩
        dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.valid] at h1 h2
        first | exact hm1 | exact hm2 | exact hwr | (dsimp only; fits [hmem.frontier_fits]))
    fun ((env, k), acc) _ => by rw [dtCompactEdgeBody, memoryCost_bind']; exact Nat.le_add_right 1 _

private def dtResetVertMapBody (x : DTResetEnv × ℕ) : Memory.Prog Unit := do
  let env := Prod.fst x
  let idx := Prod.snd x
  let u ← Memory.read (env.activeVerts + idx)
  Memory.write (env.vertMap + u) env.n

private theorem realizes_dtResetVertMapLoop : Realizes .exact
    (fun (env, n) => forRangeProg dtResetVertMapBody env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 16) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun w _ _ => Fits w 16)
    (by
      unfold dtResetVertMapBody
      realize with hv
      all_goals
        rcases hv with ⟨h1, ⟨h2, _⟩, _⟩
        dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.valid] at h1 h2
        fits [hmem.frontier_fits])
    (fun _ _ => by rw [dtResetVertMapBody, memoryCost_bind']; exact Nat.le_add_right 1 _)
    fun _ _ _ _ _ h16 _ _ _ => h16

private def dtLiftOutBody (x : DTLiftEnv × ℕ) : Memory.Prog Unit := do
  let env := Prod.fst x
  let idx := Prod.snd x
  let mu ← Memory.read (env.outBase + 4 * idx)
  let mv ← Memory.read (env.outBase + 4 * idx + 1)
  let u ← Memory.read (env.activeVerts + mu)
  let v ← Memory.read (env.activeVerts + mv)
  Memory.write (env.outBase + 4 * idx) u
  Memory.write (env.outBase + 4 * idx + 1) v

private theorem realizes_dtLiftOutLoop : Realizes .exact
    (fun (env, n) => forRangeProg dtLiftOutBody env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 16) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun w _ _ => Fits w 16)
    (by
      unfold dtLiftOutBody
      realize with hv
      all_goals
        rcases hv with ⟨h1, h2, h3, h4, ⟨h5, _⟩, ⟨h6, _⟩, _⟩
        dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.step_write,
          Memory.valid] at h1 h2 h3 h4 h5 h6
        fits [hmem.frontier_fits])
    (fun _ _ => by rw [dtLiftOutBody, memoryCost_bind']; exact Nat.le_add_right 1 _)
    fun _ _ _ _ _ h16 _ _ _ => h16

private def dtBatchEvalAndLift (d : DTLiftEvalArgs) : Memory.Prog (ℕ × ℕ) := do
  let delta ← evalDecisionTreeWithSlotMapProg
    ⟨d.tableBase, d.vCount, d.m, d.compEdges, d.outBase + 4 * d.outCnt, d.slotMap⟩
  forRangeProg dtLiftOutBody ⟨d.outBase + 4 * d.outCnt, d.activeVerts⟩ delta
  pure (d.compIdx + 1, d.outCnt + delta)

private def dtBatchEvalAndLiftSafe (w : ℕ) (d : DTLiftEvalArgs) (s : Memory.State) : Prop :=
  let q : DTScratchQuery :=
    ⟨d.tableBase, d.vCount, d.m, d.compEdges, d.outBase + 4 * d.outCnt, d.slotMap⟩
  let delta := (Memory.spec 0).clientResult s (evalDecisionTreeWithSlotMapProg q)
  Fits w 16 ∧ Fits w (d.outBase + 4 * d.outCnt) ∧
  Fits w (d.compIdx + 1) ∧ Fits w (d.outCnt + delta) ∧
  evalDecisionTreeWithSlotMapProgSafe w q s

private theorem realizes_dtBatchEvalAndLift : Realizes .exact
    dtBatchEvalAndLift (WordEncoding.encode (α := DTLiftEvalArgs))
    (WordEncoding.encode (α := ℕ × ℕ))
    dtBatchEvalAndLiftSafe (fun _ _ => 0) := by
  unfold dtBatchEvalAndLift
  realize [realizes_evalDecisionTreeWithSlotMapProg, realizes_dtLiftOutLoop]
  all_goals
    obtain ⟨h16, hob, hci, hoc, hdt⟩ := h
    first
    | exact hdt
    | fits

private def dtBatchCompStep (x : DTBatchEnv × ℕ × ℕ) : Memory.Prog (ℕ × ℕ) := do
  let env := Prod.fst x
  let st := Prod.snd x
  let edgeBase ← Memory.read (env.compMetaBase + 2 * Prod.fst st)
  let m ← Memory.read (env.compMetaBase + 2 * Prod.fst st + 1)
  let compEdges ← Memory.allocDirty (4 * m)
  let vCount ← forRangeFoldProg dtCompactEdgeBody
    ⟨edgeBase, compEdges, env.vertMap, env.activeVerts, env.numVerts⟩ m 0
  forRangeProg dtResetVertMapBody
    ⟨env.activeVerts, env.vertMap, env.numVerts⟩ vCount
  dtBatchEvalAndLift ⟨env.tableBase, vCount, m, compEdges, env.outBase, env.activeVerts,
    env.slotMap, Prod.fst st, Prod.snd st⟩

private def dtBatchCompStepSafe (w : ℕ) (x : DTBatchEnv × ℕ × ℕ)
    (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let st := Prod.snd x
  let edgeBase := s.mem (env.compMetaBase + 2 * Prod.fst st)
  let m := s.mem (env.compMetaBase + 2 * Prod.fst st + 1)
  let compEdges := s.frontier
  let s1 : Memory.State := ⟨s.mem, s.frontier + 4 * m⟩
  let cEnv : DTCompactEnv := ⟨edgeBase, compEdges, env.vertMap, env.activeVerts, env.numVerts⟩
  let vCount := (Memory.spec 0).clientResult s1 (forRangeFoldProg dtCompactEdgeBody cEnv m 0)
  let s2 := (Memory.spec 0).clientState s1 (forRangeFoldProg dtCompactEdgeBody cEnv m 0)
  let rEnv : DTResetEnv := ⟨env.activeVerts, env.vertMap, env.numVerts⟩
  let s3 := (Memory.spec 0).clientState s2 (forRangeProg dtResetVertMapBody rEnv vCount)
  Fits w 16 ∧
  env.compMetaBase + 2 * Prod.fst st + 1 < s.frontier ∧
  Fits w (4 * m) ∧ Fits w (s.frontier + 4 * m) ∧
  forRangeFoldSafe dtCompactEdgeBody dtCompactEdgeBodySafe w cEnv m 0 s1 ∧
  dtBatchEvalAndLiftSafe w ⟨env.tableBase, vCount, m, compEdges, env.outBase, env.activeVerts,
    env.slotMap, Prod.fst st, Prod.snd st⟩ s3

private theorem realizes_dtBatchCompStep : Realizes .exact
    dtBatchCompStep
    (appendWords (WordEncoding.encode (α := DTBatchEnv))
      (WordEncoding.encode (α := ℕ × ℕ)))
    (WordEncoding.encode (α := ℕ × ℕ))
    dtBatchCompStepSafe (fun _ _ => 0) := by
  unfold dtBatchCompStep
  realize [realizes_dtCompactEdgeLoop, realizes_dtResetVertMapLoop, realizes_dtBatchEvalAndLift]
  all_goals
    obtain ⟨h16, hlt, h4m, hs1, hc, hev⟩ := h
    first
    | exact hc
    | exact hev
    | fits

/-- Batch evaluates the precomputed optimal decision tree on `k` uncompacted simple components
`C_0..C_{k-1}` in `Fin n` (each with `≤ r0` active vertices), sharing one `O(n)`-initialized
`vertMap` reset via `activeVerts` and one `r0.choose 2`-word `slotMap`, returning a `GraphSlice`
in `O(n + ∑ m_i + ∑ optDepth C_i + k)` time. -/
def evalDecisionTreeBatchProg (d : DTBatchArgs) : Memory.Prog GraphSlice := do
  let totalM ← forRangeFoldProg dtBatchSumBody d.compMetaBase d.numComps 0
  let outBase ← Memory.allocDirty (4 * totalM)
  let vertMap ← Memory.allocDirty d.numVerts
  let _ ← dtFillConst (vertMap, d.numVerts)
  let activeVerts ← Memory.allocDirty d.r0
  let slotMap ← Memory.allocDirty (if d.r0 = 0 then 0 else d.r0 * (d.r0 - 1) / 2)
  let res ← iterate dtBatchCompStep
    ⟨d.tableBase, d.numVerts, d.compMetaBase, vertMap, activeVerts, slotMap, outBase⟩
    d.numComps (0, 0)
  pure ⟨d.numVerts, Prod.snd res, outBase⟩

/-- Native safety domain for `evalDecisionTreeBatchProg`. -/
def evalDecisionTreeBatchProgSafe (w : ℕ) (d : DTBatchArgs) (s : Memory.State) : Prop :=
  let totalM :=
    (Memory.spec 0).clientResult s (forRangeFoldProg dtBatchSumBody d.compMetaBase d.numComps 0)
  let s1 :=
    (Memory.spec 0).clientState s (forRangeFoldProg dtBatchSumBody d.compMetaBase d.numComps 0)
  let outBase := s1.frontier
  let vertMap := outBase + 4 * totalM
  let s2 : Memory.State := ⟨s1.mem, vertMap + d.numVerts⟩
  let s3 := (Memory.spec 0).clientState s2 (dtFillConst (vertMap, d.numVerts))
  let activeVerts := s3.frontier
  let slotMap := activeVerts + d.r0
  let maxE := if d.r0 = 0 then 0 else d.r0 * (d.r0 - 1) / 2
  let s5 : Memory.State := ⟨s3.mem, slotMap + maxE⟩
  Fits w 16 ∧ Fits w (4 * totalM) ∧ Fits w (d.r0 * (d.r0 - 1)) ∧ Fits w maxE ∧
  Fits w (s1.frontier + 4 * totalM) ∧ Fits w (vertMap + d.numVerts) ∧
  Fits w (s3.frontier + d.r0) ∧ Fits w (slotMap + maxE) ∧
  forRangeFoldSafe dtBatchSumBody dtBatchSumBodySafe w d.compMetaBase d.numComps 0 s ∧
  iterationSafe dtBatchCompStep dtBatchCompStepSafe w
    ⟨d.tableBase, d.numVerts, d.compMetaBase, vertMap, activeVerts, slotMap, outBase⟩
    d.numComps (0, 0) s5

/-- Uniform `Realizes .exact` certificate for `evalDecisionTreeBatchProg` with `work = 0`. -/
theorem realizes_evalDecisionTreeBatchProg : Realizes .exact
    evalDecisionTreeBatchProg (WordEncoding.encode (α := DTBatchArgs))
    (WordEncoding.encode (α := GraphSlice))
    evalDecisionTreeBatchProgSafe (fun _ _ => 0) := by
  unfold evalDecisionTreeBatchProg
  realize [realizes_dtBatchSumLoop, realizes_dtFillConst, realizes_dtBatchCompStep]
  all_goals
    obtain ⟨h16, h4m, hmul, hme, hs1, hvm, hs3, hs5, hsum, hcomp⟩ := h
    first
    | exact hsum
    | exact h16
    | exact le_rfl
    | exact iterationSafe_imp hcomp (fun _ => rfl) (fun _ _ hs => hs)
    | decide
    | omega
    | fits

/-! ## Section 2: Loop Specifications and Batch Evaluation Correctness -/

private theorem list_map_take_sum_add {α : Type*} (l : List α) (f : α → ℕ)
    {k : ℕ} (hk : k < l.length) :
    ((l.take (k + 1)).map f).sum = ((l.take k).map f).sum + f l[k] ∧
    ((l.take (k + 1)).map f).sum ≤ (l.map f).sum :=
  ⟨by rw [List.take_add_one, List.getElem?_eq_getElem hk]
      simp only [Option.toList_some, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton],
   ((List.take_sublist (k + 1) l).map f).sum_le_sum fun _ _ => Nat.zero_le _⟩

private theorem forRangeFold_dtBatchSum_spec {w compMetaBase n : ℕ}
    {Cs : List (List (IndexedEdge n))} {edgeBases : List ℕ} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hmeta : ∀ i (hi : i < Cs.length),
      s.mem (compMetaBase + 2 * i) = edgeBases[i]?.getD 0 ∧
      s.mem (compMetaBase + 2 * i + 1) = Cs[i].length)
    (hmeta_lt : compMetaBase + 2 * Cs.length ≤ s.frontier)
    (hfit : Fits w (Cs.length + (Cs.map List.length).sum + 1)) :
    let prog := forRangeFoldProg dtBatchSumBody compMetaBase Cs.length 0
    forRangeFoldSafe dtBatchSumBody dtBatchSumBodySafe w compMetaBase Cs.length 0 s ∧
    Memory.FramedTriple w s prog Cs.length ∅ fun res s' =>
      res = (Cs.map List.length).sum ∧ s' = s := by
  intro prog
  refine (forRangeFoldProg_framed (c := 1)
    (fun k acc t => acc = ((Cs.take k).map List.length).sum ∧ t = s) ⟨rfl, rfl⟩
    (fun k hk acc t ⟨hacc, ht⟩ _ => ?_) fun _ _ ⟨hacc, ht⟩ _ => ⟨by simpa using hacc, ht⟩).imp_right
    fun h => h.mono (by omega) fun _ _ => id
  subst hacc ht
  obtain ⟨hsum_k1, hsum_le⟩ := list_map_take_sum_add Cs List.length hk
  have hm_val := (hmeta k hk).2
  refine ⟨⟨h16, by dsimp only; rw [hm_val]; fits⟩, ?_⟩
  dsimp only [dtBatchSumBody]
  framed_walk
  rw [hm_val, hsum_k1]
  exact ⟨rfl, rfl⟩

private structure VertMapInv (vertMap activeVerts n : ℕ) (active : List ℕ) (mem : ℕ → ℕ) :
    Prop where
  /-- Active vertex IDs are pairwise distinct. -/
  nodup : active.Nodup
  /-- Every active vertex ID is `< n`. -/
  lt_n : ∀ x ∈ active, x < n
  /-- `activeVerts[t]` stores `active[t]`. -/
  active_mem : ∀ t (ht : t < active.length), mem (activeVerts + t) = active[t]
  /-- `vertMap[x]` stores the compact index `t` when `active[t] = x`. -/
  vert_in : ∀ x < n, ∀ t (ht : t < active.length), active[t] = x → mem (vertMap + x) = t
  /-- `vertMap[x]` stores sentinel `n` when `x ∉ active`. -/
  vert_out : ∀ x < n, x ∉ active → mem (vertMap + x) = n

private theorem VertMapInv.length_le {vertMap activeVerts n : ℕ} {active : List ℕ}
    {mem : ℕ → ℕ} (hinv : VertMapInv vertMap activeVerts n active mem) :
    active.length ≤ n := by
  have hcard := Finset.card_le_card (α := ℕ) (s := active.toFinset) (t := Finset.range n)
    fun x hx => Finset.mem_range.mpr (hinv.lt_n x (List.mem_toFinset.mp hx))
  rw [List.toFinset_card_of_nodup hinv.nodup, Finset.card_range] at hcard
  exact hcard

private theorem VertMapInv.congr {vertMap activeVerts n : ℕ} {active : List ℕ}
    {mem₁ mem₂ : ℕ → ℕ} (h : VertMapInv vertMap activeVerts n active mem₁)
    (hav : ∀ t < active.length, mem₂ (activeVerts + t) = mem₁ (activeVerts + t))
    (hvm : ∀ x < n, mem₂ (vertMap + x) = mem₁ (vertMap + x)) :
    VertMapInv vertMap activeVerts n active mem₂ :=
  ⟨h.nodup, h.lt_n, fun t ht => (hav t ht).trans (h.active_mem t ht),
   fun x hx t ht htx => (hvm x hx).trans (h.vert_in x hx t ht htx),
   fun x hx hnot => (hvm x hx).trans (h.vert_out x hx hnot)⟩

/-- A duplicate-free list of vertices of `V` has at most `V.card` entries. -/
private theorem length_le_card_of_mem {n : ℕ} {V : Finset (Fin n)} {l : List ℕ} (hnd : l.Nodup)
    (hV : ∀ x ∈ l, ∃ hx : x < n, (⟨x, hx⟩ : Fin n) ∈ V) : l.length ≤ V.card :=
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (V.map Fin.valEmbedding).card := Finset.card_le_card fun x hx => by
        obtain ⟨hx, hxV⟩ := hV x (List.mem_toFinset.mp hx)
        exact Finset.mem_map.mpr ⟨_, hxV, rfl⟩
    _ = V.card := Finset.card_map _

private def MapVertPost (vertMap activeVerts n r0 u : ℕ) (active : List ℕ)
    (V : Finset (Fin n)) (s : Memory.State) (res : ℕ × ℕ) (s' : Memory.State) : Prop :=
  s'.frontier = s.frontier ∧ Prod.snd res ≤ active.length + 1 ∧
  ∃ active' : List ℕ, active <+: active' ∧ active'.length = Prod.snd res ∧ active'.length ≤ r0 ∧
    ∃ (hlt : Prod.fst res < active'.length), active'[Prod.fst res]'hlt = u ∧
      VertMapInv vertMap activeVerts n active' s'.mem ∧
      (∀ x ∈ active', ∃ hx : x < n, (⟨x, hx⟩ : Fin n) ∈ V)

private theorem dtMapVertex_spec {w vertMap activeVerts n r0 u vc : ℕ}
    {active : List ℕ} {V : Finset (Fin n)} {s : Memory.State}
    (h16 : Fits w 16) (hfr : Fits w s.frontier)
    (hu : u < n) (huV : (⟨u, hu⟩ : Fin n) ∈ V) (hV_card : V.card ≤ r0)
    (hactive_V : ∀ x ∈ active, ∃ hx : x < n, (⟨x, hx⟩ : Fin n) ∈ V)
    (hinv : VertMapInv vertMap activeVerts n active s.mem) (hvc : active.length = vc)
    (hvm_lt : vertMap + n ≤ s.frontier) (hav_lt : activeVerts + r0 ≤ s.frontier)
    (hdisj_va : vertMap + n ≤ activeVerts ∨ activeVerts + r0 ≤ vertMap) :
    let args : DTMapVertArgs := ⟨vertMap, activeVerts, n, u, vc⟩
    let S : Set ℕ := Set.Ico vertMap (vertMap + n) ∪ Set.Ico activeVerts (activeVerts + r0)
    dtMapVertexSafe w args s ∧
    Memory.FramedTriple w s (dtMapVertex args) 3 S
      (MapVertPost vertMap activeVerts n r0 u active V s) := by
  intro args S
  subst hvc
  have hlen_le_r0 := (length_le_card_of_mem hinv.nodup hactive_V).trans hV_card
  have hlen_le_n : active.length ≤ n := hinv.length_le
  refine Memory.FramedTriple.safe_and ?_ fun hv => ⟨h16, by region_omega, hv⟩
  dsimp only [dtMapVertex, args]
  refine .read_bind (by region_omega) ?_
  by_cases hu_mem : u ∈ active
  · obtain ⟨t, ht, htu⟩ := List.mem_iff_getElem.mp hu_mem
    rw [hinv.vert_in u hu t ht htu]
    exact .ite (fun h => absurd h (by omega)) fun _ => .pure ⟨rfl, Nat.le_succ _, active,
      List.prefix_rfl, rfl, hlen_le_r0, ht, htu, hinv, hactive_V⟩
  rw [hinv.vert_out u hu hu_mem]
  refine .ite (fun _ => ?_) fun hne => absurd rfl hne
  -- A new vertex: append it to `active` and record its slot in `vertMap`.
  have hV' : ∀ x ∈ active ++ [u], ∃ hx : x < n, (⟨x, hx⟩ : Fin n) ∈ V := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hactive_V x hx
    · obtain rfl := List.mem_singleton.mp hx; exact ⟨hu, huV⟩
  have hnd' : (active ++ [u]).Nodup := List.nodup_append.mpr ⟨hinv.nodup, List.nodup_singleton u,
    fun a ha b hb hab => hu_mem (List.mem_singleton.mp hb ▸ hab ▸ ha)⟩
  have hlen' := length_le_card_of_mem hnd' hV'
  rw [List.length_append, List.length_singleton] at hlen'
  framed_walk
  refine ⟨rfl, le_rfl, active ++ [u], List.prefix_append _ _, by simp, by simp; omega, by simp,
    by simp, ⟨hnd', fun x hx => (hV' x hx).1, fun t ht => ?_, fun x hx t ht htx => ?_,
      fun x hx hnot => ?_⟩, hV'⟩
  · simp only [List.length_append, List.length_singleton] at ht
    by_cases htl : t = active.length
    · subst htl; update_simp; simp
    · update_simp; rw [hinv.active_mem t (by omega), List.getElem_append_left]
  · by_cases htl : t = active.length
    · subst htl; obtain rfl : x = u := by simpa using htx.symm
      update_simp
    · have ht_old : t < active.length := by simp at ht; omega
      rw [List.getElem_append_left ht_old] at htx
      have hxu : x ≠ u := fun heq => hu_mem (heq ▸ htx ▸ List.getElem_mem ht_old)
      update_simp; exact hinv.vert_in x hx t ht_old htx
  · have hxu : x ≠ u := fun heq => hnot (by simp [heq])
    update_simp; exact hinv.vert_out x hx fun ha => hnot (by simp [ha])

private theorem dtWriteCompEdge_spec {w n : ℕ} {edgeBase compEdges idx mu mv : ℕ}
    {C : List (IndexedEdge n)} {s : Memory.State}
    (h16 : Fits w 16) (hmu : Fits w mu) (hmv : Fits w mv) (hidx : idx < C.length)
    (hwt : Fits w C[idx].weight) (hid : Fits w C[idx].id)
    (hin : HoldsIndexedEdges edgeBase C s.mem)
    (hin_lt : edgeBase + 4 * C.length ≤ s.frontier)
    (hcomp_lt : compEdges + 4 * C.length ≤ s.frontier) :
    let args : DTWriteCompArgs := ⟨edgeBase, compEdges, idx, mu, mv⟩
    let S : Set ℕ := Set.Ico (compEdges + 4 * idx) (compEdges + 4 * idx + 4)
    dtWriteCompEdgeSafe w args s ∧
    Memory.FramedTriple w s (dtWriteCompEdge args) 6 S fun _ s' =>
      s'.frontier = s.frontier ∧
      s'.mem (compEdges + 4 * idx) = mu ∧
      s'.mem (compEdges + 4 * idx + 1) = mv ∧
      s'.mem (compEdges + 4 * idx + 2) = C[idx].weight ∧
      s'.mem (compEdges + 4 * idx + 3) = C[idx].id := by
  intro args S
  obtain ⟨_, _, hw, hid'⟩ := hin idx hidx
  refine Memory.FramedTriple.safe_and ?_ fun hv => ⟨h16, hv⟩
  dsimp only [dtWriteCompEdge, args]
  framed_walk
  exact ⟨rfl, by update_simp, by update_simp, by update_simp; exact hw, by update_simp; exact hid'⟩

private def EdgeCompInv {n : ℕ} (compEdges : ℕ) (C : List (IndexedEdge n)) (k : ℕ)
    (active : List ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ j (hj : j < k) (hjC : j < C.length),
    ∃ mu mv, ∃ (hmu : mu < active.length) (hmv : mv < active.length),
      active[mu]'hmu = C[j].u.val ∧ active[mv]'hmv = C[j].v.val ∧
      mem (compEdges + 4 * j) = mu ∧ mem (compEdges + 4 * j + 1) = mv ∧
      mem (compEdges + 4 * j + 2) = C[j].weight ∧ mem (compEdges + 4 * j + 3) = C[j].id

private def CompactEdgeInv {n : ℕ} (r0 compEdges vertMap activeVerts : ℕ)
    (C : List (IndexedEdge n)) (V : Finset (Fin n)) (s : Memory.State)
    (k vCount : ℕ) (t : Memory.State) : Prop :=
  vCount ≤ 2 * k ∧ vCount ≤ r0 ∧ t.frontier = s.frontier ∧
  ∃ active : List ℕ, active.length = vCount ∧
    VertMapInv vertMap activeVerts n active t.mem ∧
    (∀ x ∈ active, ∃ hx : x < n, (⟨x, hx⟩ : Fin n) ∈ V) ∧
    EdgeCompInv compEdges C k active t.mem

private theorem forRangeFold_dtCompactEdge_spec
    {w n r0 edgeBase compEdges vertMap activeVerts : ℕ}
    {C : List (IndexedEdge n)} {V : Finset (Fin n)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hV_card : V.card ≤ r0)
    (hCV : ∀ e ∈ C, e.u ∈ V ∧ e.v ∈ V)
    (hin : HoldsIndexedEdges edgeBase C s.mem)
    (hin_lt : edgeBase + 4 * C.length ≤ s.frontier)
    (hcomp_lt : compEdges + 4 * C.length ≤ s.frontier)
    (hvm_lt : vertMap + n ≤ s.frontier)
    (hav_lt : activeVerts + r0 ≤ s.frontier)
    (hdisj_ci : edgeBase + 4 * C.length ≤ compEdges ∨ compEdges + 4 * C.length ≤ edgeBase)
    (hdisj_cv : vertMap + n ≤ compEdges ∨ compEdges + 4 * C.length ≤ vertMap)
    (hdisj_ca : activeVerts + r0 ≤ compEdges ∨ compEdges + 4 * C.length ≤ activeVerts)
    (hdisj_va : vertMap + n ≤ activeVerts ∨ activeVerts + r0 ≤ vertMap)
    (hdisj_vi : edgeBase + 4 * C.length ≤ vertMap ∨ vertMap + n ≤ edgeBase)
    (hdisj_ai : edgeBase + 4 * C.length ≤ activeVerts ∨ activeVerts + r0 ≤ edgeBase)
    (hvm_init : ∀ x < n, s.mem (vertMap + x) = n) :
    let env : DTCompactEnv := ⟨edgeBase, compEdges, vertMap, activeVerts, n⟩
    let prog := forRangeFoldProg dtCompactEdgeBody env C.length 0
    let S : Set ℕ :=
      Set.Ico compEdges (compEdges + 4 * C.length) ∪
        (Set.Ico vertMap (vertMap + n) ∪ Set.Ico activeVerts (activeVerts + r0))
    forRangeFoldSafe dtCompactEdgeBody dtCompactEdgeBodySafe w env C.length 0 s ∧
    Memory.FramedTriple w s prog (14 * C.length) S fun vCount s' =>
      s'.frontier = s.frontier ∧
      Memory.WellFormed w s' ∧
      vCount ≤ r0 ∧
      vCount ≤ 2 * C.length ∧
      ∃ (active : List ℕ) (lift : Fin vCount → Fin n) (C' : List (IndexedEdge vCount))
          (hact_len : active.length = vCount),
        Function.Injective lift ∧
        (∀ t (ht : t < vCount), (lift ⟨t, ht⟩).val = active[t]'(hact_len.symm ▸ ht)) ∧
        VertMapInv vertMap activeVerts n active s'.mem ∧
        C'.length = C.length ∧
        HoldsIndexedEdges compEdges C' s'.mem ∧
        C'.map (fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩) = C := by
  intro env prog S
  have hfr := hwf.frontier_fits
  obtain ⟨hsafe_end, hft_end⟩ := forRangeFoldProg_framed (body := dtCompactEdgeBody)
    (bodySafe := dtCompactEdgeBodySafe) (env := env) (n := C.length) (init := 0) (S := S) (c := 14)
    (CompactEdgeInv r0 compEdges vertMap activeVerts C V s)
    ⟨Nat.zero_le _, Nat.zero_le _, rfl, [], rfl, ⟨List.nodup_nil, by simp, by simp, by simp,
      fun x hx _ => hvm_init x hx⟩, by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk vCount t ⟨hacc2, haccr0, htfr, active, hact_len, hvm_t, hactV, hedges⟩ hmod => by
      have hin_t : HoldsIndexedEdges edgeBase C t.mem :=
        hin.congr fun a _ _ => hmod.2 a (by region_omega) (by region_omega)
      obtain ⟨hu, hv, -, -⟩ := hin_t k hk
      obtain ⟨-, -, hw_s, hid_s⟩ := hin k hk
      obtain ⟨huV, hvV⟩ := hCV C[k] (List.getElem_mem hk)
      obtain ⟨hsafe_1, hft_1⟩ := @dtMapVertex_spec w vertMap activeVerts n r0
        (t.mem (edgeBase + 4 * k)) vCount active V t h16 (by rwa [htfr])
        (hu ▸ C[k].u.isLt) (by simpa [hu] using huV) hV_card hactV hvm_t hact_len
        (by region_omega) (by region_omega) hdisj_va
      obtain ⟨ru, s1, hru_def, hs1_def, h1, hmod1, hs1_fr, hub1, act1, hpre1, hact1_len, hact1_r0,
        hlt1, heq1, hvm1, hact1V⟩ := hft_1.exists_eq
      obtain ⟨hsafe_2, hft_2⟩ := @dtMapVertex_spec w vertMap activeVerts n r0
        (t.mem (edgeBase + 4 * k + 1)) ru.2 act1 V s1 h16 (by rwa [hs1_fr, htfr])
        (hv ▸ C[k].v.isLt) (by simpa [hv] using hvV) hV_card hact1V hvm1 hact1_len
        (by region_omega) (by region_omega) hdisj_va
      obtain ⟨rv, s2, hrv_def, hs2_def, h2, hmod2, hs2_fr, hub2, act2, hpre2, hact2_len, hact2_r0,
        hlt2, heq2, hvm2, hact2V⟩ := hft_2.exists_eq
      have hmod12 := hmod1.union hmod2
      obtain ⟨hsafe_w, hft_w⟩ := @dtWriteCompEdge_spec w n edgeBase compEdges k ru.1 rv.1 C s2
        h16 (by region_omega) (by region_omega) hk (hw_s ▸ hwf.mem_fits _)
        (hid_s ▸ hwf.mem_fits _)
        (hin_t.congr fun a _ _ => hmod12.2 a (by region_omega) (by region_omega))
        (by region_omega) (by region_omega)
      obtain ⟨_, s3, -, -, h3, hmod3, hs3_fr, hw0, hw1, hw2, hw3⟩ := hft_w.exists_eq
      refine ⟨by
          dsimp only [dtCompactEdgeBodySafe, env]
          rw [hru_def, hs1_def, hrv_def, hs2_def]
          exact ⟨h16, hsafe_1, hsafe_2, hsafe_w⟩, ?_⟩
      dsimp only [dtCompactEdgeBody, env]
      framed_walk
      refine ⟨by omega, by omega, hs3_fr.trans (hs2_fr.trans (hs1_fr.trans htfr)), act2,
        hact2_len, hvm2.congr (fun _ _ => hmod3.2 _ (by region_omega) (by region_omega))
          (fun _ _ => hmod3.2 _ (by region_omega) (by region_omega)),
        hact2V, fun j hj hjC => ?_⟩
      rcases eq_or_ne j k with rfl | hjk
      · exact ⟨ru.1, rv.1, hlt1.trans_le hpre2.length_le, hlt2,
          ((hpre2.getElem hlt1).symm.trans heq1).trans hu, heq2.trans hv, hw0, hw1, hw2, hw3⟩
      · obtain ⟨mu, mv, hmu, hmv, hmu_e, hmv_e, h0, h1, h2, h3⟩ := hedges j (by omega) hjC
        have hm (q : ℕ) (_ : q < 4) :
            s3.mem (compEdges + 4 * j + q) = t.mem (compEdges + 4 * j + q) :=
          (hmod12.union hmod3).2 _ (by region_omega) (by region_omega)
        have hpre := hpre1.trans hpre2
        exact ⟨mu, mv, hmu.trans_le hpre.length_le, hmv.trans_le hpre.length_le,
          (hpre.getElem hmu).symm.trans hmu_e, (hpre.getElem hmv).symm.trans hmv_e,
          (Nat.add_zero _ ▸ hm 0 (by omega)).trans h0, (hm 1 (by omega)).trans h1,
          (hm 2 (by omega)).trans h2, (hm 3 (by omega)).trans h3⟩)
    fun _ _ h _ => h
  refine ⟨hsafe_end, (hft_end.wellFormed hwf).mono le_rfl fun vCount s' ⟨hinv_end, hwf_end⟩ => ?_⟩
  obtain ⟨hacc2_end, haccr0_end, hfr_end, active, hact_len, hvm_end, _, hedges_end⟩ := hinv_end
  let lift : Fin vCount → Fin n := fun t =>
    ⟨active[t.val]'(by omega), hvm_end.lt_n _ (List.getElem_mem (by omega))⟩
  have hmem (i : ℕ) (hi : i < C.length) := hedges_end i hi hi
  let C' : List (IndexedEdge vCount) := (List.finRange C.length).map fun i =>
    ⟨⟨s'.mem (compEdges + 4 * i.val), by
        obtain ⟨mu, _, hmu, _, _, _, hm0, _⟩ := hmem i.val i.isLt; omega⟩,
     ⟨s'.mem (compEdges + 4 * i.val + 1), by
        obtain ⟨_, mv, _, hmv, _, _, _, hm1, _⟩ := hmem i.val i.isLt; omega⟩,
     C[i.val].weight, C[i.val].id⟩
  refine ⟨hfr_end, hwf_end, haccr0_end, hacc2_end, active, lift, C', hact_len,
    fun _ _ h => Fin.ext (hvm_end.nodup.getElem_inj_iff.mp (congrArg Fin.val h)),
    fun _ _ => rfl, hvm_end, by simp [C'], fun i hi => ?_, ?_⟩
  · have hiC : i < C.length := by simpa [C'] using hi
    obtain ⟨_, _, _, _, _, _, _, _, hm2, hm3⟩ := hmem i hiC
    simp [C', hm2, hm3]
  · refine List.ext_getElem (by simp [C']) fun i _ hi2 => ?_
    obtain ⟨mu, mv, hmu, hmv, hmu_e, hmv_e, hm0, hm1, _, _⟩ := hmem i hi2
    simp only [C', List.getElem_map, List.getElem_finRange, Fin.val_cast, lift]
    simp only [hm0, hm1, hmu_e, hmv_e]

private theorem forRange_dtResetVertMap_spec {w activeVerts vertMap n : ℕ}
    {active : List ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hinv : VertMapInv vertMap activeVerts n active s.mem)
    (hvm_lt : vertMap + n ≤ s.frontier)
    (hav_lt : activeVerts + active.length ≤ s.frontier)
    (hdisj : vertMap + n ≤ activeVerts ∨ activeVerts + active.length ≤ vertMap) :
    let env : DTResetEnv := ⟨activeVerts, vertMap, n⟩
    let prog := forRangeProg dtResetVertMapBody env active.length
    Memory.FramedTriple w s prog (2 * active.length) (Set.Ico vertMap (vertMap + n))
      fun _ s' =>
        s'.frontier = s.frontier ∧
        Memory.WellFormed w s' ∧
        ∀ x < n, s'.mem (vertMap + x) = n := by
  intro env prog
  refine forRangeProg_framed_triple
    (fun k t => (t.frontier = s.frontier ∧
      (∀ x < n, x ∉ active → t.mem (vertMap + x) = s.mem (vertMap + x)) ∧
      ∀ j < k, ∀ (hj : j < active.length), t.mem (vertMap + active[j]'hj) = n) ∧
      Memory.WellFormed w t)
    ⟨⟨rfl, fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, hwf⟩
    (fun k hk t ⟨⟨htfr, hnot_act, hreset⟩, hwt⟩ hmod => ?_)
    fun _ ⟨⟨hfr, hnot, hact⟩, hwf'⟩ _ => ⟨hfr, hwf', fun x hx => ?_⟩
  · have hu_eq : t.mem (activeVerts + k) = active[k]'hk :=
      (hmod.2 _ (by region_omega) (by region_omega)).trans (hinv.active_mem k hk)
    have hu_lt : active[k]'hk < n := hinv.lt_n _ (List.getElem_mem hk)
    have hfit_fr := hwf.frontier_fits
    refine Memory.FramedTriple.wellFormed hwt ?_
    dsimp only [dtResetVertMapBody, env]
    framed_walk
    rw [hu_eq]
    refine ⟨htfr, fun x hx hnot => ?_, fun j hj hj' => ?_⟩
    · have hne : x ≠ active[k]'hk := fun heq => hnot (heq ▸ List.getElem_mem hk)
      update_simp; exact hnot_act x hx hnot
    · by_cases hjk : j = k
      · subst hjk; update_simp
      · have hne : active[j]'hj' ≠ active[k]'hk :=
          fun heq => hjk (hinv.nodup.getElem_inj_iff.mp heq)
        update_simp; exact hreset j (by omega) hj'
  · by_cases hmem : x ∈ active
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem; exact hact j hj hj
    · exact (hnot x hx hmem).trans (hinv.vert_out x hx hmem)

private theorem forRange_dtLiftOut_spec {w n v activeVerts outBase : ℕ}
    (lift : Fin v → Fin n) (F' : List (IndexedEdge v)) {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hlift : ∀ t (ht : t < v), s.mem (activeVerts + t) = (lift ⟨t, ht⟩).val)
    (hav_lt : activeVerts + v ≤ s.frontier)
    (hout_lt : outBase + 4 * F'.length ≤ s.frontier)
    (hdisj : outBase + 4 * F'.length ≤ activeVerts ∨ activeVerts + v ≤ outBase)
    (hholds : HoldsIndexedEdges outBase F' s.mem) :
    let env : DTLiftEnv := ⟨outBase, activeVerts⟩
    let prog := forRangeProg dtLiftOutBody env F'.length
    Memory.FramedTriple w s prog (6 * F'.length) (Set.Ico outBase (outBase + 4 * F'.length))
      fun _ s' =>
        s'.frontier = s.frontier ∧
        Memory.WellFormed w s' ∧
        HoldsIndexedEdges outBase (F'.map fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩)
          s'.mem := by
  intro env prog
  let F_lifted : List (IndexedEdge n) := F'.map fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩
  refine forRangeProg_framed_triple
    (fun k t => (t.frontier = s.frontier ∧
      (∀ x, outBase + 4 * k ≤ x → t.mem x = s.mem x) ∧
      ∀ i < k, ∀ (hiL : i < F_lifted.length),
        t.mem (outBase + 4 * i) = F_lifted[i].u.val ∧
        t.mem (outBase + 4 * i + 1) = F_lifted[i].v.val ∧
        t.mem (outBase + 4 * i + 2) = F_lifted[i].weight ∧
        t.mem (outBase + 4 * i + 3) = F_lifted[i].id) ∧ Memory.WellFormed w t)
    ⟨⟨rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, hwf⟩
    (fun k hk t ⟨⟨htfr, hrest, hlifted⟩, hwt⟩ hmod => ?_)
    fun _ ⟨⟨hfr, _, hlifted⟩, hwf'⟩ _ =>
      ⟨hfr, hwf', fun i hi => hlifted i (by simpa [F_lifted] using hi) hi⟩
  obtain ⟨hmu, hmv, hw, hid⟩ := hholds k hk
  have hu_lt := F'[k].u.isLt; have hv_lt := F'[k].v.isLt
  have hav : ∀ z (hz : z < v), t.mem (activeVerts + z) = (lift ⟨z, hz⟩).val := fun z hz =>
    (hmod.2 _ (by region_omega) (by region_omega)).trans (hlift z hz)
  replace hmu := (hrest _ (by omega)).trans hmu; replace hmv := (hrest _ (by omega)).trans hmv
  replace hw := (hrest _ (by omega)).trans hw; replace hid := (hrest _ (by omega)).trans hid
  refine Memory.FramedTriple.wellFormed hwt ?_
  dsimp only [dtLiftOutBody, env]
  framed_walk
  · exact hwt.mem_fits _
  · exact hwt.mem_fits _
  rw [hmu, hmv, hav _ hu_lt, hav _ hv_lt]
  refine ⟨htfr, fun x hx => ?_, fun i hi hiL => ?_⟩
  · update_simp; exact hrest x (by omega)
  · by_cases hik : i = k
    · subst hik; update_simp; simp [F_lifted, hw, hid]
    · update_simp; exact hlifted i (by omega) hiL

private def BatchCompInv {w : ℕ} (d : DTBatchArgs)
    (Cs : List (List (IndexedEdge d.numVerts))) (s0 : Memory.State)
    (k : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop :=
  let totalM := (Cs.map List.length).sum
  let sumMk := ((Cs.take k).map List.length).sum
  st.1 = k ∧
  t.frontier ≤ s0.frontier + 4 * totalM + d.numVerts + d.r0 + d.r0.choose 2 + 5 * sumMk ∧
  s0.frontier + 4 * totalM + d.numVerts + d.r0 + d.r0.choose 2 ≤ t.frontier ∧
  Memory.WellFormed w t ∧
  (∀ a < s0.frontier, t.mem a = s0.mem a) ∧
  (∀ x < d.numVerts, t.mem (s0.frontier + 4 * totalM + x) = d.numVerts) ∧
  ∃ Fs : List (List (IndexedEdge d.numVerts)),
    Fs.length = k ∧ Fs.flatten.length = st.2 ∧ st.2 ≤ sumMk ∧
    HoldsIndexedEdges s0.frontier Fs.flatten t.mem ∧
    ∀ i (_ : i < k) (hiC : i < Cs.length) (hiF : i < Fs.length),
      Fs[i].Subperm Cs[i] ∧
      IsMinSpanningForest (Cs[i].map IndexedEdge.toWeighted) (Fs[i].map IndexedEdge.toWeighted)

private theorem dtBatchCompStep_spec {w tableFrontier : ℕ}
    {d : DTBatchArgs} {Cs : List (List (IndexedEdge d.numVerts))} {edgeBases : List ℕ}
    {s0 : Memory.State} (h16 : Fits w 16) (heb_len : edgeBases.length = Cs.length)
    (hmeta : ∀ i (hi : i < Cs.length),
      s0.mem (d.compMetaBase + 2 * i) = edgeBases[i]'(heb_len.symm ▸ hi) ∧
      s0.mem (d.compMetaBase + 2 * i + 1) = Cs[i].length)
    (hmeta_lt : d.compMetaBase + 2 * Cs.length ≤ s0.frontier)
    (hin : ∀ i (hi : i < Cs.length),
      HoldsIndexedEdges (edgeBases[i]'(heb_len.symm ▸ hi)) Cs[i] s0.mem ∧
      edgeBases[i]'(heb_len.symm ▸ hi) + 4 * Cs[i].length ≤ s0.frontier)
    (hsimp : ∀ i (hi : i < Cs.length),
      IsSimple (edgeEnds (Cs[i].map IndexedEdge.toWeighted)))
    (hvr : ∀ i (hi : i < Cs.length),
      ∃ V : Finset (Fin d.numVerts), V.card ≤ d.r0 ∧ ∀ e ∈ Cs[i], e.u ∈ V ∧ e.v ∈ V)
    (htab : HoldsDTTable d.r0 d.tableBase s0.mem)
    (hbnd : DTTableInBounds d.r0 d.tableBase tableFrontier s0.mem)
    (htab_fr : tableFrontier ≤ s0.frontier)
    (hfit : Fits w (s0.frontier + d.numVerts + d.r0 + 2 * d.r0.choose 2 +
      9 * (Cs.map List.length).sum + 1))
    {k : ℕ} (hk : k < Cs.length) (st : ℕ × ℕ) (t : Memory.State)
    (hinv : BatchCompInv (w := w) d Cs s0 k st t) :
    let vertMap := s0.frontier + 4 * (Cs.map List.length).sum
    let slotMap := vertMap + d.numVerts + d.r0
    let batchEnv : DTBatchEnv :=
      ⟨d.tableBase, d.numVerts, d.compMetaBase, vertMap, vertMap + d.numVerts, slotMap, s0.frontier⟩
    let m := Cs[k].length
    let optD := optDepth (edgeEnds (Cs[k].map IndexedEdge.toWeighted))
    dtBatchCompStepSafe w (batchEnv, st) t ∧
    Memory.FramedTriple w t (dtBatchCompStep (batchEnv, st)) (45 * m + 15 * optD + 18)
      (Set.Ici s0.frontier) (BatchCompInv (w := w) d Cs s0 (k + 1)) := by
  intro vertMap slotMap batchEnv m optD
  rcases st with ⟨k', outCnt⟩
  obtain ⟨hk_eq, ht_fr_le, hbase_le, hwt, hlt_s, hvm_t, Fs, hFs_len, hflat_len, hacc_le,
    hflat_holds, hFs_msf⟩ := hinv
  dsimp only at hk_eq hflat_len hacc_le
  subst hk_eq
  obtain ⟨hsumM_k1, hsumM_le⟩ := list_map_take_sum_add Cs List.length hk
  rw [hsumM_k1] at hsumM_le
  have hm_val : t.mem (d.compMetaBase + 2 * k' + 1) = m :=
    (hlt_s _ (by omega)).trans (hmeta k' hk).2
  have heb_val : t.mem (d.compMetaBase + 2 * k') = edgeBases[k']'(heb_len.symm ▸ hk) :=
    (hlt_s _ (by omega)).trans (hmeta k' hk).1
  obtain ⟨hin_k, hin_k_lt⟩ := hin k' hk
  let edgeBase := edgeBases[k']'(heb_len.symm ▸ hk)
  let compEdges := t.frontier
  let t1 : Memory.State := ⟨t.mem, compEdges + 4 * m⟩
  have hfit_t1 : Fits w (t.frontier + 4 * m) := by fits
  obtain ⟨V, hV_card, hCV⟩ := hvr k' hk
  obtain ⟨hsafe_c, hft_c⟩ := @forRangeFold_dtCompactEdge_spec w d.numVerts d.r0 edgeBase compEdges
    vertMap (vertMap + d.numVerts) Cs[k'] V t1 h16 ⟨hfit_t1, hwt.mem_fits⟩ hV_card hCV
    (hin_k.congr fun a _ _ => hlt_s a (by omega)) (by region_omega) (by region_omega)
    (by region_omega) (by region_omega) (by region_omega) (by region_omega) (by region_omega)
    (by region_omega) (by region_omega) (by region_omega) hvm_t
  obtain ⟨vCount, t2, hcr_def, ht2_def, hc, hmod_c, hfr_c, hwf_t2, hcr_r0, hcr_2m, active, lift, C',
    hact_len, hlift_inj, hlift_val, hvm_t2, hC'_len, hC'_holds, hC'_map⟩ := hft_c.exists_eq
  have hft_r := @forRange_dtResetVertMap_spec w (vertMap + d.numVerts) vertMap
    d.numVerts active t2 hwf_t2 hvm_t2 (by region_omega) (by region_omega) (by region_omega)
  rw [hact_len] at hft_r
  obtain ⟨_, t3, -, ht3_def, hr, hmod_r, hfr_r, hwf_t3, hvm_t3⟩ := hft_r.exists_eq
  have hpres_t3 : ∀ a < s0.frontier, t3.mem a = s0.mem a := fun a ha =>
    ((hmod_c.union hmod_r).2 a (by region_omega) (by region_omega)).trans (hlt_s a ha)
  have hmax_cr : vCount.choose 2 ≤ d.r0.choose 2 := Nat.choose_le_choose 2 hcr_r0
  have hfit_mul : Fits w (vCount * (vCount - 1)) := by rw [← Nat.two_mul_choose_two]; fits
  have hev := @evalDecisionTreeWithSlotMapProg_spec w d.r0 tableFrontier
    ⟨d.tableBase, vCount, m, compEdges, s0.frontier + 4 * outCnt, slotMap⟩ C' t3 h16 hwf_t3
    hcr_r0 hC'_len.symm (compactVertices_isSimple hC'_map (hsimp k' hk))
    (hC'_holds.congr fun a _ _ => hmod_r.2 a (by region_omega) (by region_omega))
    (by region_omega) (by region_omega) (by region_omega)
    (htab.congr hbnd fun a ha => hpres_t3 a (by omega))
    (hbnd.mono le_rfl fun a ha => hpres_t3 a (by omega)) (by region_omega) (by region_omega)
    (by region_omega) (by region_omega) (by region_omega) (by region_omega) hfit_mul
    (by region_omega)
  obtain ⟨_, t4, hdelta_def, ht4_def, hdt, hmod_dt, hsafe_dt, hwf_t4, ht4_fr_le, -, F', rfl,
    hF'_sub, hF'_holds, hF'_msf⟩ := hev.exists_eq
  have h34 := hmod_dt.1
  have hfl_le : F'.length ≤ C'.length := hF'_sub.length_le
  have hft_l := @forRange_dtLiftOut_spec w d.numVerts vCount (vertMap + d.numVerts)
    (s0.frontier + 4 * outCnt) lift F' t4 hwf_t4 (fun j hj =>
      ((hmod_r.union hmod_dt).2 _ (by region_omega) (by region_omega)).trans
        ((hvm_t2.active_mem j (hact_len ▸ hj)).trans (hlift_val j hj).symm))
    (by region_omega) (by region_omega) (by region_omega) hF'_holds
  obtain ⟨_, t5, -, ht5_def, hl, hmod_l, hfr_l, hwf_t5, hF_lifted_holds⟩ := hft_l.exists_eq
  have hmod15 := ((hmod_c.union hmod_r).union hmod_dt).union hmod_l
  have hopt_C'_eq : optDepth (edgeEnds (C'.map IndexedEdge.toWeighted)) = optD :=
    optDepth_reindex _ _ (Fin.castOrderIso (by simp [hC'_len])).toEquiv ⟨lift, hlift_inj⟩
      fun i => by
      have hi_c : i.val < C'.length := by simpa using i.isLt
      have hi_s : i.val < Cs[k'].length := by simpa [← hC'_len] using i.isLt
      have hget := congrArg (·[i.val]?) hC'_map
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi_c, List.getElem?_eq_getElem hi_s,
        Option.map_some, Option.some.injEq] at hget
      change Sym2.map lift (edgeEnds (C'.map IndexedEdge.toWeighted) i) =
        edgeEnds (Cs[k'].map IndexedEdge.toWeighted) ⟨i.val, by simpa using hi_s⟩
      simp only [edgeEnds, List.getElem_map, IndexedEdge.toWeighted, Sym2.map_mk]
      exact congrArg (fun e => s(e.u, e.v)) hget
  refine ⟨by
      dsimp only [dtBatchCompStepSafe, dtBatchEvalAndLiftSafe, batchEnv]
      rw [heb_val, hm_val, hcr_def, ht2_def, ht3_def, hdelta_def]
      exact ⟨h16, by omega, by fits, hfit_t1, hsafe_c, h16, by fits, by fits, by fits,
        hsafe_dt⟩, ?_⟩
  dsimp only [dtBatchCompStep, dtBatchEvalAndLift, batchEnv]
  framed_walk [heb_val, hm_val]
  let F_new : List (IndexedEdge d.numVerts) := F'.map fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩
  have hF_new_sub : F_new.Subperm Cs[k'] :=
    hC'_map ▸ let ⟨l, hp, hs⟩ := hF'_sub; ⟨l.map _, hp.map _, hs.map _⟩
  have hF_new_msf : IsMinSpanningForest (Cs[k'].map IndexedEdge.toWeighted)
      (F_new.map IndexedEdge.toWeighted) :=
    (show F_new.map IndexedEdge.toWeighted =
      contractEdgeList lift (F'.map IndexedEdge.toWeighted) by
        simp [F_new, contractEdgeList, contractEdge, List.map_map, Function.comp_def,
          IndexedEdge.toWeighted]) ▸ compactVertices_isMinSpanningForest hlift_inj hC'_map hF'_msf
  refine ⟨rfl, by region_omega, by region_omega, hwf_t5,
    fun a ha => (hmod15.2 a (by region_omega) (by region_omega)).trans (hlt_s a ha),
    fun x hx => ((hmod_dt.union hmod_l).2 _ (by region_omega) (by region_omega)).trans
      (hvm_t3 x hx),
    Fs ++ [F_new], by simp [hFs_len], by simp [List.flatten_append, hflat_len, F_new],
    by rw [hsumM_k1]; omega,
    by rw [List.flatten_append, List.flatten_singleton]
       exact holdsIndexedEdges_append
         (hflat_holds.congr fun a _ ha => hmod15.2 a (by region_omega) (by region_omega))
         (hflat_len.symm ▸ hF_lifted_holds),
    fun i hi hiC hiF => by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hil | rfl
      · rw [List.getElem_append_left (hFs_len.symm ▸ hil)]
        exact hFs_msf i hil hiC (hFs_len.symm ▸ hil)
      · rw [List.getElem_append_right hFs_len.le]
        simpa [hFs_len] using ⟨hF_new_sub, hF_new_msf⟩⟩

/-- Framed specification of `evalDecisionTreeBatchProg`: batch-evaluates the precomputed optimal
decision tree over `k` uncompacted simple components `C_0..C_{k-1}` in `Fin n` (each with at
most `r0` active vertices), returning a `GraphSlice` `res` with `res.numVertices = d.numVerts`,
`HoldsIndexedEdges res.edgeBase Fs.flatten s'.mem`, `Fs.flatten.length = res.numEdges`,
per-component `Subperm` and `IsMinSpanningForest`, full frame preservation below `s.frontier`,
space `≤ d.numVerts + d.r0 + d.r0.choose 2 + 9 * ∑ m_i`, and time
`≤ 47 * (n + ∑ m_i + ∑ optDepth C_i + k + 1)`. -/
theorem evalDecisionTreeBatchProg_spec {w tableFrontier : ℕ} {d : DTBatchArgs}
    {Cs : List (List (IndexedEdge d.numVerts))} {edgeBases : List ℕ} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hk_eq : d.numComps = Cs.length) (heb_len : edgeBases.length = Cs.length)
    (hmeta : ∀ i (hi : i < Cs.length),
      s.mem (d.compMetaBase + 2 * i) = edgeBases[i]'(heb_len.symm ▸ hi) ∧
      s.mem (d.compMetaBase + 2 * i + 1) = Cs[i].length)
    (hmeta_lt : d.compMetaBase + 2 * Cs.length ≤ s.frontier)
    (hin : ∀ i (hi : i < Cs.length),
      HoldsIndexedEdges (edgeBases[i]'(heb_len.symm ▸ hi)) Cs[i] s.mem ∧
      edgeBases[i]'(heb_len.symm ▸ hi) + 4 * Cs[i].length ≤ s.frontier)
    (hsimp : ∀ i (hi : i < Cs.length),
      IsSimple (edgeEnds (Cs[i].map IndexedEdge.toWeighted)))
    (hvr : ∀ i (hi : i < Cs.length),
      ∃ V : Finset (Fin d.numVerts), V.card ≤ d.r0 ∧ ∀ e ∈ Cs[i], e.u ∈ V ∧ e.v ∈ V)
    (htab : HoldsDTTable d.r0 d.tableBase s.mem)
    (hbnd : DTTableInBounds d.r0 d.tableBase tableFrontier s.mem)
    (htab_fr : tableFrontier ≤ s.frontier)
    (hfit : Fits w (s.frontier + d.numVerts + d.r0 + 2 * d.r0.choose 2 +
      9 * (Cs.map List.length).sum + 1)) :
    let prog := evalDecisionTreeBatchProg d
    let totalM := (Cs.map List.length).sum
    let sumOptD := (Cs.map fun C => optDepth (edgeEnds (C.map IndexedEdge.toWeighted))).sum
    Memory.FramedTriple w s prog
      (47 * (d.numVerts + totalM + sumOptD + Cs.length + 1)) ∅ fun res s' =>
        evalDecisionTreeBatchProgSafe w d s ∧
        res.numVertices = d.numVerts ∧
        s'.frontier ≤ s.frontier + d.numVerts + d.r0 + d.r0.choose 2 + 9 * totalM ∧
        res.edgeBase + 4 * res.numEdges ≤ s'.frontier ∧
        Memory.WellFormed w s' ∧
        ∃ Fs : List (List (IndexedEdge d.numVerts)),
          Fs.length = Cs.length ∧
          HoldsIndexedEdges res.edgeBase Fs.flatten s'.mem ∧
          Fs.flatten.length = res.numEdges ∧
          ∀ i (hi : i < Cs.length) (hiF : i < Fs.length),
            Fs[i].Subperm Cs[i] ∧
            IsMinSpanningForest (Cs[i].map IndexedEdge.toWeighted)
              (Fs[i].map IndexedEdge.toWeighted) := by
  intro prog totalM sumOptD
  obtain ⟨hsafe_sum, hft_sum⟩ := @forRangeFold_dtBatchSum_spec w d.compMetaBase d.numVerts Cs
    edgeBases s h16 hwf (fun i hi => by
      obtain ⟨h1, h2⟩ := hmeta i hi
      exact ⟨by simpa [List.getElem?_eq_getElem (heb_len.symm ▸ hi)] using h1, h2⟩)
    hmeta_lt (by fits)
  have hsum_run := (framedTriple_iff_realization.mp hft_sum).2.2.2
  -- Allocate the output and `vertMap`, fill `vertMap` with `n`, allocate the two scratch buffers.
  let vertMap := s.frontier + 4 * totalM
  let s2 : Memory.State := ⟨s.mem, vertMap + d.numVerts⟩
  obtain ⟨_, s3, -, hs3_def, hfill, hmod_fill, hfr_fill, hwf3, hvm_vals⟩ :=
    (@fillConstProg_spec w vertMap d.numVerts d.numVerts s2 ⟨by region_omega, hwf.mem_fits⟩
      (by fits) (by fits) (by region_omega)).exists_eq
  change (Memory.spec 0).clientState s2 (dtFillConst (vertMap, d.numVerts)) = s3 at hs3_def
  let slotMap := s3.frontier + d.r0
  let maxE := if d.r0 = 0 then 0 else d.r0 * (d.r0 - 1) / 2
  have hmaxE : maxE = d.r0.choose 2 := by
    dsimp only [maxE]; rw [Nat.choose_two_right]; split_ifs with h <;> simp [h]
  have hfit_mul : Fits w (d.r0 * (d.r0 - 1)) := by
    rw [← Nat.two_mul_choose_two]
    fits
  let s5 : Memory.State := ⟨s3.mem, slotMap + maxE⟩
  let batchEnv : DTBatchEnv :=
    ⟨d.tableBase, d.numVerts, d.compMetaBase, vertMap, s3.frontier, slotMap, s.frontier⟩
  -- Evaluate the components one by one, amortizing the cost against the remaining sizes.
  let Φ (k : ℕ) : ℕ := 45 * (totalM - ((Cs.take k).map List.length).sum) +
    15 * (sumOptD - ((Cs.take k).map fun C =>
      optDepth (edgeEnds (C.map IndexedEdge.toWeighted))).sum) + 18 * (Cs.length - k)
  have hav : s3.frontier = vertMap + d.numVerts := hfr_fill
  obtain ⟨hsafe_loop, hft_loop⟩ := Memory.FramedTriple.iterate_potential (s := s5)
    (body := dtBatchCompStep) (safe := dtBatchCompStepSafe) (d := batchEnv) (n := Cs.length)
    (a₀ := (0, 0)) (B := 0) (S := Set.Ici s.frontier)
    (Q := BatchCompInv (w := w) d Cs s Cs.length) Φ
    (BatchCompInv (w := w) d Cs s) ⟨rfl, by region_omega, by region_omega,
      ⟨by region_omega, hwf3.mem_fits⟩,
      fun a ha => hmod_fill.2 a (by region_omega) (by region_omega), hvm_vals, [], rfl, rfl,
      Nat.zero_le _, fun _ hi => by simp at hi, fun _ hi _ _ => absurd hi (Nat.not_lt_zero _)⟩
    (fun k hk st t hinv _ => by
      obtain ⟨hsafe_c, hft_c⟩ := dtBatchCompStep_spec h16 heb_len hmeta hmeta_lt hin hsimp hvr
        htab hbnd htab_fr hfit hk st t hinv
      rw [← hav] at hsafe_c hft_c
      obtain ⟨hsumM_k1, hsumM_le⟩ := list_map_take_sum_add Cs List.length hk
      obtain ⟨hsumO_k1, hsumO_le⟩ := list_map_take_sum_add Cs
        (fun C => optDepth (edgeEnds (C.map IndexedEdge.toWeighted))) hk
      exact ⟨hsafe_c, _, by dsimp only [Φ]; omega, hft_c⟩)
    fun _ _ h _ => h
  obtain ⟨res, s6, -, -, hloop, -, -, hfr_end_le, hfr_end_ge, hwf_end, -, -, Fs, hFs_len,
      hflat_len, hacc_le_end, hflat_holds, hFs_msf⟩ :=
    (hft_loop.mono (c' := 45 * totalM + 15 * sumOptD + 18 * Cs.length) (by simp [Φ])
      fun _ _ => id).exists_eq
  rw [List.take_of_length_le le_rfl] at hfr_end_le hacc_le_end
  have hsafe_fin : evalDecisionTreeBatchProgSafe w d s := by
    dsimp only [evalDecisionTreeBatchProgSafe]; rw [hk_eq, hsum_run.1, hsum_run.2, hs3_def]
    exact ⟨h16, by fits, hfit_mul, by fits, by fits, by fits, by fits, by fits, hsafe_sum,
      hsafe_loop⟩
  refine .drop_fresh ?_
  dsimp only [prog, evalDecisionTreeBatchProg]; rw [hk_eq]
  framed_walk
  exact ⟨hsafe_fin, rfl, by omega, by dsimp only; omega, hwf_end, Fs, hFs_len, hflat_holds,
    hflat_len, fun i hi hiF => hFs_msf i hi hi hiF⟩

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
