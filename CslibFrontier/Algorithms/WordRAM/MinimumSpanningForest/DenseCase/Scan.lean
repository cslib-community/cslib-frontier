/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.ScanOps
public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.PhaseInv
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Bounded-Heap DJP Tree Growth and Sparse Heap Reset (`ftRunTree`)

Implements and verifies bounded-heap DJP tree growth (`ftRunTree`) for a single phase of
`[FredmanTarjan1987]` (§3) / `[PettieRamachandran2002]` (§3.4 `DenseCase`) toward `#8624`,
integrating CSR vertex scans (`DenseCase/ScanOps`), tree/cut invariants (`DenseCase/TreeInv`),
thresholded min-edge extraction, sparse `O(touchedLen + 1)` Fibonacci heap reset via
`FibonacciHeap.Native.Reset.resetProg`, supervertex assignment, and amortized vertex potential
accounting.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.ftRunTree`: Word-RAM program running
  one bounded-heap DJP tree from root `t` and resetting touched heap entries.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.ftRunTreeSafe`: word-width safety
  precondition for `ftRunTree`.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.realizes_ftRunTree`: `Realizes .exact`
  witness for `ftRunTree` with zero auxiliary register work.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.ftRunTree_spec`: correctness,
  `FTPhaseInv` advancement, heap reset invariant, and amortized potential bound `≤ 7`.
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.PriorityQueue Cslib.DataStructure.PriorityQueue.FibonacciHeap
open Cslib.DataStructure.PriorityQueue.FibonacciHeap.Native
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.WordRAM.MinimumSpanningForest
open Cslib.Query.MinimumSpanningForest

/-! ## Private Tree-Growth Sub-Programs and `ftRunTree` -/

/-- Arguments for `ftRecordSel` (context, extracted vertex `y`, and output position `selLen`). -/
structure FTRecordSelArgs where
  /-- Phase context containing edge and selection-buffer addresses. -/
  ctx : FTCtx
  /-- Extracted heap vertex whose best-edge ID is recorded. -/
  y : ℕ
  /-- Current write index in the selected-edge buffer. -/
  selLen : ℕ

private word_enc_structure encFTRecordSelArgs : FTRecordSelArgs where
  ctx : encFTCtx,
  y : wordWords,
  selLen : wordWords

private instance : WordEncoding FTRecordSelArgs := ⟨11, encFTRecordSelArgs⟩

private structure FTExtractArgs where
  ctx : FTCtx
  treeId : ℕ
  touchedLen : ℕ
  selLen : ℕ

private word_enc_structure encFTExtractArgs : FTExtractArgs where
  ctx : encFTCtx,
  treeId : wordWords,
  touchedLen : wordWords,
  selLen : wordWords

private instance : WordEncoding FTExtractArgs := ⟨12, encFTExtractArgs⟩

private structure FTGrowEnv where
  ctx : FTCtx
  treeId : ℕ

private word_enc_structure encFTGrowEnv : FTGrowEnv where
  ctx : encFTCtx,
  treeId : wordWords

private instance : WordEncoding FTGrowEnv := ⟨10, encFTGrowEnv⟩

private structure FTFinishArgs where
  ctx : FTCtx
  treeId : ℕ
  nComp : ℕ
  selLen : ℕ
  jn : ℕ

private word_enc_structure encFTFinishArgs : FTFinishArgs where
  ctx : encFTCtx,
  treeId : wordWords,
  nComp : wordWords,
  selLen : wordWords,
  jn : wordWords

private instance : WordEncoding FTFinishArgs := ⟨13, encFTFinishArgs⟩

/-- Reads `bestEdge[d.y]` and writes its original edge ID to `selBuf[d.selLen]`. -/
def ftRecordSel (d : FTRecordSelArgs) : Memory.Prog Unit := do
  let eIdx ← Memory.read (d.ctx.auxBase + d.ctx.n + d.y)
  let origId ← Memory.read (d.ctx.edgeBase + 4 * eIdx + 3)
  Memory.write (d.ctx.selBufBase + d.selLen) origId

/-- Word-RAM safety precondition for `ftRecordSel`. -/
def ftRecordSelSafe (w : ℕ) (d : FTRecordSelArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (d.ctx.auxBase + 2 * d.ctx.n) ∧ Fits w (d.ctx.edgeBase + 4 * d.ctx.m) ∧
    d.y < d.ctx.n ∧ d.ctx.auxBase + 2 * d.ctx.n ≤ s.frontier ∧
    d.ctx.edgeBase + 4 * d.ctx.m ≤ s.frontier ∧ d.ctx.selBufBase + d.selLen < s.frontier ∧
    s.mem (d.ctx.auxBase + d.ctx.n + d.y) < d.ctx.m

private theorem realizes_ftRecordSel : Realizes .exact
    ftRecordSel WordEncoding.encode WordEncoding.encode ftRecordSelSafe (fun _ _ => 0) := by
  unfold ftRecordSel
  realize
  all_goals
    rcases h with ⟨h16, haux, hedge, hy, haux_fr, hedge_fr, hsel_fr, he_lt⟩
    fits

private def ftExtractAndAdvance (d : FTExtractArgs) : Memory.Prog FTGrowState := do
  let opt ← extractRawProg d.ctx.n d.ctx.fhBase
  match opt with
  | none => pure ⟨0, 0, d.touchedLen, d.selLen, d.ctx.n⟩
  | some p => do
    ftRecordSel ⟨d.ctx, p.1, d.selLen⟩
    let trY ← Memory.read (d.ctx.auxBase + p.1)
    if trY < d.treeId then
      pure ⟨0, 0, d.touchedLen, d.selLen + 1, trY⟩
    else do
      Memory.write (d.ctx.auxBase + p.1) d.treeId
      pure ⟨1, p.1, d.touchedLen, d.selLen + 1, d.ctx.n⟩

private def ftExtractAndAdvanceSafe (w : ℕ) (d : FTExtractArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (d.ctx.auxBase + 2 * d.ctx.n) ∧ Fits w (d.selLen + 1) ∧ Fits w d.ctx.n ∧
    d.treeId < d.ctx.n ∧ extractValid w ![d.ctx.n, d.ctx.fhBase] s ∧
    (∀ y k, (Memory.spec 0).clientResult s (extractRawProg d.ctx.n d.ctx.fhBase) = some (y, k) →
      let s₁ := (Memory.spec 0).clientState s (extractRawProg d.ctx.n d.ctx.fhBase)
      ftRecordSelSafe w ⟨d.ctx, y, d.selLen⟩ s₁ ∧
      d.ctx.auxBase + y < s₁.frontier)

private theorem realizes_ftExtractAndAdvance : Realizes .exact
    ftExtractAndAdvance WordEncoding.encode WordEncoding.encode
    ftExtractAndAdvanceSafe (fun _ _ => 0) := by
  unfold ftExtractAndAdvance
  realize [realizes_extractRawProg, realizes_ftRecordSel]
  all_goals
    rcases h with ⟨h16, haux, hsel, hn, ht, hex, hrec⟩
    first
    | exact hex
    | fits
    | (cases hopt : (Memory.spec 0).clientResult s (extractRawProg d.ctx.n d.ctx.fhBase) with
      | none =>
        have h0 : optionWordsWith (WordEncoding.encode (α := ℕ × ℕ)) none 0 = 0 := rfl
        simp only [hopt, h0] at *
        contradiction
      | some p =>
        have hp_rec := hrec p.1 p.2 hopt
        have hfr_rec := Memory.frontier_le_clientState (w := 0)
          ((Memory.spec 0).clientState s (extractRawProg d.ctx.n d.ctx.fhBase))
          (ftRecordSel ⟨d.ctx, p.1, d.selLen⟩)
        have h0 : optionWordsWith (WordEncoding.encode (α := ℕ × ℕ)) (some p) 0 = 1 := rfl
        have h1 : optionWordsWith (WordEncoding.encode (α := ℕ × ℕ)) (some p) 1 = p.1 := by
          simp only [optionWordsWith, WordEncoding.encode]
          rfl
        simp only [hopt, h0, h1] at *
        first
        | exact hp_rec.1
        | (apply haux.of_le; have hplt : p.1 < d.ctx.n := hp_rec.1.2.2.2.1; omega))

private def ftGrowStep (d : FTGrowEnv × FTGrowState) : Memory.Prog FTGrowState := do
  let tl ← ftScanVertex ⟨d.1.ctx, d.1.treeId, d.2.x, d.2.touchedLen⟩
  let sz ← Memory.read (d.1.ctx.fhBase + 9 * d.1.ctx.n + 4)
  if sz = 0 then
    pure ⟨0, 0, tl, d.2.selLen, d.1.ctx.n⟩
  else if d.1.ctx.thresh < sz then
    pure ⟨0, 0, tl, d.2.selLen, d.1.ctx.n⟩
  else
    ftExtractAndAdvance ⟨d.1.ctx, d.1.treeId, tl, d.2.selLen⟩

private def ftGrowStepSafe (w : ℕ) (d : FTGrowEnv × FTGrowState) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (d.1.ctx.fhBase + (9 * d.1.ctx.n + 5)) ∧ Fits w d.1.ctx.n ∧
    ftScanVertexSafe w ⟨d.1.ctx, d.1.treeId, d.2.x, d.2.touchedLen⟩ s ∧
    let tl := (Memory.spec 0).clientResult s
      (ftScanVertex ⟨d.1.ctx, d.1.treeId, d.2.x, d.2.touchedLen⟩)
    let s₁ := (Memory.spec 0).clientState s
      (ftScanVertex ⟨d.1.ctx, d.1.treeId, d.2.x, d.2.touchedLen⟩)
    d.1.ctx.fhBase + 9 * d.1.ctx.n + 4 < s₁.frontier ∧
    (s₁.mem (d.1.ctx.fhBase + 9 * d.1.ctx.n + 4) ≠ 0 →
      ¬(d.1.ctx.thresh < s₁.mem (d.1.ctx.fhBase + 9 * d.1.ctx.n + 4)) →
      ftExtractAndAdvanceSafe w ⟨d.1.ctx, d.1.treeId, tl, d.2.selLen⟩ s₁)

private theorem realizes_ftGrowStep : Realizes .exact
    ftGrowStep (appendWords encFTGrowEnv WordEncoding.encode) WordEncoding.encode
    ftGrowStepSafe (fun _ _ => 0) := by
  unfold ftGrowStep
  realize [realizes_ftScanVertex, realizes_ftExtractAndAdvance]
  all_goals
    rcases h with ⟨h16, hfh, hn, hscan, hsz_fr, hex⟩
    first
    | exact hscan
    | exact hex (by assumption) (by assumption)
    | fits

private def ftFinishTree (d : FTFinishArgs) : Memory.Prog (ℕ × ℕ) := do
  if d.jn < d.treeId then
    let supJn ← Memory.read (d.ctx.auxBase + 2 * d.ctx.n + d.jn)
    Memory.write (d.ctx.auxBase + 2 * d.ctx.n + d.treeId) supJn
    pure (d.nComp, d.selLen)
  else do
    Memory.write (d.ctx.auxBase + 2 * d.ctx.n + d.treeId) d.nComp
    pure (d.nComp + 1, d.selLen)

private def ftFinishTreeSafe (w : ℕ) (d : FTFinishArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (d.ctx.auxBase + 3 * d.ctx.n) ∧ Fits w (d.nComp + 1) ∧
    d.treeId < d.ctx.n ∧ d.ctx.auxBase + 3 * d.ctx.n ≤ s.frontier

private theorem realizes_ftFinishTree : Realizes .exact
    ftFinishTree WordEncoding.encode WordEncoding.encode ftFinishTreeSafe (fun _ _ => 0) := by
  unfold ftFinishTree
  realize
  all_goals
    rcases h with ⟨h16, haux, hnc, hs, haux_fr⟩
    fits

/-! ## Public Bounded-Heap Tree Runner (`ftRunTree`) -/

/-- Native safety domain for `ftRunTree`. -/
def ftRunTreeSafe (w : ℕ) (args : FTRunTreeArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (args.ctx.auxBase + 5 * args.ctx.n) ∧ Fits w args.ctx.n ∧
    args.root < args.ctx.n ∧ args.ctx.auxBase + 5 * args.ctx.n ≤ s.frontier ∧
    let s₁ := ⟨Function.update s.mem (args.ctx.auxBase + args.root) args.root, s.frontier⟩
    whileSafe (fun (_ : FTGrowEnv) (st : FTGrowState) => st.go = 1)
      ftGrowStep ftGrowStepSafe w ⟨args.ctx, args.root⟩ args.ctx.n
      ⟨1, args.root, 0, args.selLen, args.ctx.n⟩ s₁ ∧
    let res := (Memory.spec 0).clientResult s₁
      (boundedWhile (fun (_ : FTGrowEnv) (st : FTGrowState) => st.go = 1)
        ftGrowStep ⟨args.ctx, args.root⟩ args.ctx.n
        ⟨1, args.root, 0, args.selLen, args.ctx.n⟩)
    let s₂ := (Memory.spec 0).clientState s₁
      (boundedWhile (fun (_ : FTGrowEnv) (st : FTGrowState) => st.go = 1)
        ftGrowStep ⟨args.ctx, args.root⟩ args.ctx.n
        ⟨1, args.root, 0, args.selLen, args.ctx.n⟩)
    ResetSafe w ⟨args.ctx.n, args.ctx.fhBase, args.ctx.auxBase + 4 * args.ctx.n, res.touchedLen⟩
      s₂ ∧
    let s₃ := (Memory.spec 0).clientState s₂
      (resetProg ⟨args.ctx.n, args.ctx.fhBase, args.ctx.auxBase + 4 * args.ctx.n, res.touchedLen⟩)
    ftFinishTreeSafe w ⟨args.ctx, args.root, args.nComp, res.selLen, res.jn⟩ s₃

/-- Grows one bounded-heap DJP tree from root `args.root`, sparsely resets the Fibonacci heap in
`O(touchedLen + 1)` operations via `resetProg`, and assigns `sup[args.root]`, returning
`(nComp', selLen')`. -/
def ftRunTree (args : FTRunTreeArgs) : Memory.Prog (ℕ × ℕ) := do
  Memory.write (args.ctx.auxBase + args.root) args.root
  let res ← boundedWhile (fun (_ : FTGrowEnv) (st : FTGrowState) => st.go = 1)
    ftGrowStep ⟨args.ctx, args.root⟩ args.ctx.n ⟨1, args.root, 0, args.selLen, args.ctx.n⟩
  resetProg ⟨args.ctx.n, args.ctx.fhBase, args.ctx.auxBase + 4 * args.ctx.n, res.touchedLen⟩
  ftFinishTree ⟨args.ctx, args.root, args.nComp, res.selLen, res.jn⟩

private theorem one_le_memoryCost_ftGrowStep (d : FTGrowEnv × FTGrowState) (s : Memory.State) :
    1 ≤ memoryCost (ftGrowStep d) s := by
  rw [ftGrowStep, memoryCost_bind']
  exact Nat.le_trans (one_le_memoryCost_ftScanVertex _ s) (Nat.le_add_right _ _)

private theorem realizes_ftRunTree_work : Realizes .exact
    ftRunTree WordEncoding.encode WordEncoding.encode ftRunTreeSafe
    (fun d s => whileWork (fun (_ : FTGrowEnv) (st : FTGrowState) => st.go = 1)
      ftGrowStep (fun _ _ => 0) ⟨d.ctx, d.root⟩ d.ctx.n
      ⟨1, d.root, 0, d.selLen, d.ctx.n⟩
      ⟨Function.update s.mem (d.ctx.auxBase + d.root) d.root, s.frontier⟩) := by
  unfold ftRunTree
  realize [realizes_ftGrowStep, realizes_resetProg, realizes_ftFinishTree]
  all_goals
    rcases h with ⟨h16, haux, hn, hs, haux_fr, hbw, hres, hfin⟩
    first
    | (intro _; exact hbw)
    | exact hres
    | exact hfin
    | exact h16.of_le (by decide)
    | fits

/-- Uniform exact-basis realization of `ftRunTree` with zero extra local work. -/
theorem realizes_ftRunTree : Realizes .exact
    ftRunTree WordEncoding.encode WordEncoding.encode ftRunTreeSafe (fun _ _ => 0) := by
  refine realizes_ftRunTree_work.mono_mul 1 fun d s => ?_
  have hle := whileWork_zero_le (fun (_ : FTGrowEnv) (st : FTGrowState) => st.go = 1)
    ftGrowStep one_le_memoryCost_ftGrowStep ⟨d.ctx, d.root⟩ d.ctx.n
    ⟨1, d.root, 0, d.selLen, d.ctx.n⟩
    ⟨Function.update s.mem (d.ctx.auxBase + d.root) d.root, s.frontier⟩
  have hcost : memoryCost (boundedWhile (fun (_ : FTGrowEnv) (st : FTGrowState) => st.go = 1)
      ftGrowStep ⟨d.ctx, d.root⟩ d.ctx.n ⟨1, d.root, 0, d.selLen, d.ctx.n⟩)
      ⟨Function.update s.mem (d.ctx.auxBase + d.root) d.root, s.frontier⟩ ≤
      memoryCost (ftRunTree d) s := by
    prog_cost [ftRunTree, clientState_write]
  omega

/-! ## Inner Specifications (`ftExtractAndAdvance`, `ftGrowStep`, `ftFinishTree`) -/

/-- Specification of `ftRecordSel`: reads `bestEdge[y]` and writes its original edge ID to
`selBuf[selLen]` in `3` memory operations. -/
theorem ftRecordSel_spec {w n K mRef selLen0 selLen : ℕ} {ctx : FTCtx}
    {es : List (IndexedEdge n)} {yf : Fin n} {eIdx : Fin es.length} {s₁ : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s₁) (hwf₁ : Memory.WellFormed w s₁)
    (hsel_hi : selLen < selLen0 + n)
    (hbest : s₁.mem (ctx.auxBase + ctx.n + yf.val) = eIdx.val)
    (horig : s₁.mem (ctx.edgeBase + 4 * eIdx.val + 3) = es[eIdx.val].id) :
    ftRecordSelSafe w ⟨ctx, yf.val, selLen⟩ s₁ ∧
    FramedTriple w s₁ (ftRecordSel ⟨ctx, yf.val, selLen⟩) 3 Set.univ fun r t =>
      r = () ∧
      t = ⟨Function.update s₁.mem (ctx.selBufBase + selLen) es[eIdx.val].id, s₁.frontier⟩ := by
  have hcn := hs.cn
  have hcm := hs.cm
  have hfit_id : Fits w es[eIdx.val].id := horig ▸ hwf₁.mem_fits _
  have := hs.auxFr
  have := hs.edgeFr
  have := hs.selFr
  have := yf.isLt
  have := eIdx.isLt
  dsimp only [ftRecordSelSafe]
  refine ⟨⟨hs.fit16, hs.fitAux.of_le (by omega), hcm ▸ hs.fitEdge, hcn ▸ yf.isLt, by omega,
      hcm ▸ hs.edgeFr, by omega, by rw [hbest, hcm]; exact eIdx.isLt⟩, ?_⟩
  unfold ftRecordSel
  framed_triple [hbest, horig]

private theorem ftExtractAndAdvance_spec {w n K mRef nComp selLen0 selLen tl : ℕ}
    {hn : Fits w n} {hK : Fits w K} {ctx : FTCtx} {es : List (IndexedEdge n)} {t : Fin n}
    {selIdxs0 selTree : List (Fin es.length)} {s₀ s : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s)
    (hp : FTPostScan hn hK ctx es t nComp selLen0 selLen tl selIdxs0 selTree s₀ s)
    (hsz_pos : 1 ≤ s.mem (ctx.fhBase + 9 * n + 4))
    (hsz_le : s.mem (ctx.fhBase + 9 * n + 4) ≤ ctx.thresh) :
    let prog := ftExtractAndAdvance ⟨ctx, t.val, tl, selLen⟩
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    ftExtractAndAdvanceSafe w ⟨ctx, t.val, tl, selLen⟩ s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s + potential n ((layout n ctx.fhBase).abs s') ≤
      potential n ((layout n ctx.fhBase).abs s) + 92 * ((2 * mRef) / n) + 97 ∧
    ∃ selTree' scanned',
      FTGrowInv hn hK ctx es t nComp selLen0 selIdxs0 s₀ selTree' scanned' res s' ∧
      (∀ v : Fin n, s.mem (ctx.auxBase + v.val) = t.val →
        s'.mem (ctx.auxBase + v.val) = t.val) ∧
      res.touchedLen = tl ∧ (res.go = 1 → s.mem (ctx.auxBase + res.x) = n) := by
  rcases ctx with ⟨cn, cm, eb, ob, ab, fb, xb, sb, th⟩
  have hcn : cn = n := hs.cn
  have hcm : cm = es.length := hs.cm
  subst cn
  subst cm
  set ctx : FTCtx := ⟨n, es.length, eb, ob, ab, fb, xb, sb, th⟩
  obtain ⟨hsel_lo2, hsel_hi⟩ := hp.selLen_bounds
  have hex := extractRawProg_spec hp.hwf hn hK hp.hcut.hinv
  dsimp only at hex
  generalize h_opt : (Memory.spec 0).clientResult s (extractRawProg ctx.n ctx.fhBase) = opt at hex
  generalize h_s1 : (Memory.spec 0).clientState s (extractRawProg ctx.n ctx.fhBase) = s₁ at hex
  rcases hex with ⟨hv_ex, hinv₁, hfr₁, hwf₁, hmod₁, hcard_ex, hnone_ex, hsome_ex, hcost_ex⟩
  rcases opt with _ | ⟨y, ky⟩
  · rw [(hnone_ex rfl).1] at hcard_ex
    simp [IndexedMinPQ.dom, IndexedMinPQ.empty] at hcard_ex
    omega
  obtain ⟨hy, hk_s, hmin_ex, habs₁⟩ := hsome_ex y ky rfl
  obtain ⟨yf, rfl⟩ : ∃ yf : Fin n, y = yf.val := ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨hy_not_t, eIdx, heIdx_best, heIdx_wt, heIdx_end⟩ := hp.hcut.hheap_cut yf ky hk_s
  have hy_not_tr : yf ∉ trSet ctx.auxBase n t s.mem := fun hmem => hy_not_t (mem_trSet.mp hmem)
  have hs₁ : FTStatic w n K mRef selLen0 ctx es s₁ := hs.of_scanMod hfr₁.ge fun a ha =>
    hmod₁ a fun hfp => ha (.inl hfp)
  have hs1_best : s₁.mem (ctx.auxBase + ctx.n + yf.val) = eIdx.val :=
    (hmod₁ _ (hs.aux_not_fp (by omega))).trans heIdx_best
  have horig_eq : s₁.mem (ctx.edgeBase + 4 * eIdx.val + 3) = es[eIdx.val].id :=
    (hs₁.hin eIdx.val eIdx.isLt).2.2.2
  obtain ⟨hsafe_rec, hrec⟩ := ftRecordSel_spec hs₁ hwf₁ hsel_hi hs1_best horig_eq
  have hsafe : ftExtractAndAdvanceSafe w ⟨ctx, t.val, tl, selLen⟩ s := by
    dsimp only [ftExtractAndAdvanceSafe]
    refine ⟨hs.fit16, hs.fitAux.of_le (by dsimp only [ctx]; omega), hs.fitSel.of_le (by omega),
      hs.hn, t.isLt, ⟨hs.fitFh, hp.hcut.hinv.1, K, hK, hp.hcut.hinv.2⟩, fun y0 k0 hk0 => ?_⟩
    rw [h_opt, Option.some.injEq, Prod.mk.injEq] at hk0
    rw [h_s1, ← hk0.1]
    exact ⟨hsafe_rec, by rw [hfr₁]; have := hs.auxFr; omega⟩
  have hcutStep := ftExtract_cutStep hp.ht_tr hy_not_tr hp.htr_new heIdx_wt heIdx_end hmin_ex
    hp.hcut hp.hsel_nd hp.hphase_verts hp.hsel_tree_verts hp.htr_conn hp.hacyclic hp.hext
  have hlog_le : Nat.log 2 (s.mem (ctx.fhBase + 9 * n + 4)) ≤ (2 * mRef) / n :=
    (Nat.log_mono_right (hsz_le.trans hs.threshLe)).trans_eq (Nat.log_pow (by decide : 1 < 2) _)
  let s₂ : Memory.State :=
    ⟨Function.update s₁.mem (ctx.selBufBase + selLen) es[eIdx.val].id, s₁.frontier⟩
  have hs2_mod : ∀ a, a ∉ footprint n ctx.fhBase → a ≠ ctx.selBufBase + selLen →
      s₂.mem a = s.mem a := fun a hfp hne => (Function.update_of_ne hne _ _).trans (hmod₁ a hfp)
  have haux_s2 : ∀ a, ctx.auxBase ≤ a → a < ctx.auxBase + 5 * n → s₂.mem a = s.mem a :=
    fun a h1 h2 => hs2_mod a (hs.aux_not_fp h1) (hs.aux_ne_sel h1 h2 (by omega) (by omega))
  have hmem_yf : Function.update s₁.mem (ctx.selBufBase + selLen) es[eIdx.val].id
      (ctx.auxBase + yf.val) = s.mem (ctx.auxBase + yf.val) := haux_s2 _ (by omega) (by omega)
  have hrun : ∀ {c : ℕ} {Q : FTGrowState → Memory.State → Prop},
      FramedTriple w s₂ (if s.mem (ctx.auxBase + yf.val) < t.val then
          pure ⟨0, 0, tl, selLen + 1, s.mem (ctx.auxBase + yf.val)⟩
        else Memory.write (ctx.auxBase + yf.val) t.val >>= fun _ =>
          pure ⟨1, yf.val, tl, selLen + 1, ctx.n⟩) c Set.univ Q →
      FramedTriple w s (ftExtractAndAdvance ⟨ctx, t.val, tl, selLen⟩)
        (memoryCost (extractRawProg n ctx.fhBase) s + (3 + (c + 1))) Set.univ Q := fun h => by
    unfold ftExtractAndAdvance
    refine FramedTriple.call_eq (FramedTriple.univ_of_realization hv_ex le_rfl h_opt h_s1)
      subset_rfl (FramedTriple.call_eq hrec subset_rfl (.read_bind
        (by dsimp only [s₂]; rw [hfr₁]; have := hs.auxFr; omega) ?_))
    simpa only [hmem_yf] using h
  have hwf₂ : Memory.WellFormed w s₂ := wellFormed_update hwf₁ (horig_eq ▸ hwf₁.mem_fits _)
  obtain ⟨hinv₂, habs₂, hpot₂⟩ := framed_preserved_update (a₀ := ctx.selBufBase + selLen)
    (v := es[eIdx.val].id) hinv₁ hwf₁ (hs.sel_not_fp (by omega) (by omega))
  by_cases htrY : s.mem (ctx.auxBase + yf.val) < t.val
  · obtain ⟨hv_all, hcost, -, hres, hst⟩ := framedTriple_iff_realization.mp (hrun (c := 0)
      (Q := fun r t => r = ⟨0, 0, tl, selLen + 1, s.mem (ctx.auxBase + yf.val)⟩ ∧ t = s₂)
      (by rw [ite_eq_left htrY]; exact .pure (c := 0) ⟨rfl, rfl⟩))
    have hgrow_inv := hp.toGrowInv_merge (s' := s₂) hs hsel_lo2 hsel_hi hfr₁ hwf₂
      (fun a hfp hne _ => hs2_mod a hfp hne) hinv₂ (habs₂.trans habs₁) (Function.update_self ..)
      hcutStep heIdx_end htrY (haux_s2 _ (by omega) (by omega))
    exact ⟨hsafe, hv_all, by rw [hst, hpot₂]; omega, selTree ++ [eIdx], trSet ctx.auxBase n t s.mem,
      by rw [hres, hst]; exact hgrow_inv,
      fun v hv => by rw [hst, haux_s2 _ (by omega) (by omega)]; exact hv,
      by rw [hres]; exact ⟨rfl, fun h => absurd h Nat.zero_ne_one⟩⟩
  · have hy_is_n : s.mem (ctx.auxBase + yf.val) = n :=
      ((hp.hbound yf).resolve_left htrY).resolve_left fun h => hy_not_tr (mem_trSet.mpr h)
    let s₃ : Memory.State := ⟨Function.update s₂.mem (ctx.auxBase + yf.val) t.val, s₂.frontier⟩
    have hfit_t : Fits w t.val := hn.of_le t.isLt.le
    obtain ⟨hv_all, hcost, -, hres, hst⟩ := framedTriple_iff_realization.mp (hrun (c := 1)
      (Q := fun r t => r = ⟨1, yf.val, tl, selLen + 1, ctx.n⟩ ∧ t = s₃)
      (by
        rw [ite_eq_right htrY]
        exact .write_bind_of_mem (by dsimp only [s₂]; rw [hfr₁]; have := hs.auxFr; omega)
          hfit_t trivial (.pure (c := 0) ⟨rfl, rfl⟩)))
    obtain ⟨hinv₃, habs₃, hpot₃⟩ := framed_preserved_update (a₀ := ctx.auxBase + yf.val)
      (v := t.val) hinv₂ hwf₂ (hs.aux_not_fp (by omega))
    have hgrow_inv := hp.toGrowInv_advance (s' := s₃) hs hsel_lo2 hsel_hi hfr₁
      (wellFormed_update hwf₂ hfit_t)
      (fun a hfp hne1 hne2 => (Function.update_of_ne hne2 _ _).trans (hs2_mod a hfp hne1))
      hinv₃ (habs₃.trans (habs₂.trans habs₁))
      ((Function.update_of_ne
        (hs.aux_ne_sel (by omega) (by omega) (by omega) (by omega)).symm _ _).trans
        (Function.update_self ..))
      hcutStep heIdx_end hy_not_tr hy_is_n (Function.update_self ..)
    exact ⟨hsafe, hv_all, by rw [hst, hpot₃, hpot₂]; omega, selTree ++ [eIdx],
      trSet ctx.auxBase n t s.mem,
      by rw [hres, hst]; exact hgrow_inv, fun v hv => hst.symm ▸ (eq_or_ne v yf).elim
        (fun h => h ▸ Function.update_self ..) fun h =>
        (Function.update_of_ne (fun h' => h (Fin.ext (by omega))) _ _).trans
          ((haux_s2 _ (by omega) (by omega)).trans hv),
      by rw [hres]; exact ⟨rfl, fun _ => hy_is_n⟩⟩

private theorem ftGrowStep_spec {w n K mRef nComp selLen0 : ℕ}
    {hn : Fits w n} {hK : Fits w K} {ctx : FTCtx} {es : List (IndexedEdge n)} {t : Fin n}
    {selIdxs0 selTree : List (Fin es.length)} {scanned : Finset (Fin n)}
    {st : FTGrowState} {s₀ s : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s) (hgo1 : st.go = 1)
    (hgrow : FTGrowInv hn hK ctx es t nComp selLen0 selIdxs0 s₀ selTree scanned st s) :
    let prog := ftGrowStep (⟨ctx, t.val⟩, st)
    let st' := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    ftGrowStepSafe w (⟨ctx, t.val⟩, st) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    (∃ selTree' scanned',
      FTGrowInv hn hK ctx es t nComp selLen0 selIdxs0 s₀ selTree' scanned' st' s') ∧
    memoryCost prog s + growPot ctx n mRef t st' s' ≤ growPot ctx n mRef t st s ∧
    growRank ctx n t st' s' < growRank ctx n t st s := by
  rcases ctx with ⟨cn, cm, eb, ob, ab, fb, xb, sb, th⟩
  have hcn : cn = n := hs.cn
  subst cn
  set ctx : FTCtx := ⟨n, cm, eb, ob, ab, fb, xb, sb, th⟩
  have hctx_n : ctx.n = n := rfl
  have hgo := hgrow.hgo
  rw [ite_eq_left hgo1] at hgo
  rcases hgo with ⟨hcut, xFin, hx_eq, hx_mem, _, htr_eq_ins, hsel_tree_verts, htr_conn⟩
  have hx_tr : s.mem (ctx.auxBase + xFin.val) = t.val := mem_trSet.mp hx_mem
  have hsv := ftScanVertex_spec hs hgrow.hwf hgrow.ht_tr hx_mem hcut
  dsimp only at hsv
  rw [← hx_eq] at hsv
  generalize h_tl : (Memory.spec 0).clientResult s
    (ftScanVertex ⟨ctx, t.val, st.x, st.touchedLen⟩) = tl at hsv
  generalize h_s1 : (Memory.spec 0).clientState s
    (ftScanVertex ⟨ctx, t.val, st.x, st.touchedLen⟩) = s₁ at hsv
  rcases hsv with ⟨hsafe_sv, hv_sv, hfr₁, hwf₁, hmod₁, hcut₁, hc_sv⟩
  have htr_s1 : ∀ v : Fin n, s₁.mem (ctx.auxBase + v.val) = s.mem (ctx.auxBase + v.val) :=
    fun v => hmod₁ _ (hs.not_scanMod_aux_tr v)
  have hs₁ : FTStatic w n K mRef selLen0 ctx es s₁ := hs.of_scanMod hfr₁.ge hmod₁
  have hpost := hgrow.toPostScan hs hgo1 htr_eq_ins hsel_tree_verts htr_conn hfr₁ hwf₁ hmod₁ hcut₁
  let sz := s₁.mem (ctx.fhBase + 9 * ctx.n + 4)
  let progBr : Memory.Prog FTGrowState :=
    if sz = 0 then pure ⟨0, 0, tl, st.selLen, ctx.n⟩
    else if ctx.thresh < sz then pure ⟨0, 0, tl, st.selLen, ctx.n⟩
    else ftExtractAndAdvance ⟨ctx, t.val, tl, st.selLen⟩
  have hrun : ∀ {c : ℕ} {Q : FTGrowState → Memory.State → Prop},
      FramedTriple w s₁ progBr c Set.univ Q →
      FramedTriple w s (ftGrowStep (⟨ctx, t.val⟩, st))
        (memoryCost (ftScanVertex ⟨ctx, t.val, st.x, st.touchedLen⟩) s + (c + 1)) Set.univ Q :=
    fun h => FramedTriple.call_eq (FramedTriple.univ_of_realization hv_sv le_rfl h_tl h_s1)
      subset_rfl (.read_bind
        (by dsimp only; rw [hfr₁]; have := hs.auxFr; have := hs.fhLtAux; omega) h)
  obtain ⟨st', s₂, cExt, hft_br, hsafe_br, hc_ea, htl_ea, htr_ea, hst'_n, selTree', scanned',
      hgrow_ea⟩ : ∃ (st' : FTGrowState) (s₂ : Memory.State) (cExt : ℕ),
      FramedTriple w s₁ progBr cExt Set.univ (fun r t => r = st' ∧ t = s₂) ∧
      (sz ≠ 0 → ¬ctx.thresh < sz → ftExtractAndAdvanceSafe w ⟨ctx, t.val, tl, st.selLen⟩ s₁) ∧
      cExt + potential n ((layout n ctx.fhBase).abs s₂) ≤
        potential n ((layout n ctx.fhBase).abs s₁) + 92 * ((2 * mRef) / n) + 97 ∧
      st'.touchedLen = tl ∧
      (∀ v : Fin n, s₁.mem (ctx.auxBase + v.val) = t.val → s₂.mem (ctx.auxBase + v.val) = t.val) ∧
      (st'.go = 1 → s₁.mem (ctx.auxBase + st'.x) = n) ∧
      ∃ selTree' scanned',
        FTGrowInv hn hK ctx es t nComp selLen0 selIdxs0 s₀ selTree' scanned' st' s₂ := by
    by_cases hstop : sz = 0 ∨ ctx.thresh < sz
    · have hdom_sz : (IndexedMinPQ.dom ((framed hn hK ctx.fhBase).abs s₁)).card = sz :=
        (extractRawProg_spec hwf₁ hn hK hpost.hcut.hinv).2.2.2.2.2.1
      exact ⟨⟨0, 0, tl, st.selLen, ctx.n⟩, s₁, 0,
        .ite (fun _ => .pure ⟨rfl, rfl⟩) fun h0 => .ite (fun _ => .pure ⟨rfl, rfl⟩)
          fun hhi => (hstop.elim h0 hhi).elim,
        fun h0 hhi => (hstop.elim h0 hhi).elim, by omega, rfl, fun _ h => h,
        fun h => absurd h Nat.zero_ne_one, selTree, trSet ctx.auxBase n t s₁.mem,
        hpost.toGrowInv_stop rfl hdom_sz hstop⟩
    · have hsz_eq : sz = s₁.mem (ctx.fhBase + 9 * n + 4) := by simp [sz, hctx_n]
      obtain ⟨hsafe_ea, hv_ea, hc_ea, selTree', scanned', hgrow', htr', htl', hgo'⟩ :=
        ftExtractAndAdvance_spec hs₁ hpost (by omega) (by omega)
      exact ⟨_, _, _, .ite (fun h0 => (hstop (.inl h0)).elim) fun _ =>
          .ite (fun h1 => (hstop (.inr h1)).elim) fun _ =>
            FramedTriple.univ_of_realization hv_ea le_rfl rfl rfl,
        fun _ _ => hsafe_ea, hc_ea, htl', htr', hgo', selTree', scanned', hgrow'⟩
  have hsafe : ftGrowStepSafe w (⟨ctx, t.val⟩, st) s :=
    ⟨hs.fit16, hs.fitFh, hs.hn, hsafe_sv, by
      rw [h_tl, h_s1]
      exact ⟨by dsimp only; rw [hfr₁]; have := hs.auxFr; have := hs.fhLtAux; omega, hsafe_br⟩⟩
  obtain ⟨hv_all, hcost, -, hres, hst⟩ := framedTriple_iff_realization.mp (hrun hft_br)
  have hkeep_t : ∀ v : Fin n, s.mem (ctx.auxBase + v.val) = t.val →
      s₂.mem (ctx.auxBase + v.val) = t.val ∧ ¬(st'.go = 1 ∧ v.val = st'.x) := fun v hv => by
    rw [← htr_s1 v] at hv
    refine ⟨htr_ea v hv, fun ⟨hgo', hvx⟩ => ?_⟩
    have := hst'_n hgo'
    rw [← hvx] at this
    have := t.isLt
    omega
  have hoff_eq : ∀ a, ctx.offBase ≤ a → a < ctx.offBase + n + 1 → s₂.mem a = s.mem a :=
    fun a h1 h2 => (hgrow_ea.hmod a (hs.off_not_growMod h1 h2)).trans
      (hgrow.hmod a (hs.off_not_growMod h1 h2)).symm
  have hc_pot : memoryCost (ftGrowStep (⟨ctx, t.val⟩, st)) s + growPot ctx n mRef t st' s₂ ≤
      growPot ctx n mRef t st s := by
    have hsum := grow_vertexSum_step_le (mRef := mRef)
      (fun v => ⟨hoff_eq _ (by omega) (by omega), hoff_eq _ (by omega) (by omega)⟩)
      ⟨hx_tr, hgo1, hx_eq.symm⟩ (hkeep_t xFin hx_tr) fun v _ => hkeep_t v
    rw [vertexPot_eq ctx n mRef xFin s.mem] at hsum
    rw [hx_eq] at hc_sv hcost
    simp only [growPot_eq]
    omega
  have hrank_lt : growRank ctx n t st' s₂ < growRank ctx n t st s :=
    hgrow_ea.growRank_lt hgo1 (fun v hv => (hkeep_t v hv).1) fun h1' => by
      have hx_lt : st'.x < n := by
        have hgo' := hgrow_ea.hgo
        rw [ite_eq_left h1'] at hgo'
        obtain ⟨_, x', hx'_eq, _⟩ := hgo'
        exact hx'_eq ▸ x'.isLt
      exact (htr_s1 ⟨st'.x, hx_lt⟩).symm.trans (hst'_n h1')
  exact ⟨hsafe, hv_all, ⟨selTree', scanned', by rw [hst, hres]; exact hgrow_ea⟩,
    by rw [hst, hres]; exact hc_pot, by rw [hst, hres]; exact hrank_lt⟩

private theorem ftFinishTree_spec {w : ℕ} {ctx : FTCtx} {t nComp selLen jn : ℕ}
    {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hfit_aux : Fits w (ctx.auxBase + 3 * ctx.n)) (hfit_nc : Fits w (nComp + 1))
    (ht : t < ctx.n) (haux_fr : ctx.auxBase + 3 * ctx.n ≤ s.frontier) :
    let prog := ftFinishTree ⟨ctx, t, nComp, selLen, jn⟩
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    ftFinishTreeSafe w ⟨ctx, t, nComp, selLen, jn⟩ s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    s'.frontier = s.frontier ∧
    Memory.WellFormed w s' ∧
    (∀ a, a ≠ ctx.auxBase + 2 * ctx.n + t → s'.mem a = s.mem a) ∧
    res = (if jn < t then nComp else nComp + 1, selLen) ∧
    s'.mem (ctx.auxBase + 2 * ctx.n + t) =
      (if jn < t then s.mem (ctx.auxBase + 2 * ctx.n + jn) else nComp) ∧
    memoryCost prog s ≤ 2 := by
  let v := if jn < t then s.mem (ctx.auxBase + 2 * ctx.n + jn) else nComp
  have hft : FramedTriple w s (ftFinishTree ⟨ctx, t, nComp, selLen, jn⟩) 2 Set.univ fun r s' =>
      r = (if jn < t then nComp else nComp + 1, selLen) ∧
        s' = ⟨Function.update s.mem (ctx.auxBase + 2 * ctx.n + t) v, s.frontier⟩ := by
    unfold ftFinishTree
    dsimp only
    by_cases hjn : jn < t
    · framed_triple [ite_eq_left hjn]
      · exact hwf.mem_fits _
      · simp [v, hjn]
    · framed_triple [ite_eq_right hjn]
      simp [v, hjn]
  obtain ⟨hv, hc, -, hres, hst⟩ := framedTriple_iff_realization.mp hft
  exact ⟨⟨h16, hfit_aux, hfit_nc, ht, haux_fr⟩, hv, by rw [hst], wellFormed_clientState hwf hv,
    fun a ha => by rw [hst]; exact Function.update_of_ne ha _ _, hres,
    by rw [hst]; exact Function.update_self .., hc⟩

/-! ## Tree-Runner Initialization, Loop, Cost Accounting, and Main Specification -/

private theorem ftRunTree_init {w n K mRef : ℕ} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {t : Fin n} {nComp selLen0 : ℕ} {selIdxs0 : List (Fin es.length)} {s : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s) (hwf : Memory.WellFormed w s)
    (ht_tr_n : s.mem (ctx.auxBase + t.val) = n)
    (hfh_inv : (framed hs.hn hs.hK ctx.fhBase).inv s)
    (hfh_empty : (framed hs.hn hs.hK ctx.fhBase).abs s = IndexedMinPQ.empty n)
    (hphase : FTPhaseInv ctx es t.val nComp selLen0 (selLen0 + selIdxs0.length) selIdxs0 s.mem) :
    let s₁ : Memory.State := ⟨Function.update s.mem (ctx.auxBase + t.val) t.val, s.frontier⟩
    potential n ((layout n ctx.fhBase).abs s₁) = potential n ((layout n ctx.fhBase).abs s) ∧
    trSet ctx.auxBase n t s₁.mem = {t} ∧
    FTGrowInv hs.hn hs.hK ctx es t nComp selLen0 selIdxs0 s [] ∅
      ⟨1, t.val, 0, selLen0 + selIdxs0.length, ctx.n⟩ s₁ := by
  let s₁ : Memory.State := ⟨Function.update s.mem (ctx.auxBase + t.val) t.val, s.frontier⟩
  obtain ⟨hinv₁, habs₁, hpot₁⟩ := framed_preserved_update (v := t.val) hfh_inv hwf
    (hs.aux_not_fp (Nat.le_add_right ctx.auxBase t.val))
  have htr_s1 : ∀ v : Fin n, v ≠ t → s₁.mem (ctx.auxBase + v.val) = s.mem (ctx.auxBase + v.val) :=
    fun v hv => Function.update_of_ne (fun h => hv (Fin.ext (by omega))) _ _
  have htr_t_s1 : s₁.mem (ctx.auxBase + t.val) = t.val := Function.update_self ..
  have htrSet_s1 : trSet ctx.auxBase n t s₁.mem = {t} := by
    ext v
    simp only [mem_trSet, Finset.mem_singleton]
    by_cases hvt : v = t
    · simp [hvt, htr_t_s1]
    · rw [htr_s1 v hvt]
      rcases hphase.hbound v with _ | _ <;> exact ⟨by omega, fun h => absurd h hvt⟩
  have hcut0 : FTCutInv hs.hn hs.hK ctx es t ∅ 0 s₁ :=
    ⟨hinv₁, Nat.zero_le _, fun _ hi => by omega, by rw [touchedList_eq]; simp,
      fun _ hi => by omega, fun _ hi _ => by omega,
      fun v hv => by rw [habs₁, hfh_empty] at hv; simp [IndexedMinPQ.empty] at hv,
      fun v kv hkv => by rw [habs₁, hfh_empty] at hkv; simp [IndexedMinPQ.empty] at hkv,
      fun u hu => absurd hu (Finset.notMem_empty u)⟩
  refine ⟨hpot₁, htrSet_s1, rfl, wellFormed_update hwf (hs.hn.of_le t.isLt.le), .inr rfl,
    fun a ha => Function.update_of_ne
      (fun h => ha (.inr (.inl ⟨by omega, by have := t.isLt; omega⟩))) _ _,
    htrSet_s1 ▸ Finset.mem_singleton_self _, fun v => ?_,
    fun v hv => by rw [htrSet_s1, Finset.mem_singleton] at hv; exact hv ▸ ht_tr_n, fun v => ?_,
    hinv₁, Nat.zero_le _, fun _ hi => by dsimp only at hi; omega,
    fun v hv => by rw [habs₁, hfh_empty] at hv; simp [IndexedMinPQ.empty] at hv, by simp, ?_,
    by rw [List.append_nil]; exact hphase.hsel_nd, hphase.hsel_verts, fun idx hidx => by
      rw [List.append_nil] at hidx
      exact (hphase.hsel_verts idx hidx).imp (Finset.mem_union_left _) (Finset.mem_union_left _),
    by rw [List.append_nil]; exact hphase.hacyclic, by rw [List.append_nil]; exact hphase.hext,
    fun _ hj => absurd hj (Nat.not_lt_zero _), ?_⟩
  · by_cases hvt : v = t
    · subst hvt
      exact .inr (.inl htr_t_s1)
    · rw [htr_s1 v hvt]
      exact (hphase.hbound v).imp id .inr
  · by_cases hvt : v = t
    · subst hvt
      exact .inr ⟨ht_tr_n, htr_t_s1⟩
    · exact .inl (htr_s1 v hvt)
  · have := hphase.hsel_card
    dsimp only [s₁] at htrSet_s1
    simp only [List.append_nil, htrSet_s1, Finset.card_singleton]
    rw [ite_eq_right (fun h => Nat.one_ne_zero h.1)]
    omega
  · dsimp only
    rw [ite_eq_left rfl]
    refine ⟨hcut0, t, rfl, htrSet_s1 ▸ Finset.mem_singleton_self _, Finset.notMem_empty _,
      by rw [htrSet_s1]; simp, fun _ h => by simp at h, fun x' hx' y' hy' => ?_⟩
    rw [htrSet_s1, Finset.mem_singleton] at hx' hy'
    rw [hx', hy']
    exact (edgePartition _).refl t

private theorem ftRunTree_grow_bw {w n K mRef : ℕ} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {t : Fin n} {nComp selLen0 : ℕ} {selIdxs0 : List (Fin es.length)} {s : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s)
    (htrSet_s1 : trSet ctx.auxBase n t
      (Function.update s.mem (ctx.auxBase + t.val) t.val) = {t})
    (hgrow0 : FTGrowInv hs.hn hs.hK ctx es t nComp selLen0 selIdxs0 s [] ∅
      ⟨1, t.val, 0, selLen0 + selIdxs0.length, ctx.n⟩
      ⟨Function.update s.mem (ctx.auxBase + t.val) t.val, s.frontier⟩) :
    let s₁ : Memory.State := ⟨Function.update s.mem (ctx.auxBase + t.val) t.val, s.frontier⟩
    let st0 : FTGrowState := ⟨1, t.val, 0, selLen0 + selIdxs0.length, ctx.n⟩
    let prog := boundedWhile (fun (_ : FTGrowEnv) (st : FTGrowState) => st.go = 1)
      ftGrowStep ⟨ctx, t.val⟩ ctx.n st0
    let res := (Memory.spec 0).clientResult s₁ prog
    let s₂ := (Memory.spec 0).clientState s₁ prog
    whileSafe (fun (_ : FTGrowEnv) (st : FTGrowState) => st.go = 1)
      ftGrowStep ftGrowStepSafe w ⟨ctx, t.val⟩ ctx.n st0 s₁ ∧
    (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ prog) ∧
    res.go ≠ 1 ∧
    (∃ selTree scanned,
      FTGrowInv hs.hn hs.hK ctx es t nComp selLen0 selIdxs0 s selTree scanned res s₂) ∧
    memoryCost prog s₁ + growPot ctx n mRef t res s₂ ≤
      growPot ctx n mRef t st0 s₁ := by
  let s₁ : Memory.State := ⟨Function.update s.mem (ctx.auxBase + t.val) t.val, s.frontier⟩
  let st0 : FTGrowState := ⟨1, t.val, 0, selLen0 + selIdxs0.length, ctx.n⟩
  let I_bw (st : FTGrowState) (s_cur : Memory.State) : Prop :=
    ∃ selTree scanned,
      FTGrowInv hs.hn hs.hK ctx es t nComp selLen0 selIdxs0 s selTree scanned st s_cur
  have hbw_spec := boundedWhile_potential_spec
    (fun (_ : FTGrowEnv) (st : FTGrowState) => st.go = 1)
    ftGrowStep ftGrowStepSafe w ⟨ctx, t.val⟩ 0 I_bw (growRank ctx n t)
    (growPot ctx n mRef t) {a | growMod ctx n selLen0 selIdxs0.length a}
    (fun st s_cur _ hrank0 => by
      simp only [growRank_eq] at hrank0
      by_cases hgo : st.go = 0
      · simp [hgo]
      · rw [ite_eq_right hgo] at hrank0
        have : (trSet ctx.auxBase n t s_cur.mem).card ≤ n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        omega)
    (fun st s_cur ⟨sel_c, sc_c, hgrow_c⟩ hgo1 => by
      have hg := ftGrowStep_spec (hs.of_growMod hgrow_c.hfr.ge hgrow_c.hmod) hgo1 hgrow_c
      dsimp only at hg
      rcases hg with ⟨hsafe_g, hv_g, ⟨sel', sc', hgrow'⟩, hpot_g, hrank_g⟩
      exact ⟨hsafe_g, hv_g, by omega,
        ⟨(hgrow_c.hfr.trans hgrow'.hfr.symm).le,
          fun a _ ha => (hgrow'.hmod a ha).trans (hgrow_c.hmod a ha).symm⟩,
        ⟨sel', sc', hgrow'⟩, hrank_g⟩)
    ctx.n st0 s₁ ⟨[], ∅, hgrow0⟩
    (by
      dsimp only [st0, s₁]
      simp only [growRank_eq, ite_eq_right (by decide : ¬(1 : ℕ) = 0),
        htrSet_s1, Finset.card_singleton, hs.cn]
      omega)
  rcases hbw_spec with ⟨hsafe_bw, hv_bw, hstop_bw, hgrow₂, _, hc_bw⟩
  exact ⟨hsafe_bw, hv_bw, hstop_bw, hgrow₂, by simpa only [Nat.zero_mul, Nat.add_zero] using hc_bw⟩

private theorem ftRunTree_cost_le {w n K mRef : ℕ} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {t : Fin n} {nComp selLen0 : ℕ} {selIdxs0 selTree_bw : List (Fin es.length)}
    {scanned_bw : Finset (Fin n)} {res : FTGrowState} {res_fin : ℕ × ℕ}
    {s s₂ s₄ : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s)
    (hfh_pot : potential n ((layout n ctx.fhBase).abs s) = 0)
    (hphase : FTPhaseInv ctx es t.val nComp selLen0 (selLen0 + selIdxs0.length) selIdxs0 s.mem)
    (hpot₁ : potential n ((layout n ctx.fhBase).abs
        ⟨Function.update s.mem (ctx.auxBase + t.val) t.val, s.frontier⟩) =
      potential n ((layout n ctx.fhBase).abs s))
    (htrSet_s1 : trSet ctx.auxBase n t
      (Function.update s.mem (ctx.auxBase + t.val) t.val) = {t})
    (hgrow₂ : FTGrowInv hs.hn hs.hK ctx es t nComp selLen0 selIdxs0 s selTree_bw scanned_bw res s₂)
    (hstop_bw : res.go ≠ 1) (hb : FTRunTreeBridge ctx t nComp res res_fin s s₂ s₄)
    (hmod_s4 : ∀ a, a ∉ footprint n ctx.fhBase →
      (a < ctx.auxBase ∨ ctx.auxBase + 2 * n ≤ a) →
      (a < ctx.auxBase + 2 * n + t.val ∨ ctx.auxBase + 2 * n + t.val + 1 ≤ a) →
      (a < ctx.auxBase + 4 * n ∨ ctx.auxBase + 5 * n ≤ a) →
      (a < ctx.selBufBase + selLen0 ∨ ctx.selBufBase + selLen0 + n ≤ a) →
      s₄.mem a = s.mem a)
    (hc_bw : memoryCost (boundedWhile (fun (_ : FTGrowEnv) (st : FTGrowState) => st.go = 1)
        ftGrowStep ⟨ctx, t.val⟩ ctx.n ⟨1, t.val, 0, selLen0 + selIdxs0.length, ctx.n⟩)
        ⟨Function.update s.mem (ctx.auxBase + t.val) t.val, s.frontier⟩ +
        growPot ctx n mRef t res s₂ ≤
      growPot ctx n mRef t ⟨1, t.val, 0, selLen0 + selIdxs0.length, ctx.n⟩
        ⟨Function.update s.mem (ctx.auxBase + t.val) t.val, s.frontier⟩)
    (hc_prog : memoryCost (ftRunTree ⟨ctx, t.val, nComp, selLen0 + selIdxs0.length⟩) s ≤
      1 + memoryCost (boundedWhile (fun (_ : FTGrowEnv) (st : FTGrowState) => st.go = 1)
        ftGrowStep ⟨ctx, t.val⟩ ctx.n ⟨1, t.val, 0, selLen0 + selIdxs0.length, ctx.n⟩)
        ⟨Function.update s.mem (ctx.auxBase + t.val) t.val, s.frontier⟩ +
        (2 * res.touchedLen + 4) + 2) :
    memoryCost (ftRunTree ⟨ctx, t.val, nComp, selLen0 + selIdxs0.length⟩) s +
      (∑ v : Fin n,
        if s₄.mem (ctx.auxBase + v.val) < t.val + 1 then 0
        else vertexPot ctx n mRef v s₄.mem) ≤
      7 +
      (∑ v : Fin n,
        if s.mem (ctx.auxBase + v.val) < t.val then 0
        else vertexPot ctx n mRef v s.mem) := by
  let s₁ : Memory.State := ⟨Function.update s.mem (ctx.auxBase + t.val) t.val, s.frontier⟩
  let st0 : FTGrowState := ⟨1, t.val, 0, selLen0 + selIdxs0.length, ctx.n⟩
  have hgo0_bw : res.go = 0 := hgrow₂.hgo_bin.resolve_right hstop_bw
  have hoff_eq : ∀ (m : ℕ → ℕ), (∀ a, ctx.offBase ≤ a → a < ctx.offBase + n + 1 → m a = s.mem a) →
      ∀ v : Fin n, vertexPot ctx n mRef v m = vertexPot ctx n mRef v s.mem := fun m hm v => by
    rw [vertexPot_eq, vertexPot_eq,
      hm (ctx.offBase + v.val + 1) (by omega) (by have := v.isLt; omega),
      hm (ctx.offBase + v.val) (by omega) (by have := v.isLt; omega)]
  have hoff_s1 := hoff_eq s₁.mem fun a h1 h2 =>
    Function.update_of_ne (by have := hs.offLtFh; have := hs.fhLtAux; omega) _ _
  have hoff_s2 := hoff_eq s₂.mem fun a h1 h2 => hgrow₂.hmod a (hs.off_not_growMod h1 h2)
  have hoff_s4 := hoff_eq s₄.mem fun a h1 h2 => hmod_s4 a
    (by simp only [footprint, Finset.mem_Ico]; have := hs.offLtFh; omega)
    (.inl (by have := hs.offLtFh; have := hs.fhLtAux; omega))
    (.inl (by have := hs.offLtFh; have := hs.fhLtAux; omega))
    (.inl (by have := hs.offLtFh; have := hs.fhLtAux; omega))
    (by rcases hs.selDisjOff with hd | hd <;> [right; left] <;> omega)
  have hsum_bw_id :
      (∑ v : Fin n,
        if s₂.mem (ctx.auxBase + v.val) = t.val ∧ ¬(res.go = 1 ∧ v.val = res.x) then 0
        else vertexPot ctx n mRef v s₂.mem) +
      (∑ v : Fin n,
        if s.mem (ctx.auxBase + v.val) < t.val then 0
        else vertexPot ctx n mRef v s.mem) =
      (∑ v : Fin n,
        if s₁.mem (ctx.auxBase + v.val) = t.val ∧ ¬(st0.go = 1 ∧ v.val = st0.x) then 0
        else vertexPot ctx n mRef v s₁.mem) +
      (∑ v : Fin n,
        if s₄.mem (ctx.auxBase + v.val) < t.val + 1 then 0
        else vertexPot ctx n mRef v s₄.mem) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hoff_s1 v, hoff_s2 v, hoff_s4 v, hb.htr_s4 v]
    have hs1_false : ¬(s₁.mem (ctx.auxBase + v.val) = t.val ∧ ¬(st0.go = 1 ∧ v.val = st0.x)) :=
      fun ⟨h1, h2⟩ => h2 ⟨rfl, congrArg Fin.val
        (Finset.mem_singleton.mp (htrSet_s1 ▸ mem_trSet.mpr h1))⟩
    rw [ite_eq_right hs1_false]
    rcases hphase.hbound v with hlt | heq <;> rcases hgrow₂.htr_rel v with hrel | ⟨_, h2⟩
    · rw [hrel, ite_eq_right (by omega), ite_eq_left hlt, ite_eq_left (by omega)]
    · omega
    · rw [hrel, heq, ite_eq_right (by have := t.isLt; omega),
        ite_eq_right (by have := t.isLt; omega), ite_eq_right (by have := t.isLt; omega)]
    · rw [h2, heq, ite_eq_left ⟨rfl, fun h => by omega⟩,
        ite_eq_right (by have := t.isLt; omega), ite_eq_left (Nat.lt_succ_self _)]
      omega
  simp only [growPot_eq] at hc_bw
  rw [hpot₁.trans hfh_pot, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hc_bw
  dsimp only [st0, s₁] at hsum_bw_id
  simp only [true_and] at hsum_bw_id hc_bw
  omega

/-- Specification of `ftRunTree`: grows one bounded-heap DJP tree from root `t`, sparsely resets
touched heap entries in `O(touchedLen + 1)` memory steps via `resetProg`, assigns `sup[t]`, advances
`FTPhaseInv` from `t` to `t + 1`, and pays `memoryCost` + vertex-potential drop up to `7`. -/
theorem ftRunTree_spec {w n K mRef : ℕ} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {t : Fin n} {nComp selLen0 : ℕ} {selIdxs0 : List (Fin es.length)} {s : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s) (hwf : Memory.WellFormed w s)
    (ht_tr_n : s.mem (ctx.auxBase + t.val) = n)
    (hfh_inv : (framed hs.hn hs.hK ctx.fhBase).inv s)
    (hfh_empty : (framed hs.hn hs.hK ctx.fhBase).abs s = IndexedMinPQ.empty n)
    (hfh_pot : potential n ((layout n ctx.fhBase).abs s) = 0)
    (hphase : FTPhaseInv ctx es t.val nComp selLen0 (selLen0 + selIdxs0.length) selIdxs0 s.mem) :
    let prog := ftRunTree ⟨ctx, t.val, nComp, selLen0 + selIdxs0.length⟩
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    ftRunTreeSafe w ⟨ctx, t.val, nComp, selLen0 + selIdxs0.length⟩ s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    s'.frontier = s.frontier ∧
    Memory.WellFormed w s' ∧
    (∀ a, a ∉ footprint n ctx.fhBase →
      (a < ctx.auxBase ∨ ctx.auxBase + 2 * n ≤ a) →
      (a < ctx.auxBase + 2 * n + t.val ∨ ctx.auxBase + 2 * n + t.val + 1 ≤ a) →
      (a < ctx.auxBase + 4 * n ∨ ctx.auxBase + 5 * n ≤ a) →
      (a < ctx.selBufBase + selLen0 ∨ ctx.selBufBase + selLen0 + n ≤ a) →
      s'.mem a = s.mem a) ∧
    (framed hs.hn hs.hK ctx.fhBase).inv s' ∧
    (framed hs.hn hs.hK ctx.fhBase).abs s' = IndexedMinPQ.empty n ∧
    potential n ((layout n ctx.fhBase).abs s') = 0 ∧
    (∃ selIdxs', FTPhaseInv ctx es (t.val + 1) res.1 selLen0 res.2 selIdxs' s'.mem) ∧
    memoryCost prog s +
      (∑ v : Fin n,
        if s'.mem (ctx.auxBase + v.val) < t.val + 1 then 0
        else vertexPot ctx n mRef v s'.mem) ≤
      7 +
      (∑ v : Fin n,
        if s.mem (ctx.auxBase + v.val) < t.val then 0
        else vertexPot ctx n mRef v s.mem) := by
  rcases ctx with ⟨cn, cm, eb, ob, ab, fb, xb, sb, th⟩
  have hcn : cn = n := hs.cn
  subst cn
  set ctx : FTCtx := ⟨n, cm, eb, ob, ab, fb, xb, sb, th⟩
  have hctx_n : ctx.n = n := rfl
  let selLenCur := selLen0 + selIdxs0.length
  let s₁ : Memory.State := ⟨Function.update s.mem (ctx.auxBase + t.val) t.val, s.frontier⟩
  let st0 : FTGrowState := ⟨1, t.val, 0, selLenCur, ctx.n⟩
  obtain ⟨hpot₁, htrSet_s1, hgrow0⟩ := ftRunTree_init hs hwf ht_tr_n hfh_inv hfh_empty hphase
  have hbw := ftRunTree_grow_bw hs htrSet_s1 hgrow0
  dsimp only at hbw
  generalize h_res : (Memory.spec 0).clientResult s₁
    (boundedWhile (fun (_ : FTGrowEnv) (st : FTGrowState) => st.go = 1)
      ftGrowStep ⟨ctx, t.val⟩ ctx.n st0) = res at hbw
  generalize h_s2 : (Memory.spec 0).clientState s₁
    (boundedWhile (fun (_ : FTGrowEnv) (st : FTGrowState) => st.go = 1)
      ftGrowStep ⟨ctx, t.val⟩ ctx.n st0) = s₂ at hbw
  rcases hbw with ⟨hsafe_bw, hv_bw, hstop_bw, ⟨selTree_bw, scanned_bw, hgrow₂⟩, hc_bw⟩
  let argsR : ResetArgs := ⟨ctx.n, ctx.fhBase, ctx.auxBase + 4 * ctx.n, res.touchedLen⟩
  have hfh_rst := resetProg_spec argsR hgrow₂.hwf hs.hn hs.hK
    (hs.fitAux.of_le (by dsimp only [argsR]; have := hgrow₂.htl_le; have := t.isLt; omega))
    hgrow₂.hinv
    (by dsimp only [argsR]; rw [hgrow₂.hfr]; have := hs.auxFr; have := hgrow₂.htl_le; omega)
    hgrow₂.htouched_lt
    (fun _ _ => .inr (by dsimp only [argsR]; have := hs.fhLtAux; omega)) hgrow₂.htouched_cov
  dsimp only [argsR] at hfh_rst
  set s₃ := (Memory.spec 0).clientState s₂ (resetProg argsR)
  have h_s3 : (Memory.spec 0).clientState s₂ (resetProg argsR) = s₃ := rfl
  rcases hfh_rst with ⟨hsafe_rst, hv_rst, hfr₃, hwf₃, hmod_rst, hinv₃, hemp₃, hpot₃, hc_rst⟩
  have hft_fin := ftFinishTree_spec (ctx := ctx) (t := t.val) (nComp := nComp)
    (selLen := res.selLen) (jn := res.jn) hs.fit16 hwf₃
    (hs.fitAux.of_le (by omega)) (hs.hn.of_le (by have := hphase.hncomp_le; omega)) t.isLt
    (by rw [hfr₃, hgrow₂.hfr]; have := hs.auxFr; omega)
  dsimp only at hft_fin
  generalize h_res_fin : (Memory.spec 0).clientResult s₃
    (ftFinishTree ⟨ctx, t.val, nComp, res.selLen, res.jn⟩) = res_fin at hft_fin
  generalize h_s4 : (Memory.spec 0).clientState s₃
    (ftFinishTree ⟨ctx, t.val, nComp, res.selLen, res.jn⟩) = s₄ at hft_fin
  rcases hft_fin with ⟨hsafe_fin, hv_fin, hfr₄, hwf₄, hmod_fin, hres_fin_eq, hsup_fin_eq, hc_fin⟩
  have hsafe_all : ftRunTreeSafe w ⟨ctx, t.val, nComp, selLenCur⟩ s :=
    ⟨hs.fit16, hs.fitAux, hs.hn, t.isLt, hs.auxFr, hsafe_bw,
      by rw [h_res, h_s2]; exact hsafe_rst, by rw [h_res, h_s2, h_s3]; exact hsafe_fin⟩
  have hft : FramedTriple w s (ftRunTree ⟨ctx, t.val, nComp, selLenCur⟩)
      (memoryCost (boundedWhile (fun (_ : FTGrowEnv) (st : FTGrowState) => st.go = 1)
        ftGrowStep ⟨ctx, t.val⟩ ctx.n st0) s₁ + (2 * res.touchedLen + 4 + 2) + 1) Set.univ
      fun r t => r = res_fin ∧ t = s₄ := by
    unfold ftRunTree
    dsimp only
    exact .write_bind_of_mem (by have := hs.auxFr; have := t.isLt; omega) (hs.hn.of_le t.isLt.le)
      trivial (FramedTriple.call_eq (FramedTriple.univ_of_realization hv_bw le_rfl h_res h_s2)
        subset_rfl (FramedTriple.call_eq (FramedTriple.univ_of_realization hv_rst hc_rst rfl h_s3)
          subset_rfl (FramedTriple.univ_of_realization hv_fin hc_fin h_res_fin h_s4)))
  obtain ⟨hv_all, hc_prog, -, hres_all, hst_all⟩ := framedTriple_iff_realization.mp hft
  obtain ⟨hmod_s4, hinv₄, hemp₄, hpot₄', hb⟩ := ftRunTree_mem_bridge hs hgrow₂ hwf₃ hmod_rst hinv₃
    hemp₃ hpot₃ hfr₄ hmod_fin hres_fin_eq hsup_fin_eq
  have hsel_buf_s4 := ftRunTree_sel_buf_s4 hs hphase hgrow₂ hmod_rst hmod_fin
  have hphase_next := ftRunTree_phase_next hphase hgrow₂ hstop_bw hb hsel_buf_s4
  have hcost_all := ftRunTree_cost_le hs hfh_pot hphase hpot₁ htrSet_s1 hgrow₂ hstop_bw hb hmod_s4
    (by simpa only [s₁, st0, h_res, h_s2] using hc_bw)
    (by dsimp only [selLenCur, s₁, st0] at hc_prog; omega)
  exact ⟨hsafe_all, hv_all, hst_all ▸ hfr₄.trans (hfr₃.trans hgrow₂.hfr), hst_all ▸ hwf₄,
    fun a hfp h1 h2 h3 h4 => hst_all ▸ hmod_s4 a hfp h1 h2 h3 h4,
    hst_all ▸ hinv₄, hst_all ▸ hemp₄, hst_all ▸ hpot₄',
    ⟨selIdxs0 ++ selTree_bw, by rw [hst_all, hres_all]; exact hphase_next⟩,
    hst_all ▸ hcost_all⟩

end Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase
