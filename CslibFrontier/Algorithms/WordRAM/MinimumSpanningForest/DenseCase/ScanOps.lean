/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.Layout
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Bounded-Heap DJP CSR Scan Operations (`ftScanVertex`)

Implements and verifies the CSR adjacency scan and Fibonacci-heap relaxation subroutine
`ftScanVertex` used by `DenseCase/Scan` for a single bounded-heap contraction phase of
`[FredmanTarjan1987]` (§3) / `[PettieRamachandran2002]` (§3.4 `DenseCase`) toward `#8624`.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.FTScanArgs`, `ftScanVertex`,
  `ftScanVertexSafe`: word-encoded CSR adjacency scan and Fibonacci-heap relaxation routine.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.ScanStepCov`: inductive CSR
  adjacency coverage invariant across slots `[pStart, pStart + k)`.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.realizes_ftScanVertex`: exact
  zero-work realization of `ftScanVertex`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.ftScanVertex_spec`: correctness,
  framing, `FTCutInv` advancement, and amortized potential bound for scanning `x`'s CSR edges.
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.PriorityQueue Cslib.DataStructure.PriorityQueue.FibonacciHeap
open Cslib.DataStructure.PriorityQueue.FibonacciHeap.Native
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.WordRAM.MinimumSpanningForest
open Cslib.Query.MinimumSpanningForest

/-! ## Private Inner Sub-Programs and Word-Encoded Arguments -/

/-- Argument tuple `(ctx, y, eIdx, ew, touchedLen)` for `ftRelaxUpdate`. -/
abbrev FTRelaxUpdateArgs := FTCtx × ℕ × ℕ × ℕ × ℕ

private abbrev FTRelaxEnv := FTCtx × ℕ × ℕ

/-- Input bundle for `ftScanVertex`. -/
structure FTScanArgs where
  /-- Phase context. -/
  ctx : FTCtx
  /-- Root vertex id `t` of the active DJP tree. -/
  treeId : ℕ
  /-- Current vertex `x` whose CSR adjacency list is scanned. -/
  x : ℕ
  /-- Number of touched vertices currently recorded on the reset stack. -/
  touchedLen : ℕ

/-- Faithful twelve-word encoding of `FTScanArgs`. -/
word_enc_structure encFTScanArgs : FTScanArgs where
  ctx : encFTCtx,
  treeId : wordWords,
  x : wordWords,
  touchedLen : wordWords

instance : WordEncoding FTScanArgs := ⟨12, encFTScanArgs⟩

/-- Relax neighbor vertex `y` with incident edge `(eIdx, ew)` in the bounded Fibonacci heap,
inserting `y` onto the touched stack when absent or decreasing its key when strictly lighter. -/
def ftRelaxUpdate : FTRelaxUpdateArgs → Memory.Prog ℕ
  | (ctx, y, eIdx, ew, touchedLen) => do
    let cur ← getKeyProg ctx.n ctx.fhBase y
    match cur with
    | none =>
      Memory.write (ctx.auxBase + ctx.n + y) eIdx
      Memory.write (ctx.auxBase + 4 * ctx.n + touchedLen) y
      insertProg ctx.n ctx.fhBase y ew
      pure (touchedLen + 1)
    | some oldW =>
      if ew < oldW then
        Memory.write (ctx.auxBase + ctx.n + y) eIdx
        decreaseKeyProg ctx.n ctx.fhBase y ew
        pure touchedLen
      else
        pure touchedLen

/-- Word-RAM safety precondition for `ftRelaxUpdate`. -/
def ftRelaxUpdateSafe (w : ℕ) : FTRelaxUpdateArgs → Memory.State → Prop
  | (ctx, y, eIdx, ew, touchedLen), s =>
    Fits w 16 ∧ Fits w (ctx.fhBase + (9 * ctx.n + 5)) ∧ Fits w ctx.m ∧
      Fits w (ctx.auxBase + 5 * ctx.n) ∧ Fits w ew ∧
      y < ctx.n ∧ eIdx < ctx.m ∧ touchedLen < ctx.n ∧
      ctx.auxBase + 5 * ctx.n ≤ s.frontier ∧
      (ctx.auxBase + 5 * ctx.n ≤ ctx.fhBase ∨
        ctx.fhBase + 9 * ctx.n + 5 ≤ ctx.auxBase) ∧
      (let cur := (Memory.spec 0).clientResult s (getKeyProg ctx.n ctx.fhBase y)
       let s₁ := (Memory.spec 0).clientState s (getKeyProg ctx.n ctx.fhBase y)
       ∀ oldW, cur = some oldW → ew < oldW →
         decreaseValid w ![ctx.n, ctx.fhBase, y, ew]
           ⟨Function.update s₁.mem (ctx.auxBase + ctx.n + y) eIdx, s₁.frontier⟩)

private theorem ftRelaxUpdate_realize_goals {w y eIdx ew touchedLen : ℕ} {ctx : FTCtx}
    {s : Memory.State} (h : ftRelaxUpdateSafe w (ctx, y, eIdx, ew, touchedLen) s) :
    let s₁ := (Memory.spec 0).clientState s (getKeyProg ctx.n ctx.fhBase y)
    let cur := (Memory.spec 0).clientResult s (getKeyProg ctx.n ctx.fhBase y)
    Fits w 16 ∧ Fits w (ctx.fhBase + (9 * ctx.n + 5)) ∧ Fits w ctx.m ∧
      Fits w (ctx.auxBase + 5 * ctx.n) ∧ Fits w ew ∧ Fits w (touchedLen + 1) ∧
      Fits w (ctx.auxBase + ctx.n + y) ∧ Fits w (ctx.auxBase + 4 * ctx.n + touchedLen) ∧
      y < ctx.n ∧ eIdx < ctx.m ∧ touchedLen < ctx.n ∧
      ctx.auxBase + 5 * ctx.n ≤ s₁.frontier ∧
      (∀ oldW, cur = some oldW → ew < oldW →
        decreaseValid w ![ctx.n, ctx.fhBase, y, ew]
          ⟨Function.update s₁.mem (ctx.auxBase + ctx.n + y) eIdx, s₁.frontier⟩) := by
  rcases h with ⟨h16, hfh, hm, haux, hew, hy, he, htl, hfr, _, hdec⟩
  have hfr_gk := Memory.frontier_le_clientState (w := 0) s (getKeyProg ctx.n ctx.fhBase y)
  exact ⟨h16, hfh, hm, haux, hew, by fits, by fits, by fits, hy, he, htl, hfr.trans hfr_gk, hdec⟩

private theorem realizes_ftRelaxUpdate : Realizes .exact
    ftRelaxUpdate WordEncoding.encode WordEncoding.encode ftRelaxUpdateSafe (fun _ _ => 0) := by
  unfold ftRelaxUpdate
  realize [realizes_getKeyProg, realizes_insertProg, realizes_decreaseKeyProg]
  all_goals
    rcases d with ⟨ctx, y, eIdx, ew, touchedLen⟩
    obtain ⟨h16, hfh, hm, haux, hew, htl1, hb, ht, hy, he, htl, hfr1, hdec⟩ :=
      ftRelaxUpdate_realize_goals h
    first
    | exact hy | exact hfh | exact htl1 | exact hb | exact ht
    | omega
    | (cases hcur : (Memory.spec 0).clientResult s (getKeyProg ctx.n ctx.fhBase y) with
       | none =>
         have h0 : optionWords (none : Option ℕ) 0 = 0 := rfl
         simp only [hcur, h0] at *
         contradiction
       | some oldW =>
         have h0 : optionWords (some oldW : Option ℕ) 0 = 1 := rfl
         have h1 : optionWords (some oldW : Option ℕ) 1 = oldW := by simp [optionWords]
         simp only [hcur, h0, h1] at *
         exact hdec oldW rfl (by assumption))

private def ftRelaxOne : FTRelaxEnv × ℕ × ℕ → Memory.Prog (ℕ × ℕ)
  | ((ctx, treeId, pStart), k, tl) => do
    let y ← Memory.read (ctx.adjBase + 2 * (pStart + k))
    let eIdx ← Memory.read (ctx.adjBase + 2 * (pStart + k) + 1)
    let trY ← Memory.read (ctx.auxBase + y)
    if trY = treeId then pure (k + 1, tl)
    else do
      let ew ← Memory.read (ctx.edgeBase + 4 * eIdx + 2)
      let tl' ← ftRelaxUpdate (ctx, y, eIdx, ew, tl)
      pure (k + 1, tl')

private def ftRelaxOneSafe (w : ℕ) : FTRelaxEnv × ℕ × ℕ → Memory.State → Prop
  | ((ctx, treeId, pStart), k, tl), s =>
    Fits w 16 ∧ Fits w (ctx.adjBase + 4 * ctx.m) ∧
      Fits w (ctx.edgeBase + 4 * ctx.m) ∧ Fits w (pStart + k + 1) ∧
      pStart + k < 2 * ctx.m ∧
      ctx.adjBase + 4 * ctx.m ≤ s.frontier ∧
      ctx.edgeBase + 4 * ctx.m ≤ s.frontier ∧
      ctx.auxBase + ctx.n ≤ s.frontier ∧
      (let y := s.mem (ctx.adjBase + 2 * (pStart + k))
       let eIdx := s.mem (ctx.adjBase + 2 * (pStart + k) + 1)
       y < ctx.n ∧ eIdx < ctx.m ∧
       (s.mem (ctx.auxBase + y) ≠ treeId →
         ftRelaxUpdateSafe w (ctx, y, eIdx, s.mem (ctx.edgeBase + 4 * eIdx + 2), tl) s))

private theorem realizes_ftRelaxOne : Realizes .exact
    ftRelaxOne WordEncoding.encode WordEncoding.encode
    ftRelaxOneSafe (fun _ _ => 0) := by
  unfold ftRelaxOne
  realize [realizes_ftRelaxUpdate]
  all_goals
    rcases d with ⟨⟨ctx, treeId, pStart⟩, k, tl⟩
    dsimp only [ftRelaxOneSafe] at *
    rcases h with ⟨h16, hadj, hedge, hstep, h2m, hadj_fr, hedge_fr, haux_fr, hy, he, hupd⟩
    first
    | exact hupd (by assumption)
    | fits

/-- Scan the undirected CSR adjacency list of `d.x` and relax outgoing edges into the heap. -/
def ftScanVertex (d : FTScanArgs) : Memory.Prog ℕ := do
  let pStart ← Memory.read (d.ctx.offBase + d.x)
  let pEnd ← Memory.read (d.ctx.offBase + d.x + 1)
  let res ← iterate ftRelaxOne (d.ctx, d.treeId, pStart) (pEnd - pStart) (0, d.touchedLen)
  pure res.2

/-- Word-width safety predicate for `ftScanVertex`. -/
def ftScanVertexSafe (w : ℕ) (d : FTScanArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (d.ctx.offBase + d.ctx.n + 1) ∧ Fits w (2 * d.ctx.m + 1) ∧
    d.x < d.ctx.n ∧ d.ctx.offBase + d.ctx.n + 1 ≤ s.frontier ∧
    let pStart := s.mem (d.ctx.offBase + d.x)
    let pEnd := s.mem (d.ctx.offBase + d.x + 1)
    pStart ≤ pEnd ∧ pEnd ≤ 2 * d.ctx.m ∧
    iterationSafe ftRelaxOne ftRelaxOneSafe w (d.ctx, d.treeId, pStart)
      (pEnd - pStart) (0, d.touchedLen) s

/-- `ftScanVertex` is exact-realizable with zero auxiliary register work. -/
theorem realizes_ftScanVertex : Realizes .exact
    ftScanVertex WordEncoding.encode WordEncoding.encode ftScanVertexSafe (fun _ _ => 0) := by
  unfold ftScanVertex
  realize [realizes_ftRelaxOne]
  all_goals
    rcases h with ⟨h16, hoff, h2m, hx, hoff_fr, hp1, hp2, hiter⟩
    first
    | exact iterationSafe_imp hiter (fun _ => rfl) (fun _ _ hs => hs)
    | fits
    | omega

/-- Every call to `ftScanVertex` issues at least one memory read (`offBase[x]`). -/
theorem one_le_memoryCost_ftScanVertex (d : FTScanArgs) (s : Memory.State) :
    1 ≤ memoryCost (ftScanVertex d) s := by
  prog_cost [ftScanVertex]

/-! ## Framing and `FTCutInv` Update Lemmas -/

private theorem framedTriple_of_mod {w : ℕ} {α : Type} {s s' : Memory.State} {p : Memory.Prog α}
    {r : α} {S : Set ℕ} (hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p))
    (hr : (Memory.spec 0).clientResult s p = r) (hs : (Memory.spec 0).clientState s p = s')
    (hfr : s'.frontier = s.frontier) (hmod : ∀ a, a ∉ S → s'.mem a = s.mem a) :
    FramedTriple w s p (memoryCost p s) S fun r' t' => r' = r ∧ t' = s' := by
  have h := FramedTriple.of_realization (S := S) hv (hs.symm ▸ hfr) fun a ha =>
    by_contra fun hnot => ha (hs.symm ▸ hmod a hnot)
  rwa [hr, hs] at h

/-- Wraps a frontier-preserving Fibonacci-heap operation (`insertProg` or `decreaseKeyProg`) into a
`FramedTriple` on `Set.Ico fb (fb + (9 * n + 5))`. -/
private theorem framedTriple_of_heapOp {w n fb : ℕ} {s s' : Memory.State} {p : Memory.Prog Unit}
    (hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p))
    (hs : (Memory.spec 0).clientState s p = s') (hfr : s'.frontier = s.frontier)
    (hmod : ∀ a, a ∉ footprint n fb → s'.mem a = s.mem a) :
    FramedTriple w s p (memoryCost p s) (Set.Ico fb (fb + (9 * n + 5)))
      fun r t => r = () ∧ t = s' :=
  framedTriple_of_mod hv rfl hs hfr fun a ha =>
    hmod a (by simp only [footprint, Finset.mem_Ico]; exact ha)

/-- Realizes a `FramedTriple` whose writes stay inside
`footprint n fb ∪ {xb + n + y, xb + 4 * n + tl}` and unpacks off-footprint, other-`bestEdge`,
and prior-`touched` preservation. -/
theorem ftRelax_frame_unpack {w n fb xb y touchedLen c r' : ℕ}
    {s s_end : Memory.State} {prog : Memory.Prog ℕ}
    (hy : y < n) (htl : touchedLen < n)
    (hdisj : xb + 5 * n ≤ fb ∨ fb + 9 * n + 5 ≤ xb)
    (hfr : s_end.frontier = s.frontier)
    (hft : FramedTriple w s prog c
      (Set.Ico fb (fb + (9 * n + 5)) ∪ {xb + n + y, xb + 4 * n + touchedLen})
      fun r t => r = r' ∧ t = s_end) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ c ∧
    (Memory.spec 0).clientResult s prog = r' ∧
    (Memory.spec 0).clientState s prog = s_end ∧
    (∀ a, a ∉ footprint n fb → a ≠ xb + n + y → a ≠ xb + 4 * n + touchedLen →
      ((Memory.spec 0).clientState s prog).mem a = s.mem a) ∧
    (∀ z : Fin n, z.val ≠ y →
      ((Memory.spec 0).clientState s prog).mem (xb + n + z.val) = s.mem (xb + n + z.val)) ∧
    (∀ i < touchedLen,
      ((Memory.spec 0).clientState s prog).mem (xb + 4 * n + i) = s.mem (xb + 4 * n + i)) := by
  obtain ⟨hv, hcost, -, hmod, hres, hst⟩ := FramedTriple.realization_of_frontier_eq
    (Q := fun r t => r = r' ∧ t = s_end)
    (hft.mono le_rfl fun _ _ ⟨hr, ht⟩ => ⟨ht ▸ hfr, hr, ht⟩)
  have haux_not_fp : ∀ a, xb ≤ a → a < xb + 5 * n → a ∉ footprint n fb := fun a h1 h2 => by
    simp only [footprint, Finset.mem_Ico]
    rcases hdisj with hd | hd <;> omega
  have hm' : ∀ a, a ∉ footprint n fb → a ≠ xb + n + y → a ≠ xb + 4 * n + touchedLen →
      ((Memory.spec 0).clientState s prog).mem a = s.mem a :=
    fun a hfp h1 h2 => by_contra fun hne => by
    have ha := hmod a hne
    simp only [Set.mem_union, Set.mem_Ico, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    simp only [footprint, Finset.mem_Ico] at hfp
    rcases ha with h | h | h <;> contradiction
  exact ⟨hv, hcost, hres, hst, hm',
    fun z hz => hm' _ (haux_not_fp _ (by omega) (by have := z.isLt; omega)) (by omega) (by omega),
    fun i hi => hm' _ (haux_not_fp _ (by omega) (by omega)) (by omega) (by omega)⟩

/-- Shared postcondition of `ftRelaxUpdate` across its insert, decrease-key, and no-op branches. -/
abbrev FTRelaxUpdatePost (w n K : ℕ) (hn : Fits w n) (hK : Fits w K)
    (ctx : FTCtx) (y eIdx ew touchedLen : ℕ) (hy : y < n) (s : Memory.State) : Prop :=
  let prog := ftRelaxUpdate (ctx, y, eIdx, ew, touchedLen)
  let res := (Memory.spec 0).clientResult s prog
  let s' := (Memory.spec 0).clientState s prog
  ftRelaxUpdateSafe w (ctx, y, eIdx, ew, touchedLen) s ∧
  (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
  s'.frontier = s.frontier ∧
  Memory.WellFormed w s' ∧
  (framed hn hK ctx.fhBase).inv s' ∧
  (∀ a, a ∉ footprint n ctx.fhBase →
    a ≠ ctx.auxBase + n + y → a ≠ ctx.auxBase + 4 * n + touchedLen →
    s'.mem a = s.mem a) ∧
  (∀ z : Fin n, z.val ≠ y →
    s'.mem (ctx.auxBase + n + z.val) = s.mem (ctx.auxBase + n + z.val)) ∧
  (∀ i < touchedLen, s'.mem (ctx.auxBase + 4 * n + i) =
    s.mem (ctx.auxBase + 4 * n + i)) ∧
  (((framed hn hK ctx.fhBase).abs s ⟨y, hy⟩ = none ∧
    res = touchedLen + 1 ∧
    s'.mem (ctx.auxBase + n + y) = eIdx ∧
    s'.mem (ctx.auxBase + 4 * n + touchedLen) = y ∧
    (framed hn hK ctx.fhBase).abs s' =
      Function.update ((framed hn hK ctx.fhBase).abs s) ⟨y, hy⟩ (some ew) ∧
    memoryCost prog s + potential n ((layout n ctx.fhBase).abs s') ≤
      47 + potential n ((layout n ctx.fhBase).abs s)) ∨
   (∃ oldW, (framed hn hK ctx.fhBase).abs s ⟨y, hy⟩ = some oldW ∧
    res = touchedLen ∧
    (ew < oldW →
      s'.mem (ctx.auxBase + n + y) = eIdx ∧
      (framed hn hK ctx.fhBase).abs s' =
        Function.update ((framed hn hK ctx.fhBase).abs s) ⟨y, hy⟩ (some ew) ∧
      memoryCost prog s + potential n ((layout n ctx.fhBase).abs s') ≤
        107 + potential n ((layout n ctx.fhBase).abs s)) ∧
    (¬(ew < oldW) →
      s' = s ∧
      memoryCost prog s + potential n ((layout n ctx.fhBase).abs s') ≤
        2 + potential n ((layout n ctx.fhBase).abs s))))

/-- Insert branch of `ftRelaxUpdate`: when `y` is absent from the heap, writes `bestEdge[y]`,
pushes `y` onto `touched`, and inserts `(y, ew)` in amortized cost `≤ 47`. -/
theorem ftRelaxUpdate_insert_spec {w n m K eb ob ab fb xb sb th y eIdx ew touchedLen : ℕ}
    {s : Memory.State} {hn : Fits w n} {hK : Fits w K}
    (hwf : Memory.WellFormed w s) (hm : Fits w m)
    (hinv : (framed hn hK fb).inv s)
    (hy : y < n) (heIdx : eIdx < m) (hew : ew ≤ K)
    (htl : touchedLen < n) (haux_fr : xb + 5 * n ≤ s.frontier)
    (hdisj : xb + 5 * n ≤ fb ∨ fb + 9 * n + 5 ≤ xb)
    (hsafe : ftRelaxUpdateSafe w (⟨n, m, eb, ob, ab, fb, xb, sb, th⟩, y, eIdx, ew, touchedLen) s)
    (hft_gk : FramedTriple w s (getKeyProg n fb y) (memoryCost (getKeyProg n fb y) s) ∅
      fun r t => r = none ∧ t = s)
    (hc_gk : memoryCost (getKeyProg n fb y) s ≤ 2)
    (habs_y : (framed hn hK fb).abs s ⟨y, hy⟩ = none) :
    FTRelaxUpdatePost w n K hn hK ⟨n, m, eb, ob, ab, fb, xb, sb, th⟩ y eIdx ew touchedLen hy s := by
  have haux_not_fp : ∀ a, xb ≤ a → a < xb + 5 * n → a ∉ footprint n fb := fun a h1 h2 => by
    simp only [footprint, Finset.mem_Ico]
    rcases hdisj with hd | hd <;> omega
  have hnot_fp_best : xb + n + y ∉ footprint n fb := haux_not_fp _ (by omega) (by omega)
  have hnot_fp_tch : xb + 4 * n + touchedLen ∉ footprint n fb := haux_not_fp _ (by omega) (by omega)
  let s₂ : Memory.State := ⟨Function.update s.mem (xb + n + y) eIdx, s.frontier⟩
  have hwf₂ : Memory.WellFormed w s₂ := wellFormed_update hwf (by fits)
  obtain ⟨hinv₂, habs₂, hpot₂⟩ := framed_preserved_update (v := eIdx) hinv hwf hnot_fp_best
  let s₃ : Memory.State := ⟨Function.update s₂.mem (xb + 4 * n + touchedLen) y, s₂.frontier⟩
  obtain ⟨hinv₃, habs₃, hpot₃⟩ := framed_preserved_update (v := y) hinv₂ hwf₂ hnot_fp_tch
  have hins := insertProg_spec (wellFormed_update hwf₂ (by fits)) hn hK hinv₃ hy hew
    (by
      rw [habs₃, habs₂]
      exact habs_y)
  dsimp only at hins
  generalize h_s4 : (Memory.spec 0).clientState s₃ (insertProg n fb y ew) = s₄ at hins
  rcases hins with ⟨hv_ins, hinv₄, hfr₄, hwf₄, hmod₄, habs₄, hc_ins⟩
  have hft_ins := framedTriple_of_heapOp hv_ins h_s4 hfr₄ hmod₄
  obtain ⟨hv_all, hcost_all, hres_all, hst_all, hm', hb_o, ht_o⟩ :=
    ftRelax_frame_unpack (w := w) (fb := fb) (xb := xb) (s := s)
      (prog := ftRelaxUpdate (⟨n, m, eb, ob, ab, fb, xb, sb, th⟩, y, eIdx, ew, touchedLen))
      (c := memoryCost (getKeyProg n fb y) s + (memoryCost (insertProg n fb y ew) s₃ + 2))
      hy htl hdisj hfr₄ (by
        dsimp only [ftRelaxUpdate]
        framed_triple)
  refine ⟨hsafe, hv_all, hst_all ▸ hfr₄, hst_all ▸ hwf₄, hst_all ▸ hinv₄, hm', hb_o, ht_o,
    Or.inl ⟨habs_y, hres_all, ?_, ?_, ?_, ?_⟩⟩
  · rw [hst_all, hmod₄ _ hnot_fp_best]
    dsimp only [s₃, s₂]
    rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [hst_all, hmod₄ _ hnot_fp_tch]
    exact Function.update_self ..
  · rw [hst_all, habs₄, habs₃, habs₂]
  · rw [hst_all]
    dsimp only [s₃, s₂] at hpot₃ hpot₂ hc_ins hcost_all ⊢
    omega

/-- Decrease-key / no-op branch of `ftRelaxUpdate`: when `y` is already in the heap with key
`oldW`, lowers its key and updates `bestEdge[y]` when `ew < oldW` (amortized cost `≤ 107`) or
leaves memory untouched otherwise (cost `≤ 2`). -/
theorem ftRelaxUpdate_decrease_spec {w n m K eb ob ab fb xb sb th y eIdx ew touchedLen oldW : ℕ}
    {s : Memory.State} {hn : Fits w n} {hK : Fits w K}
    (hwf : Memory.WellFormed w s) (hm : Fits w m)
    (hinv : (framed hn hK fb).inv s)
    (hy : y < n) (heIdx : eIdx < m) (hew : ew ≤ K)
    (htl : touchedLen < n) (haux_fr : xb + 5 * n ≤ s.frontier)
    (hdisj : xb + 5 * n ≤ fb ∨ fb + 9 * n + 5 ≤ xb)
    (hsafe : ftRelaxUpdateSafe w (⟨n, m, eb, ob, ab, fb, xb, sb, th⟩, y, eIdx, ew, touchedLen) s)
    (hft_gk : FramedTriple w s (getKeyProg n fb y) (memoryCost (getKeyProg n fb y) s) ∅
      fun r t => r = some oldW ∧ t = s)
    (hc_gk : memoryCost (getKeyProg n fb y) s ≤ 2)
    (habs_y : (framed hn hK fb).abs s ⟨y, hy⟩ = some oldW) :
    FTRelaxUpdatePost w n K hn hK ⟨n, m, eb, ob, ab, fb, xb, sb, th⟩ y eIdx ew touchedLen hy s := by
  by_cases hlt : ew < oldW
  · have hnot_fp_best : xb + n + y ∉ footprint n fb := by
      simp only [footprint, Finset.mem_Ico]
      rcases hdisj with hd | hd <;> omega
    let s₂ : Memory.State := ⟨Function.update s.mem (xb + n + y) eIdx, s.frontier⟩
    have hwf₂ : Memory.WellFormed w s₂ := wellFormed_update hwf (by fits)
    obtain ⟨hinv₂, habs₂, hpot₂⟩ := framed_preserved_update (v := eIdx) hinv hwf hnot_fp_best
    have hdec := decreaseKeyProg_spec hwf₂ hn hK hinv₂ hy
      (by
        rw [habs₂]
        exact habs_y)
      (by omega) hew
    dsimp only at hdec
    generalize h_s3 : (Memory.spec 0).clientState s₂ (decreaseKeyProg n fb y ew) = s₃ at hdec
    rcases hdec with ⟨hv_dec, hinv₃, hfr₃, hwf₃, hmod₃, habs₃, hc_dec⟩
    have hft_dec := framedTriple_of_heapOp hv_dec h_s3 hfr₃ hmod₃
    obtain ⟨hv_all, hcost_all, hres_all, hst_all, hm', hb_o, ht_o⟩ :=
      ftRelax_frame_unpack (w := w) (fb := fb) (xb := xb) (s := s)
        (prog := ftRelaxUpdate (⟨n, m, eb, ob, ab, fb, xb, sb, th⟩, y, eIdx, ew, touchedLen))
        (c := memoryCost (getKeyProg n fb y) s + (memoryCost (decreaseKeyProg n fb y ew) s₂ + 1))
        hy htl hdisj hfr₃ (by
          dsimp only [ftRelaxUpdate]
          framed_triple [hlt])
    refine ⟨hsafe, hv_all, hst_all ▸ hfr₃, hst_all ▸ hwf₃, hst_all ▸ hinv₃, hm', hb_o, ht_o,
      Or.inr ⟨oldW, habs_y, hres_all, fun _ => ⟨?_, ?_, ?_⟩, fun hno => absurd hlt hno⟩⟩
    · rw [hst_all, hmod₃ _ hnot_fp_best]
      exact Function.update_self ..
    · rw [hst_all, habs₃, habs₂]
    · rw [hst_all]
      dsimp only [s₂] at hpot₂ hc_dec hcost_all ⊢
      omega
  · obtain ⟨hv_all, hcost_all, -, -, hres_all, hst_all⟩ :=
      FramedTriple.realization_of_frontier_eq (w := w) (s := s) (S := ∅)
        (c := memoryCost (getKeyProg n fb y) s) (Q := fun r t => r = touchedLen ∧ t = s)
        (p := ftRelaxUpdate (⟨n, m, eb, ob, ab, fb, xb, sb, th⟩, y, eIdx, ew, touchedLen))
        (by
          dsimp only [ftRelaxUpdate]
          framed_triple [hlt])
    refine ⟨hsafe, hv_all, hst_all.symm ▸ rfl, hst_all.symm ▸ hwf, hst_all.symm ▸ hinv,
      fun _ _ _ _ => by rw [hst_all], fun _ _ => by rw [hst_all], fun _ _ => by rw [hst_all],
      Or.inr ⟨oldW, habs_y, hres_all, fun h => absurd h hlt,
        fun _ => ⟨hst_all, by rw [hst_all]; omega⟩⟩⟩

/-- Combined specification for `ftRelaxUpdate`, dispatching to `ftRelaxUpdate_insert_spec` or
`ftRelaxUpdate_decrease_spec` according to the current heap membership of `y`. -/
theorem ftRelaxUpdate_spec {w n m K : ℕ} {ctx : FTCtx} {y eIdx ew touchedLen : ℕ}
    {s : Memory.State} (hcn : ctx.n = n) (hcm : ctx.m = m)
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hn : Fits w n) (hK : Fits w K) (hm : Fits w m)
    (hfit_fh : Fits w (ctx.fhBase + (9 * n + 5)))
    (hfit_aux : Fits w (ctx.auxBase + 5 * n))
    (hinv : (framed hn hK ctx.fhBase).inv s)
    (hy : y < n) (heIdx : eIdx < m) (hew : ew ≤ K)
    (htl : touchedLen < n) (haux_fr : ctx.auxBase + 5 * n ≤ s.frontier)
    (hdisj : ctx.auxBase + 5 * n ≤ ctx.fhBase ∨ ctx.fhBase + 9 * n + 5 ≤ ctx.auxBase) :
    FTRelaxUpdatePost w n K hn hK ctx y eIdx ew touchedLen hy s := by
  rcases ctx with ⟨cn, cm, eb, ob, ab, fb, xb, sb, th⟩
  dsimp only at *
  subst cn cm
  have hgk := getKeyProg_spec hwf hn hK hinv hy
  dsimp only at hgk
  generalize h_cur : (Memory.spec 0).clientResult s (getKeyProg n fb y) = cur at hgk
  rcases hgk with ⟨hv_gk, _, hs1_eq, hcur_eq, hc_gk⟩
  have hft_gk := FramedTriple.of_readOnly hv_gk hs1_eq h_cur le_rfl
  have hnot_fp_best : xb + n + y ∉ footprint n fb := by
    simp only [footprint, Finset.mem_Ico]
    rcases hdisj with hd | hd <;> omega
  let s₂ : Memory.State := ⟨Function.update s.mem (xb + n + y) eIdx, s.frontier⟩
  obtain ⟨hinv₂, habs₂, _⟩ := framed_preserved_update (v := eIdx) hinv hwf hnot_fp_best
  have hsafe :
      ftRelaxUpdateSafe w (⟨n, m, eb, ob, ab, fb, xb, sb, th⟩, y, eIdx, ew, touchedLen) s := by
    refine ⟨h16, hfit_fh, hm, hfit_aux, by fits, hy, heIdx, htl, haux_fr, hdisj, ?_⟩
    dsimp only
    rw [h_cur, hs1_eq]
    intro oldW hsome hlt
    exact ⟨hfit_fh, hinv₂.1, ⟨y, hy⟩, K, oldW, rfl, hK, hinv₂.2,
      by
        change (framed hn hK fb).abs s₂ ⟨y, hy⟩ = some oldW
        rw [habs₂, ← hcur_eq, hsome],
      by
        dsimp
        omega,
      hew⟩
  cases hcur_cases : cur with
  | none =>
    rw [hcur_cases] at hft_gk
    exact ftRelaxUpdate_insert_spec hwf hm hinv hy heIdx hew htl haux_fr hdisj hsafe hft_gk hc_gk
      (hcur_eq.symm.trans hcur_cases)
  | some oldW =>
    rw [hcur_cases] at hft_gk
    exact ftRelaxUpdate_decrease_spec hwf hm hinv hy heIdx hew htl haux_fr hdisj hsafe hft_gk hc_gk
      (hcur_eq.symm.trans hcur_cases)

/-- Shared cut-edge and scanned-coverage preservation under a key-lowering heap update at `y`. -/
theorem FTCutInv.cut_and_cov_of_update {w n K tl : ℕ} {hn : Fits w n} {hK : Fits w K}
    {ctx : FTCtx} {es : List (IndexedEdge n)} {t u y : Fin n} {eIdx : Fin es.length}
    {scanned : Finset (Fin n)} {s s' : Memory.State}
    (hcut : FTCutInv hn hK ctx es t scanned tl s)
    (htr_eq : ∀ z : Fin n, s'.mem (ctx.auxBase + z.val) = s.mem (ctx.auxBase + z.val))
    (hbest_y : s'.mem (ctx.auxBase + n + y.val) = eIdx.val)
    (hbest_other : ∀ z : Fin n, z ≠ y →
      s'.mem (ctx.auxBase + n + z.val) = s.mem (ctx.auxBase + n + z.val))
    (habs' : (framed hn hK ctx.fhBase).abs s' =
      Function.update ((framed hn hK ctx.fhBase).abs s) y (some es[eIdx.val].weight))
    (hy_not_tr : y ∉ trSet ctx.auxBase n t s.mem) (hu_tr : u ∈ trSet ctx.auxBase n t s.mem)
    (hrel : (es[eIdx.val].u = u ∧ es[eIdx.val].v = y) ∨
      (es[eIdx.val].v = u ∧ es[eIdx.val].u = y))
    (hle_old : ∀ old, (framed hn hK ctx.fhBase).abs s y = some old → es[eIdx.val].weight ≤ old) :
    (∀ v : Fin n, ∀ kv, (framed hn hK ctx.fhBase).abs s' v = some kv →
      s'.mem (ctx.auxBase + v.val) ≠ t.val ∧
      ∃ e0 : Fin es.length, s'.mem (ctx.auxBase + n + v.val) = e0.val ∧
        es[e0.val].weight = kv ∧
        ((es[e0.val].u ∈ trSet ctx.auxBase n t s'.mem ∧ es[e0.val].v = v) ∨
         (es[e0.val].v ∈ trSet ctx.auxBase n t s'.mem ∧ es[e0.val].u = v))) ∧
    (∀ u' ∈ scanned, ∀ e ∈ es,
      ((e.u = u' ∧ e.v ∉ trSet ctx.auxBase n t s'.mem) →
        ∃ kz, (framed hn hK ctx.fhBase).abs s' e.v = some kz ∧ kz ≤ e.weight) ∧
      ((e.v = u' ∧ e.u ∉ trSet ctx.auxBase n t s'.mem) →
        ∃ kz, (framed hn hK ctx.fhBase).abs s' e.u = some kz ∧ kz ≤ e.weight)) := by
  have htr_set_eq : trSet ctx.auxBase n t s'.mem = trSet ctx.auxBase n t s.mem := trSet_congr htr_eq
  refine ⟨fun v kv hkv => ?_, fun u' hu' e he => ?_⟩
  · rw [habs'] at hkv
    by_cases hvy : v = y
    · subst hvy
      rw [Function.update_self] at hkv
      refine ⟨fun h => hy_not_tr (mem_trSet.mpr ((htr_eq v).symm.trans h)),
        ⟨eIdx, hbest_y, Option.some.inj hkv, ?_⟩⟩
      rw [htr_set_eq]
      exact hrel.imp (fun ⟨h1, h2⟩ => ⟨h1 ▸ hu_tr, h2⟩) (fun ⟨h1, h2⟩ => ⟨h1 ▸ hu_tr, h2⟩)
    · rw [Function.update_of_ne hvy] at hkv
      obtain ⟨hne, e0, he0_best, he0_wt, he0_end⟩ := hcut.hheap_cut v kv hkv
      exact ⟨htr_eq v ▸ hne, ⟨e0, (hbest_other v hvy).trans he0_best, he0_wt, htr_set_eq ▸ he0_end⟩⟩
  · rw [htr_set_eq]
    obtain ⟨hL, hR⟩ := hcut.hscanned_cov u' hu' e he
    have upd_cov : ∀ z : Fin n,
        (∃ kz, (framed hn hK ctx.fhBase).abs s z = some kz ∧ kz ≤ e.weight) →
        ∃ kz, (framed hn hK ctx.fhBase).abs s' z = some kz ∧ kz ≤ e.weight := by
      intro z ⟨kz, hkz, hle⟩
      by_cases hzy : z = y
      · subst hzy
        exact ⟨es[eIdx.val].weight, by rw [habs', Function.update_self],
          le_trans (hle_old kz hkz) hle⟩
      · exact ⟨kz, (congrFun habs' z).trans ((Function.update_of_ne hzy _ _).trans hkz), hle⟩
    exact ⟨fun h => upd_cov e.v (hL h), fun h => upd_cov e.u (hR h)⟩

/-- Preserves `FTCutInv` when decreasing the heap key of an already-present neighbor `y`. -/
theorem FTCutInv.of_decrease {w n K tl prev : ℕ} {hn : Fits w n} {hK : Fits w K}
    {ctx : FTCtx} {es : List (IndexedEdge n)} {t u y : Fin n} {eIdx : Fin es.length}
    {scanned : Finset (Fin n)} {s s' : Memory.State}
    (hcut : FTCutInv hn hK ctx es t scanned tl s)
    (hinv' : (framed hn hK ctx.fhBase).inv s')
    (htr_eq : ∀ z : Fin n, s'.mem (ctx.auxBase + z.val) = s.mem (ctx.auxBase + z.val))
    (hbest_y : s'.mem (ctx.auxBase + n + y.val) = eIdx.val)
    (hbest_other : ∀ z : Fin n, z ≠ y →
      s'.mem (ctx.auxBase + n + z.val) = s.mem (ctx.auxBase + n + z.val))
    (habs' : (framed hn hK ctx.fhBase).abs s' =
      Function.update ((framed hn hK ctx.fhBase).abs s) y (some es[eIdx.val].weight))
    (hy_not_tr : y ∉ trSet ctx.auxBase n t s.mem) (hu_tr : u ∈ trSet ctx.auxBase n t s.mem)
    (hrel : (es[eIdx.val].u = u ∧ es[eIdx.val].v = y) ∨
      (es[eIdx.val].v = u ∧ es[eIdx.val].u = y))
    (hprev : (framed hn hK ctx.fhBase).abs s y = some prev) (hlt : es[eIdx.val].weight < prev)
    (htch_eq : ∀ i < tl, s'.mem (ctx.auxBase + 4 * n + i) = s.mem (ctx.auxBase + 4 * n + i)) :
    FTCutInv hn hK ctx es t scanned tl s' := by
  have htr_set_eq : trSet ctx.auxBase n t s'.mem = trSet ctx.auxBase n t s.mem := trSet_congr htr_eq
  obtain ⟨hheap_cut', hscanned_cov'⟩ := hcut.cut_and_cov_of_update htr_eq hbest_y hbest_other habs'
    hy_not_tr hu_tr hrel fun _ hold => Option.some.inj (hprev.symm.trans hold) ▸ hlt.le
  refine ⟨hinv', hcut.htl_le, fun i hi => htch_eq i hi ▸ hcut.htouched_lt i hi,
    touchedList_congr htch_eq ▸ hcut.htouched_nd,
    fun i hi => htch_eq i hi ▸ hcut.htouched_ne_t i hi, fun i hi hv => ?_, fun v hv => ?_,
    hheap_cut', hscanned_cov'⟩
  · have hv0 : s.mem (ctx.auxBase + 4 * n + i) < n := htch_eq i hi ▸ hv
    by_cases hvy : (⟨_, hv⟩ : Fin n) = y
    · exact Or.inl (by rw [hvy, habs', Function.update_self]; rfl)
    · have hmem_v : (⟨_, hv⟩ : Fin n) = ⟨_, hv0⟩ := Fin.ext (htch_eq i hi)
      rw [hmem_v, habs', Function.update_of_ne (hmem_v ▸ hvy), htr_set_eq]
      exact hcut.htouched_in i hi hv0
  · by_cases hvy : v = y
    · subst hvy
      obtain ⟨i, hi, heq⟩ := hcut.htouched_cov v (by simp [hprev])
      exact ⟨i, hi, (htch_eq i hi).trans heq⟩
    · rw [habs', Function.update_of_ne hvy] at hv
      obtain ⟨i, hi, heq⟩ := hcut.htouched_cov v hv
      exact ⟨i, hi, (htch_eq i hi).trans heq⟩

/-- Preserves `FTCutInv` when inserting a newly reached neighbor `y` into the heap and pushing `y`
onto the `touched` reset stack. -/
theorem FTCutInv.of_insert {w n K tl : ℕ} {hn : Fits w n} {hK : Fits w K}
    {ctx : FTCtx} {es : List (IndexedEdge n)} {t u y : Fin n} {eIdx : Fin es.length}
    {scanned : Finset (Fin n)} {s s' : Memory.State}
    (hcut : FTCutInv hn hK ctx es t scanned tl s)
    (hinv' : (framed hn hK ctx.fhBase).inv s')
    (htr_eq : ∀ z : Fin n, s'.mem (ctx.auxBase + z.val) = s.mem (ctx.auxBase + z.val))
    (ht_tr : t ∈ trSet ctx.auxBase n t s.mem)
    (hbest_y : s'.mem (ctx.auxBase + n + y.val) = eIdx.val)
    (hbest_other : ∀ z : Fin n, z ≠ y →
      s'.mem (ctx.auxBase + n + z.val) = s.mem (ctx.auxBase + n + z.val))
    (habs' : (framed hn hK ctx.fhBase).abs s' =
      Function.update ((framed hn hK ctx.fhBase).abs s) y (some es[eIdx.val].weight))
    (hy_not_tr : y ∉ trSet ctx.auxBase n t s.mem) (hu_tr : u ∈ trSet ctx.auxBase n t s.mem)
    (hrel : (es[eIdx.val].u = u ∧ es[eIdx.val].v = y) ∨
      (es[eIdx.val].v = u ∧ es[eIdx.val].u = y))
    (hnone : (framed hn hK ctx.fhBase).abs s y = none)
    (hnew : s'.mem (ctx.auxBase + 4 * n + tl) = y.val)
    (htch_eq : ∀ i < tl, s'.mem (ctx.auxBase + 4 * n + i) = s.mem (ctx.auxBase + 4 * n + i)) :
    FTCutInv hn hK ctx es t scanned (tl + 1) s' := by
  have htr_set_eq : trSet ctx.auxBase n t s'.mem = trSet ctx.auxBase n t s.mem := trSet_congr htr_eq
  have hy_ne_t : y ≠ t := fun h => hy_not_tr (h ▸ ht_tr)
  have hy_fresh : ∀ i < tl, s.mem (ctx.auxBase + 4 * n + i) ≠ y.val := fun i hi heq => by
    have hv_lt : s.mem (ctx.auxBase + 4 * n + i) < n := heq ▸ y.isLt
    have hfe : (⟨s.mem (ctx.auxBase + 4 * n + i), hv_lt⟩ : Fin n) = y := Fin.ext heq
    rcases hcut.htouched_in i hi hv_lt with hsome | htr
    · rw [hfe, hnone] at hsome
      contradiction
    · exact hy_not_tr (hfe ▸ htr)
  have hlt' : ∀ i < tl + 1, s'.mem (ctx.auxBase + 4 * n + i) < n := fun i hi => by
    by_cases hil : i < tl
    · exact htch_eq i hil ▸ hcut.htouched_lt i hil
    · have : i = tl := by omega
      exact this ▸ hnew.symm ▸ y.isLt
  have hlist_eq : touchedList ctx.auxBase n (tl + 1) s'.mem =
      touchedList ctx.auxBase n tl s.mem ++ [y.val] := by
    simp only [touchedList_eq, List.range_succ, List.map_append, List.map_singleton, hnew]
    congr 1
    exact List.map_congr_left fun i hi => htch_eq i (List.mem_range.mp hi)
  have hnd : (touchedList ctx.auxBase n (tl + 1) s'.mem).Nodup := by
    rw [hlist_eq, List.nodup_append]
    refine ⟨hcut.htouched_nd, List.nodup_singleton _, fun a ha b hb heq2 => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    rw [touchedList_eq] at ha
    obtain ⟨i, hi, heq⟩ := List.mem_map.mp ha
    exact hy_fresh i (List.mem_range.mp hi) (heq.trans heq2)
  have htl_le' : tl + 1 ≤ n :=
    (touchedList_length_le_card hnd fun i hi => Finset.mem_range.mpr (hlt' i hi)).trans_eq
      (Finset.card_range n)
  obtain ⟨hheap_cut', hscanned_cov'⟩ := hcut.cut_and_cov_of_update htr_eq hbest_y hbest_other habs'
    hy_not_tr hu_tr hrel fun _ hold => nomatch hnone.symm.trans hold
  refine ⟨hinv', htl_le', hlt', hnd, fun i hi => ?_, fun i hi hv => ?_, fun v hv => ?_,
    hheap_cut', hscanned_cov'⟩
  · by_cases hil : i < tl
    · exact htch_eq i hil ▸ hcut.htouched_ne_t i hil
    · have : i = tl := by omega
      exact this ▸ hnew.symm ▸ Fin.val_ne_of_ne hy_ne_t
  · by_cases hil : i < tl
    · have hv0 : s.mem (ctx.auxBase + 4 * n + i) < n := htch_eq i hil ▸ hv
      by_cases hvy : (⟨_, hv⟩ : Fin n) = y
      · exact Or.inl (by rw [hvy, habs', Function.update_self]; rfl)
      · have hmem_v : (⟨_, hv⟩ : Fin n) = ⟨_, hv0⟩ := Fin.ext (htch_eq i hil)
        rw [hmem_v, habs', Function.update_of_ne (hmem_v ▸ hvy), htr_set_eq]
        exact hcut.htouched_in i hil hv0
    · have : i = tl := by omega
      subst this
      have hvy : (⟨_, hv⟩ : Fin n) = y := Fin.ext hnew
      exact Or.inl (by rw [hvy, habs', Function.update_self]; rfl)
  · by_cases hvy : v = y
    · exact hvy ▸ ⟨tl, Nat.lt_succ_self tl, hnew⟩
    · rw [habs', Function.update_of_ne hvy] at hv
      obtain ⟨i, hi, heq⟩ := hcut.htouched_cov v hv
      exact ⟨i, Nat.lt_succ_of_lt hi, (htch_eq i hi).trans heq⟩

/-! ## Inductive CSR Coverage and `ftScanVertex_spec` -/

/-- Inductive adjacency-scan coverage invariant through index `k` of `[pStart, pEnd)`. -/
def ScanStepCov {w n K : ℕ} (hn : Fits w n) (hK : Fits w K)
    (ctx : FTCtx) (es : List (IndexedEdge n)) (t : Fin n) (pStart k : ℕ)
    (s : Memory.State) : Prop :=
  ∀ j < k, ∀ (hv : s.mem (ctx.adjBase + 2 * (pStart + j)) < n)
    (he : s.mem (ctx.adjBase + 2 * (pStart + j) + 1) < es.length),
    (⟨_, hv⟩ : Fin n) ∉ trSet ctx.auxBase n t s.mem →
    ∃ kz, (framed hn hK ctx.fhBase).abs s ⟨_, hv⟩ = some kz ∧
      kz ≤ es[s.mem (ctx.adjBase + 2 * (pStart + j) + 1)].weight

/-- Advances `FTCutInv` from `scanned` to `insert x scanned` once `ScanStepCov` covers all CSR
slots `[pStart, pEnd)` of vertex `x`. -/
theorem FTCutInv.insert_scanned {w n K tl pStart pEnd : ℕ} {hn : Fits w n} {hK : Fits w K}
    {ctx : FTCtx} {es : List (IndexedEdge n)} {t x : Fin n} {scanned : Finset (Fin n)}
    {s : Memory.State} (hcut : FTCutInv hn hK ctx es t scanned tl s)
    (hcsr : HoldsUndirCSR ctx.offBase ctx.adjBase es s.mem)
    (hpStart : s.mem (ctx.offBase + x.val) = pStart)
    (hpEnd : s.mem (ctx.offBase + x.val + 1) = pEnd)
    (hcov : ScanStepCov hn hK ctx es t pStart (pEnd - pStart) s) :
    FTCutInv hn hK ctx es t (insert x scanned) tl s := by
  refine ⟨hcut.hinv, hcut.htl_le, hcut.htouched_lt, hcut.htouched_nd, hcut.htouched_ne_t,
    hcut.htouched_in, hcut.htouched_cov, hcut.hheap_cut, fun u' hu' e he => ?_⟩
  rcases Finset.mem_insert.mp hu' with rfl | hu_sc
  · have of_edge : ∀ z : Fin n,
        ((e.u = u' ∧ e.v = z) ∨ (e.v = u' ∧ e.u = z)) → z ∉ trSet ctx.auxBase n t s.mem →
        ∃ kz, (framed hn hK ctx.fhBase).abs s z = some kz ∧ kz ≤ e.weight := by
      intro z hrel hz_not
      obtain ⟨i, hi, hi_mem⟩ := List.mem_iff_getElem.mp he
      obtain ⟨p, hp₁, hp₂, hpz, hpi⟩ := hcsr.exists_slot u' z ⟨i, hi⟩ (hi_mem ▸ hrel)
      rw [hpStart] at hp₁
      rw [hpEnd] at hp₂
      obtain ⟨j, rfl⟩ : ∃ j, p = pStart + j := ⟨p - pStart, by omega⟩
      have hz_lt : s.mem (ctx.adjBase + 2 * (pStart + j)) < n := hpz.symm ▸ z.isLt
      have hi_lt : s.mem (ctx.adjBase + 2 * (pStart + j) + 1) < es.length := hpi.symm ▸ hi
      have hz_eq : (⟨s.mem (ctx.adjBase + 2 * (pStart + j)), hz_lt⟩ : Fin n) = z := Fin.ext hpz
      obtain ⟨kz, hkz, hle⟩ := hcov j (by omega) hz_lt hi_lt (hz_eq ▸ hz_not)
      have hi_fin : (⟨s.mem (ctx.adjBase + 2 * (pStart + j) + 1), hi_lt⟩ : Fin es.length) =
          ⟨i, hi⟩ := Fin.ext hpi
      have hw := congrArg (fun q : Fin es.length => es[q.val].weight) hi_fin
      rw [hw, hi_mem] at hle
      exact ⟨kz, hz_eq ▸ hkz, hle⟩
    exact ⟨fun ⟨h1, h2⟩ => of_edge e.v (.inl ⟨h1, rfl⟩) h2,
      fun ⟨h1, h2⟩ => of_edge e.u (.inr ⟨h1, rfl⟩) h2⟩
  · exact hcut.hscanned_cov u' hu_sc e he

private theorem ftScanVertex_relax_cov {w n K pStart pEnd k : ℕ} {hn : Fits w n} {hK : Fits w K}
    {ctx : FTCtx} {es : List (IndexedEdge n)} {t y : Fin n} {eIdx : Fin es.length}
    {s s' : Memory.State}
    (hk : k < pEnd - pStart) (hpEnd_le : pEnd ≤ 2 * es.length)
    (hy_val : s.mem (ctx.adjBase + 2 * (pStart + k)) = y.val)
    (heIdx_eq : eIdx.val = s.mem (ctx.adjBase + 2 * (pStart + k) + 1))
    (hk_cov : ScanStepCov hn hK ctx es t pStart k s)
    (htr_set_eq : trSet ctx.auxBase n t s'.mem = trSet ctx.auxBase n t s.mem)
    (hadj_ro : ∀ p < 2 * es.length,
      s'.mem (ctx.adjBase + 2 * p) = s.mem (ctx.adjBase + 2 * p) ∧
      s'.mem (ctx.adjBase + 2 * p + 1) = s.mem (ctx.adjBase + 2 * p + 1))
    (habs_y : ∃ kz, (framed hn hK ctx.fhBase).abs s' y = some kz ∧
      kz ≤ es[eIdx.val].weight ∧
      ∀ old, (framed hn hK ctx.fhBase).abs s y = some old → kz ≤ old)
    (habs_ne : ∀ z : Fin n, z ≠ y →
      (framed hn hK ctx.fhBase).abs s' z = (framed hn hK ctx.fhBase).abs s z) :
    ScanStepCov hn hK ctx es t pStart (k + 1) s' := by
  intro j hj hv' he' hnot
  obtain ⟨hj1, hj2⟩ := hadj_ro (pStart + j) (by omega)
  by_cases hjk : j < k
  · have hnot0 : (⟨s.mem (ctx.adjBase + 2 * (pStart + j)), hj1 ▸ hv'⟩ : Fin n) ∉
        trSet ctx.auxBase n t s.mem := fun hmem => hnot <| htr_set_eq.symm ▸ by
      simpa only [mem_trSet, hj1] using hmem
    obtain ⟨kz, hkz, hle⟩ := hk_cov j hjk (hj1 ▸ hv') (hj2 ▸ he') hnot0
    have hkz' : (framed hn hK ctx.fhBase).abs s
        ⟨s'.mem (ctx.adjBase + 2 * (pStart + j)), hv'⟩ = some kz := by
      simpa only [hj1] using hkz
    have hle' : kz ≤ es[s'.mem (ctx.adjBase + 2 * (pStart + j) + 1)].weight := by
      have hi_fin : (⟨s'.mem (ctx.adjBase + 2 * (pStart + j) + 1), he'⟩ : Fin es.length) =
          ⟨s.mem (ctx.adjBase + 2 * (pStart + j) + 1), hj2 ▸ he'⟩ := Fin.ext hj2
      have hw := congrArg (fun q : Fin es.length => es[q.val].weight) hi_fin
      dsimp only at hw
      omega
    by_cases hzy : (⟨_, hv'⟩ : Fin n) = y
    · obtain ⟨ky, hky, _, hky_le⟩ := habs_y
      rw [hzy] at hkz' ⊢
      exact ⟨ky, hky, le_trans (hky_le kz hkz') hle'⟩
    · exact ⟨kz, (habs_ne _ hzy).trans hkz', hle'⟩
  · have : j = k := by omega
    subst j
    have hi_fin : (⟨s'.mem (ctx.adjBase + 2 * (pStart + k) + 1), he'⟩ : Fin es.length) = eIdx :=
      Fin.ext (hj2.trans heIdx_eq.symm)
    have hw := congrArg (fun q : Fin es.length => es[q.val].weight) hi_fin
    dsimp only at hw
    obtain ⟨ky, hky, hky_wt, _⟩ := habs_y
    have hv_eq : (⟨s'.mem (ctx.adjBase + 2 * (pStart + k)), hv'⟩ : Fin n) = y :=
      Fin.ext (hj1.trans hy_val)
    exact ⟨ky, hv_eq ▸ hky, by omega⟩

/-- Transfers `FTCutInv`, amortized heap + touched-stack potential, and key-bound guarantees across
the three-way outcome of `ftRelaxUpdate` (fresh insert, strict decrease-key, or no-op). -/
theorem FTCutInv.of_relax_outcome {w n K tl tl' costOne costU : ℕ}
    {hn : Fits w n} {hK : Fits w K} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {t x y : Fin n} {eIdx : Fin es.length} {scanned : Finset (Fin n)} {s s' : Memory.State}
    (hcut : FTCutInv hn hK ctx es t scanned tl s)
    (hinv' : (framed hn hK ctx.fhBase).inv s')
    (htr_eq : ∀ z : Fin n, s'.mem (ctx.auxBase + z.val) = s.mem (ctx.auxBase + z.val))
    (ht_tr : t ∈ trSet ctx.auxBase n t s.mem)
    (hx_tr : x ∈ trSet ctx.auxBase n t s.mem)
    (hy_not_tr : y ∉ trSet ctx.auxBase n t s.mem)
    (hrel_e : (es[eIdx.val].u = x ∧ es[eIdx.val].v = y) ∨
      (es[eIdx.val].v = x ∧ es[eIdx.val].u = y))
    (hbest_other : ∀ z : Fin n, z.val ≠ y.val →
      s'.mem (ctx.auxBase + n + z.val) = s.mem (ctx.auxBase + n + z.val))
    (htch_other : ∀ i < tl, s'.mem (ctx.auxBase + 4 * n + i) = s.mem (ctx.auxBase + 4 * n + i))
    (hcost_one : costOne ≤ costU + 4)
    (hbr :
      ((framed hn hK ctx.fhBase).abs s y = none ∧ tl' = tl + 1 ∧
        s'.mem (ctx.auxBase + n + y.val) = eIdx.val ∧
        s'.mem (ctx.auxBase + 4 * n + tl) = y.val ∧
        (framed hn hK ctx.fhBase).abs s' =
          Function.update ((framed hn hK ctx.fhBase).abs s) y (some es[eIdx.val].weight) ∧
        costU + potential n ((layout n ctx.fhBase).abs s') ≤
          47 + potential n ((layout n ctx.fhBase).abs s)) ∨
      (∃ oldW, (framed hn hK ctx.fhBase).abs s y = some oldW ∧ tl' = tl ∧
        (es[eIdx.val].weight < oldW →
          s'.mem (ctx.auxBase + n + y.val) = eIdx.val ∧
          (framed hn hK ctx.fhBase).abs s' =
            Function.update ((framed hn hK ctx.fhBase).abs s) y (some es[eIdx.val].weight) ∧
          costU + potential n ((layout n ctx.fhBase).abs s') ≤
            107 + potential n ((layout n ctx.fhBase).abs s)) ∧
        (¬es[eIdx.val].weight < oldW →
          s' = s ∧
          costU + potential n ((layout n ctx.fhBase).abs s') ≤
            2 + potential n ((layout n ctx.fhBase).abs s)))) :
    (costOne + potential n ((layout n ctx.fhBase).abs s') + 2 * tl' ≤
      potential n ((layout n ctx.fhBase).abs s) + 2 * tl + 117) ∧
    FTCutInv hn hK ctx es t scanned tl' s' ∧ tl' ≤ tl + 1 ∧
    (∃ kz, (framed hn hK ctx.fhBase).abs s' y = some kz ∧ kz ≤ es[eIdx.val].weight ∧
      ∀ old, (framed hn hK ctx.fhBase).abs s y = some old → kz ≤ old) ∧
    (∀ z : Fin n, z ≠ y →
      (framed hn hK ctx.fhBase).abs s' z = (framed hn hK ctx.fhBase).abs s z) := by
  rcases hbr with ⟨hnone, htl', hbest_u, htch_u, habs_u, hcu⟩ |
      ⟨oldW, hsome, htl', hlt_b, hge_b⟩
  · subst tl'
    exact ⟨by omega,
      hcut.of_insert hinv' htr_eq ht_tr hbest_u
        (fun z hz => hbest_other z (Fin.val_ne_of_ne hz)) habs_u hy_not_tr hx_tr hrel_e
        hnone htch_u htch_other,
      le_rfl,
      ⟨es[eIdx.val].weight, by rw [habs_u, Function.update_self], le_rfl,
        fun _ hold => nomatch hnone.symm.trans hold⟩,
      fun z hz => (congrFun habs_u z).trans (Function.update_of_ne hz _ _)⟩
  · subst tl'
    by_cases hlt_w : es[eIdx.val].weight < oldW
    · obtain ⟨hbest_u, habs_u, hcu⟩ := hlt_b hlt_w
      exact ⟨by omega,
        hcut.of_decrease hinv' htr_eq hbest_u
          (fun z hz => hbest_other z (Fin.val_ne_of_ne hz)) habs_u hy_not_tr hx_tr hrel_e
          hsome hlt_w htch_other,
        Nat.le_succ tl,
        ⟨es[eIdx.val].weight, by rw [habs_u, Function.update_self], le_rfl,
          fun _ hold => Option.some.inj (hsome.symm.trans hold) ▸ hlt_w.le⟩,
        fun z hz => (congrFun habs_u z).trans (Function.update_of_ne hz _ _)⟩
    · obtain ⟨hs'_eq, hcu⟩ := hge_b hlt_w
      refine ⟨?_, hs'_eq ▸ hcut, Nat.le_succ tl,
        ⟨oldW, hs'_eq ▸ hsome, Nat.le_of_not_lt hlt_w,
          fun _ hold => (Option.some.inj (hsome.symm.trans hold)).le⟩,
        fun _ _ => congrArg (fun u => (framed hn hK ctx.fhBase).abs u _) hs'_eq⟩
      rw [hs'_eq] at hcu ⊢
      omega

private theorem ftScanVertex_step {w n K mRef selLen0 pStart pEnd k tl : ℕ}
    {hn : Fits w n} {hK : Fits w K} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {t x : Fin n} {scanned : Finset (Fin n)} {s : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s)
    (hwf : Memory.WellFormed w s)
    (ht_tr : t ∈ trSet ctx.auxBase n t s.mem)
    (hx_tr : x ∈ trSet ctx.auxBase n t s.mem)
    (hcut : FTCutInv hn hK ctx es t scanned tl s)
    (hpStart : pStart = s.mem (ctx.offBase + x.val))
    (hpEnd : pEnd = s.mem (ctx.offBase + x.val + 1))
    (hk : k < pEnd - pStart)
    (hk_cov : ScanStepCov hn hK ctx es t pStart k s) :
    let d : FTRelaxEnv × ℕ × ℕ := ((ctx, t.val, pStart), k, tl)
    let prog := ftRelaxOne d
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    ftRelaxOneSafe w d s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s + potential n ((layout n ctx.fhBase).abs s') + 2 * res.2 ≤
      potential n ((layout n ctx.fhBase).abs s) + 2 * tl + 117 ∧
    s'.frontier = s.frontier ∧
    Memory.WellFormed w s' ∧
    (∀ a, ¬scanMod ctx n a → s'.mem a = s.mem a) ∧
    res.1 = k + 1 ∧
    FTCutInv hn hK ctx es t scanned res.2 s' ∧
    res.2 ≤ tl + 1 ∧
    ScanStepCov hn hK ctx es t pStart (k + 1) s' := by
  have hcn := hs.cn
  have hcm := hs.cm
  obtain ⟨eIdx, y, hy_val, heIdx, hrel_e⟩ := hs.hcsr.slot x (p := pStart + k)
    (by rw [← hpStart]; omega) (by rw [← hpEnd]; omega)
  have hpEnd_le : pEnd ≤ 2 * es.length := hpEnd ▸ hs.hcsr.offset_le_end (x.val + 1) x.isLt
  have mk_safe :
      (s.mem (ctx.auxBase + y.val) ≠ t.val →
        ftRelaxUpdateSafe w
          (ctx, y.val, eIdx.val, s.mem (ctx.edgeBase + 4 * eIdx.val + 2), tl) s) →
      ftRelaxOneSafe w ((ctx, t.val, pStart), k, tl) s := fun hupd => by
    refine ⟨hs.fit16, hcm ▸ hs.fitAdj, hcm ▸ hs.fitEdge, by fits [hs.fit2m], by omega,
      hcm ▸ hs.adjFr, hcm ▸ hs.edgeFr, by have := hs.auxFr; rw [hcn]; omega,
      by rw [hy_val, hcn]; exact y.isLt, by rw [heIdx, hcm]; exact eIdx.isLt, fun hne => ?_⟩
    rw [hy_val, heIdx]
    exact hupd (by rw [← hy_val]; exact hne)
  by_cases htrY : s.mem (ctx.auxBase + y.val) = t.val
  · obtain ⟨hv, hcost, -, -, hres, hst⟩ := FramedTriple.realization_of_frontier_eq (w := w)
      (s := s) (c := 3) (S := ∅) (p := ftRelaxOne ((ctx, t.val, pStart), k, tl))
      (Q := fun r t' => r = (k + 1, tl) ∧ t' = s) (by
        have := hs.adjFr
        have := hs.auxFr
        have := y.isLt
        dsimp only [ftRelaxOne]
        framed_triple [hy_val, htrY])
    refine ⟨mk_safe fun h => absurd htrY h, hv, by rw [hst, hres]; omega, by rw [hst],
      by rw [hst]; exact hwf, fun _ _ => by rw [hst], congrArg Prod.fst hres,
      by rw [hst, hres]; exact hcut, by rw [hres]; omega, ?_⟩
    rw [hst]
    intro j hj hv' he' hnot
    by_cases hjk : j < k
    · exact hk_cov j hjk hv' he' hnot
    · obtain rfl : j = k := by omega
      exact absurd (mem_trSet.mpr (by dsimp only; rw [hy_val]; exact htrY)) hnot
  · have hy_not_tr : y ∉ trSet ctx.auxBase n t s.mem := fun hy_mem => htrY (mem_trSet.mp hy_mem)
    have htl_lt : tl < n := hcut.touchedLen_lt
    have hew_eq : s.mem (ctx.edgeBase + 4 * eIdx.val + 2) = es[eIdx.val].weight :=
      (hs.hin eIdx.val eIdx.isLt).2.2.1
    have hupd := ftRelaxUpdate_spec hcn hcm hs.fit16 hwf hn hK (by fits [hs.fit2m])
      hs.fitFh hs.fitAux hcut.hinv y.isLt eIdx.isLt (hs.hKes _ (List.getElem_mem eIdx.isLt))
      htl_lt hs.auxFr (Or.inr hs.fhLtAux)
    dsimp only [FTRelaxUpdatePost] at hupd
    generalize h_ru_r : (Memory.spec 0).clientResult s
      (ftRelaxUpdate (ctx, y.val, eIdx.val, es[eIdx.val].weight, tl)) = tl' at hupd
    generalize h_ru_s : (Memory.spec 0).clientState s
      (ftRelaxUpdate (ctx, y.val, eIdx.val, es[eIdx.val].weight, tl)) = s' at hupd
    rcases hupd with ⟨hsafe_u, hv_u, hfr_u, hwf_u, hinv_u, hmod_u, hbest_other, htch_other, hbr_u⟩
    rw [Fin.eta y y.isLt] at hbr_u
    have hmod_s' : ∀ a, ¬scanMod ctx n a → s'.mem a = s.mem a := fun a ha => by
      simp only [scanMod, not_or] at ha
      exact hmod_u a ha.1 (fun heq => ha.2.1 (by rw [heq]; omega))
        (fun heq => ha.2.2 (by rw [heq]; omega))
    have hft_u := framedTriple_of_mod (S := {a | scanMod ctx n a}) hv_u h_ru_r h_ru_s hfr_u hmod_s'
    obtain ⟨hv, hcost_core, -, -, hres, hst⟩ := FramedTriple.realization_of_frontier_eq (w := w)
      (s := s) (S := {a | scanMod ctx n a}) (p := ftRelaxOne ((ctx, t.val, pStart), k, tl))
      (c := memoryCost (ftRelaxUpdate (ctx, y.val, eIdx.val, es[eIdx.val].weight, tl)) s + 4)
      (Q := fun r t' => r = (k + 1, tl') ∧ t' = s') (by
        have := hs.adjFr
        have := hs.auxFr
        have := hs.edgeFr
        have := y.isLt
        dsimp only [ftRelaxOne]
        framed_triple [hy_val, htrY, heIdx, hew_eq])
    have htr_eq : ∀ z : Fin n, s'.mem (ctx.auxBase + z.val) = s.mem (ctx.auxBase + z.val) :=
      fun z => hmod_s' _ (hs.not_scanMod_aux_tr z)
    have hadj_ro : ∀ p < 2 * es.length,
        s'.mem (ctx.adjBase + 2 * p) = s.mem (ctx.adjBase + 2 * p) ∧
        s'.mem (ctx.adjBase + 2 * p + 1) = s.mem (ctx.adjBase + 2 * p + 1) := fun p hp =>
      have := hs.adjLtFh
      ⟨hmod_s' _ (hs.not_scanMod_lt_fh (by omega)), hmod_s' _ (hs.not_scanMod_lt_fh (by omega))⟩
    obtain ⟨hpot, hcut', htl_le', habs_y, habs_ne⟩ := hcut.of_relax_outcome hinv_u htr_eq ht_tr
      hx_tr hy_not_tr hrel_e hbest_other htch_other hcost_core hbr_u
    have hcov_fin := ftScanVertex_relax_cov hk hpEnd_le hy_val heIdx.symm hk_cov
      (trSet_congr htr_eq) hadj_ro habs_y habs_ne
    refine ⟨mk_safe fun _ => hew_eq.symm ▸ hsafe_u, hv, by rw [hst, hres]; exact hpot,
      hst ▸ hfr_u, hst ▸ hwf_u, fun a ha => hst ▸ hmod_s' a ha, congrArg Prod.fst hres,
      by rw [hst, hres]; exact hcut', by rw [hres]; exact htl_le', hst ▸ hcov_fin⟩

/-- Specification of `ftScanVertex`: scans CSR neighbors of `x`, updates `bestEdge`, relaxes
the Fibonacci heap, appends newly touched vertices, and preserves `FTCutInv` and amortized
heap + touched-stack potential. -/
theorem ftScanVertex_spec {w n K mRef selLen0 tl₀ : ℕ}
    {hn : Fits w n} {hK : Fits w K} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {t x : Fin n} {scanned : Finset (Fin n)} {s : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s)
    (hwf : Memory.WellFormed w s)
    (ht_tr : t ∈ trSet ctx.auxBase n t s.mem)
    (hx_tr : x ∈ trSet ctx.auxBase n t s.mem)
    (hcut : FTCutInv hn hK ctx es t scanned tl₀ s) :
    let prog := ftScanVertex ⟨ctx, t.val, x.val, tl₀⟩
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    ftScanVertexSafe w ⟨ctx, t.val, x.val, tl₀⟩ s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    s'.frontier = s.frontier ∧
    Memory.WellFormed w s' ∧
    (∀ a, ¬scanMod ctx n a → s'.mem a = s.mem a) ∧
    FTCutInv hn hK ctx es t (insert x scanned) res s' ∧
    memoryCost prog s + potential n ((layout n ctx.fhBase).abs s') + 2 * res ≤
      potential n ((layout n ctx.fhBase).abs s) + 2 * tl₀ +
        117 * (s.mem (ctx.offBase + x.val + 1) - s.mem (ctx.offBase + x.val)) + 2 := by
  have hcn := hs.cn
  have hcm := hs.cm
  let pStart := s.mem (ctx.offBase + x.val)
  let pEnd := s.mem (ctx.offBase + x.val + 1)
  have hp_le : pStart ≤ pEnd := hs.hcsr.off_mono x
  have hpEnd_le : pEnd ≤ 2 * es.length := hs.hcsr.offset_le_end (x.val + 1) x.isLt
  have hoff_ro : ∀ (u : Memory.State), (∀ a, ¬scanMod ctx n a → u.mem a = s.mem a) →
      u.mem (ctx.offBase + x.val) = pStart ∧ u.mem (ctx.offBase + x.val + 1) = pEnd :=
    fun u humod =>
      have := hs.offLtFh
      have := x.isLt
      ⟨humod _ (hs.not_scanMod_lt_fh (by omega)), humod _ (hs.not_scanMod_lt_fh (by omega))⟩
  let inv (k : ℕ) (acc : ℕ × ℕ) (u : Memory.State) : Prop :=
    acc.1 = k ∧ u.frontier = s.frontier ∧ Memory.WellFormed w u ∧
    (∀ a, ¬scanMod ctx n a → u.mem a = s.mem a) ∧
    t ∈ trSet ctx.auxBase n t u.mem ∧ x ∈ trSet ctx.auxBase n t u.mem ∧
    FTCutInv hn hK ctx es t scanned acc.2 u ∧
    ScanStepCov hn hK ctx es t pStart k u
  let pot (_ : ℕ) (acc : ℕ × ℕ) (u : Memory.State) : ℕ :=
    potential n ((layout n ctx.fhBase).abs u) + 2 * acc.2
  have hiter := iterate_potential_spec ftRelaxOne ftRelaxOneSafe w
    (ctx, t.val, pStart) 117 (pEnd - pStart) inv pot {a | scanMod ctx n a}
    (fun k hk acc u ⟨hk_eq, hufr, huwf, humod, hut, hux, hucut, hucov⟩ => by
      obtain ⟨hpStart_u, hpEnd_u⟩ := hoff_ro u humod
      have hst := ftScanVertex_step (hs.of_scanMod hufr.ge humod) huwf hut hux hucut
        hpStart_u.symm hpEnd_u.symm hk hucov
      have hacc_eq : ((ctx, t.val, pStart), acc) = ((ctx, t.val, pStart), k, acc.2) := by
        rcases acc with ⟨a1, a2⟩
        dsimp only at hk_eq
        rw [hk_eq]
      rw [← hacc_eq] at hst
      rcases hst with ⟨hs_step, hv_step, hpot_step, hfr_step, hwf_step, hmod_step, hres1_step,
        hcut_step, _, hcov_step⟩
      have htr_u' : ∀ z : Fin n,
          ((Memory.spec 0).clientState u (ftRelaxOne ((ctx, t.val, pStart), acc))).mem
            (ctx.auxBase + z.val) = u.mem (ctx.auxBase + z.val) :=
        fun z => hmod_step _ (hs.not_scanMod_aux_tr z)
      refine ⟨hs_step, hv_step, by dsimp only [pot]; omega,
        ⟨by rw [hfr_step, hufr], fun a _ ha => hmod_step a ha⟩,
        hres1_step, hfr_step.trans hufr, hwf_step,
        fun a ha => (hmod_step a ha).trans (humod a ha),
        by rw [mem_trSet, htr_u' t]; exact mem_trSet.mp hut,
        by rw [mem_trSet, htr_u' x]; exact mem_trSet.mp hux,
        hcut_step, hcov_step⟩)
    (0, tl₀) s ⟨rfl, rfl, hwf, fun _ _ => rfl, ht_tr, hx_tr, hcut, fun _ h => absurd h (by omega)⟩
  dsimp only at hiter
  generalize h_res : (Memory.spec 0).clientResult s
    (iterate ftRelaxOne (ctx, t.val, pStart) (pEnd - pStart) (0, tl₀)) = res at hiter
  generalize h_s' : (Memory.spec 0).clientState s
    (iterate ftRelaxOne (ctx, t.val, pStart) (pEnd - pStart) (0, tl₀)) = s' at hiter
  rcases hiter with
    ⟨hsafe_it, hv_it, hpot_it, _, ⟨_, hfr', hwf', hmod', _, _, hcut', hcov'⟩⟩
  have hsafe : ftScanVertexSafe w ⟨ctx, t.val, x.val, tl₀⟩ s :=
    ⟨hs.fit16, hcn ▸ hs.fitOff, hcm ▸ hs.fit2m, hcn ▸ x.isLt, hcn ▸ hs.offFr,
      hp_le, hcm ▸ hpEnd_le, hsafe_it⟩
  have hft_it := framedTriple_of_mod (S := {a | scanMod ctx n a}) hv_it h_res h_s' hfr' hmod'
  obtain ⟨hv, hcost, -, -, hres, hst⟩ := FramedTriple.realization_of_frontier_eq (w := w) (s := s)
    (c := memoryCost (iterate ftRelaxOne (ctx, t.val, pStart) (pEnd - pStart) (0, tl₀)) s + 2)
    (S := {a | scanMod ctx n a}) (p := ftScanVertex ⟨ctx, t.val, x.val, tl₀⟩)
    (Q := fun r t' => r = res.2 ∧ t' = s') (by
      have := x.isLt
      have := hs.offFr
      dsimp only [ftScanVertex]
      framed_triple_step
      framed_triple_step
      exact FramedTriple.call_eq (c₂ := 0) hft_it subset_rfl (FramedTriple.pure ⟨hfr', rfl, rfl⟩))
  obtain ⟨hp1, hp2⟩ := hoff_ro s' hmod'
  have hcut_fin := hcut'.insert_scanned (hs.of_scanMod hfr'.ge hmod').hcsr hp1 hp2 hcov'
  refine ⟨hsafe, hv, hst ▸ hfr', hst ▸ hwf', fun a ha => hst ▸ hmod' a ha,
    by rw [hst, hres]; exact hcut_fin, ?_⟩
  rw [hst, hres]
  dsimp only [pot] at hpot_it
  omega

end Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase
