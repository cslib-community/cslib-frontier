/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionTable
public import CslibFrontier.Computability.WordRAM.LayoutVolume
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionTableBound
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionRowForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLinkForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRoomCapacity
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# The row writer's word bound is linear in the volume

The row writer of `NativeDecidingGraph.Block.rows_program`, and with it the program of
`NativeDecidingGraph.Block.PrepProgram`, writes the rows of an iteration in any word size that
fits `NativeDecidingGraph.Block.writerCapacity`: its countdown and the largest
`NativeDecidingGraph.Block.rowBound` of its rows. This file shows that this bound is linear in
the volume, in the sense of `LayoutExpression.linear`: along a family of first visits, it is at
most a constant times the volume `B` times a polynomial in the scale `S`. It suffices that the
base count after the last visit is polynomial in `S`, and that the iteration's
`NativeDecidingGraph.Block.tableBound`, the first cursor's graph, width and guess words, the
shape table and the first row's address are linear in `B`.

Every row holds the registers of a visit, the initial registers of its frame and, for an earlier
visit, the arguments of the graph link into the next one. The register forms
(`NativeDecidingGraph.Block.initialState_forms`, `RegisterForms.routeBank`) give these as
expressions in the frame's words, with the base counts multiplied only by lane spans and fixed
numbers. Each frame of the iteration asks to fit its cursor's base, its frontier, its raw refresh
index, its width bound and its lane span (`NativeBlock.two_pow_laneBits_le_roomBound`), so these
are at most `tableBound`, and so is the countdown. Its guess words end below the first guess word
plus `NativeBlock.guessSize` (`NativeBlock.ranges_of_mem_publicLayouts`), which is at most the
base count times a constant times `tableBound` (`NativeBlock.selectionSize_le`).

## Main results

* `NativeDecidingGraph.Block.writerCapacity_mem_linear`: the word bound of the row writer is
  linear in the volume.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM NativeBlock LayoutExpression RegisterForms
open Turing.MultiTapeTM (PolyBounded)

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- On tables with a shrinking degree, every frame asks to fit its lane span. -/
private theorem span_le_frameBound (ne : T.degrees ≠ []) (x : FrameLayout) :
    2 ^ laneBits T.port x.suffix T.degrees ≤ frameBound T x := by
  obtain ⟨j, js, h⟩ := List.exists_cons_of_ne_nil ne
  refine le_max_of_le_left (le_max_of_le_left ?_)
  simp only [h, List.headD_cons, List.tail_cons]
  exact two_pow_laneBits_le_roomBound ..

/-- Every frame of an iteration asks to fit at most the iteration's `tableBound`. -/
private theorem frameBound_le_tableBound {r shapes depth n raw : ℕ} {c : Cursor} {x : FrameLayout}
    (hx : x ∈ publicLayouts T r shapes depth n c raw) :
    frameBound T x ≤ tableBound T r shapes depth n c raw := by
  induction depth generalizing n c raw with
  | zero => simp [publicLayouts] at hx
  | succ k ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left ..
    · exact (ih hx).trans (le_max_right ..)

/-- A frame asks to fit its width bound, its raw refresh index and its frontier. -/
private theorem words_le_frameBound (x : FrameLayout) :
    x.cursor.widthBound ≤ frameBound T x ∧ x.raw ≤ frameBound T x ∧
      x.frontier T ≤ frameBound T x := by
  have middle : x.cursor.widthBound ≤ middleBound T x :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _))
  have old : middleBound T x ≤ 2 * (2 ^ T.port * 2 ^ T.port) * middleBound T x ^ 2 :=
    (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  simp only [frameBound, scanBound, le_max_iff]
  omega

/-- On tables with divisor at least two, the countdown of `st` is at most the `tableBound` of its
iteration, and its guess words are at most its base count times a constant times that bound. -/
private theorem le_tableBound (factor : 2 ≤ divisor T.degrees) {E : ℕ}
    (degree : ∀ j ∈ T.degrees, 2 ^ j ≤ E) (st : Visit.State) :
    st.remaining ≤ tableBound T st.suffix st.shapes st.remaining st.n st.cursor st.raw ∧
      guessSize T st.suffix st.remaining st.n ≤
        st.n * (16 * E + Fintype.card D) *
          tableBound T st.suffix st.shapes st.remaining st.n st.cursor st.raw := by
  have ne : T.degrees ≠ [] := fun nil => by simp [nil, divisor] at factor
  cases h : st.remaining with
  | zero => simp [guessSize]
  | succ k =>
    have span : 2 ^ T.inputLanes st.suffix (k + 1) ≤
        tableBound T st.suffix st.shapes (k + 1) st.n st.cursor st.raw :=
      le_max_of_le_left
        (span_le_frameBound T ne ⟨st.n, T.inputLanes st.suffix k, st.cursor, st.raw, st.shapes⟩)
    refine ⟨(T.depth_le_inputLanes _ _).trans (Nat.lt_two_pow_self.le.trans span), ?_⟩
    exact (Nat.le_add_right ..).trans ((selectionSize_le T _ degree factor _ _).trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ span)).trans_eq (by ring)))

/-- The words of frame `x` that a row of the writer holds: its base count is at most `s`, and
its other words are at most `b`. -/
private structure FrameWords (x : FrameLayout) (b s : ℕ) : Prop where
  nodes : x.n ≤ s
  count : x.n ≤ b
  span : 2 ^ x.suffix ≤ b
  field : x.cursor.widthBound ≤ b
  shapes : x.shapes ≤ b
  guesses : x.cursor.guesses ≤ b
  base : x.cursor.base ≤ b
  widths : x.cursor.widths ≤ b
  colors : x.cursor.graph.colors ≤ b
  offsets : x.cursor.graph.offsets ≤ b
  targets : x.cursor.graph.targets ≤ b
  shifts : x.cursor.graph.shifts ≤ b
  raw : x.raw ≤ b
  frontier : x.frontier T ≤ b

/-- A bound on the words of every frame of the iteration from `st`: its `tableBound`, the end of
its guess words, its shape table, its base count after the last visit and its first cursor's
width tape and graph. -/
private def frameCap (st : Visit.State) : ℕ :=
  tableBound T st.suffix st.shapes st.remaining st.n st.cursor st.raw +
    (st.cursor.guesses + guessSize T st.suffix st.remaining st.n) + st.shapes +
    T.outputBases st.remaining st.n + (st.cursor.widths + st.cursor.graph.colors +
      st.cursor.graph.offsets + st.cursor.graph.targets + st.cursor.graph.shifts)

/-- On tables with a shrinking degree, the words of every frame of the iteration from `st` are at
most any bound on its `frameCap`, and its base count is at most the one after the last visit. -/
private theorem frameWords_of_mem (ne : T.degrees ≠ []) {st : Visit.State} {x : FrameLayout}
    (hx : x ∈ publicLayouts T st.suffix st.shapes st.remaining st.n st.cursor st.raw) {b : ℕ}
    (hb : frameCap T st ≤ b) : FrameWords T x b (T.outputBases st.remaining st.n) := by
  obtain ⟨i, rest, hdepth, hn, -⟩ := exists_of_mem_publicLayouts T hx
  obtain ⟨-, guesses, -, hshapes⟩ := ranges_of_mem_publicLayouts T ne hx
  have frame := frameBound_le_tableBound T hx
  obtain ⟨hw, hraw, hfront⟩ := words_le_frameBound T x
  have base := (x.base_le_frontier T).trans hfront
  have nodes : x.n ≤ T.outputBases st.remaining st.n := by
    rw [hn, T.outputBases_eq_mul_pow, T.outputBases_eq_mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (T.le_nextBases 1) (by omega))
  have span : 2 ^ x.suffix ≤ frameBound T x :=
    (Nat.pow_le_pow_right two_pos (by rw [laneBits_eq]; omega)).trans (span_le_frameBound T ne x)
  have first : CursorAllocated x.cursor ∨ x.cursor = st.cursor := by
    cases h : st.remaining <;> rw [h] at hx
    · simp [publicLayouts] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr rfl
    · exact .inl (allocated_of_mem_publicLayouts T (FrameLayout.nextCursor_allocated _ T) hx)
  unfold frameCap at hb
  have ptr (p : Cursor → ℕ) (hp : ∀ c, CursorAllocated c → p c ≤ c.base)
      (hst : p st.cursor ≤ b) : p x.cursor ≤ b := by
    rcases first with a | e
    · exact (hp _ a).trans (base.trans (frame.trans (by omega)))
    · exact e ▸ hst
  exact ⟨nodes, by omega, span.trans (frame.trans (by omega)), by omega, by omega, by omega,
    by omega, ptr (·.widths) (fun _ a => a.widths) (by omega),
    ptr (·.graph.colors) (fun _ a => a.colors) (by omega),
    ptr (·.graph.offsets) (fun _ a => a.offsets) (by omega),
    ptr (·.graph.targets) (fun _ a => a.targets) (by omega),
    ptr (·.graph.shifts) (fun _ a => a.shifts) (by omega), by omega, by omega⟩

/-- The words of a family of frames whose words are bounded by `B` and whose base counts are
bounded by `S`: the base count is polynomial in `S` and the other words are linear in `B`. -/
private theorem lin_frame {α : Type*} (B S : α → ℕ) (f : α → FrameLayout)
    (h : ∀ q, FrameWords T (f q) (B q) (S q)) :
    PolyBounded S (fun q => (f q).n) ∧
    Word (linear B S) (fun q => 2 ^ (f q).suffix) ∧
    CursorData (A := linear B S) (fun q => (f q).cursor) ∧
    Word (linear B S) (fun q => (f q).shapes) ∧
    Word (linear B S) (fun q => (f q).raw) ∧ Word (linear B S) (fun q => (f q).frontier T) :=
  ⟨by growth_poly [fun q => (h q).nodes], linear.of_le_volume fun q => (h q).span,
    ⟨⟨linear.of_le_volume fun q => (h q).colors, linear.of_le_volume fun q => (h q).offsets,
        linear.of_le_volume fun q => (h q).targets, linear.of_le_volume fun q => (h q).shifts⟩,
      linear.of_le_volume fun q => (h q).base, linear.of_le_volume fun q => (h q).widths,
      linear.of_le_volume fun q => (h q).guesses, linear.of_le_volume fun q => (h q).field⟩,
    linear.of_le_volume fun q => (h q).shapes, linear.of_le_volume fun q => (h q).raw,
    linear.of_le_volume fun q => (h q).frontier⟩

/-- A row of the writer at visit `st`, with the words of its frame bounded by `b` and `s`, the
base count of the next frame bounded by `s`, the next lane span bounded by `b`, and the registers
before and after the row bounded by `b`. -/
private structure RowBoundIn (i t : Params) (link : Bool) where
  st : Visit.State
  b : ℕ
  s : ℕ
  limits : FrameWords T (Visit.layout T st (if link then st.remaining + 1 else 0)) b s
  hNextN : (if link then T.nextBases st.n else 0) ≤ s
  hInputs : Finset.univ.sup (Visit.inputs st) ≤ b
  hSucc : Finset.univ.sup (Visit.inputs (if link then advanceRow T i t st else st)) ≤ b
  hNextSpan : 2 ^ (if link then T.inputLanes st.suffix st.remaining else 0) ≤ b

/-- The `rowBound` of every row of `RowBoundIn` is at most `C * (b + 1) * (s + 1) ^ e`. -/
private theorem exists_rowBound_le (i t : Params) (link : Bool) :
    ∃ C e : ℕ, ∀ q : RowBoundIn T i t link,
      rowBound T i t link q.st ≤ C * (q.b + 1) * (q.s + 1) ^ e := by
  let B : RowBoundIn T i t link → ℕ := fun q => q.b
  let S : RowBoundIn T i t link → ℕ := fun q => q.s
  let f : RowBoundIn T i t link → FrameLayout :=
    fun q => Visit.layout T q.st (if link then q.st.remaining + 1 else 0)
  obtain ⟨hn, hr, hc, hshapes, hraw, hfront⟩ := lin_frame T B S f RowBoundIn.limits
  have hCore := initialState_forms (A := linear B S) T i t hn hr hraw hshapes hc
  have hBank : Columns (linear B S) (fun q => visitWords T i t link q.st) := by
    cases link with
    | false =>
      simp only [visitWords, f, Bool.false_eq_true, ↓reduceIte, rowState,
        Data.banks] at hCore ⊢
      exact Columns.append hCore (Columns.constant _)
    | true =>
      have hNextN : PolyBounded S (fun q => T.nextBases q.st.n) :=
        PolyBounded.self.mono fun q => q.hNextN
      have darts : Word (linear B S) fun q => T.nextBases q.st.n * 2 ^ T.degrees.headD T.port :=
        (linear.of_polynomial hNextN).mul_right (Word.literal _)
      have lanes : Word (linear B S) fun q => 2 ^ T.inputLanes q.st.suffix q.st.remaining :=
        linear.of_le_volume fun q => q.hNextSpan
      simp only [visitWords, f, ↓reduceIte, rowState, Data.banks, Visit.layout] at hCore ⊢
      exact Columns.append hCore (routeBank _ (linear.of_polynomial hNextN)
        (shrinkSpan _ (laneSpan T.port T.degrees.tail lanes))
        (linear.of_le hfront fun _ => Nat.le_add_right ..) hfront (hfront.add darts)
        ((hfront.add darts).add darts))
  have hAddr : Word (linear B S) (fun q => q.st.address) :=
    linear.of_le_volume fun q => (Finset.le_sup (f := Visit.inputs q.st)
      (Finset.mem_univ (12 : Fin 14))).trans q.hInputs
  exact mem_linear.1 (((linear.of_le_volume fun q => q.hSucc).add (linear.sup hBank)).add
    (hAddr.add (Word.literal _)))

/-- If every row of `RowBoundIn` has `rowBound` at most `bound b s`, the rows written from `st`
with `k` linked rows left have `rowPeak` at most `bound g s`, when the rows end by `g`, `k ≤ g`
and every frame of the iteration has its words bounded by `g` and `s`. -/
private theorem rowPeak_le_of_bound {i t : Params} {g s : ℕ} (bound : ℕ → ℕ → ℕ)
    (hFit : ∀ link (q : RowBoundIn T i t link), rowBound T i t link q.st ≤ bound q.b q.s)
    (st : Visit.State) (k : ℕ) (hk : k ≤ g)
    (hSpace : st.address + rowSize T i t * (k + 1) ≤ g)
    (hSmall : ∀ x ∈ publicLayouts T st.suffix st.shapes (k + 1) st.n st.cursor st.raw,
      FrameWords T x g s) :
    rowPeak T i t k st ≤ bound g s := by
  have hStateWords : ∀ (u : Visit.State) (m : ℕ),
      let x := Visit.layout T u m
      FrameWords T x g s → u.remaining ≤ g → u.address ≤ g →
      Finset.univ.sup (Visit.inputs u) ≤ g := by
    intro u m x hx hRem hAddr
    refine Finset.sup_le fun j _ => ?_
    have hSufLe : u.suffix ≤ x.suffix := by
      change u.suffix ≤ T.inputLanes u.suffix m
      rw [T.inputLanes_eq]; omega
    fin_cases j <;> first
      | exact hx.count | exact hRem | exact hx.shapes | exact hx.base
      | exact hx.guesses | exact hx.field | exact hx.raw | exact hAddr
      | exact hx.widths | exact hx.colors | exact hx.offsets | exact hx.targets
      | exact hx.shifts | exact hSufLe.trans ((Nat.lt_two_pow_self).le.trans hx.span)
  induction k generalizing st with
  | zero =>
    have hx := hSmall _ List.mem_cons_self
    have hSW := hStateWords ({ st with remaining := 0 }) 0 hx (Nat.zero_le _)
      ((Nat.le_add_right ..).trans hSpace)
    exact hFit false ⟨{ st with remaining := 0 }, g, s, hx, Nat.zero_le _,
      hSW, hSW, (Nat.two_pow_pos _).trans_le hx.span⟩
  | succ k ih =>
    let a : Visit.State := { st with remaining := k }
    let u := advanceRow T i t a
    have hx := hSmall _ List.mem_cons_self
    have hTail : ∀ y ∈ publicLayouts T u.suffix u.shapes (k + 1) u.n u.cursor u.raw,
        FrameWords T y g s := fun y hy => hSmall y (List.mem_cons_of_mem _ hy)
    have hNext := hTail _ List.mem_cons_self
    have hAfter : u.address + rowSize T i t * (k + 1) ≤ g := by
      change st.address + rowSize T i t + rowSize T i t * (k + 1) ≤ g
      rw [Nat.add_right_comm, Nat.add_assoc]
      rwa [Nat.mul_succ (rowSize T i t) (k + 1)] at hSpace
    have hk' : k ≤ g := (Nat.le_succ k).trans hk
    exact max_le (hFit true ⟨a, g, s, hx, hNext.nodes,
        hStateWords a (k + 1) hx hk' ((Nat.le_add_right ..).trans hSpace),
        hStateWords u k hNext hk' ((Nat.le_add_right ..).trans hAfter), hNext.span⟩)
      (ih u hk' hAfter hTail)

/-- **The row writer's word bound is linear in the volume.** Take, on tables with divisor at
least two, a family of first visits `s x` of the row writer. Suppose that the base count after
the last visit is polynomial in the scale `S`, and that the iteration's `tableBound`, the first
cursor's graph, width and guess words, the shape table and the first row's address are linear in
the volume `B`. Then the word bound `writerCapacity` of the row writer is linear in `B`. -/
theorem writerCapacity_mem_linear (factor : 2 ≤ divisor T.degrees) (i t : Params) {α : Type*}
    {B S : α → ℕ} {s : α → Visit.State}
    (bases : PolyBounded S fun x => T.outputBases (s x).remaining (s x).n)
    (table : Word (linear B S) fun x =>
      tableBound T (s x).suffix (s x).shapes (s x).remaining (s x).n (s x).cursor (s x).raw)
    (graph : GraphData (A := linear B S) fun x => (s x).cursor.graph)
    (widths : Word (linear B S) fun x => (s x).cursor.widths)
    (guesses : Word (linear B S) fun x => (s x).cursor.guesses)
    (shapes : Word (linear B S) fun x => (s x).shapes)
    (address : Word (linear B S) fun x => (s x).address) :
    Word (linear B S) fun x => writerCapacity T i t (s x) := by
  have ne : T.degrees ≠ [] := fun nil => by simp [nil, divisor] at factor
  have degree (j : ℕ) (hj : j ∈ T.degrees) : 2 ^ j ≤ (T.degrees.map (2 ^ ·)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hj)
  have bound := le_tableBound T factor degree
  obtain ⟨Cf, ef, hf⟩ := exists_rowBound_le T i t false
  obtain ⟨Ct, et, ht⟩ := exists_rowBound_le T i t true
  have size : Word (linear B S) fun x => guessSize T (s x).suffix (s x).remaining (s x).n :=
    linear.of_le (Word.mul_left (show PolyBounded S fun x =>
      (s x).n * (16 * (T.degrees.map (2 ^ ·)).sum + Fintype.card D) by
        growth_poly [fun x => T.le_outputBases (s x).remaining (s x).n]) table)
      fun x => (bound (s x)).2
  have rem : Word (linear B S) fun x => (s x).remaining :=
    linear.of_le table fun x => (bound (s x)).1
  let m (x : α) := T.outputBases (s x).remaining (s x).n
  let g (x : α) := frameCap T (s x) + ((s x).address + rowSize T i t * (s x).remaining)
  have hm : PolyBounded S fun x => Cf * (m x + 1) ^ ef + Ct * (m x + 1) ^ et := by growth_poly
  have hg : Word (linear B S) fun x => g x + 1 :=
    (((((table.add (guesses.add size)).add shapes).add (linear.of_polynomial bases)).add
      ((((widths.add graph.colors).add graph.offsets).add graph.targets).add graph.shifts)).add
        (address.add (Word.mul_left (PolyBounded.const (rowSize T i t)) rem))).add
          (Word.literal 1)
  refine linear.of_le (rem.add (Word.mul_right hg hm)) fun x => ?_
  have hgx : (s x).address + rowSize T i t * (s x).remaining ≤ g x := Nat.le_add_left ..
  have hkx : (s x).remaining ≤ g x := by
    have := (bound (s x)).1
    simp only [g, frameCap]
    omega
  cases h : (s x).remaining with
  | zero => simp [writerCapacity, h]
  | succ k =>
    have hy (y : FrameLayout)
        (hy : y ∈ publicLayouts T (s x).suffix (s x).shapes (k + 1) (s x).n (s x).cursor
          (s x).raw) : FrameWords T y (g x) (m x) := by
      rw [← h] at hy
      exact frameWords_of_mem T ne hy (Nat.le_add_right ..)
    rw [h] at hgx hkx
    have peak := rowPeak_le_of_bound T (fun b m => Cf * (b + 1) * (m + 1) ^ ef +
        Ct * (b + 1) * (m + 1) ^ et)
      (fun link q => by
        cases link
        exacts [(hf q).trans (Nat.le_add_right ..), (ht q).trans (Nat.le_add_left ..)])
      (s x) k (by omega) hgx hy
    simp only [writerCapacity, h]
    exact max_le (by omega) (peak.trans (le_of_eq (by ring)) |>.trans (Nat.le_add_left ..))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

end
