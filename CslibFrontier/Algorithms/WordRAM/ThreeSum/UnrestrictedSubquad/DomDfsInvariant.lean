/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Preliminaries
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Primitives
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.CoordSort
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.DomDfsCode
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Structured
public import Mathlib.Data.Finset.Card

import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.Linarith

/-!
# Dominance DFS Stack Representation, Invariants, and Midpoint-Split Algebra

This module defines the ghost frame/stack model (`DomFrame`, `ChanDomCtx`, `DomFrameValid`,
`DomStackInv`), the potential function (`domFramePot`, `domStackPot`), and the pure combinatorial
and memory-frame lemmas showing how popping a frame and splitting it at its midpoint preserves
the dominance-DFS stack invariant.

## Main definitions

* `DomFrame` and its midpoint-split helpers (`DomFrame.mid`, `leftPts`, `rightPts`, `redPts`,
  `bluePts`, `crossPts`, `leftFrame`, `rightFrame`, `leftList`, `rightList`, `pushChildren`).
* `StackSlotHolds`: named predicate asserting a 3-word stack slot holds `(f.c, f.l, f.r)`.
* `domFramePairs`, `stackPairs`, `stackPairsDisjoint`: sets of matching `(a, c)` pairs covered
  by a frame or a stack of frames.
* `chanDomRecCoeff`, `chanDomBSearchCoeff`, `domFramePot`, `domStackPot`: potential coefficients
  and total stack potential charging both recursive sorting and base-case binary searches.
* `ChanDomCtx`, `DomFrameValid`, `DomStackInv`: full machine-state invariant for the explicit-
  stack dominance DFS.
* `DomStepSplitInv`: structured bundle recording the exact pair-partition, sortedness, validity,
  and potential consequences of splitting a frame at its midpoint.

## Main results

* `domStack_length_le`: every valid disjoint stack has depth at most `m * t`.
* `exec_domDfsCondPush`: execution and stack-slot preservation for `domDfsCondPushCode`.
* `domDfsStep_restLR_props`: packages all combinatorial and validity invariants of the
  post-split stack `f.pushChildren rest`.

## Implementation notes

Multi-conjunct stack-slot memory assertions (`StackSlotHolds`) and 10+/12+ split lemmas
(`DomFrameSplitProps`, `DomStepSplitInv`) are packaged as documented `Prop`-valued `structure`s,
and `DomFrame` methods replace repeated inline `let mid`/`let L`/`let R`/`let restLR` bindings.
`ChanDomCtx.of_mem_regs_eq` takes a uniform preservation predicate on registers `< 18` rather than
a 15-conjunct tuple hypothesis.

## References

* [T. M. Chan, *All-Pairs Shortest Paths with Real Weights in O(n³ / log n) Time*][Chan2008]
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

open Cslib.WordRAM
open ChanDomReg
open scoped Finset

attribute [local wram_arith]
  chanKeyBase chanSortPermBase chanTmpPtsBase chanLevelBase chanStackBase

/-! ## Dominance DFS Frame Representation and Midpoint-Split Helpers -/

/-- One active frame on the explicit dominance-DFS stack: coordinate `c`, active slice `[l, r)`
in level array `c`, and ghost point list `pts` currently stored in that slice. -/
structure DomFrame where
  /-- Current dominance coordinate index `0 ≤ c < ds - 1`. -/
  c : ℕ
  /-- Left slice endpoint (inclusive). -/
  l : ℕ
  /-- Right slice endpoint (exclusive). -/
  r : ℕ
  /-- Ghost list of points stored in `[l, r)` at coordinate `c`. -/
  pts : List ℕ

/-- Midpoint `(f.l + f.r) / 2` where frame `f` is split. -/
@[expose] def DomFrame.mid (f : DomFrame) : ℕ := (f.l + f.r) / 2

/-- Left half of `f.pts` corresponding to `[f.l, f.mid)`. -/
@[expose] def DomFrame.leftPts (f : DomFrame) : List ℕ := f.pts.take (f.mid - f.l)

/-- Right half of `f.pts` corresponding to `[f.mid, f.r)`. -/
@[expose] def DomFrame.rightPts (f : DomFrame) : List ℕ := f.pts.drop (f.mid - f.l)

/-- Red points (`< t`) in the left half of `f`. -/
@[expose] def DomFrame.redPts (t : ℕ) (f : DomFrame) : List ℕ := domRedPts t f.l f.mid f.pts

/-- Blue points (`≥ t`) in the right half of `f`. -/
@[expose] def DomFrame.bluePts (t : ℕ) (f : DomFrame) : List ℕ := domBluePts t f.l f.mid f.pts

/-- Cross point list (`redPts ++ bluePts`) collected from the midpoint split of `f`. -/
@[expose] def DomFrame.crossPts (t : ℕ) (f : DomFrame) : List ℕ := f.redPts t ++ f.bluePts t

/-- Left half child frame on coordinate `f.c`. -/
@[expose] def DomFrame.leftFrame (f : DomFrame) : DomFrame := ⟨f.c, f.l, f.mid, f.leftPts⟩

/-- Right half child frame on coordinate `f.c`. -/
@[expose] def DomFrame.rightFrame (f : DomFrame) : DomFrame := ⟨f.c, f.mid, f.r, f.rightPts⟩

/-- Singleton list containing `f.leftFrame` when it has length `≥ 2`, else empty. -/
@[expose] def DomFrame.leftList (f : DomFrame) : List DomFrame :=
  if f.l + 1 < f.mid then [f.leftFrame] else []

/-- Singleton list containing `f.rightFrame` when it has length `≥ 2`, else empty. -/
@[expose] def DomFrame.rightList (f : DomFrame) : List DomFrame :=
  if f.mid + 1 < f.r then [f.rightFrame] else []

/-- Stack obtained by appending any nontrivial left/right midpoint sub-frames of `f` to `rest`. -/
@[expose] def DomFrame.pushChildren (rest : List DomFrame) (f : DomFrame) : List DomFrame :=
  rest ++ f.leftList ++ f.rightList

/-- Stack slot `idx` holds the three words `(f.c, f.l, f.r)` at `chanStackBase + 3 * idx`. -/
structure StackSlotHolds (work d t idx : ℕ) (f : DomFrame) (mem : ℕ → ℕ) : Prop where
  /-- Coordinate word at offset `0`. -/
  coord : mem (chanStackBase work d t + 3 * idx) = f.c
  /-- Left endpoint word at offset `1`. -/
  left : mem (chanStackBase work d t + 3 * idx + 1) = f.l
  /-- Right endpoint word at offset `2`. -/
  right : mem (chanStackBase work d t + 3 * idx + 2) = f.r

/-- Set of matching red–blue pairs `(a, b)` whose points both occur in `pts`. -/
@[expose] noncomputable def domFramePairs (I : ZeroTriangleInstance) (b0 ds : ℕ)
    (π pts : List ℕ) : Finset (Fin I.t × Fin I.t) :=
  open Classical in
  Finset.univ.filter fun p =>
    p.1.val ∈ pts ∧ I.t + p.2.val ∈ pts ∧ SlabPairMatches I b0 ds π p.1 p.2

/-- Properties of splitting a sorted nodup point list `pts` at prefix length `m`. -/
private structure DomFrameSplitProps (I : ZeroTriangleInstance) (M b0 ds c m : ℕ)
    (π pts : List ℕ) : Prop where
  /-- The prefix `pts.take m` has no duplicates. -/
  leftNodup : (pts.take m).Nodup
  /-- The suffix `pts.drop m` has no duplicates. -/
  rightNodup : (pts.drop m).Nodup
  /-- The collected cross list has no duplicates. -/
  crossNodup : ((pts.take m).filter (fun p => decide (p < I.t)) ++
    (pts.drop m).filter (fun p => !decide (p < I.t))).Nodup
  /-- The prefix remains sorted by coordinate `c`. -/
  leftSorted : (pts.take m).Pairwise
    (fun p q => domCoordKey I M b0 π c p ≤ domCoordKey I M b0 π c q)
  /-- The suffix remains sorted by coordinate `c`. -/
  rightSorted : (pts.drop m).Pairwise
    (fun p q => domCoordKey I M b0 π c p ≤ domCoordKey I M b0 π c q)
  /-- Every red–blue cross pair satisfies the coordinate `c` dominance inequality. -/
  crossKeyLe : ∀ a, a < I.t → a ∈ (pts.take m).filter (fun p => decide (p < I.t)) →
    ∀ b, b < I.t → I.t + b ∈ (pts.drop m).filter (fun p => !decide (p < I.t)) →
    domCoordKey I M b0 π c a ≤ domCoordKey I M b0 π c (I.t + b)
  /-- Left and right matching pair sets are disjoint. -/
  disjLR : Disjoint (domFramePairs I b0 ds π (pts.take m)) (domFramePairs I b0 ds π (pts.drop m))
  /-- Left and cross matching pair sets are disjoint. -/
  disjLC : Disjoint (domFramePairs I b0 ds π (pts.take m))
    (domFramePairs I b0 ds π ((pts.take m).filter (fun p => decide (p < I.t)) ++
      (pts.drop m).filter (fun p => !decide (p < I.t))))
  /-- Right and cross matching pair sets are disjoint. -/
  disjRC : Disjoint (domFramePairs I b0 ds π (pts.drop m))
    (domFramePairs I b0 ds π ((pts.take m).filter (fun p => decide (p < I.t)) ++
      (pts.drop m).filter (fun p => !decide (p < I.t))))
  /-- Matching pairs of `pts` decompose as the disjoint union of left, right, and cross pairs. -/
  unionEq : domFramePairs I b0 ds π pts =
    domFramePairs I b0 ds π (pts.take m) ∪ domFramePairs I b0 ds π (pts.drop m) ∪
      domFramePairs I b0 ds π ((pts.take m).filter (fun p => decide (p < I.t)) ++
        (pts.drop m).filter (fun p => !decide (p < I.t)))

/-- Splitting a sorted nodup list `pts` at index `m` partitions `domFramePairs` into three
disjoint pieces (left, right, and red–blue cross pairs). -/
private theorem domFramePairs_split {I : ZeroTriangleInstance} {M b0 ds c m : ℕ}
    {π pts : List ℕ} (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t)
    (hc_lt : c + 1 < ds) (hnd : pts.Nodup)
    (hAB : ∀ a b : Fin I.t, (I.wAB a b).natAbs ≤ M)
    (hBC : ∀ b c : Fin I.t, (I.wBC b c).natAbs ≤ M)
    (hpw : pts.Pairwise (fun p q => domCoordKey I M b0 π c p ≤ domCoordKey I M b0 π c q)) :
    DomFrameSplitProps I M b0 ds c m π pts := by
  set L := pts.take m
  set R := pts.drop m
  set redPts := L.filter (fun p => decide (p < I.t))
  set bluePts := R.filter (fun p => !decide (p < I.t))
  set crossPts := redPts ++ bluePts
  have hLR : L ++ R = pts := List.take_append_drop m pts
  obtain ⟨hL_nd, hR_nd, hLR_disj⟩ := List.nodup_append.mp (hLR.symm ▸ hnd)
  obtain ⟨hL_pw, hR_pw, hLR_pw⟩ := List.pairwise_append.mp (hLR.symm ▸ hpw)
  have hcross_nd : crossPts.Nodup := List.nodup_append.mpr ⟨hL_nd.filter _, hR_nd.filter _,
    fun a ha b hb => by
      simp only [redPts, bluePts, List.mem_filter, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
        Bool.not_true, decide_eq_false_iff_not] at ha hb
      omega⟩
  have hcross_key : ∀ a (ha : a < I.t), a ∈ redPts → ∀ b (hb : b < I.t), I.t + b ∈ bluePts →
      domCoordKey I M b0 π c a ≤ domCoordKey I M b0 π c (I.t + b) := fun a _ ha b _ hb =>
    hLR_pw a (List.mem_of_mem_filter ha) (I.t + b) (List.mem_of_mem_filter hb)
  have hno_RL : ∀ (a b : Fin I.t), a.val ∈ R → I.t + b.val ∈ L → ¬SlabPairMatches I b0 ds π a b :=
    fun a b haR hbL hmatch =>
      (domCoordKey_blue_le_red_iff
        (by
          have := (perm_range_getD_lt hπ_perm).2 c (by omega)
          omega)
        (by
          have := (perm_range_getD_lt hπ_perm).2 (c + 1) hc_lt
          omega)).mp
        (hLR_pw (I.t + b.val) hbL a.val haR)
        ((slabPairMatches_iff_forall_domCoordKey hπ_perm hb0_ds hAB hBC a b).mp hmatch c hc_lt)
  have hmem_cross_red : ∀ a : Fin I.t,
      a.val ∈ (pts.take m).filter (fun p => decide (p < I.t)) ++
        (pts.drop m).filter (fun p => !decide (p < I.t)) ↔ a.val ∈ pts.take m := fun a => by
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, a.isLt, and_true,
      not_true_eq_false, and_false, or_false]
  have hmem_cross_blue : ∀ b : Fin I.t,
      I.t + b.val ∈ (pts.take m).filter (fun p => decide (p < I.t)) ++
        (pts.drop m).filter (fun p => !decide (p < I.t)) ↔ I.t + b.val ∈ pts.drop m := fun b => by
    have hge : ¬(I.t + b.val < I.t) := by omega
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, hge, and_false,
      not_false_eq_true, and_true, false_or]
  refine ⟨hL_nd, hR_nd, hcross_nd, hL_pw, hR_pw, hcross_key,
    Finset.disjoint_left.mpr fun p hpL hpR => by
      simp only [domFramePairs, Finset.mem_filter] at hpL hpR
      obtain ⟨_, haL, _, _⟩ := hpL
      obtain ⟨_, haR, _, _⟩ := hpR
      exact hLR_disj p.1.val haL p.1.val haR rfl,
    Finset.disjoint_left.mpr fun p hpL hpC => by
      simp only [domFramePairs, Finset.mem_filter, hmem_cross_blue] at hpL hpC
      obtain ⟨_, _, hbL, _⟩ := hpL
      obtain ⟨_, _, hbC, _⟩ := hpC
      exact hLR_disj (I.t + p.2.val) hbL (I.t + p.2.val) hbC rfl,
    Finset.disjoint_left.mpr fun p hpR hpC => by
      simp only [domFramePairs, Finset.mem_filter, hmem_cross_red] at hpR hpC
      obtain ⟨_, haR, _, _⟩ := hpR
      obtain ⟨_, haC, _, _⟩ := hpC
      exact hLR_disj p.1.val haC p.1.val haR rfl, ?_⟩
  have hmem_pts : ∀ x, x ∈ pts ↔ x ∈ pts.take m ∨ x ∈ pts.drop m := fun x => by
    rw [← List.mem_append, List.take_append_drop]
  ext p
  simp only [domFramePairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    hmem_cross_red, hmem_cross_blue]
  rw [hmem_pts p.1.val, hmem_pts (I.t + p.2.val)]
  constructor
  · rintro ⟨haL | haR, hbL | hbR, hm⟩
    · exact Or.inl (Or.inl ⟨haL, hbL, hm⟩)
    · exact Or.inr ⟨haL, hbR, hm⟩
    · exact absurd hm (hno_RL p.1 p.2 haR hbL)
    · exact Or.inl (Or.inr ⟨haR, hbR, hm⟩)
  · rintro ((⟨ha, hb, hm⟩ | ⟨ha, hb, hm⟩) | ⟨ha, hb, hm⟩)
    · exact ⟨Or.inl ha, Or.inl hb, hm⟩
    · exact ⟨Or.inr ha, Or.inr hb, hm⟩
    · exact ⟨Or.inl ha, Or.inr hb, hm⟩

private theorem domFramePairs_eq_empty_of_length_le_one {I : ZeroTriangleInstance}
    {b0 ds : ℕ} {π pts : List ℕ} (hlen : pts.length ≤ 1) :
    domFramePairs I b0 ds π pts = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [domFramePairs, Finset.mem_filter] at hp
  obtain ⟨_, hp1, hp2, _⟩ := hp
  obtain ⟨i, hi, hai⟩ := List.getElem_of_mem hp1
  obtain ⟨j, hj, hbj⟩ := List.getElem_of_mem hp2
  have hij : i = j := by omega
  subst hij
  have hlt := p.1.isLt
  omega

/-- Every stack of pairwise interval-disjoint frames of length `≥ 2` across `m` coordinates has
depth at most `m * t`. -/
theorem domStack_length_le {m t : ℕ} (frames : List DomFrame)
    (hc_lt : ∀ f ∈ frames, f.c < m) (hlen : ∀ f ∈ frames, f.l + 2 ≤ f.r)
    (hr_le : ∀ f ∈ frames, f.r ≤ 2 * t)
    (hdisj : frames.Pairwise (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l)) :
    frames.length ≤ m * t := by
  have hpart : frames.length = ∑ c ∈ Finset.range m,
      (frames.filter (fun f => decide (f.c = c))).length := by
    clear hdisj hlen hr_le
    induction frames with
    | nil => simp
    | cons hd tl ih =>
      have hhd := hc_lt hd (List.mem_cons_self ..)
      rw [List.length_cons, ih (fun f hf => hc_lt f (List.mem_cons_of_mem _ hf))]
      simp only [List.filter_cons]
      have hsum_add : ∑ c ∈ Finset.range m,
          (if decide (hd.c = c) then hd :: tl.filter (fun f => decide (f.c = c))
            else tl.filter (fun f => decide (f.c = c))).length =
          ∑ c ∈ Finset.range m, ((tl.filter (fun f => decide (f.c = c))).length +
            if hd.c = c then 1 else 0) :=
        Finset.sum_congr rfl fun c _ => by by_cases h : hd.c = c <;> simp [h]
      rw [hsum_add, Finset.sum_add_distrib, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_range.mpr hhd)]
  have hlevel : ∀ c < m, (frames.filter (fun f => decide (f.c = c))).length ≤ t := by
    intro c _
    set L := frames.filter (fun f => decide (f.c = c))
    have hL_len : ∀ i : Fin L.length, L[i].l + 2 ≤ L[i].r := fun i =>
      hlen _ (List.mem_of_mem_filter (List.getElem_mem i.isLt))
    have hL_rle : ∀ i : Fin L.length, L[i].r ≤ 2 * t := fun i =>
      hr_le _ (List.mem_of_mem_filter (List.getElem_mem i.isLt))
    have hL_disj : ∀ i j : Fin L.length, i ≠ j →
        Disjoint (Finset.Ico L[i].l L[i].r) (Finset.Ico L[j].l L[j].r) := by
      have hpwL : L.Pairwise (fun f₁ f₂ => f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l) := by
        refine (hdisj.filter _).imp_of_mem fun {a b} ha hb hab => ?_
        have ha' : a.c = c := by simpa using (List.mem_filter.mp ha).2
        have hb' : b.c = c := by simpa using (List.mem_filter.mp hb).2
        exact hab (ha'.trans hb'.symm)
      intro i j hij
      refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
      simp only [Finset.mem_Ico, Fin.getElem_fin] at hxi hxj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · rcases List.pairwise_iff_getElem.mp hpwL i.val j.val i.isLt j.isLt hlt with h | h <;> omega
      · rcases List.pairwise_iff_getElem.mp hpwL j.val i.val j.isLt i.isLt hgt with h | h <;> omega
    have hsum : ∑ i : Fin L.length, (Finset.Ico L[i].l L[i].r).card ≤ 2 * t := by
      rw [← Finset.card_biUnion (fun i _ j _ hij => hL_disj i j hij)]
      calc (Finset.univ.biUnion fun i : Fin L.length => Finset.Ico L[i].l L[i].r).card
          ≤ (Finset.range (2 * t)).card := Finset.card_le_card fun x hx => by
            simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_Ico, true_and,
              Finset.mem_range] at hx ⊢
            obtain ⟨i, _, hxr⟩ := hx
            exact lt_of_lt_of_le hxr (hL_rle i)
        _ = 2 * t := Finset.card_range _
    have hlb : 2 * L.length ≤ ∑ i : Fin L.length, (Finset.Ico L[i].l L[i].r).card := by
      calc 2 * L.length = ∑ _i : Fin L.length, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ i : Fin L.length, (Finset.Ico L[i].l L[i].r).card := Finset.sum_le_sum fun i _ => by
            rw [Nat.card_Ico]
            have := hL_len i
            omega
    omega
  rw [hpart]
  calc ∑ c ∈ Finset.range m, (frames.filter (fun f => decide (f.c = c))).length
      ≤ ∑ _c ∈ Finset.range m, t := Finset.sum_le_sum fun c hc => hlevel c (Finset.mem_range.mp hc)
    _ = m * t := by simp

/-! ## Dominance DFS Context, Stack Invariant, and Potential -/

/-- Persistent register and read-only memory context throughout a dominance-DFS run for slab
`[b0, b0 + ds)` and permutation `π`. -/
structure ChanDomCtx (I : ZeroTriangleInstance) (bAB bBC bAC M work d b0 ds : ℕ)
    (π : List ℕ) (s : Data 44) : Prop where
  /-- Encoded `wAB`, `wBC`, `wAC` matrices and magnitude bounds `≤ M`. -/
  mat : MatrixMem I bAB bBC bAC M s.mem
  /-- Current slab permutation `π` stored at `work[0..ds)`. -/
  π_hold : Block.HoldsList work π s.mem
  /-- `zT = I.t`. -/
  rT : s.regs zT = I.t
  /-- `zBaseAB = bAB`. -/
  rAB : s.regs zBaseAB = bAB
  /-- `zBaseBC = bBC`. -/
  rBC : s.regs zBaseBC = bBC
  /-- `zBaseAC = bAC`. -/
  rAC : s.regs zBaseAC = bAC
  /-- `zM = M`. -/
  rM : s.regs zM = M
  /-- `zWork = work`. -/
  rWork : s.regs zWork = work
  /-- `zD = d`. -/
  rD : s.regs zD = d
  /-- `zB0 = b0`. -/
  rB0 : s.regs zB0 = b0
  /-- `zDs = ds`. -/
  rDs : s.regs zDs = ds
  /-- `zMCoord = ds - 1`. -/
  rMCoord : s.regs zMCoord = ds - 1
  /-- `zZero = 0`. -/
  rZero : s.regs zZero = 0
  /-- `zOne = 1`. -/
  rOne : s.regs zOne = 1
  /-- `zTwo = 2`. -/
  rTwo : s.regs zTwo = 2
  /-- `zTwoM = 2 * M`. -/
  rTwoM : s.regs zTwoM = 2 * M
  /-- `zThreeM = 3 * M`. -/
  rThreeM : s.regs zThreeM = 3 * M
  /-- Answer accumulator stays Boolean (`0` or `1`). -/
  ans_le : s.regs zAns ≤ 1

/-- Transfers `ChanDomCtx` across any transition preserving memory below `work + d`, context
registers `< 18` other than `zAns`, and the Boolean answer bound. -/
theorem ChanDomCtx.of_mem_regs_eq {I : ZeroTriangleInstance} {bAB bBC bAC M work d b0 ds : ℕ}
    {π : List ℕ} {s s' : Data 44} (h : ChanDomCtx I bAB bBC bAC M work d b0 ds π s)
    (hmem_lt : ∀ a < work + d, s'.mem a = s.mem a)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hπ_len : π.length ≤ d)
    (hregs : ∀ i : Fin 44, i.val < 18 → i ≠ zAns → s'.regs i = s.regs i)
    (hans : s'.regs zAns ≤ 1) : ChanDomCtx I bAB bBC bAC M work d b0 ds π s' where
  mat :=
    { ab := fun a b => by
        have := List.mul_add_lt_sq a.isLt b.isLt
        have := hdisj.ab
        rw [hmem_lt _ (by omega)]
        exact h.mat.ab a b
      bc := fun b c => by
        have := List.mul_add_lt_sq b.isLt c.isLt
        have := hdisj.bc
        rw [hmem_lt _ (by omega)]
        exact h.mat.bc b c
      ac := fun a c => by
        have := List.mul_add_lt_sq a.isLt c.isLt
        have := hdisj.ac
        rw [hmem_lt _ (by omega)]
        exact h.mat.ac a c
      boundAB := h.mat.boundAB
      boundBC := h.mat.boundBC
      boundAC := h.mat.boundAC }
  π_hold := fun q => by
    dsimp only [Block.read]
    have hql : q.val < π.length := q.isLt
    rw [hmem_lt _ (by omega)]
    exact h.π_hold q
  rT := (hregs zT (by decide) (by decide)).trans h.rT
  rAB := (hregs zBaseAB (by decide) (by decide)).trans h.rAB
  rBC := (hregs zBaseBC (by decide) (by decide)).trans h.rBC
  rAC := (hregs zBaseAC (by decide) (by decide)).trans h.rAC
  rM := (hregs zM (by decide) (by decide)).trans h.rM
  rWork := (hregs zWork (by decide) (by decide)).trans h.rWork
  rD := (hregs zD (by decide) (by decide)).trans h.rD
  rB0 := (hregs zB0 (by decide) (by decide)).trans h.rB0
  rDs := (hregs zDs (by decide) (by decide)).trans h.rDs
  rMCoord := (hregs zMCoord (by decide) (by decide)).trans h.rMCoord
  rZero := (hregs zZero (by decide) (by decide)).trans h.rZero
  rOne := (hregs zOne (by decide) (by decide)).trans h.rOne
  rTwo := (hregs zTwo (by decide) (by decide)).trans h.rTwo
  rTwoM := (hregs zTwoM (by decide) (by decide)).trans h.rTwoM
  rThreeM := (hregs zThreeM (by decide) (by decide)).trans h.rThreeM
  ans_le := hans

/-- Validity invariant for an individual frame `f` stored at level `f.c` in memory `mem`. -/
structure DomFrameValid (I : ZeroTriangleInstance) (M work d b0 ds : ℕ) (π : List ℕ)
    (f : DomFrame) (mem : ℕ → ℕ) : Prop where
  /-- Active coordinate is strictly below `ds - 1`. -/
  c_lt : f.c < ds - 1
  /-- Slice has at least `2` points. -/
  len_ge : f.l + 2 ≤ f.r
  /-- Slice stays within `[0, 2 * I.t)`. -/
  r_le : f.r ≤ 2 * I.t
  /-- Ghost list length matches the slice length `f.r - f.l`. -/
  pts_len : f.pts.length = f.r - f.l
  /-- Level memory `[chanLevelBase + f.c * (2 * I.t) + f.l ..)` holds `f.pts`. -/
  holds : Block.HoldsList (chanLevelBase work d I.t + f.c * (2 * I.t) + f.l) f.pts mem
  /-- Points in `f.pts` are duplicate-free. -/
  nodup : f.pts.Nodup
  /-- Every point index in `f.pts` is `< 2 * I.t`. -/
  lt_two_t : ∀ p ∈ f.pts, p < 2 * I.t
  /-- `f.pts` is sorted by coordinate `f.c`. -/
  sorted : f.pts.Pairwise (fun p q => domCoordKey I M b0 π f.c p ≤ domCoordKey I M b0 π f.c q)
  /-- Every red–blue pair in `f.pts` already satisfies all earlier coordinates `r' < f.c`. -/
  pre_dom : ∀ a, a < I.t → a ∈ f.pts → ∀ b, b < I.t → I.t + b ∈ f.pts →
    ∀ r' < f.c, domCoordKey I M b0 π r' a ≤ domCoordKey I M b0 π r' (I.t + b)

/-- Memory footprint modified during a dominance-DFS execution (keys, sort scratch, level arrays,
and explicit stack). -/
abbrev chanDfsFootprint (work d t : ℕ) : Finset ℕ :=
  (Block.mk (chanKeyBase work d) (6 * t + d * (2 * t) + 3 * d * t)).footprint

/-- Union of matching pairs across all frames currently on the stack. -/
@[expose] noncomputable def stackPairs (I : ZeroTriangleInstance) (b0 ds : ℕ) (π : List ℕ) :
    List DomFrame → Finset (Fin I.t × Fin I.t)
  | [] => ∅
  | f :: fs => domFramePairs I b0 ds π f.pts ∪ stackPairs I b0 ds π fs

/-- `stackPairs` distributes over list append. -/
theorem stackPairs_append (I : ZeroTriangleInstance) (b0 ds : ℕ) (π : List ℕ)
    (fs₁ fs₂ : List DomFrame) :
    stackPairs I b0 ds π (fs₁ ++ fs₂) = stackPairs I b0 ds π fs₁ ∪ stackPairs I b0 ds π fs₂ := by
  induction fs₁ with
  | nil => simp [stackPairs]
  | cons hd tl ih => simp [stackPairs, ih, Finset.union_assoc]

/-- Pairwise disjointness of `domFramePairs` across all frames on the stack. -/
@[expose] def stackPairsDisjoint (I : ZeroTriangleInstance) (b0 ds : ℕ) (π : List ℕ)
    (frames : List DomFrame) : Prop :=
  frames.Pairwise (fun f₁ f₂ => Disjoint (domFramePairs I b0 ds π f₁.pts)
    (domFramePairs I b0 ds π f₂.pts))

/-- Membership characterization for `stackPairs`. -/
theorem mem_stackPairs_iff {I : ZeroTriangleInstance} {b0 ds : ℕ} {π : List ℕ}
    {gs : List DomFrame} {p : Fin I.t × Fin I.t} :
    p ∈ stackPairs I b0 ds π gs ↔ ∃ g ∈ gs, p ∈ domFramePairs I b0 ds π g.pts := by
  induction gs with
  | nil => simp [stackPairs]
  | cons g tl ih => simp [stackPairs, ih]

/-- Per-point sorting/splitting work coefficient in `domFramePot`. -/
abbrev chanDomRecCoeff (t : ℕ) : ℕ := 90 * (Nat.log 2 (2 * t) + 1) + 150

/-- Per-pair base-case binary-search work coefficient in `domFramePot`. -/
abbrev chanDomBSearchCoeff (ds : ℕ) : ℕ := 40 * (Nat.log 2 ds + 1) + 70

/-- Potential of a single active dominance-DFS frame `f`. -/
@[expose] noncomputable def domFramePot (I : ZeroTriangleInstance) (b0 ds : ℕ) (π : List ℕ)
    (f : DomFrame) : ℕ :=
  chanDomRecCoeff I.t * (f.r - f.l) * domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l)) +
    chanDomBSearchCoeff ds * (domFramePairs I b0 ds π f.pts).card

/-- Total potential of a dominance-DFS frame stack. -/
@[expose] noncomputable def domStackPot (I : ZeroTriangleInstance) (b0 ds : ℕ) (π : List ℕ)
    (frames : List DomFrame) : ℕ :=
  (frames.map (domFramePot I b0 ds π)).sum

/-- Complete loop invariant for the explicit-stack dominance DFS (`domDfsLoopCode`). -/
structure DomStackInv (I : ZeroTriangleInstance) (bAB bBC bAC M work d b0 ds initAns : ℕ)
    (π : List ℕ) (xmem : ℕ → ℕ) (st : List DomFrame × Finset (Fin I.t × Fin I.t))
    (s : Data 44) : Prop where
  /-- Persistent registers and read-only matrix/permutation memory. -/
  ctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π s
  /-- Memory writes stay inside `chanDfsFootprint`. -/
  mod : Modifies (chanDfsFootprint work d I.t) xmem s.mem
  /-- Hardware stack pointer `zSp` equals the ghost frame count. -/
  sp_eq : s.regs zSp = st.1.length
  /-- Every active stack slot `idx < st.1.length` holds its frame triple. -/
  stack_mem : ∀ idx (hidx : idx < st.1.length), StackSlotHolds work d I.t idx st.1[idx] s.mem
  /-- Coordinates along the stack are non-decreasing from bottom to top. -/
  mono_c : st.1.Pairwise (fun f₁ f₂ => f₁.c ≤ f₂.c)
  /-- Frames at the same coordinate occupy disjoint index intervals. -/
  disj_lvl : st.1.Pairwise (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l)
  /-- Every frame on the stack satisfies `DomFrameValid`. -/
  frames_valid : ∀ f ∈ st.1, DomFrameValid I M work d b0 ds π f s.mem
  /-- Matching pair sets of distinct stack frames are pairwise disjoint. -/
  pairs_disj : stackPairsDisjoint I b0 ds π st.1
  /-- Completed pairs `st.2` are disjoint from pending stack pairs. -/
  done_disj : Disjoint st.2 (stackPairs I b0 ds π st.1)
  /-- Completed and pending pairs partition all matching pairs in `[0, 2 * I.t)`. -/
  pairs_cover : st.2 ∪ stackPairs I b0 ds π st.1 =
    domFramePairs I b0 ds π (List.range (2 * I.t))
  /-- `zAns = 1` iff `initAns = 1` or some completed pair has a zero-triangle hit in the slab. -/
  ans_iff : s.regs zAns = 1 ↔ initAns = 1 ∨ ∃ p ∈ st.2, SlabHasHit I b0 ds p.1 p.2

/-- Transfers `DomFrameValid` across any memory transition agreeing on the frame's slice. -/
theorem domFrameValid_of_mem_eq {I : ZeroTriangleInstance} {M work d b0 ds : ℕ}
    {π : List ℕ} {f : DomFrame} {m₁ m₂ : ℕ → ℕ}
    (hf : DomFrameValid I M work d b0 ds π f m₁)
    (heq : ∀ q < f.r - f.l, m₂ (chanLevelBase work d I.t + f.c * (2 * I.t) + f.l + q) =
      m₁ (chanLevelBase work d I.t + f.c * (2 * I.t) + f.l + q)) :
    DomFrameValid I M work d b0 ds π f m₂ :=
  ⟨hf.c_lt, hf.len_ge, hf.r_le, hf.pts_len, fun q => by
    dsimp only [Block.read]
    have hq_lt : q.val < f.r - f.l := hf.pts_len ▸ q.isLt
    rw [heq q.val hq_lt]
    exact hf.holds q,
    hf.nodup, hf.lt_two_t, hf.sorted, hf.pre_dom⟩

/-- Executing `domDfsCondPushCode` appends `[fNew]` to `fs` iff `lv + 1 < rv` within `19` steps. -/
theorem exec_domDfsCondPush {w work d t c lv rv : ℕ} {rl rr : Fin 44}
    {fs : List DomFrame} {fNew : DomFrame} (x : Data 44)
    (hrl : rl.val < 26) (hrr : rr.val < 26)
    (hfc : fNew.c = c) (hfl : fNew.l = lv) (hfr : fNew.r = rv)
    (hT : x.regs zT = t) (hwork : x.regs zWork = work) (hD : x.regs zD = d)
    (ho : x.regs zOne = 1) (hSp : x.regs zSp = fs.length)
    (hc : x.regs zCoord = c) (hl : x.regs rl = lv) (hr : x.regs rr = rv)
    (hsm : ∀ idx (hidx : idx < fs.length), StackSlotHolds work d t idx fs[idx] x.mem)
    (hlen : lv + 1 < rv → fs.length < d * t)
    (hfit : Fits w (chanStackBase work d t + 3 * d * t + 4))
    (hfit_l1 : Fits w (lv + 1)) :
    ∃ y, ExecWithin w (domDfsCondPushCode rl rr) x y 19 ∧
      Modifies (Block.mk (chanStackBase work d t) (3 * d * t)).footprint x.mem y.mem ∧
      y.regs zSp = (fs ++ if lv + 1 < rv then [fNew] else []).length ∧
      (∀ idx (hidx : idx < (fs ++ if lv + 1 < rv then [fNew] else []).length),
        StackSlotHolds work d t idx (fs ++ if lv + 1 < rv then [fNew] else [])[idx] y.mem) ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zSp → y.regs i = x.regs i := by
  refine WP.exists_execWithin ?_
  unfold domDfsCondPushCode
  have hne4 {q : Fin 44} (hq : q.val < 26) : q ≠ zS4 := ne_of_lt_26_le hq (by decide)
  have hne0 {q : Fin 44} (hq : q.val < 26) : q ≠ zS0 := ne_of_lt_26_le hq (by decide)
  have hrl4 : rl ≠ zS4 := hne4 hrl
  have hrr4 : rr ≠ zS4 := hne4 hrr
  by_cases hcond : lv + 1 < rv
  · wram_exec [hl, ho, hr, hcond, hfit_l1]
    have hlt_dt : fs.length < d * t := hlen hcond
    have h3dt : 3 * d * t = 3 * (d * t) := Nat.mul_assoc 3 d t
    wram_call exec_domDfsPushCode [hT, hwork, hD, ho, hSp, hc, hl, hr]
      with y ⟨hy_mod, hm0, hm1, hm2, hy_sp, hy_reg⟩
    refine ⟨by omega, by mem_frame, by simp [hcond, hy_sp], fun idx hidx => ?_, fun i hi hne => ?_⟩
    · simp only [hcond, ↓reduceIte] at hidx ⊢
      by_cases hlt : idx < fs.length
      · simp only [List.getElem_append_left hlt]
        have hslot := hsm idx hlt
        refine ⟨?_, ?_, ?_⟩
        · have := hslot.coord
          mem_frame
        · have := hslot.left
          mem_frame
        · have := hslot.right
          mem_frame
      · have heq : idx = fs.length := by
          simp only [List.length_append, List.length_singleton] at hidx
          omega
        subst heq
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
        exact ⟨hm0.trans hfc.symm, hm1.trans hfl.symm, hm2.trans hfr.symm⟩
    · have hi4 := hne4 hi
      regs_frame
  · wram_exec [hl, ho, hr, hcond, hfit_l1]
    refine ⟨by mem_frame, ?_, fun idx hidx => ?_, fun i hi hne => ?_⟩
    · simp only [hcond, ↓reduceIte, List.length_append, List.length_nil, Nat.add_zero]
      regs_frame
    · simp only [hcond, ↓reduceIte, List.append_nil] at hidx ⊢
      have hslot := hsm idx hidx
      refine ⟨?_, ?_, ?_⟩
      · have := hslot.coord
        mem_frame
      · have := hslot.left
        mem_frame
      · have := hslot.right
        mem_frame
    · have hi4 := hne4 hi
      have hi0 := hne0 hi
      regs_frame

/-! ## Midpoint-Split Stack Preservation and Potential Decomposition -/

private theorem pairwise_append_ite_two {α : Type*} {R : α → α → Prop} {xs : List α}
    {p₁ p₂ : Prop} [Decidable p₁] [Decidable p₂] {a b : α}
    (hxs : xs.Pairwise R) (ha : p₁ → ∀ x ∈ xs, R x a) (hb : p₂ → ∀ x ∈ xs, R x b)
    (hab : p₁ → p₂ → R a b) :
    (xs ++ (if p₁ then [a] else []) ++ (if p₂ then [b] else [])).Pairwise R := by
  split_ifs <;> simp only [List.append_nil, List.pairwise_append, List.pairwise_singleton,
    List.mem_append, List.mem_singleton, forall_eq, true_and]
  · exact ⟨⟨hxs, fun x hx => ha ‹_› x hx⟩, fun x hx => hx.elim (hb ‹_› x) (· ▸ hab ‹_› ‹_›)⟩
  · exact ⟨hxs, fun x hx => ha ‹_› x hx⟩
  · exact ⟨hxs, fun x hx => hb ‹_› x hx⟩
  · exact hxs

private theorem forall_mem_append_ite_two {α : Type*} {P : α → Prop} {xs : List α}
    {p₁ p₂ : Prop} [Decidable p₁] [Decidable p₂] {a b : α}
    (hxs : ∀ x ∈ xs, P x) (ha : p₁ → P a) (hb : p₂ → P b) :
    ∀ x ∈ xs ++ (if p₁ then [a] else []) ++ (if p₂ then [b] else []), P x := by
  intro x hx
  split_ifs at hx <;> simp only [List.append_nil, List.mem_append, List.mem_singleton] at hx
  · rcases hx with (h | rfl) | rfl
    · exact hxs x h
    · exact ha ‹_›
    · exact hb ‹_›
  · rcases hx with h | rfl
    · exact hxs x h
    · exact ha ‹_›
  · rcases hx with h | rfl
    · exact hxs x h
    · exact hb ‹_›
  · exact hxs x hx

private theorem domDfsStep_half_pot_le {I : ZeroTriangleInstance} {b0 ds : ℕ} {π : List ℕ}
    {f : DomFrame} (hsz : f.l + 2 ≤ f.r) :
    (f.leftList.map (domFramePot I b0 ds π)).sum +
      (f.rightList.map (domFramePot I b0 ds π)).sum ≤
      chanDomRecCoeff I.t * (f.r - f.l) *
          domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) +
        chanDomBSearchCoeff ds *
          ((domFramePairs I b0 ds π f.leftPts).card +
            (domFramePairs I b0 ds π f.rightPts).card) := by
  set mid := f.mid
  set Brec := chanDomRecCoeff I.t
  set Cbs := chanDomBSearchCoeff ds
  have hhalf (a b : ℕ) (P : List ℕ) (hc : Nat.clog 2 (b - a) ≤ Nat.clog 2 (f.r - f.l) - 1) :
      ((if a + 1 < b then [(⟨f.c, a, b, P⟩ : DomFrame)] else []).map
        (domFramePot I b0 ds π)).sum ≤
        Brec * (b - a) * domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) +
          Cbs * (domFramePairs I b0 ds π P).card := by
    split_ifs
    · simp only [List.map_singleton, List.sum_singleton, domFramePot]
      have hmul := Nat.mul_le_mul_left (Brec * (b - a))
        (domPot_mono_right (rem := ds - 1 - f.c) hc)
      dsimp only [Brec, Cbs] at hmul ⊢
      omega
    · simp
  have hL_pot := hhalf f.l mid f.leftPts (by
    have hdiv := Nat.clog_add_one_le_of_le_div (b := 2) (n := f.r - f.l) (by decide) (by omega)
      (by
        dsimp only [mid, DomFrame.mid]
        omega : mid - f.l ≤ (f.r - f.l + 2 - 1) / 2)
    omega)
  have hR_pot := hhalf mid f.r f.rightPts (by
    have hdiv := Nat.clog_add_one_le_of_le_div (b := 2) (n := f.r - f.l) (by decide) (by omega)
      (by
        dsimp only [mid, DomFrame.mid]
        omega : f.r - mid ≤ (f.r - f.l + 2 - 1) / 2)
    omega)
  have hsub_add : (mid - f.l) + (f.r - mid) = f.r - f.l := by
    dsimp only [mid, DomFrame.mid]
    omega
  have hsum_eq : Brec * (mid - f.l) * domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) +
      Brec * (f.r - mid) * domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) =
      Brec * (f.r - f.l) * domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) := by
    rw [← hsub_add]
    ring
  have hmul_c : Cbs * (domFramePairs I b0 ds π f.leftPts).card +
      Cbs * (domFramePairs I b0 ds π f.rightPts).card =
      Cbs * ((domFramePairs I b0 ds π f.leftPts).card +
        (domFramePairs I b0 ds π f.rightPts).card) := by ring
  dsimp only [DomFrame.leftList, DomFrame.rightList, DomFrame.leftFrame, DomFrame.rightFrame,
    Brec, Cbs] at hL_pot hR_pot hsum_eq hmul_c ⊢
  linarith

/-- Bundled combinatorial, validity, and potential invariants of the stack `f.pushChildren rest`
obtained by popping `f` from `rest ++ [f]` and pushing its nontrivial midpoint halves. -/
structure DomStepSplitInv (I : ZeroTriangleInstance) (M work d b0 ds : ℕ) (π : List ℕ)
    (mem : ℕ → ℕ) (rest : List DomFrame) (f : DomFrame)
    (done : Finset (Fin I.t × Fin I.t)) : Prop where
  /-- The collected cross point list has no duplicates. -/
  crossNodup : (f.crossPts I.t).Nodup
  /-- Every red–blue cross pair satisfies coordinate `f.c`. -/
  crossKeyLe : ∀ a, a < I.t → a ∈ f.redPts I.t → ∀ b, b < I.t → I.t + b ∈ f.bluePts I.t →
    domCoordKey I M b0 π f.c a ≤ domCoordKey I M b0 π f.c (I.t + b)
  /-- Coordinates along `f.pushChildren rest` remain non-decreasing. -/
  monoC : (f.pushChildren rest).Pairwise (fun f₁ f₂ => f₁.c ≤ f₂.c)
  /-- Same-coordinate frames in `f.pushChildren rest` occupy disjoint intervals. -/
  disjLvl : (f.pushChildren rest).Pairwise
    (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l)
  /-- Every frame in `f.pushChildren rest` has coordinate `≤ f.c`. -/
  coordLe : ∀ g ∈ f.pushChildren rest, g.c ≤ f.c
  /-- Every frame in `f.pushChildren rest` satisfies `DomFrameValid` in `mem`. -/
  framesValid : ∀ g ∈ f.pushChildren rest, DomFrameValid I M work d b0 ds π g mem
  /-- Matching pair sets across `f.pushChildren rest` are pairwise disjoint. -/
  pairsDisj : stackPairsDisjoint I b0 ds π (f.pushChildren rest)
  /-- Completed pairs remain disjoint from `f.pushChildren rest`. -/
  doneDisj : Disjoint done (stackPairs I b0 ds π (f.pushChildren rest))
  /-- Pending pairs of `f.pushChildren rest` are disjoint from the cross pairs of `f`. -/
  crossDisj : Disjoint (stackPairs I b0 ds π (f.pushChildren rest))
    (domFramePairs I b0 ds π (f.crossPts I.t))
  /-- Total pending pairs of `rest ++ [f]` split into `f.pushChildren rest` and cross pairs. -/
  stackPairsEq : stackPairs I b0 ds π (rest ++ [f]) =
    stackPairs I b0 ds π (f.pushChildren rest) ∪ domFramePairs I b0 ds π (f.crossPts I.t)
  /-- Cardinality decomposition of `domFramePairs` for `f`. -/
  cardSplit : (domFramePairs I b0 ds π f.pts).card =
    (domFramePairs I b0 ds π f.leftPts).card + (domFramePairs I b0 ds π f.rightPts).card +
      (domFramePairs I b0 ds π (f.crossPts I.t)).card
  /-- Upper bound on the sum of potentials of the left and right half sub-frames. -/
  halfPotLe : (f.leftList.map (domFramePot I b0 ds π)).sum +
      (f.rightList.map (domFramePot I b0 ds π)).sum ≤
    chanDomRecCoeff I.t * (f.r - f.l) *
        domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) +
      chanDomBSearchCoeff ds *
        ((domFramePairs I b0 ds π f.leftPts).card + (domFramePairs I b0 ds π f.rightPts).card)

/-- Establishes `DomStepSplitInv` for `f.pushChildren rest` when popping `f` from `rest ++ [f]`. -/
theorem domDfsStep_restLR_props {I : ZeroTriangleInstance} {M work d b0 ds : ℕ}
    {π : List ℕ} {mem : ℕ → ℕ} {rest : List DomFrame} {f : DomFrame}
    {done : Finset (Fin I.t × Fin I.t)}
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t)
    (hAB : ∀ a b : Fin I.t, (I.wAB a b).natAbs ≤ M)
    (hBC : ∀ b c : Fin I.t, (I.wBC b c).natAbs ≤ M)
    (hf_val : DomFrameValid I M work d b0 ds π f mem)
    (hrest_val : ∀ g ∈ rest, DomFrameValid I M work d b0 ds π g mem)
    (hmono : (rest ++ [f]).Pairwise (fun f₁ f₂ => f₁.c ≤ f₂.c))
    (hdisj : (rest ++ [f]).Pairwise (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l))
    (hpdisj : stackPairsDisjoint I b0 ds π (rest ++ [f]))
    (hddisj : Disjoint done (stackPairs I b0 ds π (rest ++ [f]))) :
    DomStepSplitInv I M work d b0 ds π mem rest f done := by
  set mid := f.mid
  set L := f.leftPts
  set R := f.rightPts
  have hord : f.l < mid ∧ mid < f.r := by
    have := hf_val.len_ge
    dsimp only [mid, DomFrame.mid]
    omega
  have hL_len : L.length = mid - f.l := by
    simp only [L, DomFrame.leftPts, List.length_take, hf_val.pts_len]
    omega
  have hR_len : R.length = f.r - mid := by
    simp only [R, DomFrame.rightPts, List.length_drop, hf_val.pts_len]
    omega
  -- Phase 1: apply the pure midpoint-split partition lemma to `f.pts`.
  have hc_lt' : f.c + 1 < ds := by
    have := hf_val.c_lt
    omega
  have hsp := domFramePairs_split hπ_perm hb0_ds hc_lt' hf_val.nodup
    hAB hBC hf_val.sorted (m := mid - f.l)
  obtain ⟨hmono_rest, _, hmono_f⟩ := List.pairwise_append.mp hmono
  obtain ⟨hdisj_rest, _, hdisj_f⟩ := List.pairwise_append.mp hdisj
  obtain ⟨hpdisj_rest, _, hpdisj_f⟩ := List.pairwise_append.mp hpdisj
  have hrest_c_le : ∀ g ∈ rest, g.c ≤ f.c := fun g hg =>
    hmono_f g hg f (List.mem_singleton_self _)
  have hrest_disj_f : ∀ g ∈ rest, g.c = f.c → g.r ≤ f.l ∨ f.r ≤ g.l := fun g hg =>
    hdisj_f g hg f (List.mem_singleton_self _)
  -- Phase 2: validate the left and right half sub-frames when nontrivial.
  have hL_val (h1 : f.l + 1 < mid) : DomFrameValid I M work d b0 ds π f.leftFrame mem :=
    ⟨hf_val.c_lt, h1, Nat.le_trans (le_of_lt hord.2) hf_val.r_le, hL_len, fun q => by
        have hq : q.val < (f.pts.take (f.mid - f.l)).length := q.isLt
        have hq_pts : q.val < f.pts.length := by
          have := hf_val.pts_len
          dsimp only [L, DomFrame.leftPts, mid] at hL_len
          omega
        change mem (chanLevelBase work d I.t + f.c * (2 * I.t) + f.l + q.val) =
          (f.pts.take (f.mid - f.l))[q.val]'hq
        rw [List.getElem_take]
        exact hf_val.holds.get q.val hq_pts,
      hsp.leftNodup, fun p hp => hf_val.lt_two_t p (List.mem_of_mem_take hp), hsp.leftSorted,
      fun a ha haL b hb hbL r' hr' =>
        hf_val.pre_dom a ha (List.mem_of_mem_take haL) b hb (List.mem_of_mem_take hbL) r' hr'⟩
  have hR_val (h2 : mid + 1 < f.r) : DomFrameValid I M work d b0 ds π f.rightFrame mem :=
    ⟨hf_val.c_lt, h2, hf_val.r_le, hR_len, fun q => by
        have hq : q.val < (f.pts.drop (f.mid - f.l)).length := q.isLt
        have hq_pts : mid - f.l + q.val < f.pts.length := by
          have := hf_val.pts_len
          dsimp only [R, DomFrame.rightPts, mid] at hR_len
          omega
        have hq' := hf_val.holds.get (mid - f.l + q.val) hq_pts
        have haddr : chanLevelBase work d I.t + f.c * (2 * I.t) + f.l + (mid - f.l + q.val) =
            chanLevelBase work d I.t + f.c * (2 * I.t) + f.mid + q.val := by
          dsimp only [mid]
          omega
        rw [haddr] at hq'
        change mem (chanLevelBase work d I.t + f.c * (2 * I.t) + f.mid + q.val) =
          (f.pts.drop (f.mid - f.l))[q.val]'hq
        rw [List.getElem_drop]
        exact hq',
      hsp.rightNodup, fun p hp => hf_val.lt_two_t p (List.mem_of_mem_drop hp), hsp.rightSorted,
      fun a ha haR b hb hbR r' hr' =>
        hf_val.pre_dom a ha (List.mem_of_mem_drop haR) b hb (List.mem_of_mem_drop hbR) r' hr'⟩
  -- Phase 3: relate `stackPairs` before and after replacing `f` with its nontrivial halves.
  have hsp_ite {g : DomFrame} {cond : Prop} [Decidable cond] (hlo : ¬cond → g.pts.length ≤ 1) :
      stackPairs I b0 ds π (if cond then [g] else []) = domFramePairs I b0 ds π g.pts := by
    split_ifs with h
    · simp [stackPairs]
    · simp [stackPairs, domFramePairs_eq_empty_of_length_le_one (hlo h)]
  have hsp_st : stackPairs I b0 ds π (rest ++ [f]) =
      stackPairs I b0 ds π rest ∪ domFramePairs I b0 ds π f.pts := by
    simp [stackPairs_append, stackPairs]
  have hsp_LR : stackPairs I b0 ds π (f.pushChildren rest) =
      stackPairs I b0 ds π rest ∪ domFramePairs I b0 ds π L ∪ domFramePairs I b0 ds π R := by
    simp only [DomFrame.pushChildren, DomFrame.leftList, DomFrame.rightList, stackPairs_append,
      hsp_ite (g := f.leftFrame) (cond := f.l + 1 < f.mid)
        (fun h => by
          change L.length ≤ 1
          dsimp only [mid] at hL_len
          omega),
      hsp_ite (g := f.rightFrame) (cond := f.mid + 1 < f.r)
        (fun h => by
          change R.length ≤ 1
          dsimp only [mid] at hR_len
          omega)]
    rfl
  have hsub_L := hsp.unionEq ▸ Finset.subset_union_left.trans Finset.subset_union_left
  have hsub_R := hsp.unionEq ▸ Finset.subset_union_right.trans Finset.subset_union_left
  have hsp_eq : stackPairs I b0 ds π (rest ++ [f]) =
      stackPairs I b0 ds π (f.pushChildren rest) ∪ domFramePairs I b0 ds π (f.crossPts I.t) := by
    rw [hsp_st, hsp_LR, hsp.unionEq]
    simp only [Finset.union_assoc, L, R, DomFrame.leftPts, DomFrame.rightPts, DomFrame.crossPts,
      DomFrame.redPts, DomFrame.bluePts, domRedPts, domBluePts, mid]
  refine ⟨hsp.crossNodup, hsp.crossKeyLe,
    pairwise_append_ite_two hmono_rest (fun _ => hrest_c_le)
      (fun _ => hrest_c_le) (fun _ _ => le_rfl),
    pairwise_append_ite_two hdisj_rest
      (fun _ a ha hce => (hrest_disj_f a ha hce).elim Or.inl
        fun h => Or.inr (Nat.le_trans (le_of_lt hord.2) h))
      (fun _ a ha hce => (hrest_disj_f a ha hce).elim
        (fun h => Or.inl (Nat.le_trans h (le_of_lt hord.1))) Or.inr)
      (fun _ _ _ => Or.inl le_rfl),
    forall_mem_append_ite_two hrest_c_le (fun _ => le_rfl) (fun _ => le_rfl),
    forall_mem_append_ite_two hrest_val hL_val hR_val,
    pairwise_append_ite_two hpdisj_rest
      (fun _ a ha => (hpdisj_f a ha f (List.mem_singleton_self _)).mono_right hsub_L)
      (fun _ a ha => (hpdisj_f a ha f (List.mem_singleton_self _)).mono_right hsub_R)
      (fun _ _ => hsp.disjLR),
    by
      rw [hsp_LR]
      rw [hsp_st, Finset.disjoint_union_right] at hddisj
      exact Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hddisj.1, hddisj.2.mono_right hsub_L⟩,
         hddisj.2.mono_right hsub_R⟩,
    hsp_LR ▸ Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨(Finset.disjoint_left.mpr fun p hp =>
          let ⟨g, hg, hpg⟩ := mem_stackPairs_iff.mp hp
          Finset.disjoint_left.mp (hpdisj_f g hg f
            (List.mem_singleton_self _)) hpg).mono_right (hsp.unionEq ▸ Finset.subset_union_right),
        hsp.disjLC⟩, hsp.disjRC⟩,
    hsp_eq,
    by
      rw [hsp.unionEq,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hsp.disjLC, hsp.disjRC⟩),
        Finset.card_union_of_disjoint hsp.disjLR]
      rfl,
    domDfsStep_half_pot_le hf_val.len_ge⟩

end Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad
