/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolBalanced
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Logic.Function.UpdateKernel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Deamortized Hysteresis, Top-Boundary Debt, and Bounded-Swap `BlockPoolState` Operations

All definitions and theorems in this module are **original**. They complete the pure mathematical
invariants and bounded-swap bucket append / pop-back operations of `BlockPoolState` as an
intermediate step toward `#3167` and `#5356` (motivated by
[BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–5; no Word-RAM running-time, metadata-space,
or dictionary theorem is proved here).

## Main definitions

* `BlockPoolState.BktHyst`: per-bucket hysteresis invariant parameterized by remaining ticks
  `t ≤ 16`.
* `BlockPoolState.blkWork`: per-block evacuation work measure for an arbitrary physical block `P`
  (bounded by `2 * K` under `CoreValid` when `P < bFull`, vanishing iff `blkTag P = 0`).
* `BlockPoolState.topDebt`: top-boundary Lyapunov debt at `bFull - 2` (bounded by `3 * K` under
  `CoreValid`; under the internal resting step invariant proved privately in this module to
  discharge the `16` top-clean ticks inside `stepPopBack`, each `topCleanOne` step decrements
  `topDebt` by `1` whenever `0 < topDebt`).
* `BlockPoolState.Balanced`: full resting invariant (`CoreValid`, `BktHyst · 0`,
  `P + 2 ≤ bFull` on non-unreserved and active top-swap blocks, `topDebt ≤ 16 * rem`, and
  `bktCount b ≤ maxSlabs * K`).
* `BlockPoolState.stepAppend`, `BlockPoolState.stepPopBack`: pure deamortized bucket append and
  pop-back transitions emitting explicit `PhysSwap` lists.

## Main results

* `BlockPoolState.empty_balanced`: `empty M K maxSlabs` is `Balanced`.
* `BlockPoolState.Balanced.stepAppend_spec`: appending to bucket `b` (`b < M`,
  `bktCount b < maxSlabs * K`) followed by `16` bucket ticks restores `Balanced`, preserves `M`,
  `K`, and `maxSlabs`, emits at most `16` swaps `< nSide + 1`, and preserves all live lookups.
* `BlockPoolState.Balanced.stepPopBack_spec`: popping the back of bucket `b` (`b < M`,
  `0 < bktCount b`) followed by `16` bucket ticks and `16` top-clean ticks restores `Balanced`,
  preserves `M`, `K`, and `maxSlabs`, emits at most `33` swaps `< nSide`, preserves all remaining
  lookups, and leaves the popped item at slot `nSide - 1`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–5][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

open scoped BigOperators

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Finset

namespace BlockPoolState

private theorem applySwaps_of_all_lt {α : Type*} :
    ∀ (sws : List PhysSwap) (arr : ℕ → α) {n : ℕ},
      (∀ sw ∈ sws, sw.p₁ < n ∧ sw.p₂ < n) → applySwaps sws arr n = arr n
  | [], _, _, _ => rfl
  | sw :: rest, arr, n, hlt => by
    rw [applySwaps_cons,
      applySwaps_of_all_lt rest _ (fun s hs => hlt s (List.mem_cons_of_mem _ hs))]
    obtain ⟨h1, h2⟩ := hlt sw List.mem_cons_self
    exact PhysSwap.apply_of_ne sw arr (ne_of_gt h1) (ne_of_gt h2)

/-- Per-bucket hysteresis invariant with `t ≤ 16` remaining rebalance ticks (`t = 0` at rest). -/
@[expose] def BktHyst (bp : BlockPoolState) (b t : ℕ) : Prop :=
  if bp.actCode b = 0 then
    (bp.r b < 5 * bp.K ∨ (t = 16 ∧ bp.r b = 5 * bp.K)) ∧
    (0 < bp.q b →
      7 * bp.K < 2 * bp.r b ∨
      (t = 16 ∧ 7 * bp.K ≤ 2 * (bp.r b + 1) ∧ 2 * bp.r b ≤ 7 * bp.K))
  else if bp.actCode b ≤ bp.K then
    80 * bp.K ≤ 16 * bp.r b + bp.actCur b + t ∧
    16 * bp.r b ≤ 80 * bp.K + bp.actCur b + t
  else
    71 * bp.K + bp.actCur b ≤ 16 * bp.r b + t ∧
    16 * bp.r b + bp.actCur b ≤ 73 * bp.K + t

private theorem BktHyst.r_bounds {bp : BlockPoolState} {b t : ℕ} (hK : 64 ≤ bp.K)
    (hc_le : bp.actCode b ≤ 2 * bp.K) (ht : t ≤ 16) (hh : bp.BktHyst b t) :
    bp.r b < 6 * bp.K ∧
    (bp.actCode b ≠ 0 → 4 * bp.K ≤ bp.r b ∧ bp.actCur b + 1 ≤ bp.r b) := by
  have hcur_le := actCur_le_K hc_le
  unfold BktHyst at hh
  by_cases hc0 : bp.actCode b = 0
  · rw [ite_eq_left hc0] at hh
    exact ⟨by omega, fun hne => absurd hc0 hne⟩
  · rw [ite_eq_right hc0] at hh
    by_cases hcK : bp.actCode b ≤ bp.K
    · rw [ite_eq_left hcK] at hh
      have hcur_lt : bp.actCur b < bp.K := by
        rw [actCur_of_val rfl, ite_eq_right hc0, ite_eq_left hcK]; omega
      exact ⟨by omega, fun _ => ⟨by omega, by omega⟩⟩
    · rw [ite_eq_right hcK] at hh
      exact ⟨by omega, fun _ => ⟨by omega, by omega⟩⟩

private theorem BktHyst.pos_r_and_actCur_lt {bp : BlockPoolState} {b : ℕ} (hK : 64 ≤ bp.K)
    (hc_le : bp.actCode b ≤ 2 * bp.K) (hh : bp.BktHyst b 0) (hcnt : 0 < bp.bktCount b) :
    1 ≤ bp.r b ∧ bp.actCur b ≤ bp.r b - 1 := by
  by_cases hc0 : bp.actCode b = 0
  · unfold BktHyst at hh; rw [ite_eq_left hc0] at hh
    have hac0 : bp.actCur b = 0 := by rw [actCur_of_val hc0, ite_eq_left rfl]
    rw [hac0]
    by_cases hq0 : bp.q b = 0
    · unfold bktCount at hcnt; rw [hq0] at hcnt; omega
    · have := hh.2 (Nat.pos_of_ne_zero hq0); omega
  · obtain ⟨_, hact⟩ := hh.r_bounds hK hc_le (Nat.zero_le 16)
    obtain ⟨_, hlt⟩ := hact hc0
    omega

private theorem BktHyst.promote_cur_lt_r {bp : BlockPoolState} {b t : ℕ}
    (hK : 64 ≤ bp.K) (hc_le : bp.actCode b ≤ 2 * bp.K) (ht : t ≤ 16)
    (hh : bp.BktHyst b t) (hc_ne : bp.actCode b ≠ 0) (hcK : bp.actCode b ≤ bp.K) :
    bp.actCode b - 1 < bp.r b := by
  have hcur_lt := ((hh.r_bounds hK hc_le ht).2 hc_ne).2
  have hc_eq : bp.actCur b = bp.actCode b - 1 := by
    rw [actCur_of_val rfl, ite_eq_right hc_ne, ite_eq_left hcK]
  omega

private theorem bktHyst_of_unchanged {bp bp' : BlockPoolState} {b t : ℕ}
    (hK : bp'.K = bp.K) (hq : bp'.q b = bp.q b) (hr : bp'.r b = bp.r b)
    (hac : bp'.actCode b = bp.actCode b) (hh : bp.BktHyst b t) :
    bp'.BktHyst b t := by
  have hcur : bp'.actCur b = bp.actCur b := actCur_of_eq hK hac
  unfold BktHyst at hh ⊢; rwa [hK, hq, hr, hac, hcur]

private theorem sum_r_act_ge {bp : BlockPoolState}
    (hact_ge : ∀ b < bp.M, bp.actCode b ≠ 0 → 4 * bp.K ≤ bp.r b) :
    bp.actBucketCount * (4 * bp.K) ≤
      ∑ b ∈ (Finset.range bp.M).filter (fun b => bp.actCode b ≠ 0), bp.r b := by
  unfold actBucketCount
  rw [← Finset.sum_const_nat (fun _ _ => rfl)]
  exact Finset.sum_le_sum fun b hb => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hb
    exact hact_ge b (mem_range.mp h1) h2

private theorem CoreValid.unresLen_ge_of_idle_bucket {bp : BlockPoolState} (hv : bp.CoreValid)
    {b m : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (hr : m * bp.K ≤ bp.r b)
    (hact_ge : ∀ b' < bp.M, bp.actCode b' ≠ 0 → 4 * bp.K ≤ bp.r b') :
    m ≤ bp.unresLen := by
  have hrem_lt : bp.rem < bp.K := Nat.mod_lt bp.nSide hv.K_pos
  set S_act := (Finset.range bp.M).filter (fun b' => bp.actCode b' ≠ 0)
  have hb_not : b ∉ S_act := fun hm => (mem_filter.mp hm).2 hc0
  have hsub : insert b S_act ⊆ Finset.range bp.M := fun x hx =>
    (mem_insert.mp hx).elim (fun h => h ▸ mem_range.mpr hb) (fun h => (mem_filter.mp h).1)
  have hsum_ge : m * bp.K + bp.actBucketCount * (4 * bp.K) ≤ ∑ x ∈ Finset.range bp.M, bp.r x :=
    (Nat.add_le_add hr (sum_r_act_ge hact_ge)).trans
      ((Finset.sum_insert hb_not).symm.le.trans (Finset.sum_le_sum_of_subset hsub))
  rw [hv.sum_r_eq_tail_supply] at hsum_ge
  by_contra hlt
  have hmul : (bp.unresLen + 1) * bp.K ≤ m * bp.K := Nat.mul_le_mul_right bp.K (by omega)
  rw [Nat.add_one_mul] at hmul; nlinarith

private theorem CoreValid.unresLen_ge_five_of_promote {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (hr5 : 5 * bp.K ≤ bp.r b)
    (hact : ∀ b' < bp.M, bp.actCode b' ≠ 0 → ∃ t' ≤ 16, bp.BktHyst b' t') :
    5 ≤ bp.unresLen :=
  hv.unresLen_ge_of_idle_bucket hb hc0 hr5 fun b' hb' hne => by
    obtain ⟨t', ht', hh'⟩ := hact b' hb' hne
    exact ((hh'.r_bounds hv.K_ge (hv.bkt_bounds b' hb').2.2.2.1 ht').2 hne).1

private theorem CoreValid.unresLen_ge_three_of_slab {bp : BlockPoolState} (hv : bp.CoreValid)
    {P : ℕ} (hP : P < bp.bFull) (htag1 : bp.blkTag P = 1)
    (hhyst : ∀ b' < bp.M, bp.BktHyst b' 0) :
    3 ≤ bp.unresLen := by
  have hrem_lt : bp.rem < bp.K := Nat.mod_lt bp.nSide hv.K_pos
  obtain ⟨hb₀, hvp₀, _⟩ := hv.slab_bwd P hP htag1
  set b₀ := bp.blkMeta1 P
  have hq₀ : 0 < bp.q b₀ := Nat.zero_lt_of_lt hvp₀
  have hact_ge : ∀ b' < bp.M, bp.actCode b' ≠ 0 → 4 * bp.K ≤ bp.r b' := fun b' hb' hne =>
    (((hhyst b' hb').r_bounds hv.K_ge (hv.bkt_bounds b' hb').2.2.2.1 (Nat.zero_le 16)).2 hne).1
  by_cases hc₀ : bp.actCode b₀ = 0
  · have hh₀ := hhyst b₀ hb₀; unfold BktHyst at hh₀; rw [ite_eq_left hc₀] at hh₀
    exact hv.unresLen_ge_of_idle_bucket hb₀ hc₀ (by have := hh₀.2 hq₀; omega) hact_ge
  · have hpos_act : 1 ≤ bp.actBucketCount :=
      Finset.card_pos.mpr ⟨b₀, mem_filter.mpr ⟨mem_range.mpr hb₀, hc₀⟩⟩
    have hsum_ge : bp.actBucketCount * (4 * bp.K) ≤ ∑ x ∈ Finset.range bp.M, bp.r x :=
      (sum_r_act_ge hact_ge).trans (Finset.sum_le_sum_of_subset (filter_subset _ _))
    rw [hv.sum_r_eq_tail_supply] at hsum_ge
    by_contra hlt3
    have hmul : (bp.unresLen + 1) * bp.K ≤ 3 * bp.K := Nat.mul_le_mul_right bp.K (by omega)
    rw [Nat.add_one_mul] at hmul; nlinarith

/-- Per-block evacuation work measure for an arbitrary physical block `P` (bounded by `2 * K`
under `CoreValid` when `P < bFull`, vanishing iff `blkTag P = 0`). -/
@[expose] def blkWork (bp : BlockPoolState) (P : ℕ) : ℕ :=
  if bp.blkTag P = 0 then 0
  else if bp.blkTag P = 1 then bp.K
  else
    let b := bp.blkMeta1 P
    if bp.K < bp.actCode b then bp.actCur b
    else (bp.K - bp.actCur b) + bp.K

private theorem blkWork_eq_of_unchanged {bp bp' : BlockPoolState} {Q : ℕ}
    (hK : bp'.K = bp.K) (htag : bp'.blkTag Q = bp.blkTag Q)
    (h2 : bp.blkTag Q ≠ 0 → bp.blkTag Q ≠ 1 →
      bp'.blkMeta1 Q = bp.blkMeta1 Q ∧
      bp'.actCode (bp.blkMeta1 Q) = bp.actCode (bp.blkMeta1 Q)) :
    bp'.blkWork Q = bp.blkWork Q := by
  unfold blkWork; rw [hK, htag]
  by_cases ht0 : bp.blkTag Q = 0
  · simp [ht0]
  · by_cases ht1 : bp.blkTag Q = 1
    · simp [ht1]
    · obtain ⟨hm1, hac⟩ := h2 ht0 ht1
      simp only [ht0, ht1, ↓reduceIte, hm1, hac, actCur_of_eq hK hac]

private theorem CoreValid.blkWork_le_two_K {bp : BlockPoolState} (hv : bp.CoreValid) {P : ℕ}
    (hP : P < bp.bFull) : bp.blkWork P ≤ 2 * bp.K := by
  unfold blkWork
  by_cases ht0 : bp.blkTag P = 0
  · simp [ht0]
  · rw [ite_eq_right ht0]
    by_cases ht1 : bp.blkTag P = 1
    · rw [ite_eq_left ht1]; omega
    · rw [ite_eq_right ht1]; dsimp only
      have ht2 : bp.blkTag P = 2 := by have := hv.blkTag_lt P hP; omega
      obtain ⟨hb, _, _⟩ := hv.act_bwd P hP ht2
      have hcur_le := actCur_le_K (hv.bkt_bounds (bp.blkMeta1 P) hb).2.2.2.1
      split_ifs <;> omega

private theorem CoreValid.blkWork_eq_zero_iff {bp : BlockPoolState} (hv : bp.CoreValid) {P : ℕ}
    (hP : P < bp.bFull) : bp.blkWork P = 0 ↔ bp.blkTag P = 0 := by
  have hK := hv.K_pos
  unfold blkWork
  by_cases ht0 : bp.blkTag P = 0
  · simp [ht0]
  · rw [ite_eq_right ht0]; dsimp only
    suffices hpos : 0 < (if bp.blkTag P = 1 then bp.K else
        if bp.K < bp.actCode (bp.blkMeta1 P) then bp.actCur (bp.blkMeta1 P)
        else (bp.K - bp.actCur (bp.blkMeta1 P)) + bp.K) by
      exact ⟨fun h => by omega, fun h => absurd h ht0⟩
    by_cases ht1 : bp.blkTag P = 1
    · rw [ite_eq_left ht1]; exact hK
    · rw [ite_eq_right ht1]
      have ht2 : bp.blkTag P = 2 := by have := hv.blkTag_lt P hP; omega
      obtain ⟨_, hc_ne, _⟩ := hv.act_bwd P hP ht2
      by_cases hgt : bp.K < bp.actCode (bp.blkMeta1 P)
      · rw [ite_eq_left hgt, actCur_of_val rfl, ite_eq_right hc_ne, ite_eq_right (by omega)]; omega
      · rw [ite_eq_right hgt]; omega

/-- Top-boundary Lyapunov debt measuring remaining `topCleanOne` steps needed to clear
`P = bFull - 2` under the resting hysteresis invariant (bounded by `3 * K` under `CoreValid`). -/
@[expose] def topDebt (bp : BlockPoolState) : ℕ :=
  if bp.bFull < 2 then 0
  else
    let P := bp.bFull - 2
    if bp.topSwapAct = 0 then
      bp.blkWork P
    else if bp.topSwapSrc = P then
      bp.K - bp.topSwapCur
    else if bp.topSwapDst = P then
      (bp.K - bp.topSwapCur) + bp.blkWork bp.topSwapSrc
    else if bp.blkTag P = 0 then
      0
    else
      (bp.K - bp.topSwapCur) + bp.blkWork P

private theorem CoreValid.topDebt_le_three_K {bp : BlockPoolState} (hv : bp.CoreValid) :
    bp.topDebt ≤ 3 * bp.K := by
  unfold topDebt
  by_cases hlt2 : bp.bFull < 2
  · rw [ite_eq_left hlt2]; exact Nat.zero_le _
  · rw [ite_eq_right hlt2]; dsimp only
    have hP_lt : bp.bFull - 2 < bp.bFull := by omega
    by_cases ha0 : bp.topSwapAct = 0
    · rw [ite_eq_left ha0]; exact (hv.blkWork_le_two_K hP_lt).trans (by omega)
    · rw [ite_eq_right ha0]
      have ha1 : bp.topSwapAct = 1 := by have := hv.topSwap_act_le; omega
      obtain ⟨_, hsrc_lt, _, _, _⟩ := hv.topSwap_valid ha1
      have hbw_s := hv.blkWork_le_two_K hsrc_lt
      have hbw_p := hv.blkWork_le_two_K hP_lt
      split_ifs <;> omega

private theorem CoreValid.topDebt_eq_zero_iff {bp : BlockPoolState} (hv : bp.CoreValid) :
    bp.topDebt = 0 ↔
    (2 ≤ bp.bFull →
      bp.blkTag (bp.bFull - 2) = 0 ∧
      (bp.topSwapAct = 1 → bp.topSwapSrc ≠ bp.bFull - 2 ∧ bp.topSwapDst ≠ bp.bFull - 2)) := by
  unfold topDebt
  by_cases hlt2 : bp.bFull < 2
  · rw [ite_eq_left hlt2]; exact ⟨fun _ h => absurd h (not_le_of_gt hlt2), fun _ => rfl⟩
  · rw [ite_eq_right hlt2]; dsimp only
    have hge2 : 2 ≤ bp.bFull := by omega
    set P := bp.bFull - 2
    have hP_lt : P < bp.bFull := by omega
    by_cases ha0 : bp.topSwapAct = 0
    · rw [ite_eq_left ha0, hv.blkWork_eq_zero_iff hP_lt]
      exact ⟨fun ht0 _ => ⟨ht0, fun h1 => by omega⟩, fun h => (h hge2).1⟩
    · rw [ite_eq_right ha0]
      have ha1 : bp.topSwapAct = 1 := by have := hv.topSwap_act_le; omega
      obtain ⟨hcur_lt, _, _, _, _⟩ := hv.topSwap_valid ha1
      by_cases hs : bp.topSwapSrc = P
      · rw [ite_eq_left hs]
        exact ⟨fun h => by omega, fun h => absurd hs (h hge2 |>.2 ha1 |>.1)⟩
      · rw [ite_eq_right hs]
        by_cases hd : bp.topSwapDst = P
        · rw [ite_eq_left hd]
          exact ⟨fun h => by omega, fun h => absurd hd (h hge2 |>.2 ha1 |>.2)⟩
        · rw [ite_eq_right hd]
          by_cases ht0 : bp.blkTag P = 0
          · rw [ite_eq_left ht0]
            exact ⟨fun _ _ => ⟨ht0, fun _ => ⟨hs, hd⟩⟩, fun _ => rfl⟩
          · rw [ite_eq_right ht0]
            exact ⟨fun h => by omega, fun h => absurd (h hge2).1 ht0⟩

/-- Full resting invariant of the deamortized `M`-bucket `BlockPoolState`. -/
structure Balanced (bp : BlockPoolState) : Prop where
  /-- Underlying `CoreValid` bijection and allocator invariant. -/
  core : bp.CoreValid
  /-- Every bucket stays within the configured `maxSlabs * K` capacity cap. -/
  bktCount_le : ∀ b < bp.M, bp.bktCount b ≤ bp.maxSlabs * bp.K
  /-- Every bucket satisfies resting hysteresis (`t = 0`). -/
  hyst : ∀ b < bp.M, bp.BktHyst b 0
  /-- Every non-unreserved block satisfies `P + 2 ≤ bFull`, excluding the top full block
  `bFull - 1` (and indices `≥ bFull`). -/
  low_blk : ∀ P, bp.blkTag P ≠ 0 → P + 2 ≤ bp.bFull
  /-- Any active top-boundary swap source and destination satisfy `P + 2 ≤ bFull`, excluding the
  top full block `bFull - 1` (and indices `≥ bFull`). -/
  low_swap : bp.topSwapAct = 1 →
    bp.topSwapSrc + 2 ≤ bp.bFull ∧ bp.topSwapDst + 2 ≤ bp.bFull
  /-- Top-boundary Lyapunov debt is covered by `16 * rem` remaining decrements. -/
  debt_le : bp.topDebt ≤ 16 * bp.rem

/-- The empty `BlockPoolState` is `Balanced` whenever `1 ≤ M` and `64 ≤ K`. -/
theorem empty_balanced {M K maxSlabs : ℕ} (hM : 1 ≤ M) (hK : 64 ≤ K) :
    (empty M K maxSlabs).Balanced where
  core := empty_coreValid hM hK
  bktCount_le := fun _ _ => by simp [bktCount, empty]
  hyst := fun _ _ => by unfold BktHyst; simp [empty]; omega
  low_blk := fun _ h => absurd rfl h
  low_swap := fun h => by simp [empty] at h
  debt_le := by simp [topDebt, empty, bFull]

private theorem CoreValid.prom_q_lt_of_bktCount_le {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hle : bp.bktCount b ≤ bp.maxSlabs * bp.K)
    (h_or : 5 * bp.K ≤ bp.r b ∨ bp.actCode b = bp.K) :
    bp.q b < bp.maxSlabs := by
  obtain ⟨_, _, _, _, hcur_le_r⟩ := hv.bkt_bounds b hb
  have hr1 : 1 ≤ bp.r b := by
    rcases h_or with h5 | hcK
    · have := hv.K_ge; omega
    · have hcur : bp.actCur b = bp.K - 1 := by
        rw [actCur_of_val hcK, ite_eq_right (by have := hv.K_ge; omega), ite_eq_left le_rfl]
      have := hv.K_ge; omega
  unfold bktCount at hle
  by_contra hge
  have hmul : bp.maxSlabs * bp.K ≤ bp.q b * bp.K :=
    Nat.mul_le_mul_right _ (Nat.le_of_not_lt hge)
  linarith

private structure StepInv (bp : BlockPoolState) (b_tick t : ℕ) : Prop where
  core : bp.CoreValid
  bktCount_le : ∀ b < bp.M, bp.bktCount b ≤ bp.maxSlabs * bp.K
  t_le : t ≤ 16
  hyst_tick : b_tick < bp.M → bp.BktHyst b_tick t
  hyst_other : ∀ b < bp.M, b ≠ b_tick → bp.BktHyst b 0
  low_blk : ∀ P, bp.blkTag P ≠ 0 → P + 2 ≤ bp.bFull
  low_swap : bp.topSwapAct = 1 →
    bp.topSwapSrc + 2 ≤ bp.bFull ∧ bp.topSwapDst + 2 ≤ bp.bFull

private def bktTickOne (bp : BlockPoolState) (b : ℕ) : BlockPoolState × Option PhysSwap :=
  (bp.maybeStartBktJob b).actStepOne b

private theorem StepInv.of_preserved {bp bp' : BlockPoolState} {b t t' : ℕ}
    (hsi : bp.StepInv b t) (hcv' : bp'.CoreValid)
    (hM : bp'.M = bp.M) (hK : bp'.K = bp.K) (hms : bp'.maxSlabs = bp.maxSlabs)
    (hBf : bp'.bFull = bp.bFull) (hbc : ∀ b', bp'.bktCount b' = bp.bktCount b')
    (ht' : t' ≤ 16) (hh_b : b < bp'.M → bp'.BktHyst b t')
    (hh_oth : ∀ b' < bp.M, b' ≠ b → bp'.BktHyst b' 0)
    (hlow_b : ∀ P, bp'.blkTag P ≠ 0 → P + 2 ≤ bp.bFull)
    (htsa : bp'.topSwapAct = bp.topSwapAct) (htss : bp'.topSwapSrc = bp.topSwapSrc)
    (htsd : bp'.topSwapDst = bp.topSwapDst) :
    bp'.StepInv b t' :=
  { core := hcv', t_le := ht', hyst_tick := hh_b
    bktCount_le := fun b' hb' => by
      rw [hM] at hb'; rw [hbc b', hms, hK]; exact hsi.bktCount_le b' hb'
    hyst_other := fun b' hb' hne => hh_oth b' (hM ▸ hb') hne
    low_blk := fun P htag => hBf.symm ▸ hlow_b P htag
    low_swap := fun ha => by rw [hBf, htss, htsd]; exact hsi.low_swap (htsa ▸ ha) }

private theorem blkWork_eq_of_act_other {bp bp' : BlockPoolState} (hv : bp.CoreValid)
    {b P : ℕ} (hP : P < bp.bFull) (hp : P ≠ bp.actBlk b) (hK : bp'.K = bp.K)
    (htag : bp'.blkTag P = bp.blkTag P) (hm1 : bp'.blkMeta1 P = bp.blkMeta1 P)
    (hac : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b') :
    bp'.blkWork P = bp.blkWork P :=
  blkWork_eq_of_unchanged hK htag fun ht0 ht1 => by
    have ht2 : bp.blkTag P = 2 := by have := hv.blkTag_lt P hP; omega
    have hbe : bp.blkMeta1 P ≠ b :=
      fun he => hp ((hv.act_bwd P hP ht2).2.2.symm.trans (by rw [he]))
    exact ⟨hm1, hac _ hbe⟩

private theorem actStepOne_promote_fst {bp : BlockPoolState} {b : ℕ}
    (hc_ne : bp.actCode b ≠ 0) (hcK : bp.actCode b ≤ bp.K)
    (hcur_lt_r : bp.actCode b - 1 < bp.r b) :
    let bp₁ := (bp.swapTailCoords
      (bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * bp.K)))
      (bp.blkMeta2 (bp.actBlk b) * bp.K + (bp.actCode b - 1))).1
    (bp.actStepOne b).1 =
      if (bp.actCode b - 1) + 1 < bp.K then promoteMidState bp₁ b
      else promoteCommitState bp₁ b := by
  unfold actStepOne; rw [ite_eq_right hc_ne, ite_eq_left hcK]; dsimp only
  rw [ite_eq_right (not_le_of_gt hcur_lt_r)]; split_ifs <;> rfl

private theorem blkWork_sub_one_at_act {bp bp' : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hK : bp'.K = bp.K)
    (hat : bp'.blkWork (bp.actBlk b) = bp.blkWork (bp.actBlk b) - 1)
    (ht_other : ∀ P < bp.bFull, P ≠ bp.actBlk b → bp'.blkTag P = bp.blkTag P)
    (hm1_other : ∀ P < bp.bFull, P ≠ bp.actBlk b → bp'.blkMeta1 P = bp.blkMeta1 P)
    (hac_other : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b') :
    ∀ P < bp.bFull,
      bp'.blkWork P = if P = bp.actBlk b then bp.blkWork P - 1 else bp.blkWork P :=
  fun P hP => if hp : P = bp.actBlk b then by subst hp; rw [ite_eq_left rfl, hat]
    else by
      rw [ite_eq_right hp]
      exact blkWork_eq_of_act_other hv hP hp hK (ht_other P hP hp) (hm1_other P hP hp) hac_other

private theorem actStepOne_blkWork_and_hyst {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_ne : bp.actCode b ≠ 0)
    (hcur_lt_r : bp.actCode b ≤ bp.K → bp.actCode b - 1 < bp.r b) :
    let bp' := (bp.actStepOne b).1
    (∀ P < bp.bFull,
      bp'.blkWork P = if P = bp.actBlk b then bp.blkWork P - 1 else bp.blkWork P) ∧
    (∀ P, bp'.blkTag P ≠ 0 → bp.blkTag P ≠ 0) ∧
    bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧ bp'.bFull = bp.bFull ∧
    bp'.topSwapAct = bp.topSwapAct ∧ bp'.topSwapSrc = bp.topSwapSrc ∧
    bp'.topSwapDst = bp.topSwapDst ∧ bp'.topSwapCur = bp.topSwapCur ∧
    (∀ b' ≠ b, ∀ t', bp.BktHyst b' t' → bp'.BktHyst b' t') := by
  have hK := hv.K_pos
  obtain ⟨_, hP_tag2, hP_m1⟩ := hv.act_fwd b hb hc_ne
  by_cases hcK : bp.actCode b ≤ bp.K
  · have hcur_b : bp.actCur b = bp.actCode b - 1 := by
      rw [actCur_of_val rfl, ite_eq_right hc_ne, ite_eq_left hcK]
    dsimp only; rw [actStepOne_promote_fst hc_ne hcK (hcur_lt_r hcK)]
    set bp₁ := (bp.swapTailCoords
      (bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * bp.K)))
      (bp.blkMeta2 (bp.actBlk b) * bp.K + (bp.actCode b - 1))).1
    obtain ⟨hM₁, hK₁, hms₁, hn₁, hq₁, hr₁, _, hac₁, hab₁, _, hbt₁, hbm1₁, _, _, _, _, _, _, _,
      htsa₁, htss₁, htsd₁, htsc₁⟩ := bp.swapTailCoords_unchanged
        (bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * bp.K)))
        (bp.blkMeta2 (bp.actBlk b) * bp.K + (bp.actCode b - 1))
    have hBf₁ : bp₁.bFull = bp.bFull := by unfold bFull; rw [hn₁, hK₁]
    by_cases hmid : (bp.actCode b - 1) + 1 < bp.K
    · rw [ite_eq_left hmid]
      set bp' := promoteMidState bp₁ b
      have hac'_b : bp'.actCur b = (bp.actCode b - 1) + 1 := by
        rw [actCur_of_val (Function.update_self ..), show bp'.K = bp.K from hK₁, congrFun hac₁ b,
          ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      refine ⟨blkWork_sub_one_at_act hv hK₁ ?_ (fun P _ _ => congrFun hbt₁ P)
          (fun P _ _ => congrFun hbm1₁ P)
          (fun _ hne => (Function.update_of_ne hne ..).trans (congrFun hac₁ _)),
        fun P h => by rwa [show bp'.blkTag = bp.blkTag from hbt₁] at h,
        hM₁, hK₁, hms₁, hBf₁, htsa₁, htss₁, htsd₁, htsc₁, fun b' hne t' hh =>
          bktHyst_of_unchanged hK₁ (congrFun hq₁ b') (congrFun hr₁ b')
            ((Function.update_of_ne hne ..).trans (congrFun hac₁ b')) hh⟩
      simp only [blkWork, show bp'.blkTag = bp.blkTag from hbt₁, show bp'.K = bp.K from hK₁,
        show bp'.blkMeta1 = bp.blkMeta1 from hbm1₁, hP_tag2, hP_m1, hac'_b, hcur_b,
        show bp'.actCode b = bp.actCode b + 1 from (Function.update_self ..).trans (by rw [hac₁]),
        show (2 : ℕ) = 0 ↔ False by decide, show (2 : ℕ) = 1 ↔ False by decide, ↓reduceIte,
        show ¬bp.K < bp.actCode b + 1 by omega, show ¬bp.K < bp.actCode b by omega]; omega
    · rw [ite_eq_right hmid]
      have hbt' : (promoteCommitState bp₁ b).blkTag =
          Function.update bp.blkTag (bp.actBlk b) 1 := by
        dsimp only [promoteCommitState, freeTb]; rw [hbt₁, hab₁]
      refine ⟨blkWork_sub_one_at_act hv hK₁ ?_
          (fun P _ hp => by rw [hbt', Function.update_of_ne hp])
          (fun P _ _ => congrFun hbm1₁ P)
          (fun _ hne => (Function.update_of_ne hne ..).trans (congrFun hac₁ _)),
        fun P h => by
          rw [hbt'] at h
          exact if hp : P = bp.actBlk b then by rw [hp, hP_tag2]; decide
            else by rwa [Function.update_of_ne hp] at h,
        hM₁, hK₁, hms₁, hBf₁, htsa₁, htss₁, htsd₁, htsc₁, fun b' hne t' hh =>
          bktHyst_of_unchanged hK₁ ((Function.update_of_ne hne ..).trans (congrFun hq₁ b'))
            ((Function.update_of_ne hne ..).trans (congrFun hr₁ b'))
            ((Function.update_of_ne hne ..).trans (congrFun hac₁ b')) hh⟩
      simp only [blkWork, hbt', Function.update_self,
        show (promoteCommitState bp₁ b).K = bp.K from hK₁, hP_tag2, hP_m1,
        hcur_b, show (1 : ℕ) = 0 ↔ False by decide, show (2 : ℕ) = 0 ↔ False by decide,
        show (2 : ℕ) = 1 ↔ False by decide, ↓reduceIte, not_lt.mpr hcK]; omega
  · have hc_gt : bp.K < bp.actCode b := lt_of_not_ge hcK
    set cur := bp.actCode b - bp.K
    have hcur_b : bp.actCur b = cur := by
      rw [actCur_of_val rfl, ite_eq_right hc_ne, ite_eq_right hcK]
    unfold actStepOne; rw [ite_eq_right hc_ne, ite_eq_right hcK]; dsimp only
    set bp₁ := bp.demoteStepBase b
    by_cases hgt1 : 1 < cur
    · rw [ite_eq_left hgt1]; dsimp only
      set bp' : BlockPoolState :=
        { bp₁ with actCode := Function.update bp₁.actCode b (bp.actCode b - 1) }
      have hac'_b : bp'.actCur b = cur - 1 := by
        rw [actCur_of_val (Function.update_self ..), show bp'.K = bp.K from rfl,
          ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      refine ⟨blkWork_sub_one_at_act hv rfl ?_ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ hne => Function.update_of_ne hne ..),
        fun _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun b' hne t' hh =>
          bktHyst_of_unchanged (bp := bp) rfl rfl rfl (Function.update_of_ne hne ..) hh⟩
      simp only [blkWork, show bp'.blkTag = bp.blkTag from rfl, show bp'.K = bp.K from rfl,
        show bp'.blkMeta1 = bp.blkMeta1 from rfl, hP_tag2, hP_m1, hac'_b, hcur_b,
        show bp'.actCode b = bp.actCode b - 1 from Function.update_self ..,
        show (2 : ℕ) = 0 ↔ False by decide, show (2 : ℕ) = 1 ↔ False by decide, ↓reduceIte,
        show bp.K < bp.actCode b - 1 by omega, hc_gt]
    · rw [ite_eq_right hgt1]; dsimp only
      refine ⟨blkWork_sub_one_at_act hv rfl ?_ (fun _ _ hp => Function.update_of_ne hp ..)
          (fun _ _ hp => Function.update_of_ne hp ..) (fun _ hne => Function.update_of_ne hne ..),
        fun P h => by
          change Function.update bp.blkTag (bp.actBlk b) 0 P ≠ 0 at h
          exact if hp : P = bp.actBlk b then absurd (by rw [hp, Function.update_self] at h; exact h)
            (by decide) else by rwa [Function.update_of_ne hp] at h,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun b' hne t' hh =>
          bktHyst_of_unchanged (bp := bp) rfl rfl rfl (Function.update_of_ne hne ..) hh⟩
      simp only [blkWork,
        show (bp₁.unresPush (bp.actBlk b)).blkTag (bp.actBlk b) = 0 from Function.update_self ..,
        hP_tag2, hP_m1, hcur_b, show cur = 1 by omega, show (2 : ℕ) = 0 ↔ False by decide,
        show (2 : ℕ) = 1 ↔ False by decide, ↓reduceIte, hc_gt]

private theorem topDebt_le_of_blkWork_le {bp bp' : BlockPoolState}
    (hBf : bp'.bFull = bp.bFull) (hK : bp'.K = bp.K)
    (htsa : bp'.topSwapAct = bp.topSwapAct) (htss : bp'.topSwapSrc = bp.topSwapSrc)
    (htsd : bp'.topSwapDst = bp.topSwapDst) (htsc : bp'.topSwapCur = bp.topSwapCur)
    (hsrc_lt : bp.topSwapAct ≠ 0 → bp.topSwapSrc < bp.bFull)
    (htag0 : 2 ≤ bp.bFull → bp'.blkTag (bp.bFull - 2) ≠ 0 → bp.blkTag (bp.bFull - 2) ≠ 0)
    (hbw : ∀ P < bp.bFull,
      (2 ≤ bp.bFull ∧ P = bp.bFull - 2 ∨ bp.topSwapAct ≠ 0 ∧ P = bp.topSwapSrc) →
      bp'.blkWork P ≤ bp.blkWork P) :
    bp'.topDebt ≤ bp.topDebt := by
  unfold topDebt; rw [hBf, hK, htsa, htss, htsd, htsc]
  by_cases hlt2 : bp.bFull < 2
  · rw [ite_eq_left hlt2, ite_eq_left hlt2]
  · rw [ite_eq_right hlt2, ite_eq_right hlt2]; dsimp only
    have hge2 : 2 ≤ bp.bFull := Nat.le_of_not_lt hlt2
    have hP_lt : bp.bFull - 2 < bp.bFull := by omega
    by_cases ha0 : bp.topSwapAct = 0
    · rw [ite_eq_left ha0, ite_eq_left ha0]; exact hbw _ hP_lt (Or.inl ⟨hge2, rfl⟩)
    · rw [ite_eq_right ha0, ite_eq_right ha0]
      by_cases hs : bp.topSwapSrc = bp.bFull - 2
      · rw [ite_eq_left hs, ite_eq_left hs]
      · rw [ite_eq_right hs, ite_eq_right hs]
        by_cases hd : bp.topSwapDst = bp.bFull - 2
        · rw [ite_eq_left hd, ite_eq_left hd]
          exact Nat.add_le_add_left (hbw _ (hsrc_lt ha0) (Or.inr ⟨ha0, rfl⟩)) _
        · rw [ite_eq_right hd, ite_eq_right hd]
          by_cases ht'0 : bp'.blkTag (bp.bFull - 2) = 0
          · rw [ite_eq_left ht'0]; exact Nat.zero_le _
          · rw [ite_eq_right ht'0, ite_eq_right (htag0 hge2 ht'0)]
            exact Nat.add_le_add_left (hbw _ hP_lt (Or.inl ⟨hge2, rfl⟩)) _

private theorem actStepOne_bktHyst {bp : BlockPoolState} (hv : bp.CoreValid)
    {b t : ℕ} (hb : b < bp.M) (hc_ne : bp.actCode b ≠ 0)
    (ht : t ≤ 16) (hh : bp.BktHyst b t) :
    (bp.actStepOne b).1.BktHyst b (t - 1) := by
  have hK64 := hv.K_ge
  obtain ⟨_, _, _, hc_le, _⟩ := hv.bkt_bounds b hb
  obtain ⟨_, hcur_lt_r⟩ := (hh.r_bounds hK64 hc_le ht).2 hc_ne
  unfold BktHyst at hh; rw [ite_eq_right hc_ne] at hh
  by_cases hcK : bp.actCode b ≤ bp.K
  · rw [ite_eq_left hcK] at hh
    have hcur_eq : bp.actCur b = bp.actCode b - 1 := by
      rw [actCur_of_val rfl, ite_eq_right hc_ne, ite_eq_left hcK]
    rw [hcur_eq] at hcur_lt_r hh
    rw [actStepOne_promote_fst hc_ne hcK hcur_lt_r]
    set bp₁ := (bp.swapTailCoords
      (bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * bp.K)))
      (bp.blkMeta2 (bp.actBlk b) * bp.K + (bp.actCode b - 1))).1
    obtain ⟨_, hK₁, _, _, _, hr₁, _, hac₁, _⟩ := bp.swapTailCoords_unchanged
      (bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * bp.K)))
      (bp.blkMeta2 (bp.actBlk b) * bp.K + (bp.actCode b - 1))
    by_cases hmid : (bp.actCode b - 1) + 1 < bp.K
    · rw [ite_eq_left hmid]
      set bp' := promoteMidState bp₁ b
      have hac'_val : bp'.actCode b = bp.actCode b + 1 :=
        (Function.update_self ..).trans (by rw [hac₁])
      have hac'_b : bp'.actCur b = (bp.actCode b - 1) + 1 := by
        rw [actCur_of_val hac'_val, show bp'.K = bp.K from hK₁, ite_eq_right (by omega),
          ite_eq_left (by omega)]; omega
      unfold BktHyst
      rw [hac'_val, show bp'.K = bp.K from hK₁, show bp'.r b = bp.r b from congrFun hr₁ b,
        hac'_b, ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · rw [ite_eq_right hmid]
      simp only [BktHyst, promoteCommitState, freeTb, Function.update_self, ↓reduceIte,
        show bp₁.K = bp.K from hK₁, show bp₁.r = bp.r from hr₁]
      exact ⟨Or.inl (by omega), fun _ => Or.inl (by omega)⟩
  · unfold actStepOne; rw [ite_eq_right hc_ne]; rw [ite_eq_right hcK] at hh ⊢; dsimp only
    set cur := bp.actCode b - bp.K
    have hcur_eq : bp.actCur b = cur := by
      rw [actCur_of_val rfl, ite_eq_right hc_ne, ite_eq_right hcK]
    rw [hcur_eq] at hh
    by_cases hgt1 : 1 < cur
    · rw [ite_eq_left hgt1]; dsimp only
      set bp' : BlockPoolState :=
        { bp.demoteStepBase b with
          actCode := Function.update (bp.demoteStepBase b).actCode b (bp.actCode b - 1) }
      have hac'_b : bp'.actCur b = cur - 1 := by
        rw [actCur_of_val (Function.update_self ..), show bp'.K = bp.K from rfl,
          ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      unfold BktHyst
      rw [show bp'.actCode b = bp.actCode b - 1 from Function.update_self ..,
        show bp'.K = bp.K from rfl, show bp'.r b = bp.r b from rfl, hac'_b,
        ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    · rw [ite_eq_right hgt1]; dsimp only
      simp only [BktHyst, demoteStepBase, unresPush, Function.update_self, ↓reduceIte]
      exact ⟨Or.inl (by omega), fun _ => Or.inl (by omega)⟩

private theorem blkWork_eq_of_retag_idle {bp bp_m : BlockPoolState} (hv : bp.CoreValid)
    {b Q : ℕ} (hQ : Q < bp.bFull) (hc0 : bp.actCode b = 0)
    (hK : bp_m.K = bp.K) (hbt : bp_m.blkTag Q = bp.blkTag Q)
    (hm1 : bp.blkTag Q = 2 → bp_m.blkMeta1 Q = bp.blkMeta1 Q)
    (hac : ∀ b' ≠ b, bp_m.actCode b' = bp.actCode b') :
    bp_m.blkWork Q = bp.blkWork Q :=
  blkWork_eq_of_unchanged hK hbt fun ht0 ht1 => by
    have ht2 : bp.blkTag Q = 2 := by have := hv.blkTag_lt Q hQ; omega
    have hbe : bp.blkMeta1 Q ≠ b := fun he => (hv.act_bwd Q hQ ht2).2.1 (he ▸ hc0)
    exact ⟨hm1 ht2, hac _ hbe⟩

private theorem StepInv.maybeStartBktJob_step {bp : BlockPoolState} {b t : ℕ}
    (hsi : bp.StepInv b t) (hb : b < bp.M) :
    let bp_m := bp.maybeStartBktJob b
    bp_m.StepInv b t ∧ bp_m.M = bp.M ∧ bp_m.K = bp.K ∧ bp_m.maxSlabs = bp.maxSlabs ∧
    bp_m.nSide = bp.nSide ∧ (∀ b', bp_m.bktCount b' = bp.bktCount b') ∧
    bp_m.topDebt ≤ bp.topDebt ∧
    (∀ b' < bp.M, ∀ loc' < bp.bktCount b', bp_m.toPhys b' loc' = bp.toPhys b' loc') := by
  have hv := hsi.core; have hK64 := hv.K_ge
  have hsrc_lt : bp.topSwapAct ≠ 0 → bp.topSwapSrc < bp.bFull := fun ha =>
    (hv.topSwap_valid (by have := hv.topSwap_act_le; omega)).2.1
  obtain ⟨hcv_m, hn_m, hbc_m, htp_m⟩ := hv.maybeStartBktJob_spec hb
  by_cases hc : bp.actCode b ≠ 0
  · unfold maybeStartBktJob; rw [ite_eq_left hc]
    exact ⟨hsi, rfl, rfl, rfl, rfl, fun _ => rfl, le_rfl, fun _ _ _ _ => rfl⟩
  · push Not at hc
    have hh_b := hsi.hyst_tick hb; unfold BktHyst at hh_b; rw [ite_eq_left hc] at hh_b
    by_cases hr5 : 5 * bp.K ≤ bp.r b
    · have ht16 : t = 16 ∧ bp.r b = 5 * bp.K := hh_b.1.elim (fun h => by omega) id
      have h5_ul := hv.unresLen_ge_five_of_promote hb hc hr5 fun b' hb' hne =>
        ⟨0, Nat.zero_le 16, hsi.hyst_other b' hb' (fun he => hne (he ▸ hc))⟩
      have hprom : 5 * bp.K ≤ bp.r b ∧ bp.q b < bp.maxSlabs ∧ 5 ≤ bp.unresLen :=
        ⟨hr5, hv.prom_q_lt_of_bktCount_le hb (hsi.bktCount_le b hb) (Or.inl hr5), h5_ul⟩
      obtain ⟨_, _, hP_add3, hP_avoids⟩ := hv.findPromoteIdx_spec h5_ul
      set idx := bp.findPromoteIdx; set P_act := bp.unresStack idx
      dsimp only; unfold maybeStartBktJob at hcv_m hn_m hbc_m htp_m ⊢
      rw [ite_eq_right (not_not.mpr hc), ite_eq_left hprom] at hcv_m hn_m hbc_m htp_m ⊢
      set bp_m := maybeStartPromoteState bp b
      have hbt_p : ∀ Q ≠ P_act, bp_m.blkTag Q = bp.blkTag Q := fun Q h => Function.update_of_ne h ..
      refine ⟨hsi.of_preserved hcv_m rfl rfl rfl rfl hbc_m hsi.t_le
          (fun _ => by
            simp only [BktHyst, actCur, show bp_m.actCode b = 1 from Function.update_self ..,
              show bp_m.K = bp.K from rfl, show bp_m.r b = bp.r b from rfl,
              show (1 : ℕ) = 0 ↔ False by decide, show 1 ≤ bp.K by omega, ↓reduceIte,
              ht16.1, ht16.2]; omega)
          (fun b' hb' hne => bktHyst_of_unchanged (bp := bp) rfl rfl rfl
            (Function.update_of_ne hne ..) (hsi.hyst_other b' hb' hne))
          (fun P htag => if hp : P = P_act then by omega
            else hsi.low_blk P (by rwa [hbt_p P hp] at htag))
          rfl rfl rfl,
        rfl, rfl, rfl, hn_m, hbc_m, topDebt_le_of_blkWork_le rfl rfl rfl rfl rfl rfl hsrc_lt
          (fun hge2 h => by rwa [hbt_p _ (by omega)] at h)
          (fun Q hQ hcond => by
            have hneQ : Q ≠ P_act := hcond.elim (fun h => by omega)
              (fun ⟨ha, hq⟩ => by rw [hq]; exact (hP_avoids.resolve_left ha).2.symm)
            exact (blkWork_eq_of_retag_idle (bp_m := bp_m) hv hQ hc rfl (hbt_p Q hneQ)
              (fun ht2 => (Function.update_of_ne hneQ ..).trans
                (hv.unresRemoveAt_blkMeta1_ne0 (by rw [ht2]; decide)))
              (fun _ hne => Function.update_of_ne hne ..)).le), htp_m⟩
    · by_cases hdem : 0 < bp.q b ∧ 2 * bp.r b ≤ 7 * bp.K
      · have ht16 : t = 16 ∧ 7 * bp.K ≤ 2 * (bp.r b + 1) ∧ 2 * bp.r b ≤ 7 * bp.K :=
          (hh_b.2 hdem.1).elim (fun h => by omega) id
        set vp := bp.q b - 1; set P_act := bp.slabOf b vp
        have hP_tag1 : bp.blkTag P_act = 1 := (hv.slab_fwd b hb vp (by omega)).2.1
        obtain ⟨hM₁, hK₁, hms₁, _, hq₁, hr₁, _, hac₁, _, _, _, hbt₁, hm1₁, _, _, _, _,
          htsa₁, htss₁, htsd₁, htsc₁, _⟩ := bp.allocTbFor_unchanged P_act
        dsimp only; unfold maybeStartBktJob at hcv_m hn_m hbc_m htp_m ⊢
        rw [ite_eq_right (not_not.mpr hc), ite_eq_right (fun h => hr5 h.1),
          ite_eq_left hdem] at hcv_m hn_m hbc_m htp_m ⊢
        set bp_m := maybeStartDemoteState bp b
        have hK_m : bp_m.K = bp.K := hK₁
        have hBf_m : bp_m.bFull = bp.bFull := by unfold bFull; rw [hn_m, hK_m]
        have hbt_m : bp_m.blkTag = Function.update bp.blkTag P_act 2 := by
          dsimp only [bp_m, maybeStartDemoteState]; rw [← hbt₁]
        have hm1_m : bp_m.blkMeta1 = Function.update bp.blkMeta1 P_act b := by
          dsimp only [bp_m, maybeStartDemoteState]; rw [← hm1₁]
        have hac_m : bp_m.actCode = Function.update bp.actCode b (2 * bp.K) := by
          dsimp only [bp_m, maybeStartDemoteState]; rw [← hac₁]
        have htag_imp : ∀ P, bp_m.blkTag P ≠ 0 → bp.blkTag P ≠ 0 := fun P htag => by
          rw [hbt_m] at htag
          exact if hp : P = P_act then by rw [hp, hP_tag1]; decide
            else by rwa [Function.update_of_ne hp] at htag
        refine ⟨hsi.of_preserved hcv_m hM₁ hK₁ hms₁ hBf_m hbc_m hsi.t_le
            (fun _ => by
              simp only [BktHyst, actCur, hac_m, Function.update_self, show bp_m.K = bp.K from hK₁,
                show bp_m.r b = bp.r b + bp.K from Function.update_self ..,
                show 2 * bp.K ≠ 0 by omega, show ¬2 * bp.K ≤ bp.K by omega,
                ↓reduceIte, ht16.1]; omega)
            (fun b' hb' hne => bktHyst_of_unchanged hK₁
              ((Function.update_of_ne hne ..).trans (congrFun hq₁ b'))
              ((Function.update_of_ne hne ..).trans (congrFun hr₁ b'))
              (by rw [hac_m, Function.update_of_ne hne]) (hsi.hyst_other b' hb' hne))
            (fun P htag => hsi.low_blk P (htag_imp P htag))
            htsa₁ htss₁ htsd₁, hM₁, hK₁, hms₁, hn_m, hbc_m,
          topDebt_le_of_blkWork_le hBf_m hK₁ htsa₁ htss₁ htsd₁ htsc₁ hsrc_lt
            (fun _ => htag_imp _) fun Q hQ _ => le_of_eq (by
              by_cases hp : Q = P_act
              · subst hp
                simp only [blkWork, actCur, show bp_m.K = bp.K from hK₁, hbt_m, hm1_m, hac_m,
                  Function.update_self, hP_tag1, show (2 : ℕ) = 0 ↔ False by decide,
                  show (2 : ℕ) = 1 ↔ False by decide, show (1 : ℕ) = 0 ↔ False by decide,
                  show 2 * bp.K ≠ 0 by omega, show ¬2 * bp.K ≤ bp.K by omega,
                  show bp.K < 2 * bp.K by omega, ↓reduceIte]; omega
              · exact blkWork_eq_of_retag_idle hv hQ hc hK₁
                  (by rw [hbt_m, Function.update_of_ne hp])
                  (fun _ => by rw [hm1_m, Function.update_of_ne hp])
                  (fun _ hne => by rw [hac_m, Function.update_of_ne hne])), htp_m⟩
      · unfold maybeStartBktJob
        rw [ite_eq_right (not_not.mpr hc), ite_eq_right (fun h => hr5 h.1), ite_eq_right hdem]
        exact ⟨hsi, rfl, rfl, rfl, rfl, fun _ => rfl, le_rfl, fun _ _ _ _ => rfl⟩

private theorem StepInv.bktHyst_sub_of_idle {bp : BlockPoolState} {b t : ℕ}
    (hsi : bp.StepInv b t) (hb : b < bp.M) (hc0_m : (bp.maybeStartBktJob b).actCode b = 0) :
    (bp.maybeStartBktJob b).BktHyst b (t - 1) := by
  have hv := hsi.core
  have h_bp_c0 : bp.actCode b = 0 := by
    by_contra hne
    have h_eq : bp.maybeStartBktJob b = bp := by unfold maybeStartBktJob; rw [ite_eq_left hne]
    rw [h_eq] at hc0_m; exact hne hc0_m
  have hnot_r5 : ¬(5 * bp.K ≤ bp.r b) := fun hr5 => by
    have hq_lt := hv.prom_q_lt_of_bktCount_le hb (hsi.bktCount_le b hb) (Or.inl hr5)
    have h5_ul := hv.unresLen_ge_five_of_promote hb h_bp_c0 hr5 fun b' hb' hne =>
      ⟨0, Nat.zero_le 16, hsi.hyst_other b' hb' (fun he => hne (he ▸ h_bp_c0))⟩
    have hm_act : (bp.maybeStartBktJob b).actCode b = 1 := by
      unfold maybeStartBktJob
      rw [ite_eq_right (not_not.mpr h_bp_c0), ite_eq_left ⟨hr5, hq_lt, h5_ul⟩]
      exact Function.update_self ..
    rw [hm_act] at hc0_m; exact absurd hc0_m (by decide)
  have hnp : ¬(5 * bp.K ≤ bp.r b ∧ bp.q b < bp.maxSlabs ∧ 5 ≤ bp.unresLen) := fun h => hnot_r5 h.1
  have hnot_dem : ¬(0 < bp.q b ∧ 2 * bp.r b ≤ 7 * bp.K) := fun hdem => by
    have hm_act : (bp.maybeStartBktJob b).actCode b = 2 * bp.K := by
      unfold maybeStartBktJob
      rw [ite_eq_right (not_not.mpr h_bp_c0), ite_eq_right hnp, ite_eq_left hdem]
      exact Function.update_self ..
    have := hv.K_ge; rw [hm_act] at hc0_m; omega
  have h_eq : bp.maybeStartBktJob b = bp := by
    unfold maybeStartBktJob
    rw [ite_eq_right (not_not.mpr h_bp_c0), ite_eq_right hnp, ite_eq_right hnot_dem]
  rw [h_eq]; unfold BktHyst; rw [ite_eq_left h_bp_c0]
  exact ⟨Or.inl (by omega), fun hq0 => Or.inl (by by_contra hle; exact hnot_dem ⟨hq0, by omega⟩)⟩

private theorem StepInv.bktTickOne_spec {bp : BlockPoolState} {b t : ℕ}
    (hsi : bp.StepInv b t) (hb : b < bp.M) :
    let (bp', osw) := bp.bktTickOne b
    bp'.StepInv b (t - 1) ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧
    bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    bp'.topDebt ≤ bp.topDebt ∧
    (∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  obtain ⟨hsi_m, hM_m, hK_m, hms_m, hn_m, hbc_m, hdebt_m, htp_m⟩ := hsi.maybeStartBktJob_step hb
  set bp_m := bp.maybeStartBktJob b
  have hv_m := hsi_m.core
  have hb_m : b < bp_m.M := hM_m.symm ▸ hb
  have hprom_q : bp_m.actCode b = bp_m.K → bp_m.q b < bp_m.maxSlabs := fun hcK =>
    hv_m.prom_q_lt_of_bktCount_le hb_m (hsi_m.bktCount_le b hb_m) (Or.inr hcK)
  have hact_spec := hv_m.actStepOne_spec hb_m hprom_q
  rcases hstep : bp_m.actStepOne b with ⟨bp', osw⟩
  rw [hstep] at hact_spec
  obtain ⟨hcv', hn', hbc', hsw', harr'⟩ := hact_spec
  have hbp'_fst : bp' = (bp_m.actStepOne b).1 := by rw [hstep]
  by_cases hc0_m : bp_m.actCode b = 0
  · have hbp'_eq : bp' = bp_m ∧ osw = none := by
      unfold actStepOne at hstep; rw [ite_eq_left hc0_m] at hstep
      exact ⟨(Prod.mk.inj hstep).1.symm, (Prod.mk.inj hstep).2.symm⟩
    rw [show bp.bktTickOne b = (bp', osw) from hstep, hbp'_eq.1, hbp'_eq.2]
    refine ⟨{ hsi_m with t_le := by have := hsi_m.t_le; omega
                         hyst_tick := fun _ => hsi.bktHyst_sub_of_idle hb hc0_m },
      hM_m, hK_m, hms_m, hn_m, hbc_m, hdebt_m, fun _ h => by simp at h,
      fun arr b' loc' hb' hloc' => congrArg arr (htp_m b' hb' loc' hloc')⟩
  · rw [show bp.bktTickOne b = (bp', osw) from hstep]
    have hh_m := hsi_m.hyst_tick hb_m
    obtain ⟨hbw_step, htag_imp, hM', hK', hms', hBf', htsa', htss', htsd', htsc', hh_oth⟩ :=
      actStepOne_blkWork_and_hyst hv_m hb_m hc0_m
        (hh_m.promote_cur_lt_r hv_m.K_ge (hv_m.bkt_bounds b hb_m).2.2.2.1 hsi_m.t_le hc0_m)
    rw [← hbp'_fst] at hbw_step htag_imp hM' hK' hms' hBf' htsa' htss' htsd' htsc' hh_oth
    have hh_sub : bp'.BktHyst b (t - 1) := by
      rw [hbp'_fst]; exact actStepOne_bktHyst hv_m hb_m hc0_m hsi_m.t_le hh_m
    have hdebt' : bp'.topDebt ≤ bp_m.topDebt :=
      topDebt_le_of_blkWork_le hBf' hK' htsa' htss' htsd' htsc'
        (fun ha => (hv_m.topSwap_valid (by have := hv_m.topSwap_act_le; omega)).2.1)
        (fun _ => htag_imp _) (fun P hP _ => by rw [hbw_step P hP]; split_ifs <;> omega)
    have hsi' : bp'.StepInv b (t - 1) :=
      hsi_m.of_preserved hcv' hM' hK' hms' hBf' hbc' (by have := hsi_m.t_le; omega)
        (fun _ => hh_sub) (fun b' hb' hne => hh_oth b' hne 0 (hsi_m.hyst_other b' hb' hne))
        (fun P htag => hsi_m.low_blk P (htag_imp P htag)) htsa' htss' htsd'
    refine ⟨hsi', hM'.trans hM_m, hK'.trans hK_m, hms'.trans hms_m, hn'.trans hn_m,
      fun b' => (hbc' b').trans (hbc_m b'), hdebt'.trans hdebt_m,
      fun sw hsw => hn_m ▸ hsw' sw hsw, fun arr b' loc' hb' hloc' =>
        (harr' arr b' loc' (hM_m.symm ▸ hb') ((hbc_m b').symm ▸ hloc')).trans
          (congrArg arr (htp_m b' hb' loc' hloc'))⟩

private theorem opt_cons_swaps_spec.{u} {bp bp₁ bp₂ : BlockPoolState}
    {osw : Option PhysSwap} {sws : List PhysSwap} {t : ℕ}
    (hM₁ : bp₁.M = bp.M) (hn₁ : bp₁.nSide = bp.nSide)
    (hbc₁ : ∀ b', bp₁.bktCount b' = bp.bktCount b')
    (hsw₁ : ∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide)
    (harr₁ : ∀ {α : Type u} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp₁.toPhys b' loc') = arr (bp.toPhys b' loc'))
    (hlen' : sws.length ≤ t)
    (hsw' : ∀ sw ∈ sws, sw.p₁ < bp₁.nSide ∧ sw.p₂ < bp₁.nSide)
    (harr' : ∀ {α : Type u} (arr : ℕ → α) (b' loc' : ℕ), b' < bp₁.M → loc' < bp₁.bktCount b' →
      applySwaps sws arr (bp₂.toPhys b' loc') = arr (bp₁.toPhys b' loc')) :
    (osw.toList ++ sws).length ≤ t + 1 ∧
    (∀ sw ∈ osw.toList ++ sws, sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type u} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps (osw.toList ++ sws) arr (bp₂.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  have hopt_len : osw.toList.length ≤ 1 := by cases osw <;> simp
  refine ⟨by rw [List.length_append]; omega, fun sw hm => ?_, fun arr b' loc' hb' hloc' => ?_⟩
  · rcases List.mem_append.mp hm with h1 | h2
    · cases osw with
      | none => simp at h1
      | some s =>
          rw [Option.toList_some, List.mem_singleton] at h1
          exact hsw₁ sw (congrArg some h1.symm)
    · exact hn₁ ▸ hsw' sw h2
  · rw [applySwaps_append]
    exact (harr' (applySwaps osw.toList arr) b' loc' (hM₁.symm ▸ hb')
      ((hbc₁ b').symm ▸ hloc')).trans (harr₁ arr b' loc' hb' hloc')

private def iterPoolSwaps (step : BlockPoolState → BlockPoolState × Option PhysSwap) :
    ℕ → BlockPoolState → BlockPoolState × List PhysSwap
  | 0, bp => (bp, [])
  | t + 1, bp =>
    let (bp₁, osw) := step bp
    let (bp₂, sws) := iterPoolSwaps step t bp₁
    (bp₂, osw.toList ++ sws)

private theorem iterPoolSwaps_spec.{u}
    {step : BlockPoolState → BlockPoolState × Option PhysSwap}
    {Inv : ℕ → BlockPoolState → Prop}
    (hstep : ∀ k bp, Inv (k + 1) bp →
      let (bp₁, osw) := step bp
      Inv k bp₁ ∧ bp₁.M = bp.M ∧ bp₁.K = bp.K ∧ bp₁.maxSlabs = bp.maxSlabs ∧
      bp₁.nSide = bp.nSide ∧ (∀ b', bp₁.bktCount b' = bp.bktCount b') ∧
      (∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
      (∀ {α : Type u} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
        applySwaps osw.toList arr (bp₁.toPhys b' loc') = arr (bp.toPhys b' loc'))) :
    ∀ t {bp : BlockPoolState}, Inv t bp →
      let (bp', sws) := iterPoolSwaps step t bp
      Inv 0 bp' ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧
      bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
      sws.length ≤ t ∧ (∀ sw ∈ sws, sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
      (∀ {α : Type u} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
        applySwaps sws arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc'))
  | 0, _, hinv =>
    ⟨hinv, rfl, rfl, rfl, rfl, fun _ => rfl, le_rfl, fun _ h => by simp at h,
      fun _ _ _ _ _ => rfl⟩
  | t + 1, bp, hinv => by
    have hs := hstep t bp hinv
    rcases heq : step bp with ⟨bp₁, osw⟩
    rw [heq] at hs
    obtain ⟨hinv₁, hM₁, hK₁, hms₁, hn₁, hbc₁, hsw₁, harr₁⟩ := hs
    have ih := iterPoolSwaps_spec hstep t hinv₁
    rcases hrec : iterPoolSwaps step t bp₁ with ⟨bp₂, sws⟩
    rw [hrec] at ih
    obtain ⟨hinv', hM', hK', hms', hn', hbc', hlen', hsw', harr'⟩ := ih
    unfold iterPoolSwaps; dsimp only; rw [heq]; dsimp only; rw [hrec]; dsimp only
    obtain ⟨hlen, hsw, harr⟩ :=
      opt_cons_swaps_spec hM₁ hn₁ hbc₁ hsw₁ harr₁ hlen' hsw' harr'
    exact ⟨hinv', hM'.trans hM₁, hK'.trans hK₁, hms'.trans hms₁, hn'.trans hn₁,
      fun b' => (hbc' b').trans (hbc₁ b'), hlen, hsw, harr⟩

private def runBktTicks (b t : ℕ) (bp : BlockPoolState) : BlockPoolState × List PhysSwap :=
  iterPoolSwaps (fun s => s.bktTickOne b) t bp

private theorem StepInv.runBktTicks_spec.{u} {b : ℕ} (t : ℕ) {bp : BlockPoolState}
    (hb : b < bp.M) (hsi : bp.StepInv b t) :
    let (bp', sws) := runBktTicks b t bp
    bp'.StepInv b 0 ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧
    bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    bp'.topDebt ≤ bp.topDebt ∧
    sws.length ≤ t ∧ (∀ sw ∈ sws, sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type u} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps sws arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  have h := iterPoolSwaps_spec.{u} (step := fun s => s.bktTickOne b)
    (Inv := fun k s => b < s.M ∧ s.StepInv b k ∧ s.topDebt ≤ bp.topDebt)
    (fun k s ⟨hb_s, hsi_s, hd_s⟩ => by
      have hs := hsi_s.bktTickOne_spec hb_s
      rcases heq : s.bktTickOne b with ⟨s₁, osw⟩
      rw [heq] at hs; obtain ⟨hsi₁, hM₁, hK₁, hms₁, hn₁, hbc₁, hd₁, hsw₁, harr₁⟩ := hs
      exact ⟨⟨hM₁.symm ▸ hb_s, hsi₁, hd₁.trans hd_s⟩, hM₁, hK₁, hms₁, hn₁, hbc₁, hsw₁, harr₁⟩)
    t ⟨hb, hsi, le_rfl⟩
  rcases hr : runBktTicks b t bp with ⟨bp', sws⟩
  dsimp only [runBktTicks] at hr; rw [hr] at h
  obtain ⟨⟨_, hsi', hd'⟩, hM', hK', hms', hn', hbc', hlen', hsw', harr'⟩ := h
  exact ⟨hsi', hM', hK', hms', hn', hbc', hd', hlen', hsw', harr'⟩

private theorem StepInv.topSwapStepOne_debt_and_inv {bp : BlockPoolState} {b₀ : ℕ}
    (hsi : bp.StepInv b₀ 0) (ha1 : bp.topSwapAct = 1) :
    let bp' := bp.topSwapStepOne.1
    bp'.StepInv b₀ 0 ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧
    bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    (2 ≤ bp.bFull →
      (bp.topSwapSrc = bp.bFull - 2 ∨ bp.topSwapDst = bp.bFull - 2 ∨
        bp.blkTag (bp.bFull - 2) ≠ 0) →
      bp'.topDebt = bp.topDebt - 1) := by
  have hv := hsi.core
  obtain ⟨hcur_lt, hS_lt, hD_lt, hD_tag0, hSD⟩ := hv.topSwap_valid ha1
  obtain ⟨_, hD_low⟩ := hsi.low_swap ha1
  have hcv_ts : bp.topSwapStepOne.1.CoreValid := (CoreValid.topSwapStepOne_spec.{0} hv).1
  rcases hts : bp.topSwapStepOne with ⟨bp_ts, osw_ts⟩
  rw [hts] at hcv_ts; dsimp only
  unfold topSwapStepOne at hts
  rw [ite_eq_right (by omega : bp.topSwapAct ≠ 0)] at hts; dsimp only at hts
  by_cases hmid : bp.topSwapCur + 1 < bp.K
  · rw [ite_eq_left hmid] at hts; injection hts with hts_eq _; rw [← hts_eq]
    set bp' : BlockPoolState := { bp with topSwapCur := bp.topSwapCur + 1 }
    have hsi' : bp'.StepInv b₀ 0 :=
      { hsi with core := { hv with topSwap_valid := fun _ => ⟨hmid, hS_lt, hD_lt, hD_tag0, hSD⟩ } }
    refine ⟨hsi', rfl, rfl, rfl, rfl, fun _ => rfl, fun hge2 hcond => ?_⟩
    unfold topDebt
    have hnot2 : ¬bp.bFull < 2 := not_lt.mpr hge2
    have hbw_eq : ∀ Q, bp'.blkWork Q = bp.blkWork Q := fun _ => rfl
    simp only [show bp'.bFull = bp.bFull from rfl, show bp'.K = bp.K from rfl,
      show bp'.topSwapAct = 1 from ha1, ha1, show bp'.topSwapSrc = bp.topSwapSrc from rfl,
      show bp'.topSwapDst = bp.topSwapDst from rfl,
      show bp'.topSwapCur = bp.topSwapCur + 1 from rfl, show bp'.blkTag = bp.blkTag from rfl,
      hbw_eq, hnot2, show (1 : ℕ) = 0 ↔ False by decide, ↓reduceIte]
    set P := bp.bFull - 2
    by_cases hs : bp.topSwapSrc = P
    · rw [ite_eq_left hs, ite_eq_left hs]; omega
    · rw [ite_eq_right hs, ite_eq_right hs]
      by_cases hd : bp.topSwapDst = P
      · rw [ite_eq_left hd, ite_eq_left hd]; omega
      · rw [ite_eq_right hd, ite_eq_right hd]
        have htP : bp.blkTag P ≠ 0 := hcond.elim (fun h => absurd h hs)
          (fun h => h.elim (fun h => absurd h hd) id)
        rw [ite_eq_right htP, ite_eq_right htP]; omega
  · rw [ite_eq_right hmid] at hts; injection hts with hts_eq _; rw [← hts_eq]
    have hcur_top : bp.topSwapCur + 1 = bp.K := by omega
    set S := bp.topSwapSrc; set D := bp.topSwapDst; set bp' := bp.commitTopSwap
    obtain ⟨hf, hbt', hbm1', _, _⟩ := hv.commitTopSwap_fields_and_unres ha1
    obtain ⟨hM', hK', hms', hn_c, hq', hr', _, hac', _, _, _, _, _, _, _, htsa'⟩ := hf
    have hBf' : bp'.bFull = bp.bFull := by unfold bFull; rw [hn_c, hK']
    have hsi' : bp'.StepInv b₀ 0 :=
      { core := hts_eq ▸ hcv_ts, t_le := Nat.zero_le 16
        bktCount_le := fun b' hb' => by
          rw [hM'] at hb'; unfold bktCount; rw [hq', hK', hr', hms']; exact hsi.bktCount_le b' hb'
        hyst_tick := fun hb0 => bktHyst_of_unchanged hK' (congrFun hq' b₀) (congrFun hr' b₀)
          (congrFun hac' b₀) (hsi.hyst_tick (hM' ▸ hb0))
        hyst_other := fun b' hb' hne => bktHyst_of_unchanged hK' (congrFun hq' b') (congrFun hr' b')
          (congrFun hac' b') (hsi.hyst_other b' (hM' ▸ hb') hne)
        low_blk := fun P htag => by
          rw [hBf']; rw [hbt'] at htag
          by_cases ps : P = S
          · rw [ps, Equiv.swap_apply_left, hD_tag0] at htag; exact absurd rfl htag
          · by_cases pd : P = D
            · exact pd ▸ hD_low
            · rw [Equiv.swap_apply_of_ne_of_ne ps pd] at htag; exact hsi.low_blk P htag
        low_swap := fun h1 => by rw [htsa'] at h1; exact absurd h1 (by decide) }
    refine ⟨hsi', hM', hK', hms', hn_c, fun b' => by unfold bktCount; rw [hq', hK', hr'],
      fun hge2 hcond => ?_⟩
    unfold topDebt
    rw [hBf', hK', htsa', ha1, ite_eq_right (not_lt.mpr hge2), ite_eq_right (not_lt.mpr hge2)]
    dsimp only; rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
    set P := bp.bFull - 2
    by_cases hs : S = P
    · rw [ite_eq_left hs]; unfold blkWork
      rw [hbt', ← hs, Equiv.swap_apply_left, hD_tag0, ite_eq_left rfl]; omega
    · rw [ite_eq_right hs]
      by_cases hd : D = P
      · rw [ite_eq_left hd]
        have hbw_DP : bp'.blkWork P = bp.blkWork S := by
          unfold blkWork
          rw [hK', ← hd, hbt', hbm1', Equiv.swap_apply_right]
          dsimp only
          rw [hac', show ∀ x, bp'.actCur x = bp.actCur x from
            fun x => actCur_of_eq hK' (congrFun hac' x)]
        dsimp only [S] at hbw_DP; rw [hbw_DP]; omega
      · rw [ite_eq_right hd]
        have htP : bp.blkTag P ≠ 0 := hcond.elim (fun h => absurd h hs)
          (fun h => h.elim (fun h => absurd h hd) id)
        have hτP : Equiv.swap bp.topSwapSrc bp.topSwapDst P = P :=
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs) (Ne.symm hd)
        rw [ite_eq_right htP, blkWork_eq_of_unchanged hK' (by rw [hbt', hτP])
          (fun _ _ => ⟨by rw [hbm1', hτP], congrFun hac' _⟩)]; omega

private theorem StepInv.topClean_noop {bp bp' : BlockPoolState} {b₀ : ℕ} {osw : Option PhysSwap}
    (hsi : bp.StepInv b₀ 0) (heq : (bp, none) = (bp', osw)) (hd0 : bp.topDebt = 0) :
    bp'.StepInv b₀ 0 ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧
    bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    bp'.topDebt = bp.topDebt - 1 ∧
    (∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨hsi, rfl, rfl, rfl, rfl, fun _ => rfl, by rw [hd0], fun _ h => by simp at h,
    fun _ _ _ _ _ => rfl⟩

private theorem StepInv.topCleanOne_debt_spec {bp : BlockPoolState} {b₀ : ℕ}
    (hsi : bp.StepInv b₀ 0) :
    let (bp', osw) := bp.topCleanOne
    bp'.StepInv b₀ 0 ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧
    bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    bp'.topDebt = bp.topDebt - 1 ∧
    (∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  have hv := hsi.core
  have hh_all : ∀ b' < bp.M, bp.BktHyst b' 0 := fun b' hb' =>
    if he : b' = b₀ then he ▸ hsi.hyst_tick (he ▸ hb') else hsi.hyst_other b' hb' he
  have htc_core := hv.topCleanOne_spec fun b hb hcK =>
    hv.prom_q_lt_of_bktCount_le hb (hsi.bktCount_le b hb) (Or.inr hcK)
  rcases htc : bp.topCleanOne with ⟨bp', osw⟩
  rw [htc] at htc_core
  obtain ⟨hcv', hn', hbc', hsw', harr'⟩ := htc_core
  unfold topCleanOne at htc
  by_cases hlt2 : bp.bFull < 2
  · rw [ite_eq_left hlt2] at htc
    exact hsi.topClean_noop htc (by unfold topDebt; rw [ite_eq_left hlt2])
  · rw [ite_eq_right hlt2] at htc; dsimp only at htc
    have hge2 : 2 ≤ bp.bFull := by omega
    set P := bp.bFull - 2
    by_cases ha1 : bp.topSwapAct = 1
    · rw [ite_eq_left ha1] at htc
      by_cases hcond : bp.topSwapSrc = P ∨ bp.topSwapDst = P ∨ bp.blkTag P ≠ 0
      · rw [ite_eq_left hcond] at htc
        obtain ⟨hsi_s, hM_s, hK_s, hms_s, _, _, hdebt_s⟩ := hsi.topSwapStepOne_debt_and_inv ha1
        have heq : bp' = bp.topSwapStepOne.1 := by rw [htc]
        rw [← heq] at hsi_s hM_s hK_s hms_s hdebt_s
        exact ⟨hsi_s, hM_s, hK_s, hms_s, hn', hbc', hdebt_s hge2 hcond, hsw', harr'⟩
      · rw [ite_eq_right hcond] at htc; push Not at hcond
        exact hsi.topClean_noop htc (by
          unfold topDebt; rw [ite_eq_right hlt2]; dsimp only
          rw [ite_eq_right (by omega), ite_eq_right hcond.1, ite_eq_right hcond.2.1,
            ite_eq_left hcond.2.2])
    · rw [ite_eq_right ha1] at htc
      have ha0 : bp.topSwapAct = 0 := by have := hv.topSwap_act_le; omega
      by_cases ht0 : bp.blkTag P = 0
      · rw [ite_eq_left ht0] at htc
        exact hsi.topClean_noop htc (by
          unfold topDebt; rw [ite_eq_right hlt2]; dsimp only
          rw [ite_eq_left ha0, (hv.blkWork_eq_zero_iff (by omega)).mpr ht0])
      · rw [ite_eq_right ht0] at htc
        by_cases ht2 : bp.blkTag P = 2
        · rw [ite_eq_left ht2] at htc
          have heq : bp' = (bp.actStepOne (bp.blkMeta1 P)).1 := by rw [htc]
          obtain ⟨hb_P, hc_ne_P, hab_P⟩ := hv.act_bwd P (by omega) ht2
          set b_P := bp.blkMeta1 P; have hh_bP := hh_all b_P hb_P
          obtain ⟨hbw_step, htag_imp, hM', hK', hms', hBf', htsa', htss', htsd', _, hh_oth⟩ :=
            actStepOne_blkWork_and_hyst hv hb_P hc_ne_P (hh_bP.promote_cur_lt_r hv.K_ge
              (hv.bkt_bounds b_P hb_P).2.2.2.1 (Nat.zero_le 16) hc_ne_P)
          have hh_bP' := actStepOne_bktHyst hv hb_P hc_ne_P (Nat.zero_le 16) hh_bP
          rw [← heq] at hbw_step htag_imp hM' hK' hms' hBf' htsa' htss' htsd' hh_oth hh_bP'
          have hh_all' : ∀ b' < bp'.M, bp'.BktHyst b' 0 := fun b' hb' =>
            if he : b' = b_P then he ▸ hh_bP' else hh_oth b' he 0 (hh_all b' (hM' ▸ hb'))
          have hdebt' : bp'.topDebt = bp.topDebt - 1 := by
            unfold topDebt
            rw [hBf', hK', htsa', ha0, ite_eq_right hlt2, ite_eq_right hlt2]; dsimp only
            rw [ite_eq_left rfl, ite_eq_left rfl, hbw_step P (by omega), ite_eq_left hab_P.symm]
          exact ⟨hsi.of_preserved hcv' hM' hK' hms' hBf' hbc' (Nat.zero_le 16) (hh_all' b₀)
              (fun b' hb' _ => hh_all' b' (hM'.symm ▸ hb'))
              (fun Q htag => hsi.low_blk Q (htag_imp Q htag)) htsa' htss' htsd',
            hM', hK', hms', hn', hbc', hdebt', hsw', harr'⟩
        · rw [ite_eq_right ht2] at htc
          have ht1 : bp.blkTag P = 1 := by have := hv.blkTag_lt P (by omega); omega
          have h3 : 3 ≤ bp.unresLen := hv.unresLen_ge_three_of_slab (by omega) ht1 hh_all
          rw [ite_eq_left h3] at htc
          obtain ⟨_, hidx_lt, hD_add3⟩ := hv.findTopSwapIdx_spec h3
          obtain ⟨hD_lt, hD_tag0, _⟩ := hv.unres_fwd bp.findTopSwapIdx hidx_lt
          set D := bp.unresStack bp.findTopSwapIdx
          set bp_s : BlockPoolState :=
            { bp with topSwapAct := 1, topSwapSrc := P, topSwapDst := D, topSwapCur := 0 }
          have hsi_s : bp_s.StepInv b₀ 0 :=
            { hsi with
              core := { hv with topSwap_act_le := le_rfl
                                topSwap_valid := fun _ =>
                                  ⟨hv.K_pos, by change P < bp.bFull; omega, hD_lt, hD_tag0,
                                    by change P ≠ D; omega⟩ }
              low_swap := fun _ =>
                ⟨by change P + 2 ≤ bp.bFull; omega, by change D + 2 ≤ bp.bFull; omega⟩ }
          obtain ⟨hsi', hM', hK', hms', _, _, hdebt_s⟩ := hsi_s.topSwapStepOne_debt_and_inv rfl
          have heq : bp' = bp_s.topSwapStepOne.1 := by rw [htc]
          rw [← heq] at hsi' hM' hK' hms' hdebt_s
          have hdebt_bps : bp_s.topDebt = bp.topDebt := by
            unfold topDebt
            rw [show bp_s.bFull = bp.bFull from rfl, show bp_s.K = bp.K from rfl,
              show bp_s.topSwapAct = 1 from rfl, show bp_s.topSwapSrc = P from rfl,
              show bp_s.topSwapCur = 0 from rfl, ha0, ite_eq_right hlt2, ite_eq_right hlt2]
            dsimp only
            rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0), ite_eq_left rfl, ite_eq_left rfl]
            unfold blkWork; rw [ite_eq_right (by rw [ht1]; decide), ite_eq_left ht1]; omega
          exact ⟨hsi', hM', hK', hms', hn', hbc', by rw [hdebt_s hge2 (Or.inl rfl), hdebt_bps],
            hsw', harr'⟩

private def runTopCleanTicks (t : ℕ) (bp : BlockPoolState) : BlockPoolState × List PhysSwap :=
  iterPoolSwaps BlockPoolState.topCleanOne t bp

private theorem StepInv.runTopCleanTicks_spec.{u} {b₀ : ℕ} (t : ℕ) {bp : BlockPoolState}
    (hsi : bp.StepInv b₀ 0) :
    let (bp', sws) := runTopCleanTicks t bp
    bp'.StepInv b₀ 0 ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧
    bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    bp'.topDebt = bp.topDebt - t ∧
    sws.length ≤ t ∧ (∀ sw ∈ sws, sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type u} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps sws arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  have h := iterPoolSwaps_spec.{u} (step := BlockPoolState.topCleanOne)
    (Inv := fun k s => s.StepInv b₀ 0 ∧ k ≤ t ∧ s.topDebt = bp.topDebt - (t - k))
    (fun k s ⟨hsi_s, hk_le, hd_s⟩ => by
      have hs := hsi_s.topCleanOne_debt_spec
      rcases heq : s.topCleanOne with ⟨s₁, osw⟩
      rw [heq] at hs; obtain ⟨hsi₁, hM₁, hK₁, hms₁, hn₁, hbc₁, hd₁, hsw₁, harr₁⟩ := hs
      exact ⟨⟨hsi₁, by omega, by rw [hd₁, hd_s]; omega⟩, hM₁, hK₁, hms₁, hn₁, hbc₁, hsw₁, harr₁⟩)
    t ⟨hsi, le_rfl, by omega⟩
  rcases hr : runTopCleanTicks t bp with ⟨bp', sws⟩
  dsimp only [runTopCleanTicks] at hr; rw [hr] at h
  obtain ⟨⟨hsi', _, hd'⟩, hM', hK', hms', hn', hbc', hlen', hsw', harr'⟩ := h
  exact ⟨hsi', hM', hK', hms', hn', hbc', by rw [hd', Nat.sub_zero], hlen', hsw', harr'⟩

attribute [local irreducible] runBktTicks runTopCleanTicks

private def rawPostAppend (bp : BlockPoolState) (b : ℕ) : BlockPoolState :=
  let t_new := bp.blkMeta2 bp.bFull * bp.K + bp.rem
  let rk_new := (bp.head b + bp.r b) % (6 * bp.K)
  let bp₁ : BlockPoolState :=
    { bp with
      nSide := bp.nSide + 1
      r := Function.update bp.r b (bp.r b + 1)
      tailRing := Function.update bp.tailRing b (Function.update (bp.tailRing b) rk_new t_new)
      tailOwnerBkt := Function.update bp.tailOwnerBkt t_new b
      tailOwnerRing := Function.update bp.tailOwnerRing t_new rk_new }
  if bp.rem + 1 < bp.K then bp₁
  else
    let bp_alloc := (bp₁.unresPush bp.bFull).allocTbFor (bp.bFull + 1)
    { bp_alloc with blkTag := Function.update bp_alloc.blkTag (bp.bFull + 1) 0 }

private theorem rawAppend_common_facts {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) :
    let t_new := bp.blkMeta2 bp.bFull * bp.K + bp.rem
    let rk_new := (bp.head b + bp.r b) % (6 * bp.K)
    bp.r b + 1 < 6 * bp.K ∧
    t_new / bp.K = bp.blkMeta2 bp.bFull ∧
    t_new % bp.K = bp.rem ∧
    t_new < 8 * bp.M * bp.K ∧
    (∀ b' < bp.M, ∀ k, bp.actCur b' ≤ k → k < bp.r b' →
      bp.tailRing b' ((bp.head b' + k) % (6 * bp.K)) ≠ t_new) ∧
    (∀ k < bp.r b, (bp.head b + k) % (6 * bp.K) ≠ rk_new) ∧
    (∀ (bp_x : BlockPoolState), bp_x.actCode b = bp.actCode b → bp_x.K = bp.K →
      bp_x.q b = bp.q b → bp_x.r b = bp.r b + 1 → bp_x.BktHyst b 16) := by
  have hv := hbal.core; have hK := hv.K_pos; have hK64 := hv.K_ge
  obtain ⟨_, hr_lt, _, hc_le, _⟩ := hv.bkt_bounds b hb
  have hh_b := hbal.hyst b hb
  have hoff_lt : bp.rem < bp.K := Nat.mod_lt bp.nSide hK
  obtain ⟨htb_top_lt, htb_top_eq⟩ := hv.tb_fwd bp.bFull le_rfl (Or.inl hv.blkTag_top)
  have ht_div : (bp.blkMeta2 bp.bFull * bp.K + bp.rem) / bp.K = bp.blkMeta2 bp.bFull :=
    Nat.mul_add_div_of_lt _ hoff_lt
  have ht_mod : (bp.blkMeta2 bp.bFull * bp.K + bp.rem) % bp.K = bp.rem :=
    Nat.mul_add_mod_of_lt hoff_lt
  refine ⟨by unfold BktHyst at hh_b; have := actCur_le_K hc_le; split_ifs at hh_b <;> omega,
    ht_div, ht_mod, by
      rw [Nat.mul_comm (bp.blkMeta2 bp.bFull)]
      exact Nat.mul_add_lt_mul_of_lt_of_lt (htb_top_lt.trans_le hv.tbHighWater_le_max) hoff_lt,
    fun b' hb' k hge hlt hte => by
      have htf := hv.tail_fwd b' hb' k hge hlt; dsimp only at htf
      rw [hte, ht_div, ht_mod, htb_top_eq] at htf
      rcases htf.2.2.2.1 with ⟨_, h1 | h2⟩ | ⟨h1, _, _⟩ <;> omega,
    fun k hk hrke =>
      ne_of_lt hk (Nat.add_left_cancel (mod_inj_of_range (Nat.le_add_right _ _)
        (Nat.add_lt_add_left (hk.trans hr_lt) _) (Nat.le_add_right _ _)
        (Nat.add_lt_add_left hr_lt _) hrke)),
    fun bp_x hc_x hK_x hq_x hr_x => by
      have hac_x := actCur_of_eq hK_x hc_x
      unfold BktHyst at hh_b ⊢; rw [hc_x, hK_x, hq_x, hr_x, hac_x]
      by_cases hc0 : bp.actCode b = 0
      · rw [ite_eq_left hc0] at hh_b ⊢
        refine ⟨by rcases hh_b.1 with h | ⟨h0, _⟩ <;> omega, fun hq0 => ?_⟩
        rcases hh_b.2 hq0 with h | ⟨h0, _⟩ <;> omega
      · rw [ite_eq_right hc0] at hh_b ⊢; split_ifs at hh_b ⊢ <;> omega⟩

private def UnresTbInv (bp : BlockPoolState) : Prop :=
  (∀ i < bp.unresLen, bp.unresStack i < bp.bFull ∧ bp.blkTag (bp.unresStack i) = 0 ∧
    bp.blkMeta1 (bp.unresStack i) = i) ∧
  (∀ P < bp.bFull, bp.blkTag P = 0 →
    bp.blkMeta1 P < bp.unresLen ∧ bp.unresStack (bp.blkMeta1 P) = P) ∧
  bp.TbAllocInv

private theorem CoreValid.unresTb_of_same {bp bp' : BlockPoolState} (hv : bp.CoreValid)
    (hM : bp'.M = bp.M) (hBf : bp'.bFull = bp.bFull) (hbt : bp'.blkTag = bp.blkTag)
    (hm1 : bp'.blkMeta1 = bp.blkMeta1) (hm2 : bp'.blkMeta2 = bp.blkMeta2)
    (huL : bp'.unresLen = bp.unresLen) (huS : bp'.unresStack = bp.unresStack)
    (hthw : bp'.tbHighWater = bp.tbHighWater) (hft : bp'.freeTbTop = bp.freeTbTop)
    (hfs : bp'.freeTbStack = bp.freeTbStack) (htpb : bp'.tbPhysBlk = bp.tbPhysBlk) :
    bp'.UnresTbInv :=
  ⟨fun i hi => by rw [huL] at hi; rw [huS, hBf, hbt, hm1]; exact hv.unres_fwd i hi,
   fun P hP ht => by rw [hBf] at hP; rw [hbt] at ht; rw [hm1, huL, huS]; exact hv.unres_bwd P hP ht,
   hv.tb_inv_of_same_tag02 hM hBf hthw hft hfs htpb hm2 fun _ _ => by rw [hbt]⟩

private theorem rawPostAppend_fields {bp : BlockPoolState} (hv : bp.CoreValid) (b : ℕ) :
    let bp' := bp.rawPostAppend b
    let t_new := bp.blkMeta2 bp.bFull * bp.K + bp.rem
    let rk_new := (bp.head b + bp.r b) % (6 * bp.K)
    (bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧ bp'.nSide = bp.nSide + 1 ∧
      bp'.q = bp.q ∧ bp'.r = Function.update bp.r b (bp.r b + 1) ∧ bp'.head = bp.head ∧
      bp'.actCode = bp.actCode ∧ bp'.actBlk = bp.actBlk ∧ bp'.slabOf = bp.slabOf ∧
      bp'.tailRing = Function.update bp.tailRing b (Function.update (bp.tailRing b) rk_new t_new) ∧
      bp'.tailOwnerBkt = Function.update bp.tailOwnerBkt t_new b ∧
      bp'.tailOwnerRing = Function.update bp.tailOwnerRing t_new rk_new ∧
      bp'.topSwapAct = bp.topSwapAct ∧ bp'.topSwapSrc = bp.topSwapSrc ∧
      bp'.topSwapDst = bp.topSwapDst ∧ bp'.topSwapCur = bp.topSwapCur) ∧
    (bp.rem + 1 < bp.K → bp'.bFull = bp.bFull ∧ bp'.rem = bp.rem + 1 ∧
      bp'.blkTag = bp.blkTag ∧ bp'.blkMeta1 = bp.blkMeta1 ∧ bp'.blkMeta2 = bp.blkMeta2) ∧
    (¬bp.rem + 1 < bp.K → bp'.bFull = bp.bFull + 1 ∧ bp'.rem = 0 ∧
      bp'.blkTag = Function.update bp.blkTag (bp.bFull + 1) 0 ∧
      bp'.blkMeta1 = Function.update bp.blkMeta1 bp.bFull bp.unresLen ∧
      bp'.unresLen = bp.unresLen + 1 ∧
      bp'.unresStack = Function.update bp.unresStack bp.unresLen bp.bFull ∧
      ∀ P ≠ bp.bFull + 1, bp'.blkMeta2 P = bp.blkMeta2 P) ∧
    bp.bFull ≤ bp'.bFull ∧
    (∀ P ≤ bp.bFull, bp'.blkTag P = bp.blkTag P ∧ bp'.blkMeta2 P = bp.blkMeta2 P) ∧
    (∀ P < bp.bFull, bp'.blkMeta1 P = bp.blkMeta1 P) ∧
    (∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) → bp'.tbPhysBlk (bp.blkMeta2 P) = P) ∧
    (∀ P off, off < bp.K →
      ((P ≤ bp'.bFull ∧ (P < bp'.bFull ∨ off < bp'.rem)) ↔
        ((P ≤ bp.bFull ∧ (P < bp.bFull ∨ off < bp.rem)) ∨ (P = bp.bFull ∧ off = bp.rem)))) := by
  have hK := hv.K_pos; have hrem_lt : bp.rem < bp.K := Nat.mod_lt bp.nSide hK
  set t_new := bp.blkMeta2 bp.bFull * bp.K + bp.rem
  set rk_new := (bp.head b + bp.r b) % (6 * bp.K)
  set bp₁ : BlockPoolState :=
    { bp with
      nSide := bp.nSide + 1, r := Function.update bp.r b (bp.r b + 1)
      tailRing := Function.update bp.tailRing b (Function.update (bp.tailRing b) rk_new t_new)
      tailOwnerBkt := Function.update bp.tailOwnerBkt t_new b
      tailOwnerRing := Function.update bp.tailOwnerRing t_new rk_new }
  by_cases hmid : bp.rem + 1 < bp.K
  · have hdef : bp.rawPostAppend b = bp₁ := by unfold rawPostAppend; rw [ite_eq_left hmid]
    have hns1 : bp.nSide + 1 = bp.bFull * bp.K + (bp.rem + 1) := by have := bp.nSide_eq; omega
    have hBf' : (bp.rawPostAppend b).bFull = bp.bFull := by
      rw [hdef]; change (bp.nSide + 1) / bp.K = _; rw [hns1]; exact Nat.mul_add_div_of_lt _ hmid
    have hrem' : (bp.rawPostAppend b).rem = bp.rem + 1 := by
      rw [hdef]; change (bp.nSide + 1) % bp.K = _; rw [hns1]; exact Nat.mul_add_mod_of_lt hmid
    dsimp only; rw [hBf', hrem']
    exact ⟨by rw [hdef]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl⟩,
      fun _ => ⟨rfl, rfl, by rw [hdef], by rw [hdef], by rw [hdef]⟩, fun hn => absurd hmid hn,
      le_rfl, fun _ _ => ⟨by rw [hdef], by rw [hdef]⟩, fun _ _ => by rw [hdef],
      fun P hP ht => by rw [hdef]; exact (hv.tb_fwd P hP ht).2, fun P off _ => by omega⟩
  · set bp_u := bp₁.unresPush bp.bFull
    have hdef : bp.rawPostAppend b =
        { bp_u.allocTbFor (bp.bFull + 1) with
          blkTag := Function.update (bp_u.allocTbFor (bp.bFull + 1)).blkTag
            (bp.bFull + 1) 0 } := by
      unfold rawPostAppend; rw [ite_eq_right hmid]
    obtain ⟨hM₁, hK₁, hms₁, hn₁, hq₁, hr₁, hhd₁, hac₁, hab₁, hsl₁, htr₁, hbt₁, hm1₁, huL₁, huS₁,
      hob₁, hor₁, htsa₁, htss₁, htsd₁, htsc₁, hm2₁⟩ := bp_u.allocTbFor_unchanged (bp.bFull + 1)
    have hns_eq : bp.nSide + 1 = (bp.bFull + 1) * bp.K := by
      have := bp.nSide_eq; rw [Nat.add_one_mul]; omega
    have hn_r : (bp.rawPostAppend b).nSide = bp.nSide + 1 := by rw [hdef]; exact hn₁
    have hK_r : (bp.rawPostAppend b).K = bp.K := by rw [hdef]; exact hK₁
    have hBf' : (bp.rawPostAppend b).bFull = bp.bFull + 1 := by
      change (bp.rawPostAppend b).nSide / (bp.rawPostAppend b).K = _
      rw [hn_r, hK_r, hns_eq, Nat.mul_div_cancel _ hK]
    have hrem' : (bp.rawPostAppend b).rem = 0 := by
      change (bp.rawPostAppend b).nSide % (bp.rawPostAppend b).K = _
      rw [hn_r, hK_r, hns_eq, Nat.mul_mod_left]
    have hbt' : (bp.rawPostAppend b).blkTag = Function.update bp.blkTag (bp.bFull + 1) 0 := by
      ext Q; rw [hdef]; dsimp only; rw [hbt₁]; dsimp only [bp_u, unresPush, bp₁]
      by_cases h1 : Q = bp.bFull + 1
      · subst h1; simp
      · rw [Function.update_of_ne h1, Function.update_of_ne h1]
        exact if h2 : Q = bp.bFull then by subst h2; rw [Function.update_self, hv.blkTag_top]
          else Function.update_of_ne h2 ..
    have htb_old : ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) →
        (bp.rawPostAppend b).tbPhysBlk (bp.blkMeta2 P) = P := fun P hP ht => by
      obtain ⟨htb_lt, htb_eq⟩ := hv.tb_fwd P hP ht
      rw [hdef]; change (bp_u.allocTbFor (bp.bFull + 1)).tbPhysBlk (bp.blkMeta2 P) = P
      unfold allocTbFor; split_ifs with hft
      · dsimp only [bp_u, unresPush, bp₁] at hft ⊢
        rw [Function.update_of_ne ((hv.freeTb_valid _ (by omega)).2 P hP ht), htb_eq]
      · dsimp only [bp_u, unresPush, bp₁] at hft ⊢
        rw [Function.update_of_ne (ne_of_lt htb_lt), htb_eq]
    dsimp only; rw [hBf', hrem']
    refine ⟨⟨by rw [hdef]; exact hM₁, hK_r, by rw [hdef]; exact hms₁, hn_r,
        by rw [hdef]; exact hq₁, by rw [hdef]; exact hr₁, by rw [hdef]; exact hhd₁,
        by rw [hdef]; exact hac₁, by rw [hdef]; exact hab₁, by rw [hdef]; exact hsl₁,
        by rw [hdef]; exact htr₁, by rw [hdef]; exact hob₁, by rw [hdef]; exact hor₁,
        by rw [hdef]; exact htsa₁, by rw [hdef]; exact htss₁, by rw [hdef]; exact htsd₁,
        by rw [hdef]; exact htsc₁⟩,
      fun h => absurd h hmid, fun _ => ⟨rfl, rfl, hbt', by rw [hdef]; exact hm1₁,
        by rw [hdef]; exact huL₁, by rw [hdef]; exact huS₁,
        fun P hne => by rw [hdef]; exact hm2₁ P hne⟩,
      by omega, fun P hP => ⟨by rw [hbt', Function.update_of_ne (by omega)],
        by rw [hdef]; exact hm2₁ P (by omega)⟩,
      fun P hP => by rw [hdef]; exact (congrFun hm1₁ P).trans (Function.update_of_ne (by omega) ..),
      htb_old, fun P off _ => by omega⟩

private theorem Balanced.rawPostAppend_tailInv {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) :
    (bp.rawPostAppend b).TailInv := by
  have hv := hbal.core; have hK := hv.K_pos
  obtain ⟨_, hr_lt, _, _, hcur_le_r⟩ := hv.bkt_bounds b hb
  obtain ⟨_, ht_div, ht_mod, ht_lt, ht_not_live, hrk_not_live, _⟩ := rawAppend_common_facts hbal hb
  obtain ⟨hf, _, _, hBf_le, hle_tag_m2, hlt_m1, htb_old, hdom_iff⟩ := rawPostAppend_fields hv b
  obtain ⟨hM', hK', _, _, _, hr', hhd', hac', _, _, htr', hob', hor', _, _, _, _⟩ := hf
  set bp' := bp.rawPostAppend b
  set t_new := bp.blkMeta2 bp.bFull * bp.K + bp.rem
  set rk_new := (bp.head b + bp.r b) % (6 * bp.K)
  have hacur' : ∀ x, bp'.actCur x = bp.actCur x := fun x => actCur_of_eq hK' (congrFun hac' x)
  refine ⟨fun b' hb' k hge hlt => ?_, fun P hP off hoff hdom hor => ?_⟩
  · rw [hM'] at hb'; rw [hacur'] at hge; rw [hr'] at hlt; dsimp only
    rw [hM', hK', hhd', htr', hob', hor']
    by_cases hnew : b' = b ∧ k = bp.r b
    · obtain ⟨rfl, rfl⟩ := hnew
      rw [Function.update_self, Function.update_self, ht_div, ht_mod,
        htb_old _ le_rfl (Or.inl hv.blkTag_top),
        (hle_tag_m2 _ le_rfl).1, (hle_tag_m2 _ le_rfl).2,
        Function.update_self, Function.update_self]
      have hdm := (hdom_iff bp.bFull bp.rem (Nat.mod_lt bp.nSide hK)).mpr (Or.inr ⟨rfl, rfl⟩)
      exact ⟨ht_lt, hdm.1, rfl, Or.inl ⟨hv.blkTag_top, hdm.2⟩, rfl, rfl⟩
    · have hk_old : k < bp.r b' :=
        if he : b' = b then by subst he; rw [Function.update_self] at hlt; omega
        else by rwa [Function.update_of_ne he] at hlt
      rw [Function.update_update_apply_of_ne (fun ⟨he, hrke⟩ => by
        subst he; exact hrk_not_live k hk_old hrke)]
      have htf := hv.tail_fwd b' hb' k hge hk_old; dsimp only at htf
      have hne_t := ht_not_live b' hb' k hge hk_old
      have htb_e := htb_old _ htf.2.1 (htf.2.2.2.1.imp And.left (fun h => h.2.1))
      rw [htf.2.2.1] at htb_e
      rw [Function.update_of_ne hne_t, Function.update_of_ne hne_t, htb_e,
        (hle_tag_m2 _ htf.2.1).1, (hle_tag_m2 _ htf.2.1).2]
      refine ⟨htf.1, htf.2.1.trans hBf_le, htf.2.2.1, ?_, htf.2.2.2.2.1, htf.2.2.2.2.2⟩
      rcases htf.2.2.2.1 with ⟨h0, hd⟩ | ⟨hPl, h2, hgm⟩
      · exact Or.inl ⟨h0, ((hdom_iff _ _ (Nat.mod_lt _ hK)).mpr (Or.inl ⟨htf.2.1, hd⟩)).2⟩
      · rw [hlt_m1 _ hPl, hacur']; exact Or.inr ⟨hPl.trans_le hBf_le, h2, hgm⟩
  · rw [hK'] at hoff; have hdom_old := (hdom_iff P off hoff).mp ⟨hP, hdom⟩
    have hP_le_old : P ≤ bp.bFull := hdom_old.elim And.left fun ⟨h, _⟩ => h.le
    dsimp only; rw [hM', hK', hhd', htr', hob', hor', (hle_tag_m2 P hP_le_old).2, hacur', hr']
    set t := bp.blkMeta2 P * bp.K + off
    by_cases hte : t = t_new
    · rw [hte, Function.update_self, Function.update_self, Function.update_self,
        Function.update_self, Function.update_self, circOffset_add_mod hr_lt]
      exact ⟨hb, Nat.mod_lt _ (by omega), hcur_le_r, Nat.lt_succ_self _, rfl⟩
    · have hdo : P < bp.bFull ∨ off < bp.rem :=
        hdom_old.elim And.right fun ⟨h1, h2⟩ => absurd (by dsimp [t, t_new]; rw [h1, h2]) hte
      have hor_old : bp.blkTag P = 0 ∨ (bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ off) := by
        rw [(hle_tag_m2 P hP_le_old).1] at hor
        exact hor.imp id fun ⟨h2, hge⟩ => by
          have hp0 : P < bp.bFull :=
            lt_of_le_of_ne hP_le_old fun he => by rw [he, hv.blkTag_top] at h2; omega
          rw [hlt_m1 P hp0, hacur'] at hge; exact ⟨h2, hge⟩
      obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv.tail_bwd P hP_le_old off hoff hdo hor_old
      rw [Function.update_of_ne hte, Function.update_of_ne hte,
        Function.update_update_apply_of_ne (fun ⟨h1, h2⟩ => by
          rw [h1] at hlt'; exact hrk_not_live _ hlt' ((add_circOffset_mod hrko).trans h2))]
      refine ⟨hbo, hrko, hge, ?_, htr⟩
      exact if hbe : bp.tailOwnerBkt t = b then by
          rw [hbe, Function.update_self]; rw [hbe] at hlt'; exact Nat.lt_succ_of_lt hlt'
        else by rw [Function.update_of_ne hbe]; exact hlt'

private theorem Balanced.rawPostAppend_coreValid {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) :
    (bp.rawPostAppend b).CoreValid := by
  have hv := hbal.core
  obtain ⟨hq_le, _, hhd_lt, hc_le, hcur_le_r⟩ := hv.bkt_bounds b hb
  obtain ⟨hr_add_lt, _, _, _, _, _, _⟩ := rawAppend_common_facts hbal hb
  obtain ⟨hf, hcase1, hcase2, hBf_le, hle_tag_m2, hlt_m1, _, _⟩ := rawPostAppend_fields hv b
  obtain ⟨hM', hK', hms', _, hq', hr', hhd', hac', hab', hsl', _, _, _,
    htsa', htss', htsd', htsc'⟩ := hf
  set bp' := bp.rawPostAppend b
  have hacur' : ∀ x, bp'.actCur x = bp.actCur x := fun x => actCur_of_eq hK' (congrFun hac' x)
  have hunres_tb : bp'.UnresTbInv := by
    by_cases hmid : bp.rem + 1 < bp.K
    · have hdef : bp' = { bp with
        nSide := bp.nSide + 1, r := Function.update bp.r b (bp.r b + 1)
        tailRing := Function.update bp.tailRing b (Function.update (bp.tailRing b)
          ((bp.head b + bp.r b) % (6 * bp.K)) (bp.blkMeta2 bp.bFull * bp.K + bp.rem))
        tailOwnerBkt := Function.update bp.tailOwnerBkt (bp.blkMeta2 bp.bFull * bp.K + bp.rem) b
        tailOwnerRing := Function.update bp.tailOwnerRing
          (bp.blkMeta2 bp.bFull * bp.K + bp.rem) ((bp.head b + bp.r b) % (6 * bp.K)) } := by
        dsimp only [bp']; unfold rawPostAppend; rw [ite_eq_left hmid]
      exact hv.unresTb_of_same hM' (hcase1 hmid).1 (by rw [hdef]) (by rw [hdef]) (by rw [hdef])
        (by rw [hdef]) (by rw [hdef]) (by rw [hdef]) (by rw [hdef]) (by rw [hdef]) (by rw [hdef])
    · obtain ⟨hBf', _, hbt', hm1', huL', huS', _⟩ := hcase2 hmid
      obtain ⟨hu_f, hu_b⟩ := hv.unresPush_unres (bp' := bp') (P_add := bp.bFull) (by omega)
        huL' huS' (fun P _ _ => by rw [hm1']; rfl) fun P => by
          rw [hBf', hbt']
          by_cases h1 : P = bp.bFull + 1
          · subst h1; simp
          · rw [Function.update_of_ne h1]
            exact if h2 : P = bp.bFull then by subst h2; simp [hv.blkTag_top]
              else ⟨fun ⟨h, ht⟩ => Or.inl ⟨by omega, ht⟩,
                fun h => h.elim (fun ⟨h, ht⟩ => ⟨by omega, ht⟩) (fun he => absurd he h2)⟩
      have h_al : bp'.tbHighWater = (bp.allocTbFor (bp.bFull + 1)).tbHighWater ∧
          bp'.freeTbTop = (bp.allocTbFor (bp.bFull + 1)).freeTbTop ∧
          bp'.freeTbStack = (bp.allocTbFor (bp.bFull + 1)).freeTbStack ∧
          bp'.tbPhysBlk = (bp.allocTbFor (bp.bFull + 1)).tbPhysBlk ∧
          (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
            bp'.blkMeta2 P = (bp.allocTbFor (bp.bFull + 1)).blkMeta2 P) := by
        dsimp only [bp', rawPostAppend]; rw [ite_eq_right hmid]
        dsimp only [allocTbFor, unresPush]
        split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
      exact ⟨hu_f, hu_b, hv.allocTbFor_inv (bp' := bp')
        (P_in := bp.bFull + 1) (by omega) hM' h_al.1 h_al.2.1 h_al.2.2.1 h_al.2.2.2.1 h_al.2.2.2.2
        fun P => by
          rw [hBf', hbt']
          exact if h1 : P = bp.bFull + 1 then by subst h1; simp
            else by rw [Function.update_of_ne h1]; exact ⟨fun ⟨h, ht⟩ => Or.inl ⟨by omega, ht⟩,
              fun h => h.elim (fun ⟨h, ht⟩ => ⟨by omega, ht⟩) (fun he => absurd he h1)⟩⟩
  obtain ⟨hu_f, hu_b, htb_f, hft_v, hft_i, hthw_s, hthw_m⟩ := hunres_tb
  obtain ⟨htf', htb'⟩ := hbal.rawPostAppend_tailInv hb
  have hbt_lt_top : (∀ P < bp'.bFull, bp'.blkTag P < 3) ∧ bp'.blkTag bp'.bFull = 0 := by
    by_cases hmid : bp.rem + 1 < bp.K
    · obtain ⟨hBf', _, hbt', _, _⟩ := hcase1 hmid
      exact ⟨fun P hP => by rw [hbt']; exact hv.blkTag_lt P (hBf' ▸ hP),
        by rw [hBf', hbt']; exact hv.blkTag_top⟩
    · obtain ⟨hBf', _, hbt', _, _, _, _⟩ := hcase2 hmid
      refine ⟨fun P hP => ?_, by rw [hBf', hbt', Function.update_self]⟩
      rw [hBf'] at hP; rw [hbt', Function.update_of_ne (ne_of_lt hP)]
      exact if hp : P = bp.bFull then by subst hp; rw [hv.blkTag_top]; decide
        else hv.blkTag_lt P (by omega)
  have hP_lt_of_tag : ∀ P < bp'.bFull, bp'.blkTag P ≠ 0 → P < bp.bFull := fun P hP hne => by
    by_cases hmid : bp.rem + 1 < bp.K
    · rw [(hcase1 hmid).1] at hP; exact hP
    · rw [(hcase2 hmid).1] at hP
      exact if hp : P = bp.bFull then
          absurd ((hle_tag_m2 P hp.le).1.trans (hp ▸ hv.blkTag_top)) hne
        else by omega
  exact
    { M_pos := hM'.symm ▸ hv.M_pos, K_ge := hK'.symm ▸ hv.K_ge
      bkt_bounds := fun b' hb' => by
        rw [hM'] at hb'; rw [hacur', hms', hK', hq', hr', hhd', hac']
        by_cases he : b' = b
        · subst he; rw [Function.update_self]
          exact ⟨hq_le, hr_add_lt, hhd_lt, hc_le, hcur_le_r.trans (Nat.le_succ _)⟩
        · rw [Function.update_of_ne he]; exact hv.bkt_bounds b' hb'
      blkTag_lt := hbt_lt_top.1, blkTag_top := hbt_lt_top.2, unres_fwd := hu_f, unres_bwd := hu_b
      slab_fwd := fun b' hb' v hvp => by
        rw [hM'] at hb'; rw [hq'] at hvp; obtain ⟨a1, a2, a3, a4⟩ := hv.slab_fwd b' hb' v hvp
        rw [hsl', (hle_tag_m2 _ a1.le).1, (hle_tag_m2 _ a1.le).2, hlt_m1 _ a1]
        exact ⟨a1.trans_le hBf_le, a2, a3, a4⟩
      slab_bwd := fun P hP h1 => by
        have hPl := hP_lt_of_tag P hP (by rw [h1]; decide)
        rw [hM', hq', hsl', hlt_m1 P hPl, (hle_tag_m2 P hPl.le).2]
        exact hv.slab_bwd P hPl ((hle_tag_m2 P hPl.le).1.symm.trans h1)
      act_fwd := fun b' hb' hne => by
        rw [hM'] at hb'; rw [hac'] at hne; obtain ⟨a1, a2, a3⟩ := hv.act_fwd b' hb' hne
        rw [hab', (hle_tag_m2 _ a1.le).1, hlt_m1 _ a1]; exact ⟨a1.trans_le hBf_le, a2, a3⟩
      act_bwd := fun P hP h2 => by
        have hPl := hP_lt_of_tag P hP (by rw [h2]; decide)
        rw [hM', hac', hab', hlt_m1 P hPl]
        exact hv.act_bwd P hPl ((hle_tag_m2 P hPl.le).1.symm.trans h2)
      tb_fwd := htb_f, freeTb_valid := hft_v, freeTb_inj := hft_i
      tbHighWater_supply := hthw_s, tbHighWater_le_max := hthw_m
      topSwap_act_le := htsa'.symm ▸ hv.topSwap_act_le
      topSwap_valid := fun ha => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hv.topSwap_valid (htsa' ▸ ha)
        rw [hK', htsc', htss', htsd', (hle_tag_m2 _ a3.le).1]
        exact ⟨a1, a2.trans_le hBf_le, a3.trans_le hBf_le, a4, a5⟩
      tail_fwd := htf', tail_bwd := htb' }

private theorem Balanced.rawPostAppend_spec {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) (hcap : bp.bktCount b < bp.maxSlabs * bp.K) :
    let bp' := bp.rawPostAppend b
    bp'.StepInv b 16 ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧
    bp'.nSide = bp.nSide + 1 ∧ bp'.bktCount b = bp.bktCount b + 1 ∧
    (∀ b' ≠ b, bp'.bktCount b' = bp.bktCount b') ∧
    bp'.topDebt ≤ 16 * bp'.rem ∧ bp'.toPhys b (bp.bktCount b) = bp.nSide ∧
    (∀ b' < bp.M, ∀ loc' < bp.bktCount b', bp'.toPhys b' loc' = bp.toPhys b' loc') := by
  have hv := hbal.core
  obtain ⟨_, _, _, _, hcur_le_r⟩ := hv.bkt_bounds b hb
  obtain ⟨_, ht_div, ht_mod, _, _, hrk_not_live, hh_b16⟩ := rawAppend_common_facts hbal hb
  obtain ⟨hf, hcase1, hcase2, hBf_le, _, _, htb_old, _⟩ := rawPostAppend_fields hv b
  obtain ⟨hM', hK', hms', hn', hq', hr', hhd', hac', hab', hsl', htr', _, _,
    htsa', htss', htsd', htsc'⟩ := hf
  have hcv' := hbal.rawPostAppend_coreValid hb
  set bp' := bp.rawPostAppend b
  have hacur' : ∀ x, bp'.actCur x = bp.actCur x := fun x => actCur_of_eq hK' (congrFun hac' x)
  have heff' : ∀ E o, bp'.effBlk E o = bp.effBlk E o := fun _ _ => by
    unfold effBlk; rw [htsa', htsc', htss', htsd']
  have hbc_b : bp'.bktCount b = bp.bktCount b + 1 := by
    unfold bktCount; rw [hq', hK', hr', Function.update_self]; omega
  have hbc_ne : ∀ b' ≠ b, bp'.bktCount b' = bp.bktCount b' := fun b' hne => by
    unfold bktCount; rw [hq', hK', hr', Function.update_of_ne hne]
  have hsi' : bp'.StepInv b 16 :=
    { core := hcv', t_le := le_rfl
      bktCount_le := fun b' hb' => by
        rw [hM'] at hb'; rw [hms', hK']
        exact if he : b' = b then by subst he; rw [hbc_b]; exact hcap
          else by rw [hbc_ne b' he]; exact hbal.bktCount_le b' hb'
      hyst_tick := fun _ => hh_b16 bp' (congrFun hac' b) hK' (congrFun hq' b)
        (by rw [hr', Function.update_self])
      hyst_other := fun b' hb' hne => bktHyst_of_unchanged hK' (congrFun hq' b')
        (by rw [hr', Function.update_of_ne hne]) (congrFun hac' b') (hbal.hyst b' (hM' ▸ hb'))
      low_blk := fun P htag => by
        by_cases hmid : bp.rem + 1 < bp.K
        · obtain ⟨hBf', _, hbt', _, _⟩ := hcase1 hmid
          rw [hBf']; rw [hbt'] at htag; exact hbal.low_blk P htag
        · obtain ⟨hBf', _, hbt', _, _, _, _⟩ := hcase2 hmid
          rw [hBf']; rw [hbt'] at htag
          by_cases hp1 : P = bp.bFull + 1
          · subst hp1; rw [Function.update_self] at htag; exact absurd rfl htag
          · rw [Function.update_of_ne hp1] at htag; have := hbal.low_blk P htag; omega
      low_swap := fun ha => by
        obtain ⟨hs2, hd2⟩ := hbal.low_swap (htsa' ▸ ha)
        rw [htss', htsd']; exact ⟨by omega, by omega⟩ }
  have hdebt' : bp'.topDebt ≤ 16 * bp'.rem := by
    by_cases hmid : bp.rem + 1 < bp.K
    · obtain ⟨hBf', hrem', hbt', hm1', _⟩ := hcase1 hmid
      have hbw_eq : ∀ Q, bp'.blkWork Q = bp.blkWork Q := fun Q => by
        simp only [blkWork, hK', hbt', hm1', hac', hacur']
      have htd : bp'.topDebt = bp.topDebt := by
        unfold topDebt; rw [hBf', hK', htsa', htss', htsd', htsc', hbt']; simp only [hbw_eq]
      rw [htd, hrem']; exact hbal.debt_le.trans (by omega)
    · obtain ⟨hBf', _, hbt', _, _, _, _⟩ := hcase2 hmid
      have hdebt0 : bp'.topDebt = 0 := by
        rw [hcv'.topDebt_eq_zero_iff, hBf']; intro hge2
        have ht_pm1 : bp.blkTag (bp.bFull + 1 - 2) = 0 := by
          by_contra hne0; have := hbal.low_blk _ hne0; omega
        refine ⟨by rw [hbt', Function.update_of_ne (by omega), ht_pm1], fun ha1 => ?_⟩
        obtain ⟨hs2, hd2⟩ := hbal.low_swap (htsa' ▸ ha1)
        rw [htss', htsd']; exact ⟨by omega, by omega⟩
      rw [hdebt0]; exact Nat.zero_le _
  refine ⟨hsi', hM', hK', hms', hn', hbc_b, hbc_ne, hdebt', ?_, fun b' hb' loc' hloc' => ?_⟩
  · unfold toPhys bktCount; dsimp only; rw [hK', hq', hacur', hhd', htr']
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_right (not_lt.mpr hcur_le_r),
      Function.update_self, Function.update_self]; unfold physOfTail
    rw [hK', ht_div, ht_mod, htb_old bp.bFull le_rfl (Or.inl hv.blkTag_top), heff',
      hv.effBlk_bFull, bp.nSide_eq]
  · unfold toPhys; dsimp only; rw [hK', hq', hsl', hacur', hab', hhd', htr']
    split_ifs with h1 h2
    · rw [heff']
    · rw [heff']
    · set k := loc' - bp.q b' * bp.K
      have hk_r : k < bp.r b' := by unfold bktCount at hloc'; omega
      rw [Function.update_update_apply_of_ne (fun ⟨he, hrke⟩ => by
        subst he; exact hrk_not_live k hk_r hrke)]
      have htf := hv.tail_fwd b' hb' k (Nat.le_of_not_lt h2) hk_r; dsimp only at htf
      unfold physOfTail; rw [hK', heff']
      have htb_e := htb_old _ htf.2.1 (htf.2.2.2.1.imp And.left (fun h => h.2.1))
      rw [htf.2.2.1] at htb_e; rw [htb_e]

private def popEndCoord (bp : BlockPoolState) (b : ℕ) : ℕ :=
  bp.tailRing b ((bp.head b + (bp.r b - 1)) % (6 * bp.K))

private def popTopCoord (bp : BlockPoolState) : ℕ :=
  if 0 < bp.rem then bp.blkMeta2 bp.bFull * bp.K + (bp.rem - 1)
  else bp.blkMeta2 (bp.bFull - 1) * bp.K + (bp.K - 1)

private def prepPopBktBack (bp : BlockPoolState) (b : ℕ) : BlockPoolState × Option PhysSwap :=
  bp.swapTailCoords (bp.popEndCoord b) bp.popTopCoord

private theorem Balanced.rem_zero_top_block {bp : BlockPoolState} (hbal : bp.Balanced)
    (hn_pos : 0 < bp.nSide) (hrem0 : bp.rem = 0) :
    1 ≤ bp.bFull ∧ bp.blkTag (bp.bFull - 1) = 0 ∧
    (∀ o, bp.effBlk (bp.bFull - 1) o = bp.bFull - 1) ∧
    bp.bFull * bp.K = (bp.bFull - 1) * bp.K + bp.K := by
  have hBf_pos : 1 ≤ bp.bFull := by
    have hns := bp.nSide_eq; rw [hrem0, add_zero] at hns
    by_contra h0; rw [show bp.bFull = 0 by omega, zero_mul] at hns; omega
  have hP_tag0 : bp.blkTag (bp.bFull - 1) = 0 := by
    by_contra hne0; have := hbal.low_blk (bp.bFull - 1) hne0; omega
  refine ⟨hBf_pos, hP_tag0, fun o => ?_, ?_⟩
  · by_cases ha1 : bp.topSwapAct = 1
    · obtain ⟨hs2, hd2⟩ := hbal.low_swap ha1
      exact effBlk_eq_self_of_ne (by omega) (by omega)
    · unfold effBlk; simp [ha1]
  · conv_lhs => rw [show bp.bFull = (bp.bFull - 1) + 1 by omega]
    rw [Nat.add_one_mul]

private theorem Balanced.popTopCoord_live_and_phys {bp : BlockPoolState} (hbal : bp.Balanced)
    (hn_pos : 0 < bp.nSide) :
    bp.LiveTail bp.popTopCoord ∧ bp.physOfTail bp.popTopCoord = bp.nSide - 1 := by
  have hv := hbal.core; have hK := hv.K_pos
  unfold popTopCoord
  by_cases hrem : 0 < bp.rem
  · rw [ite_eq_left hrem]
    have hoff : bp.rem - 1 < bp.K := by have := Nat.mod_lt bp.nSide hK; unfold rem; omega
    obtain ⟨hbo, hrko, hk_ge, hk_lt, htr⟩ :=
      hv.tail_bwd bp.bFull le_rfl (bp.rem - 1) hoff (Or.inr (by omega)) (Or.inl hv.blkTag_top)
    refine ⟨⟨_, hbo, _, hk_ge, hk_lt, by rwa [add_circOffset_mod hrko]⟩, ?_⟩
    unfold physOfTail
    rw [Nat.mul_add_div_of_lt _ hoff, Nat.mul_add_mod_of_lt hoff,
      (hv.tb_fwd bp.bFull le_rfl (Or.inl hv.blkTag_top)).2, hv.effBlk_bFull]
    have := bp.nSide_eq; omega
  · rw [ite_eq_right hrem]
    have hrem0 : bp.rem = 0 := by omega
    obtain ⟨hBf_pos, hP_tag0, hP_eff, hmul⟩ := hbal.rem_zero_top_block hn_pos hrem0
    set P_prev := bp.bFull - 1
    have hP_lt : P_prev < bp.bFull := by omega
    have hoff : bp.K - 1 < bp.K := by omega
    obtain ⟨hbo, hrko, hk_ge, hk_lt, htr⟩ :=
      hv.tail_bwd P_prev hP_lt.le (bp.K - 1) hoff (Or.inl hP_lt) (Or.inl hP_tag0)
    refine ⟨⟨_, hbo, _, hk_ge, hk_lt, by rwa [add_circOffset_mod hrko]⟩, ?_⟩
    unfold physOfTail
    rw [Nat.mul_add_div_of_lt _ hoff, Nat.mul_add_mod_of_lt hoff,
      (hv.tb_fwd P_prev hP_lt.le (Or.inl hP_tag0)).2, hP_eff]
    have hns := bp.nSide_eq; rw [hrem0, add_zero] at hns
    omega

private theorem CoreValid.nSide_pos_of_bktCount_pos {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hcnt : 0 < bp.bktCount b) : 0 < bp.nSide := by
  have hsum := hv.sum_bktCount_eq_nSide
  have hle :=
    Finset.single_le_sum (f := bp.bktCount) (fun _ _ => Nat.zero_le _) (mem_range.mpr hb)
  omega

private theorem Balanced.prepPopBktBack_spec {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) (hcnt : 0 < bp.bktCount b) :
    let (bp₁, osw) := bp.prepPopBktBack b
    bp₁.Balanced ∧ bp₁.M = bp.M ∧ bp₁.K = bp.K ∧ bp₁.maxSlabs = bp.maxSlabs ∧
    bp₁.nSide = bp.nSide ∧ (∀ b', bp₁.bktCount b' = bp.bktCount b') ∧ 0 < bp.nSide ∧
    bp₁.toPhys b (bp.bktCount b - 1) = bp.nSide - 1 ∧
    (∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp₁.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  have hv := hbal.core
  have hn_pos : 0 < bp.nSide := hv.nSide_pos_of_bktCount_pos hb hcnt
  obtain ⟨hr_pos, hcur_le_rm1⟩ :=
    (hbal.hyst b hb).pos_r_and_actCur_lt hv.K_ge (hv.bkt_bounds b hb).2.2.2.1 hcnt
  have hlive_end : bp.LiveTail (bp.popEndCoord b) :=
    ⟨b, hb, bp.r b - 1, hcur_le_rm1, by omega, rfl⟩
  obtain ⟨hlive_top, hphys_top⟩ := hbal.popTopCoord_live_and_phys hn_pos
  unfold prepPopBktBack
  obtain ⟨hv₁, htr_live, _, _⟩ := hv.swapTailCoords_coreValid hlive_end hlive_top
  have huf := bp.swapTailCoords_unchanged (bp.popEndCoord b) bp.popTopCoord
  rcases hsw : bp.swapTailCoords (bp.popEndCoord b) bp.popTopCoord with ⟨bp₁, osw⟩
  rw [hsw] at hv₁ htr_live huf
  dsimp only at hv₁ htr_live huf
  obtain ⟨hM₁, hK₁, hms₁, hn₁, hq₁, hr₁, hhd₁, hac₁, _, _, hbt₁, hbm1₁, _, _, _, _, _, _, htpb₁,
    htsa₁, htss₁, htsd₁, htsc₁⟩ := huf
  have hBf₁ : bp₁.bFull = bp.bFull := by unfold bFull; rw [hn₁, hK₁]
  have hrem₁ : bp₁.rem = bp.rem := by unfold rem; rw [hn₁, hK₁]
  have hbw₁ : ∀ Q, bp₁.blkWork Q = bp.blkWork Q := fun Q =>
    blkWork_eq_of_unchanged hK₁ (congrFun hbt₁ Q) fun _ _ => ⟨congrFun hbm1₁ Q, congrFun hac₁ _⟩
  have hdebt₁ : bp₁.topDebt = bp.topDebt := by
    unfold topDebt; simp only [hBf₁, hK₁, htsa₁, htss₁, htsd₁, htsc₁, hbt₁, hbw₁]
  have hbal₁ : bp₁.Balanced :=
    { core := hv₁
      bktCount_le := fun b' hb' => by
        rw [hM₁] at hb'; unfold bktCount; rw [hq₁, hK₁, hr₁, hms₁]; exact hbal.bktCount_le b' hb'
      hyst := fun b' hb' => bktHyst_of_unchanged hK₁ (congrFun hq₁ b') (congrFun hr₁ b')
        (congrFun hac₁ b') (hbal.hyst b' (hM₁ ▸ hb'))
      low_blk := fun P htag => by rw [hBf₁]; rw [hbt₁] at htag; exact hbal.low_blk P htag
      low_swap := fun ha => by rw [hBf₁, htss₁, htsd₁]; exact hbal.low_swap (htsa₁ ▸ ha)
      debt_le := by rw [hdebt₁, hrem₁]; exact hbal.debt_le }
  have htp₁_end : bp₁.toPhys b (bp.bktCount b - 1) = bp.nSide - 1 := by
    unfold toPhys bktCount; rw [hq₁, hK₁, actCur_of_eq hK₁ (congrFun hac₁ b), hhd₁]
    have hsub : bp.q b * bp.K + bp.r b - 1 - bp.q b * bp.K = bp.r b - 1 := by omega
    rw [ite_eq_right (by omega), hsub, ite_eq_right (not_lt.mpr hcur_le_rm1)]
    have htr_e := htr_live b hb (bp.r b - 1) hcur_le_rm1 (by omega)
    dsimp only [popEndCoord] at htr_e; rw [Equiv.swap_apply_left] at htr_e; rw [htr_e]
    have heff₁ : bp₁.effBlk = bp.effBlk := by
      ext E o; unfold effBlk; rw [htsa₁, htsc₁, htss₁, htsd₁]
    unfold physOfTail; rw [hK₁, htpb₁, heff₁]; exact hphys_top
  refine ⟨hbal₁, hM₁, hK₁, hms₁, hn₁, fun b' => by unfold bktCount; rw [hq₁, hK₁, hr₁],
    hn_pos, htp₁_end, ?_, ?_⟩
  · have hsp := CoreValid.swapTailCoords_spec.{0} hv hlive_end hlive_top
    rw [hsw] at hsp; exact hsp.2.1
  · intro α arr b' loc' hb' hloc'
    have hsp := CoreValid.swapTailCoords_spec.{_} hv hlive_end hlive_top
    rw [hsw] at hsp; exact hsp.2.2 arr b' loc' hb' hloc'

private def commitPopBktBack (bp₁ : BlockPoolState) (b : ℕ) : BlockPoolState :=
  if 0 < bp₁.rem then
    { bp₁ with
      nSide := bp₁.nSide - 1
      r := Function.update bp₁.r b (bp₁.r b - 1) }
  else
    let bp₂ := (bp₁.freeTb (bp₁.blkMeta2 bp₁.bFull)).unresRemoveAt (bp₁.blkMeta1 (bp₁.bFull - 1))
    { bp₂ with
      nSide := bp₁.nSide - 1
      r := Function.update bp₂.r b (bp₁.r b - 1) }

private theorem pop_bktHyst16 {bp₁ : BlockPoolState} (hbal₁ : bp₁.Balanced)
    {b : ℕ} (hb : b < bp₁.M) (bp_x : BlockPoolState)
    (hc_x : bp_x.actCode b = bp₁.actCode b) (hk_x : bp_x.K = bp₁.K)
    (hq_x : bp_x.q b = bp₁.q b) (hr_x : bp_x.r b = bp₁.r b - 1) :
    bp_x.BktHyst b 16 := by
  have hh_b := hbal₁.hyst b hb
  have hac_x := actCur_of_eq hk_x hc_x
  unfold BktHyst at hh_b ⊢; rw [hc_x, hk_x, hq_x, hr_x, hac_x]
  by_cases hc0 : bp₁.actCode b = 0
  · rw [ite_eq_left hc0] at hh_b ⊢
    refine ⟨Or.inl (by rcases hh_b.1 with h | ⟨h0, _⟩ <;> omega), fun hq0 => ?_⟩
    rcases hh_b.2 hq0 with h | ⟨h0, _⟩
    · by_cases hgt : 7 * bp₁.K < 2 * (bp₁.r b - 1)
      · exact Or.inl hgt
      · exact Or.inr ⟨rfl, by omega, by omega⟩
    · omega
  · rw [ite_eq_right hc0] at hh_b ⊢; split_ifs at hh_b ⊢ <;> omega

private theorem pop_physOfTail_end {bp₁ : BlockPoolState} (hbal₁ : bp₁.Balanced)
    {b : ℕ} (hb : b < bp₁.M) (hcnt : 0 < bp₁.bktCount b)
    (htp_end : bp₁.toPhys b (bp₁.bktCount b - 1) = bp₁.nSide - 1) :
    1 ≤ bp₁.r b ∧ bp₁.actCur b ≤ bp₁.r b - 1 ∧
    bp₁.physOfTail (bp₁.tailRing b ((bp₁.head b + (bp₁.r b - 1)) % (6 * bp₁.K))) =
      bp₁.nSide - 1 := by
  have hv₁ := hbal₁.core
  obtain ⟨hr_pos, hcur_le_rm1⟩ :=
    (hbal₁.hyst b hb).pos_r_and_actCur_lt hv₁.K_ge (hv₁.bkt_bounds b hb).2.2.2.1 hcnt
  refine ⟨hr_pos, hcur_le_rm1, ?_⟩
  have h := htp_end; unfold toPhys bktCount at h
  have hsub : bp₁.q b * bp₁.K + bp₁.r b - 1 - bp₁.q b * bp₁.K = bp₁.r b - 1 := by omega
  rw [ite_eq_right (by omega), hsub, ite_eq_right (not_lt.mpr hcur_le_rm1)] at h
  exact h

private theorem pop_toPhys_lt {bp₁ bp' : BlockPoolState} (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hcnt : 0 < bp₁.bktCount b)
    (htp_end : bp₁.toPhys b (bp₁.bktCount b - 1) = bp₁.nSide - 1)
    (hbc_b : bp'.bktCount b = bp₁.bktCount b - 1)
    (hbc_ne : ∀ b' ≠ b, bp'.bktCount b' = bp₁.bktCount b')
    (htp_eq : ∀ b' loc', bp'.toPhys b' loc' = bp₁.toPhys b' loc') :
    ∀ b' < bp₁.M, ∀ loc' < bp'.bktCount b',
      bp'.toPhys b' loc' = bp₁.toPhys b' loc' ∧ bp'.toPhys b' loc' < bp₁.nSide - 1 :=
  fun b' hb' loc' hloc' => by
    rw [htp_eq b' loc']
    have hloc1 : loc' < bp₁.bktCount b' := by
      by_cases hbe : b' = b
      · subst hbe; rw [hbc_b] at hloc'; omega
      · rwa [hbc_ne b' hbe] at hloc'
    have hlt_ns := hv₁.toPhys_lt hb' hloc1
    have hne_end : bp₁.toPhys b' loc' ≠ bp₁.nSide - 1 := fun heq => by
      rw [← htp_end] at heq
      obtain ⟨rfl, _⟩ := hv₁.toPhys_inj hb' hloc1 hb (by omega) heq
      rw [hbc_b] at hloc'; omega
    exact ⟨rfl, by omega⟩

private theorem pop_tail_k_lt_pred {bp₁ : BlockPoolState} (hv₁ : bp₁.CoreValid)
    {b P off : ℕ} (hP : P ≤ bp₁.bFull) (hoff : off < bp₁.K)
    (htag : bp₁.blkTag P = 0 ∨ bp₁.blkTag P = 2)
    (hphys_end : bp₁.physOfTail (bp₁.tailRing b ((bp₁.head b + (bp₁.r b - 1)) % (6 * bp₁.K))) =
      bp₁.nSide - 1)
    (hlt_end : bp₁.effBlk P off * bp₁.K + off < bp₁.nSide - 1)
    (hrko : bp₁.tailOwnerRing (bp₁.blkMeta2 P * bp₁.K + off) < 6 * bp₁.K)
    (hlt' : circOffset (6 * bp₁.K) (bp₁.head (bp₁.tailOwnerBkt (bp₁.blkMeta2 P * bp₁.K + off)))
      (bp₁.tailOwnerRing (bp₁.blkMeta2 P * bp₁.K + off)) <
      bp₁.r (bp₁.tailOwnerBkt (bp₁.blkMeta2 P * bp₁.K + off)))
    (htr : bp₁.tailRing (bp₁.tailOwnerBkt (bp₁.blkMeta2 P * bp₁.K + off))
      (bp₁.tailOwnerRing (bp₁.blkMeta2 P * bp₁.K + off)) = bp₁.blkMeta2 P * bp₁.K + off) :
    circOffset (6 * bp₁.K) (bp₁.head (bp₁.tailOwnerBkt (bp₁.blkMeta2 P * bp₁.K + off)))
      (bp₁.tailOwnerRing (bp₁.blkMeta2 P * bp₁.K + off)) <
      Function.update bp₁.r b (bp₁.r b - 1) (bp₁.tailOwnerBkt (bp₁.blkMeta2 P * bp₁.K + off)) := by
  set t := bp₁.blkMeta2 P * bp₁.K + off
  by_cases hbe : bp₁.tailOwnerBkt t = b
  · rw [hbe, Function.update_self]; rw [hbe] at hlt' htr
    have hne_k : circOffset (6 * bp₁.K) (bp₁.head b) (bp₁.tailOwnerRing t) ≠ bp₁.r b - 1 :=
      fun hke => by
        have hrk_eq : bp₁.tailOwnerRing t = (bp₁.head b + (bp₁.r b - 1)) % (6 * bp₁.K) := by
          rw [← hke, add_circOffset_mod hrko]
        have hp_t : bp₁.physOfTail t = bp₁.effBlk P off * bp₁.K + off := by
          unfold physOfTail; dsimp only [t]
          rw [Nat.mul_add_div_of_lt _ hoff, Nat.mul_add_mod_of_lt hoff, (hv₁.tb_fwd P hP htag).2]
        rw [← htr, hrk_eq, hphys_end] at hp_t; omega
    omega
  · rw [Function.update_of_ne hbe]; exact hlt'

private theorem commitPopBktBack_fields {bp₁ : BlockPoolState} (hbal₁ : bp₁.Balanced)
    {b : ℕ} (hr_pos : 1 ≤ bp₁.r b) (hn_pos : 0 < bp₁.nSide) :
    let bp' := bp₁.commitPopBktBack b
    (bp'.M = bp₁.M ∧ bp'.K = bp₁.K ∧ bp'.maxSlabs = bp₁.maxSlabs ∧ bp'.nSide = bp₁.nSide - 1 ∧
      bp'.q = bp₁.q ∧ bp'.r = Function.update bp₁.r b (bp₁.r b - 1) ∧ bp'.head = bp₁.head ∧
      bp'.actCode = bp₁.actCode ∧ bp'.actBlk = bp₁.actBlk ∧ bp'.slabOf = bp₁.slabOf ∧
      bp'.tailRing = bp₁.tailRing ∧ bp'.blkTag = bp₁.blkTag ∧ bp'.blkMeta2 = bp₁.blkMeta2 ∧
      bp'.tbPhysBlk = bp₁.tbPhysBlk ∧ bp'.tailOwnerBkt = bp₁.tailOwnerBkt ∧
      bp'.tailOwnerRing = bp₁.tailOwnerRing ∧ bp'.topSwapAct = bp₁.topSwapAct ∧
      bp'.topSwapSrc = bp₁.topSwapSrc ∧ bp'.topSwapDst = bp₁.topSwapDst ∧
      bp'.topSwapCur = bp₁.topSwapCur) ∧
    (bp'.bktCount b = bp₁.bktCount b - 1 ∧ (∀ b' ≠ b, bp'.bktCount b' = bp₁.bktCount b') ∧
      (∀ x, bp'.actCur x = bp₁.actCur x) ∧ (∀ b' loc', bp'.toPhys b' loc' = bp₁.toPhys b' loc')) ∧
    bp'.bFull * bp₁.K + bp'.rem = bp₁.nSide - 1 ∧
    bp'.bFull ≤ bp₁.bFull ∧
    (∀ P, bp₁.blkTag P ≠ 0 → bp'.blkMeta1 P = bp₁.blkMeta1 P) ∧
    (∀ P, bp₁.blkTag P ≠ 0 → P < bp'.bFull) ∧
    (∀ o, bp₁.effBlk bp'.bFull o = bp'.bFull) ∧
    (∀ P < bp'.bFull, ∀ o, bp₁.effBlk P o < bp'.bFull) ∧
    (0 < bp₁.rem → bp'.bFull = bp₁.bFull ∧ bp'.rem = bp₁.rem - 1) ∧
    (bp₁.rem = 0 → 1 ≤ bp₁.bFull ∧ bp'.bFull = bp₁.bFull - 1 ∧ bp'.rem = bp₁.K - 1 ∧
      bp₁.blkTag (bp₁.bFull - 1) = 0) := by
  have hv₁ := hbal₁.core; have hK := hv₁.K_pos
  have hf : (bp₁.commitPopBktBack b).M = bp₁.M ∧ (bp₁.commitPopBktBack b).K = bp₁.K ∧
      (bp₁.commitPopBktBack b).maxSlabs = bp₁.maxSlabs ∧
      (bp₁.commitPopBktBack b).nSide = bp₁.nSide - 1 ∧ (bp₁.commitPopBktBack b).q = bp₁.q ∧
      (bp₁.commitPopBktBack b).r = Function.update bp₁.r b (bp₁.r b - 1) ∧
      (bp₁.commitPopBktBack b).head = bp₁.head ∧ (bp₁.commitPopBktBack b).actCode = bp₁.actCode ∧
      (bp₁.commitPopBktBack b).actBlk = bp₁.actBlk ∧ (bp₁.commitPopBktBack b).slabOf = bp₁.slabOf ∧
      (bp₁.commitPopBktBack b).tailRing = bp₁.tailRing ∧
      (bp₁.commitPopBktBack b).blkTag = bp₁.blkTag ∧
      (bp₁.commitPopBktBack b).blkMeta2 = bp₁.blkMeta2 ∧
      (bp₁.commitPopBktBack b).tbPhysBlk = bp₁.tbPhysBlk ∧
      (bp₁.commitPopBktBack b).tailOwnerBkt = bp₁.tailOwnerBkt ∧
      (bp₁.commitPopBktBack b).tailOwnerRing = bp₁.tailOwnerRing ∧
      (bp₁.commitPopBktBack b).topSwapAct = bp₁.topSwapAct ∧
      (bp₁.commitPopBktBack b).topSwapSrc = bp₁.topSwapSrc ∧
      (bp₁.commitPopBktBack b).topSwapDst = bp₁.topSwapDst ∧
      (bp₁.commitPopBktBack b).topSwapCur = bp₁.topSwapCur := by
    unfold commitPopBktBack; split_ifs <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl⟩
  have hfs := hf
  obtain ⟨_, hK', _, hn', hq', hr', hhd', hac', hab', hsl', htr', _, _, htpb',
    _, _, htsa', htss', htsd', htsc'⟩ := hfs
  have hacur' : ∀ x, (bp₁.commitPopBktBack b).actCur x = bp₁.actCur x :=
    fun x => actCur_of_eq hK' (congrFun hac' x)
  have hns_sub : (bp₁.commitPopBktBack b).bFull * bp₁.K + (bp₁.commitPopBktBack b).rem =
      bp₁.nSide - 1 := by
    unfold bFull rem; rw [hn', hK', Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hrem_pos : 0 < bp₁.rem →
      (bp₁.commitPopBktBack b).bFull = bp₁.bFull ∧ (bp₁.commitPopBktBack b).rem = bp₁.rem - 1 :=
    fun hr => by
      have hrem_lt : bp₁.rem < bp₁.K := Nat.mod_lt bp₁.nSide hK
      have hns : bp₁.nSide - 1 = bp₁.bFull * bp₁.K + (bp₁.rem - 1) := by
        have := bp₁.nSide_eq; omega
      unfold bFull rem; rw [hn', hK', hns]
      exact ⟨Nat.mul_add_div_of_lt _ (by omega), Nat.mul_add_mod_of_lt (by omega)⟩
  have hrem_zero : bp₁.rem = 0 → 1 ≤ bp₁.bFull ∧
      (bp₁.commitPopBktBack b).bFull = bp₁.bFull - 1 ∧
      (bp₁.commitPopBktBack b).rem = bp₁.K - 1 ∧ bp₁.blkTag (bp₁.bFull - 1) = 0 := fun hr0 => by
    obtain ⟨hBf_pos, hP0, _, hm⟩ := hbal₁.rem_zero_top_block hn_pos hr0
    have hns : bp₁.nSide - 1 = (bp₁.bFull - 1) * bp₁.K + (bp₁.K - 1) := by
      have hns := bp₁.nSide_eq; rw [hr0, add_zero] at hns; omega
    unfold bFull rem; rw [hn', hK', hns]
    exact ⟨hBf_pos, Nat.mul_add_div_of_lt _ (by omega), Nat.mul_add_mod_of_lt (by omega), hP0⟩
  refine ⟨hf, ⟨by unfold bktCount; rw [hq', hK', hr', Function.update_self]; omega,
      fun b' hne => by unfold bktCount; rw [hq', hK', hr', Function.update_of_ne hne], hacur',
      fun b' loc' => by
        unfold toPhys physOfTail effBlk
        rw [hq', hK', hsl', hacur', hab', hhd', htr', htpb', htsa', htsc', htss', htsd']⟩,
    hns_sub, ?_, ?_, ?_, ?_, ?_, hrem_pos, hrem_zero⟩
  · by_cases hr : 0 < bp₁.rem
    · exact (hrem_pos hr).1.le
    · rw [(hrem_zero (by omega)).2.1]; omega
  · intro P hne0
    unfold commitPopBktBack; by_cases hr : 0 < bp₁.rem
    · rw [ite_eq_left hr]
    · rw [ite_eq_right hr]; exact hv₁.unresRemoveAt_blkMeta1_ne0 hne0
  · intro P hne; have := hbal₁.low_blk P hne
    by_cases hr : 0 < bp₁.rem
    · rw [(hrem_pos hr).1]; omega
    · rw [(hrem_zero (by omega)).2.1]; omega
  · intro o
    by_cases hr : 0 < bp₁.rem
    · rw [(hrem_pos hr).1]; exact hv₁.effBlk_bFull o
    · have hr0 : bp₁.rem = 0 := by omega
      rw [(hrem_zero hr0).2.1]
      exact (hbal₁.rem_zero_top_block hn_pos hr0).2.2.1 o
  · intro P hP o
    by_cases hr : 0 < bp₁.rem
    · rw [(hrem_pos hr).1] at hP ⊢; exact hv₁.effBlk_lt_bFull hP o
    · rw [(hrem_zero (by omega)).2.1] at hP ⊢
      by_cases ha1 : bp₁.topSwapAct = 1
      · obtain ⟨hs2, hd2⟩ := hbal₁.low_swap ha1
        unfold effBlk; split_ifs
        · rw [Equiv.swap_apply_def]; split_ifs <;> omega
        · exact hP
      · unfold effBlk; simp [ha1, hP]

private theorem Balanced.commitPopBktBack_tailInv {bp₁ : BlockPoolState} (hbal₁ : bp₁.Balanced)
    {b : ℕ} (hb : b < bp₁.M) (hcnt : 0 < bp₁.bktCount b) (hn_pos : 0 < bp₁.nSide)
    (htp_end : bp₁.toPhys b (bp₁.bktCount b - 1) = bp₁.nSide - 1) :
    (bp₁.commitPopBktBack b).TailInv := by
  have hv₁ := hbal₁.core
  obtain ⟨hr_pos, _, hphys_end⟩ := pop_physOfTail_end hbal₁ hb hcnt htp_end
  obtain ⟨hf, ⟨hbc_b, hbc_ne, hacur', htp_eq⟩, hns_sub, hBf_le, hm1_ne0, hlow_lt,
    heff_top, heff_lt, hrem_pos, hrem_zero⟩ := commitPopBktBack_fields hbal₁ hr_pos hn_pos
  obtain ⟨hM', hK', _, _, hq', hr', hhd', _, _, _, htr', hbt', hm2', htpb',
    hob', hor', _, _, _, _⟩ := hf
  set bp' := bp₁.commitPopBktBack b
  have htp_lt := pop_toPhys_lt hv₁ hb hcnt htp_end hbc_b hbc_ne htp_eq
  refine ⟨fun b' hb' k hge hlt => ?_, fun P hP off hoff hdom hor => ?_⟩
  · rw [hM'] at hb'; rw [hacur'] at hge; rw [hr'] at hlt; dsimp only
    rw [hM', hK', hhd', htr', htpb', hm2', hbt', hob', hor']
    have hk_old : k < bp₁.r b' :=
      if he : b' = b then by subst he; rw [Function.update_self] at hlt; omega
      else by rwa [Function.update_of_ne he] at hlt
    have htf := hv₁.tail_fwd b' hb' k hge hk_old; dsimp only at htf
    set t' := bp₁.tailRing b' ((bp₁.head b' + k) % (6 * bp₁.K))
    set Pt := bp₁.tbPhysBlk (t' / bp₁.K)
    have hPt_le : Pt ≤ bp'.bFull := by
      by_cases hrem : 0 < bp₁.rem
      · rw [(hrem_pos hrem).1]; exact htf.2.1
      · have hrem0 : bp₁.rem = 0 := by omega
        rw [(hrem_zero hrem0).2.1]
        rcases htf.2.2.2.1 with ⟨_, hPl | hrm⟩ | ⟨hPl, _, _⟩
        · omega
        · rw [hrem0] at hrm; omega
        · omega
    refine ⟨htf.1, hPt_le, htf.2.2.1, ?_, htf.2.2.2.2.1, htf.2.2.2.2.2⟩
    rcases htf.2.2.2.1 with ⟨h0, _⟩ | ⟨_, h2, hgm⟩
    · refine Or.inl ⟨h0, ?_⟩
      by_cases hp_top : Pt = bp'.bFull
      · right
        have hp_lt := (htp_lt b' hb' (bp₁.q b' * bp₁.K + k)
          (by unfold bktCount; rw [hq', hK', hr']; omega)).2
        rw [htp_eq] at hp_lt; unfold toPhys at hp_lt; dsimp only at hp_lt
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left,
          ite_eq_right (not_lt.mpr hge)] at hp_lt
        unfold physOfTail at hp_lt
        change bp₁.effBlk Pt (t' % bp₁.K) * bp₁.K + t' % bp₁.K < _ at hp_lt
        rw [hp_top, heff_top, ← hns_sub] at hp_lt; omega
      · exact Or.inl (by omega)
    · rw [hm1_ne0 Pt (by rw [h2]; decide), hacur']
      exact Or.inr ⟨hlow_lt Pt (by rw [h2]; decide), h2, hgm⟩
  · rw [hK'] at hoff; rw [hbt'] at hor; dsimp only
    rw [hM', hK', hhd', htr', hm2', hob', hor', hacur', hr']
    have hor_old : bp₁.blkTag P = 0 ∨ (bp₁.blkTag P = 2 ∧ bp₁.actCur (bp₁.blkMeta1 P) ≤ off) :=
      hor.imp id fun ⟨h2, hge⟩ => by
        rw [hm1_ne0 P (by rw [h2]; decide), hacur'] at hge; exact ⟨h2, hge⟩
    have hdom_old : P < bp₁.bFull ∨ off < bp₁.rem := by
      by_cases hrem : 0 < bp₁.rem
      · obtain ⟨hBf', hrem'⟩ := hrem_pos hrem
        rw [hBf', hrem'] at hdom; exact hdom.imp id (by omega)
      · obtain ⟨hBf_pos, hBf', _, _⟩ := hrem_zero (by omega); exact Or.inl (by omega)
    obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv₁.tail_bwd P (hP.trans hBf_le) off hoff hdom_old hor_old
    have hlt_end : bp₁.effBlk P off * bp₁.K + off < bp₁.nSide - 1 := by
      rw [← hns_sub]
      by_cases hPl : P < bp'.bFull
      · have h1 := Nat.mul_le_mul_right bp₁.K (heff_lt P hPl off); rw [Nat.add_one_mul] at h1; omega
      · rw [show P = bp'.bFull by omega, heff_top]; have := hdom.resolve_left hPl; omega
    exact ⟨hbo, hrko, hge,
      pop_tail_k_lt_pred hv₁ (hP.trans hBf_le) hoff (hor_old.imp id And.left) hphys_end hlt_end
        hrko hlt' htr, htr⟩

private theorem Balanced.commitPopBktBack_coreValid {bp₁ : BlockPoolState} (hbal₁ : bp₁.Balanced)
    {b : ℕ} (hb : b < bp₁.M) (hcnt : 0 < bp₁.bktCount b) (hn_pos : 0 < bp₁.nSide)
    (htp_end : bp₁.toPhys b (bp₁.bktCount b - 1) = bp₁.nSide - 1) :
    (bp₁.commitPopBktBack b).CoreValid := by
  have hv₁ := hbal₁.core
  obtain ⟨hq_le, hr_lt, hhd_lt, hc_le, _⟩ := hv₁.bkt_bounds b hb
  obtain ⟨hr_pos, hcur_le_rm1, _⟩ := pop_physOfTail_end hbal₁ hb hcnt htp_end
  obtain ⟨hf, ⟨_, _, hacur', _⟩, _, hBf_le, hm1_ne0, hlow_lt, _, _, hrem_pos, hrem_zero⟩ :=
    commitPopBktBack_fields hbal₁ hr_pos hn_pos
  obtain ⟨hM', hK', hms', _, hq', hr', hhd', hac', hab', hsl', _, hbt', hm2', htpb',
    _, _, htsa', htss', htsd', htsc'⟩ := hf
  set bp' := bp₁.commitPopBktBack b
  have hunres_tb : bp'.UnresTbInv := by
    by_cases hrem : 0 < bp₁.rem
    · have hdef : bp' = { bp₁ with
          nSide := bp₁.nSide - 1, r := Function.update bp₁.r b (bp₁.r b - 1) } := by
        dsimp only [bp']; unfold commitPopBktBack; rw [ite_eq_left hrem]
      exact hv₁.unresTb_of_same hM' (hrem_pos hrem).1 hbt' (by rw [hdef]) hm2' (by rw [hdef])
        (by rw [hdef]) (by rw [hdef]) (by rw [hdef]) (by rw [hdef]) htpb'
    · have hdef : bp' =
          { (bp₁.freeTb (bp₁.blkMeta2 bp₁.bFull)).unresRemoveAt
              (bp₁.blkMeta1 (bp₁.bFull - 1)) with
            nSide := bp₁.nSide - 1, r := Function.update bp₁.r b (bp₁.r b - 1) } := by
        dsimp only [bp']; unfold commitPopBktBack; rw [ite_eq_right hrem]; rfl
      obtain ⟨hBf_pos, hBf', _, hP0⟩ := hrem_zero (by omega)
      obtain ⟨hidx_lt, hidx_eq⟩ := hv₁.unres_bwd (bp₁.bFull - 1) (by omega) hP0
      obtain ⟨hu_f, hu_b⟩ := hv₁.unresRemoveAt_unres (bp' := bp') hidx_lt
        (by rw [hdef]; rfl) (by rw [hdef]; rfl) (fun _ _ _ => by rw [hdef]; rfl) fun P => by
          rw [hBf', hidx_eq, hbt']
          exact ⟨fun ⟨h, ht⟩ => ⟨by omega, ht, by omega⟩, fun ⟨h, ht, hne⟩ => ⟨by omega, ht⟩⟩
      exact ⟨hu_f, hu_b, hv₁.freeTb_inv (bp' := bp')
        (P_out := bp₁.bFull) le_rfl (Or.inl hv₁.blkTag_top) hM' (by rw [hdef]; rfl)
        (by rw [hdef]; rfl) (by rw [hdef]; rfl) htpb' (fun _ _ _ => by rw [hdef]; rfl) fun P => by
          rw [hBf', hbt']
          exact ⟨fun ⟨h, ht⟩ => ⟨by omega, ht, by omega⟩, fun ⟨h, ht, hne⟩ => ⟨by omega, ht⟩⟩⟩
  obtain ⟨hu_f, hu_b, htb_f, hft_v, hft_i, hthw_s, hthw_m⟩ := hunres_tb
  obtain ⟨htf', htb'⟩ := hbal₁.commitPopBktBack_tailInv hb hcnt hn_pos htp_end
  exact
    { M_pos := hM'.symm ▸ hv₁.M_pos, K_ge := hK'.symm ▸ hv₁.K_ge
      bkt_bounds := fun b' hb' => by
        rw [hM'] at hb'; rw [hacur', hms', hK', hq', hr', hhd', hac']
        exact if he : b' = b then by
            subst he; rw [Function.update_self]; exact ⟨hq_le, by omega, hhd_lt, hc_le, hcur_le_rm1⟩
          else by rw [Function.update_of_ne he]; exact hv₁.bkt_bounds b' hb'
      blkTag_lt := fun P hP => by rw [hbt']; exact hv₁.blkTag_lt P (lt_of_lt_of_le hP hBf_le)
      blkTag_top := by
        rw [hbt']; by_cases hrem : 0 < bp₁.rem
        · rw [(hrem_pos hrem).1]; exact hv₁.blkTag_top
        · obtain ⟨_, hBf', _, hP0⟩ := hrem_zero (by omega); rw [hBf']; exact hP0
      unres_fwd := hu_f, unres_bwd := hu_b
      slab_fwd := fun b' hb' v hvp => by
        rw [hM'] at hb'; rw [hq'] at hvp; obtain ⟨a1, a2, a3, a4⟩ := hv₁.slab_fwd b' hb' v hvp
        rw [hsl', hbt', hm1_ne0 _ (by rw [a2]; decide), hm2']
        exact ⟨hlow_lt _ (by rw [a2]; decide), a2, a3, a4⟩
      slab_bwd := fun P hP h1 => by
        rw [hbt'] at h1; rw [hM', hq', hsl', hm1_ne0 P (by rw [h1]; decide), hm2']
        exact hv₁.slab_bwd P (lt_of_lt_of_le hP hBf_le) h1
      act_fwd := fun b' hb' hne => by
        rw [hM'] at hb'; rw [hac'] at hne; obtain ⟨a1, a2, a3⟩ := hv₁.act_fwd b' hb' hne
        rw [hab', hbt', hm1_ne0 _ (by rw [a2]; decide)]
        exact ⟨hlow_lt _ (by rw [a2]; decide), a2, a3⟩
      act_bwd := fun P hP h2 => by
        rw [hbt'] at h2; rw [hM', hac', hab', hm1_ne0 P (by rw [h2]; decide)]
        exact hv₁.act_bwd P (lt_of_lt_of_le hP hBf_le) h2
      tb_fwd := htb_f, freeTb_valid := hft_v, freeTb_inj := hft_i
      tbHighWater_supply := hthw_s, tbHighWater_le_max := hthw_m
      topSwap_act_le := htsa'.symm ▸ hv₁.topSwap_act_le
      topSwap_valid := fun ha => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hv₁.topSwap_valid (htsa' ▸ ha)
        rw [hK', htsc', htss', htsd', hbt']
        by_cases hrem : 0 < bp₁.rem
        · rw [(hrem_pos hrem).1]; exact ⟨a1, a2, a3, a4, a5⟩
        · have hrem0 : bp₁.rem = 0 := by omega
          obtain ⟨_, hBf', _, _⟩ := hrem_zero hrem0
          have hclean2 := hv₁.topDebt_eq_zero_iff.mp
            (by have := hbal₁.debt_le; rw [hrem0] at this; omega)
          obtain ⟨hs2, hd2⟩ := hbal₁.low_swap (htsa' ▸ ha)
          rw [hBf']; by_cases hge2 : 2 ≤ bp₁.bFull
          · obtain ⟨hs_ne, hd_ne⟩ := (hclean2 hge2).2 (htsa' ▸ ha)
            exact ⟨a1, by omega, by omega, a4, a5⟩
          · omega
      tail_fwd := htf', tail_bwd := htb' }

private theorem Balanced.commitPopBktBack_spec {bp₁ : BlockPoolState} (hbal₁ : bp₁.Balanced)
    {b : ℕ} (hb : b < bp₁.M) (hcnt : 0 < bp₁.bktCount b)
    (htp_end : bp₁.toPhys b (bp₁.bktCount b - 1) = bp₁.nSide - 1) :
    let bp' := bp₁.commitPopBktBack b
    bp'.StepInv b 16 ∧ bp'.M = bp₁.M ∧ bp'.K = bp₁.K ∧ bp'.maxSlabs = bp₁.maxSlabs ∧
    bp'.nSide = bp₁.nSide - 1 ∧ bp'.bktCount b = bp₁.bktCount b - 1 ∧
    (∀ b' ≠ b, bp'.bktCount b' = bp₁.bktCount b') ∧
    bp'.topDebt ≤ 16 * bp'.rem + 16 ∧
    (∀ b' < bp₁.M, ∀ loc' < bp'.bktCount b',
      bp'.toPhys b' loc' = bp₁.toPhys b' loc' ∧ bp'.toPhys b' loc' < bp₁.nSide - 1) := by
  have hv₁ := hbal₁.core
  have hn_pos : 0 < bp₁.nSide := hv₁.nSide_pos_of_bktCount_pos hb hcnt
  obtain ⟨hr_pos, _, _⟩ := pop_physOfTail_end hbal₁ hb hcnt htp_end
  obtain ⟨hf, ⟨hbc_b, hbc_ne, hacur', htp_eq⟩, _, _, hm1_ne0, _, _, _, hrem_pos, hrem_zero⟩ :=
    commitPopBktBack_fields hbal₁ hr_pos hn_pos
  obtain ⟨hM', hK', hms', hn', hq', hr', _, hac', _, _, _, hbt', _, _,
    _, _, htsa', htss', htsd', htsc'⟩ := hf
  have hcv' := hbal₁.commitPopBktBack_coreValid hb hcnt hn_pos htp_end
  set bp' := bp₁.commitPopBktBack b
  have hsi' : bp'.StepInv b 16 :=
    { core := hcv', t_le := le_rfl
      bktCount_le := fun b' hb' => by
        rw [hM'] at hb'; rw [hms', hK']
        exact if he : b' = b then by
            subst he; rw [hbc_b]; exact (Nat.sub_le _ 1).trans (hbal₁.bktCount_le b' hb')
          else by rw [hbc_ne b' he]; exact hbal₁.bktCount_le b' hb'
      hyst_tick := fun _ => pop_bktHyst16 hbal₁ hb bp' (congrFun hac' b) hK' (congrFun hq' b)
        (by rw [hr', Function.update_self])
      hyst_other := fun b' hb' hne => bktHyst_of_unchanged hK' (congrFun hq' b')
        (by rw [hr', Function.update_of_ne hne]) (congrFun hac' b') (hbal₁.hyst b' (hM' ▸ hb'))
      low_blk := fun P htag => by
        rw [hbt'] at htag; have hlow := hbal₁.low_blk P htag
        by_cases hrem : 0 < bp₁.rem
        · rw [(hrem_pos hrem).1]; exact hlow
        · have hrem0 : bp₁.rem = 0 := by omega
          have hclean2 := hv₁.topDebt_eq_zero_iff.mp
            (by have := hbal₁.debt_le; rw [hrem0] at this; omega)
          rw [(hrem_zero hrem0).2.1]
          by_cases hge2 : 2 ≤ bp₁.bFull
          · have hne : P ≠ bp₁.bFull - 2 := fun he => htag (he ▸ (hclean2 hge2).1); omega
          · omega
      low_swap := fun ha => by
        rw [htss', htsd']; obtain ⟨hs2, hd2⟩ := hbal₁.low_swap (htsa' ▸ ha)
        by_cases hrem : 0 < bp₁.rem
        · rw [(hrem_pos hrem).1]; exact ⟨hs2, hd2⟩
        · have hrem0 : bp₁.rem = 0 := by omega
          have hclean2 := hv₁.topDebt_eq_zero_iff.mp
            (by have := hbal₁.debt_le; rw [hrem0] at this; omega)
          rw [(hrem_zero hrem0).2.1]
          by_cases hge2 : 2 ≤ bp₁.bFull
          · obtain ⟨hs_ne, hd_ne⟩ := (hclean2 hge2).2 (htsa' ▸ ha); exact ⟨by omega, by omega⟩
          · omega }
  have hdebt_bd : bp'.topDebt ≤ 16 * bp'.rem + 16 := by
    by_cases hrem : 0 < bp₁.rem
    · obtain ⟨hBf', hrem'⟩ := hrem_pos hrem
      have hbw_eq : ∀ Q, bp'.blkWork Q = bp₁.blkWork Q := fun Q => by
        by_cases h0 : bp₁.blkTag Q = 0
        · unfold blkWork; rw [hbt', h0, ite_eq_left rfl, ite_eq_left rfl]
        · simp only [blkWork, hK', hbt', hm1_ne0 Q h0, hac', hacur']
      have htd : bp'.topDebt = bp₁.topDebt := by
        unfold topDebt; rw [hBf', hK', htsa', htss', htsd', htsc', hbt']; simp only [hbw_eq]
      rw [htd, hrem']; have := hbal₁.debt_le; omega
    · obtain ⟨_, _, hrem', _⟩ := hrem_zero (by omega)
      rw [hrem']; have h3k := hcv'.topDebt_le_three_K; rw [hK'] at h3k; omega
  exact ⟨hsi', hM', hK', hms', hn', hbc_b, hbc_ne, hdebt_bd,
    pop_toPhys_lt hv₁ hb hcnt htp_end hbc_b hbc_ne htp_eq⟩

/-- Complete deamortized bucket append: binds physical slot `bp.nSide` to bucket `b` and runs `16`
bucket rebalance ticks, emitting the resulting `PhysSwap` list. -/
def stepAppend (bp : BlockPoolState) (b : ℕ) : BlockPoolState × List PhysSwap :=
  runBktTicks b 16 (bp.rawPostAppend b)

/-- End-to-end `Balanced` specification for `stepAppend`: restores `Balanced` with at most `16`
physical swaps `< bp.nSide + 1`, preserves `M`, `K`, and `maxSlabs`, binds `(b, bp.bktCount b)` to
the newly appended payload at `bp.nSide`, and preserves every previously live lookup across
`applySwaps res.2`. -/
theorem Balanced.stepAppend_spec {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) (hcap : bp.bktCount b < bp.maxSlabs * bp.K) :
    let res := bp.stepAppend b
    res.1.Balanced ∧ res.1.M = bp.M ∧ res.1.K = bp.K ∧ res.1.maxSlabs = bp.maxSlabs ∧
    res.1.nSide = bp.nSide + 1 ∧ res.1.bktCount b = bp.bktCount b + 1 ∧
    (∀ b' ≠ b, res.1.bktCount b' = bp.bktCount b') ∧
    res.2.length ≤ 16 ∧ (∀ sw ∈ res.2, sw.p₁ < bp.nSide + 1 ∧ sw.p₂ < bp.nSide + 1) ∧
    (∀ {α : Type*} (arr : ℕ → α),
      applySwaps res.2 arr (res.1.toPhys b (bp.bktCount b)) = arr bp.nSide ∧
      ∀ b' < bp.M, ∀ loc' < bp.bktCount b',
        applySwaps res.2 arr (res.1.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  obtain ⟨hsi0, hM0, hK0, hms0, hn0, hbc_b0, hbc_ne0, hdebt0, htp_new0, htp_old0⟩ :=
    hbal.rawPostAppend_spec hb hcap
  have hrun := hsi0.runBktTicks_spec 16 (hM0.symm ▸ hb)
  unfold stepAppend
  rcases heq : runBktTicks b 16 (bp.rawPostAppend b) with ⟨bp', sws⟩
  rw [heq] at hrun
  obtain ⟨hsi', hM', hK', hms', hn', hbc', hdebt', hlen', hsw', harr'⟩ := hrun
  have hrem_eq : bp'.rem = (bp.rawPostAppend b).rem := by unfold rem; rw [hn', hK']
  have hbal' : bp'.Balanced :=
    { core := hsi'.core, bktCount_le := hsi'.bktCount_le
      hyst := fun b' hb' => if he : b' = b then he ▸ hsi'.hyst_tick (he ▸ hb')
        else hsi'.hyst_other b' hb' he
      low_blk := hsi'.low_blk, low_swap := hsi'.low_swap
      debt_le := by rw [hrem_eq]; exact hdebt'.trans hdebt0 }
  refine ⟨hbal', hM'.trans hM0, hK'.trans hK0, hms'.trans hms0, hn'.trans hn0,
    (hbc' b).trans hbc_b0, fun b' hne => (hbc' b').trans (hbc_ne0 b' hne), hlen',
    fun sw hm => hn0 ▸ hsw' sw hm, fun arr => ⟨?_, fun b' hb' loc' hloc' => ?_⟩⟩
  · exact (harr' arr b (bp.bktCount b) (hM0.symm ▸ hb) (by rw [hbc_b0]; omega)).trans
      (congrArg arr htp_new0)
  · have hlt : loc' < (bp.rawPostAppend b).bktCount b' :=
      if he : b' = b then by subst he; rw [hbc_b0]; omega else by rw [hbc_ne0 b' he]; exact hloc'
    exact (harr' arr b' loc' (hM0.symm ▸ hb') hlt).trans (congrArg arr (htp_old0 b' hb' loc' hloc'))

/-- Complete deamortized bucket pop-back: moves the back element of bucket `b` to physical slot
`bp.nSide - 1`, shrinks `nSide` by `1`, and runs `16` bucket rebalance ticks followed by `16`
top-boundary cleaning ticks. -/
def stepPopBack (bp : BlockPoolState) (b : ℕ) : BlockPoolState × List PhysSwap :=
  let (bp₁, osw₀) := bp.prepPopBktBack b
  let (bp₂, sws₁) := runBktTicks b 16 (bp₁.commitPopBktBack b)
  let (bp₃, sws₂) := runTopCleanTicks 16 bp₂
  (bp₃, osw₀.toList ++ sws₁ ++ sws₂)

/-- End-to-end `Balanced` specification for `stepPopBack`: restores `Balanced` with at most `33`
physical swaps `< bp.nSide`, preserves `M`, `K`, and `maxSlabs`, preserves every remaining lookup
across `applySwaps res.2`, and leaves the popped item at physical slot `bp.nSide - 1`. -/
theorem Balanced.stepPopBack_spec {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) (hcnt : 0 < bp.bktCount b) :
    let res := bp.stepPopBack b
    res.1.Balanced ∧ res.1.M = bp.M ∧ res.1.K = bp.K ∧ res.1.maxSlabs = bp.maxSlabs ∧
    0 < bp.nSide ∧ res.1.nSide = bp.nSide - 1 ∧ res.1.bktCount b = bp.bktCount b - 1 ∧
    (∀ b' ≠ b, res.1.bktCount b' = bp.bktCount b') ∧
    res.2.length ≤ 33 ∧ (∀ sw ∈ res.2, sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α),
      applySwaps res.2 arr (bp.nSide - 1) = arr (bp.toPhys b (bp.bktCount b - 1)) ∧
      ∀ b' < bp.M, ∀ loc' < res.1.bktCount b',
        applySwaps res.2 arr (res.1.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  have hprep := hbal.prepPopBktBack_spec hb hcnt
  unfold stepPopBack; dsimp only
  rcases hp : bp.prepPopBktBack b with ⟨bp₁, osw₀⟩
  rw [hp] at hprep; dsimp only
  obtain ⟨hbal₁, hM₁, hK₁, hms₁, hn₁, hbc₁, hn_pos, htp_end, hsw₀, harr₀⟩ := hprep
  obtain ⟨hsi0, hM0, hK0, hms0, hn0, hbc_b0, hbc_ne0, hdebt0, htp0⟩ :=
    hbal₁.commitPopBktBack_spec (hM₁.symm ▸ hb) (hbc₁ b ▸ hcnt)
      (by rw [hbc₁ b, hn₁]; exact htp_end)
  have hb_run := hsi0.runBktTicks_spec 16 (hM0.symm ▸ hM₁.symm ▸ hb)
  rcases h1 : runBktTicks b 16 (bp₁.commitPopBktBack b) with ⟨bp₂, sws₁⟩
  rw [h1] at hb_run; dsimp only
  obtain ⟨hsi₂, hM₂, hK₂, hms₂, hn₂, hbc₂, hdebt₂, hlen₁, hsw₁, harr₁⟩ := hb_run
  have hc_run := hsi₂.runTopCleanTicks_spec 16
  rcases h2 : runTopCleanTicks 16 bp₂ with ⟨bp₃, sws₂⟩
  rw [h2] at hc_run; dsimp only
  obtain ⟨hsi₃, hM₃, hK₃, hms₃, hn₃, hbc₃, hdebt₃, hlen₂, hsw₂, harr₂⟩ := hc_run
  have hrem_eq : bp₃.rem = (bp₁.commitPopBktBack b).rem := by unfold rem; rw [hn₃, hn₂, hK₃, hK₂]
  have hbal₃ : bp₃.Balanced :=
    { core := hsi₃.core, bktCount_le := hsi₃.bktCount_le
      hyst := fun b' hb' => if he : b' = b then he ▸ hsi₃.hyst_tick (he ▸ hb')
        else hsi₃.hyst_other b' hb' he
      low_blk := hsi₃.low_blk, low_swap := hsi₃.low_swap
      debt_le := by rw [hrem_eq, hdebt₃]; have := hdebt₂.trans hdebt0; omega }
  have hopt_len : osw₀.toList.length ≤ 1 := by cases osw₀ <;> simp
  have hsw1_lt : ∀ sw ∈ sws₁, sw.p₁ < bp.nSide - 1 ∧ sw.p₂ < bp.nSide - 1 := fun sw hm => by
    have := hsw₁ sw hm; rwa [hn0, hn₁] at this
  have hsw2_lt : ∀ sw ∈ sws₂, sw.p₁ < bp.nSide - 1 ∧ sw.p₂ < bp.nSide - 1 := fun sw hm => by
    have := hsw₂ sw hm; rwa [hn₂, hn0, hn₁] at this
  refine ⟨hbal₃, by rw [hM₃, hM₂, hM0, hM₁], by rw [hK₃, hK₂, hK0, hK₁],
    by rw [hms₃, hms₂, hms0, hms₁], hn_pos,
    by rw [hn₃, hn₂, hn0, hn₁], by rw [hbc₃ b, hbc₂ b, hbc_b0, hbc₁ b],
    fun b' hne => by rw [hbc₃ b', hbc₂ b', hbc_ne0 b' hne, hbc₁ b'],
    by simp only [List.length_append]; omega, fun sw hm => ?_,
    fun arr => ⟨?_, fun b' hb' loc' hloc' => ?_⟩⟩
  · rcases List.mem_append.mp hm with h12 | h3
    · rcases List.mem_append.mp h12 with h0 | h1'
      · cases osw₀ with
        | none => simp at h0
        | some s =>
            rw [Option.toList_some, List.mem_singleton] at h0
            exact hsw₀ sw (congrArg some h0.symm)
      · obtain ⟨a, c⟩ := hsw1_lt sw h1'; exact ⟨by omega, by omega⟩
    · obtain ⟨a, c⟩ := hsw2_lt sw h3; exact ⟨by omega, by omega⟩
  · rw [applySwaps_append, applySwaps_append, applySwaps_of_all_lt sws₂ _ hsw2_lt,
      applySwaps_of_all_lt sws₁ _ hsw1_lt, ← htp_end]
    exact harr₀ arr b (bp.bktCount b - 1) hb (by omega)
  · rw [applySwaps_append, applySwaps_append]
    have hloc2 : loc' < bp₂.bktCount b' := hbc₃ b' ▸ hloc'
    have hloc0 : loc' < (bp₁.commitPopBktBack b).bktCount b' := hbc₂ b' ▸ hloc2
    have hloc_old : loc' < bp.bktCount b' := by
      by_cases he : b' = b
      · subst he; rw [hbc_b0, hbc₁ b'] at hloc0; omega
      · rw [hbc_ne0 b' he, hbc₁ b'] at hloc0; exact hloc0
    exact (harr₂ _ b' loc' (hM₂.symm ▸ hM0.symm ▸ hM₁.symm ▸ hb') hloc2).trans
      ((harr₁ _ b' loc' (hM0.symm ▸ hM₁.symm ▸ hb') hloc0).trans
        (by rw [(htp0 b' (hM₁.symm ▸ hb') loc' hloc0).1]; exact harr₀ arr b' loc' hb' hloc_old))

end BlockPoolState

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
