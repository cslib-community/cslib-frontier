/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowRanges
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Total length of the free-window slices over all lanes

`WindowConfig.ranges` gives each lane of `twoLow` literals an advice slice for its links, an
advice slice for its gates, and a part of the query slice. One lane's slices can be long, but
consecutive lanes cover consecutive literals, so their slices mostly follow one another. This
file bounds the sum of each slice length over the first `N` lanes, which is the total work of
copying the windows.

Each bound charges a lane to the advance of a bounded cursor, plus a constant per lane: the
start of the next lane's link slice, the start of the gate slice `nVal` lanes later, and the
position of the next lane in the query slice. The gate slices need the longer step because a
lane's first vertex, `vertBound`, advances only once per row of `nVal` literals.

## Main results

* `WindowConfig.sum_ranges_lenL_le`: the link slices total at most `adviceLen + 4 * N`.
* `WindowConfig.sum_ranges_qLen_le`: the query parts total at most `qSpan`.
* `WindowConfig.sum_ranges_lenG_le`: if `twoLow < gOff`, the gate slices total at most
  `nVal * adviceLen + 2 * N`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM

/-- Charge each lane to the increase of a bounded cursor over `K` lanes, plus fixed overhead.
Splitting the same prefix at `K` and at `N` leaves only the last `K` cursor values to pay for. -/
private theorem sum_lane_cost_le (f : ℕ → ℕ) (B K N overhead : ℕ) (cost : ℕ → ℕ)
    (hB : ∀ i, f i ≤ B) (h : ∀ i, cost i + f i ≤ f (i + K) + overhead) :
    ∑ i : Fin N, cost i ≤ K * B + overhead * N := by
  rw [Fin.sum_univ_eq_sum_range cost]
  have hsum := Finset.sum_le_sum (s := Finset.range N) (fun i _ => h i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Nat.add_comm _ K, Nat.mul_comm N] at hsum
  have hsplit := Finset.sum_range_add f K N
  rw [Nat.add_comm K N, Finset.sum_range_add] at hsplit
  have htail := Finset.sum_le_card_nsmul (Finset.range K) (fun i => f (N + i)) B
    (fun i _ => hB _)
  rw [Finset.card_range, smul_eq_mul] at htail
  omega

namespace WindowConfig

-- Consecutive lanes partition the literal interval, with empty windows in the padding.
private def laneFirst (c : WindowConfig) (i : ℕ) := min c.mLit (i * c.twoLow - c.pad)

private def laneCount (c : WindowConfig) (i : ℕ) :=
  min c.mLit (i * c.twoLow + c.twoLow - c.pad) - laneFirst c i

private theorem laneFirst_mono (c : WindowConfig) : Monotone (laneFirst c) :=
  fun _ _ h => min_le_min_left _ (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ h) _)

private theorem laneFirst_add_count (c : WindowConfig) (i : ℕ) :
    laneFirst c i + laneCount c i = laneFirst c (i + 1) := by
  rw [laneCount, ← Nat.succ_mul]
  exact Nat.add_sub_of_le (laneFirst_mono c (Nat.le_succ i))

private theorem laneCount_le (c : WindowConfig) (i : ℕ) : laneCount c i ≤ c.twoLow := by
  dsimp only [laneCount, laneFirst]
  omega

/-- The link slices of the first `N` lanes have total length at most `adviceLen + 4 * N`. -/
theorem sum_ranges_lenL_le (c : WindowConfig) (argTbl gateTbl : List (ℕ × ℕ)) (N : ℕ) :
    ∑ ℓ : Fin N, (c.ranges argTbl gateTbl ℓ).lenL ≤ c.adviceLen + 4 * N := by
  let start (i : ℕ) := laneFirst c i / 8 - c.kOff + 1
  let stop (i : ℕ) := laneFirst c i / 8 +
    ((laneFirst c i + laneCount c i + 7) / 8 - laneFirst c i / 8) - c.kOff
  let cursor (i : ℕ) :=
    min c.adviceLen (2 * (FindLeafLoop.offset argTbl (start i) - 2) - c.zPad)
  let cost (i : ℕ) :=
    min c.adviceLen (2 * FindLeafLoop.offset argTbl (stop i) - c.zPad) - cursor i
  refine (sum_lane_cost_le cursor c.adviceLen 1 N 4 cost (fun _ => min_le_left ..) ?_).trans_eq
    (by rw [one_mul])
  intro i
  have mono : laneFirst c i ≤ laneFirst c (i + 1) := laneFirst_mono c (Nat.le_succ i)
  have lower := FindLeafLoop.offset_mono argTbl
    (show start i ≤ start (i + 1) by dsimp only [start]; omega)
  have upper := FindLeafLoop.offset_mono argTbl
    (show stop i ≤ start (i + 1) by dsimp only [start, stop]; rw [laneFirst_add_count]; omega)
  dsimp only [cost, cursor]
  omega

/-- The query parts of the first `N` lanes have total length at most `qSpan`. -/
theorem sum_ranges_qLen_le (c : WindowConfig) (argTbl gateTbl : List (ℕ × ℕ)) (N : ℕ) :
    ∑ ℓ : Fin N, (c.ranges argTbl gateTbl ℓ).qLen ≤ c.qSpan := by
  let pos (i : ℕ) := min (laneFirst c i) (c.qBase + c.qSpan) - c.qBase
  have mono : Monotone pos :=
    fun _ _ h => Nat.sub_le_sub_right (min_le_min_right _ (laneFirst_mono c h)) _
  calc ∑ ℓ : Fin N, (c.ranges argTbl gateTbl ℓ).qLen
      ≤ ∑ i ∈ Finset.range N, (pos (i + 1) - pos i) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (c.ranges argTbl gateTbl i).qLen)]
        refine Finset.sum_le_sum fun i _ => ?_
        change min (laneFirst c i + laneCount c i) (c.qBase + c.qSpan) -
          max (laneFirst c i) c.qBase ≤ _
        rw [laneFirst_add_count]
        dsimp only [pos]
        omega
    _ = pos N - pos 0 := Finset.sum_range_tsub mono N
    _ ≤ c.qSpan := by dsimp only [pos]; omega

/-- If lane `i` starts after `litBase` and lane `i + nVal` starts before `mLit`, then the later
lane starts one row of `nVal` literals further on, so its first vertex is `twoLow * (nVal / 24)`
larger. -/
private theorem vertBound_laneFirst_add (c : WindowConfig) (i : ℕ) (hn : 0 < c.nVal)
    (hpos : c.litBase < laneFirst c i) (hlast : laneFirst c (i + c.nVal) ≠ c.mLit) :
    vertBound c.litBase c.nVal c.headLen (laneFirst c (i + c.nVal)) =
      vertBound c.litBase c.nVal c.headLen (laneFirst c i) + c.twoLow * (c.nVal / 24) := by
  have shift : laneFirst c (i + c.nVal) - c.litBase =
      laneFirst c i - c.litBase + c.nVal * c.twoLow := by
    dsimp only [laneFirst] at hlast hpos ⊢
    rw [Nat.add_mul] at hlast ⊢
    omega
  unfold vertBound
  dsimp only
  rw [shift, Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left, Nat.add_mul]
  omega

/-- If `twoLow < gOff`, so that a lane before the first circuit gate has an empty gate slice,
the gate slices of the first `N` lanes have total length at most `nVal * adviceLen + 2 * N`. -/
theorem sum_ranges_lenG_le (c : WindowConfig) (argTbl gateTbl : List (ℕ × ℕ)) (N : ℕ)
    (hGOff : c.twoLow < c.gOff) :
    ∑ ℓ : Fin N, (c.ranges argTbl gateTbl ℓ).lenG ≤ c.nVal * c.adviceLen + 2 * N := by
  let gate (i : ℕ) := vertBound c.litBase c.nVal c.headLen (laneFirst c i) - c.inputs
  let base (i : ℕ) :=
    min c.adviceLen (2 * (FindLeafLoop.offset gateTbl (gate i - c.gOff + 1) - 1) - c.zPad)
  let stop (i : ℕ) := min c.adviceLen
    (2 * FindLeafLoop.offset gateTbl (gate i + (laneCount c i + 1) - c.gOff) - c.zPad)
  -- Charge a lane crossing the final literal to all remaining advice. Before the first
  -- circuit gate there is no charge, even when the table begins with empty leaves.
  let cursor (i : ℕ) :=
    if laneFirst c i = c.mLit then c.adviceLen else if gate i = 0 then 0 else base i
  have slice (i j : ℕ) (h : gate i + laneCount c i ≤ gate j) :
      stop i - base i + base i ≤ base j + 2 := by
    have := FindLeafLoop.offset_mono gateTbl
      (show gate i - c.gOff + 1 ≤ gate j - c.gOff + 1 by omega)
    have := FindLeafLoop.offset_mono gateTbl
      (show gate i + (laneCount c i + 1) - c.gOff ≤ gate j - c.gOff + 1 by omega)
    dsimp only [stop, base]
    omega
  refine sum_lane_cost_le cursor c.adviceLen c.nVal N 2 (fun i => stop i - base i)
    (fun i => by unfold cursor base; split_ifs <;> omega) fun i => ?_
  by_cases done : laneFirst c i = c.mLit
  · have := slice i i (by
      have : laneCount c i = 0 := Nat.sub_eq_zero_of_le ((min_le_left ..).trans done.ge)
      omega)
    have later : laneFirst c (i + c.nVal) = c.mLit :=
      le_antisymm (min_le_left ..) (done.ge.trans (laneFirst_mono c (Nat.le_add_right ..)))
    simp only [cursor, done, later, ↓reduceIte]
    omega
  by_cases hg : gate i = 0
  · have := laneCount_le c i
    simp [cursor, done, hg, stop, show laneCount c i + 1 - c.gOff = 0 by omega]
  by_cases hl : laneFirst c (i + c.nVal) = c.mLit
  · grind
  -- With no vertex per row, every lane would sit before the first circuit gate.
  have hrow : 0 < c.nVal / 24 := Nat.pos_of_ne_zero fun h => hg (by simp [gate, vertBound, h])
  -- Moving by nVal lanes advances exactly twoLow rows; every full row supplies a vertex.
  have step : gate i + laneCount c i ≤ gate (i + c.nVal) := by
    have firstPos : c.litBase < laneFirst c i := by
      by_contra! h
      exact hg (by simp [gate, vertBound, Nat.sub_eq_zero_of_le h])
    have hvb := vertBound_laneFirst_add c i (by omega) firstPos hl
    have hcount := laneCount_le c i
    have hmul := Nat.le_mul_of_pos_right c.twoLow hrow
    dsimp only [gate] at hg ⊢
    omega
  simp only [cursor, done, hg, hl, show gate (i + c.nVal) ≠ 0 by omega, ↓reduceIte]
  exact slice _ _ step

end WindowConfig

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
