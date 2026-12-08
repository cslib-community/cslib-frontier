/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Column
import Mathlib.Tactic.FinCases

/-!
# Repositioning between native transcript column passes

Each backward stride follows the previous header flag in the same column.
At the same time the simulated work head is advanced towards a fresh region.
The width templates and the transcript itself remain in place.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open WorkCell

variable {k : ℕ} {input : List Bool}

private def scratchShiftTapes : Fin 3 ↪ Fin 4 := ⟨![1, 0, 3], by decide⟩

private noncomputable def backAndAdvance :=
  ((shift (-1)).extendTapes Fin.castSuccEmb).seq ((shift 1).extendTapes scratchShiftTapes)

/-- Rewind a column to its first entry and advance the simulated work head.
The two unary templates hold a row stride and a forward scratch stride. -/
public noncomputable def rewindColumn :=
  backAndAdvance.seq ((whileCond (fun _ work => (work 0).isSome) backAndAdvance).seq
    ((shift 1).extendTapes Fin.castSuccEmb))

/-- The expected tape heads after a traversal. Contents and the two templates are unchanged. -/
@[expose] public def columnHeads (c : Cfg 4 Bool Unit input) (log scratch : ℤ) :
    Cfg 4 Bool Unit input :=
  { c with workTapePos := Function.update (Function.update c.workTapePos 0 log) 1 scratch }

private def retreatCfg (c : Cfg 4 Bool Unit input) (stride reserve n : ℕ) :
    Cfg 4 Bool Unit input :=
  columnHeads c (c.workTapePos 0 - (n : ℤ) * stride) (c.workTapePos 1 + (n : ℤ) * reserve)

private theorem retreatRun (c : Cfg 4 Bool Unit input) (stride reserve n : ℕ)
    (hs : WidthAt (c.workTapes 2) (c.workTapePos 2) stride)
    (hr : WidthAt (c.workTapes 3) (c.workTapePos 3) reserve) :
    let budget := 2 * stride + 4 + (2 * reserve + 4)
    RunsBetween backAndAdvance (retreatCfg c stride reserve n)
      (retreatCfg c stride reserve (n + 1)) budget (4 * (budget + 2)) := by
  intro budget
  let cfg := retreatCfg c stride reserve n
  let mid := { cfg with workTapePos := (Function.update cfg.workTapePos 0
    (cfg.workTapePos 0 - stride)) }
  have h₁ := shift_extendTapes_run (Fin.castSuccEmb : Fin 3 ↪ Fin 4) cfg stride (-1)
    (by simpa [cfg, retreatCfg, columnHeads] using hs)
  have he₁ : (Fin.castSuccEmb : Fin 3 ↪ Fin 4) 0 = 0 := rfl
  simp only [he₁, SignType.coe_neg_one, mul_neg_one, ← sub_eq_add_neg] at h₁
  have h₂ := shift_extendTapes_run scratchShiftTapes mid reserve 1
    (by simpa [mid, cfg, retreatCfg, columnHeads, scratchShiftTapes] using hr)
  have he₂ : scratchShiftTapes 0 = 1 := rfl
  simp only [he₂, SignType.coe_one, mul_one] at h₂
  have hm : { mid with workTapePos := (Function.update mid.workTapePos 1
      (mid.workTapePos 1 + reserve)) } = retreatCfg c stride reserve (n + 1) := by
    refine Cfg.ext rfl rfl rfl (funext fun j => ?_) rfl
    fin_cases j <;> simp [mid, cfg, retreatCfg, columnHeads, add_mul, sub_sub]
    ring
  rw [hm] at h₂
  exact ((RunsBetween.of_runFrom h₁).seq (RunsBetween.of_runFrom h₂)).mono le_rfl (by omega)

/-- The rewind clock, including the final forward step from the blank sentinel. -/
@[expose] public def rewindColumnClock (w gap reserve rows : ℕ) : ℕ :=
  let stride := 2 + 2 * w + gap
  (rows + 1) * (2 * stride + 2 * reserve + 9) + (2 * stride + 4)

/-- Rewinding takes time linear in the row count. The blank predecessor is a sentinel one
row stride before the first entry in the column, including when there are no rows. -/
public theorem rewindColumn_run (c : Cfg 4 Bool Unit input) {w gap reserve : ℕ}
    (i : Fin k) (start : ℤ) (rows : List (WorkTranscriptRow k))
    (hcol : ColumnAt w gap (c.workTapes 0) start i rows)
    (hpos : c.workTapePos 0 = entryPos w gap rows.length start)
    (hs : WidthAt (c.workTapes 2) (c.workTapePos 2) (2 + 2 * w + gap))
    (hr : WidthAt (c.workTapes 3) (c.workTapePos 3) reserve)
    (hblank : c.workTapes 0 (start - (2 + 2 * (w : ℤ) + gap)) = none) :
    rewindColumn.runFrom (c.withState (some rewindColumn.q₀))
      (rewindColumnClock w gap reserve rows.length) =
      (columnHeads c start (c.workTapePos 1 + ((rows.length + 1 : ℕ) : ℤ) * reserve)).withState
        none := by
  let stride := 2 + 2 * w + gap
  let body := 2 * stride + 4 + (2 * reserve + 4)
  let cfg (n : ℕ) := retreatCfg c stride reserve (n + 1)
  have h0 : retreatCfg c stride reserve 0 = c := by
    refine Cfg.ext rfl rfl rfl (funext fun j => ?_) rfl
    fin_cases j <;> simp [retreatCfg, columnHeads]
  have first : RunsBetween backAndAdvance c (cfg 0) body (4 * (body + 2)) := by
    simpa only [h0] using retreatRun c stride reserve 0 hs hr
  have headAt (n : ℕ) (hn : n < rows.length) :
      (cfg n).workTapePos 0 = entryPos w gap (rows.length - 1 - n) start := by
    have hlen : rows.length - 1 - n + (n + 1) = rows.length := by omega
    have hlenZ : ((rows.length - 1 - n : ℕ) : ℤ) + ↑(n + 1) = rows.length := by
      exact_mod_cast hlen
    change c.workTapePos 0 - ↑(n + 1) * stride = _
    rw [hpos]
    unfold stride entryPos
    push_cast
    rw [← hlenZ]
    push_cast
    ring
  have bodyRun (n) (hn : n < rows.length) :
      ((cfg n).workTapeSymbols 0).isSome ∧
        RunsBetween backAndAdvance (cfg n) (cfg (n + 1)) body (4 * (body + 2)) := by
    constructor
    · change (c.workTapes 0 ((cfg n).workTapePos 0)).isSome
      rw [headAt n hn, (hcol.entry ⟨rows.length - 1 - n, by omega⟩).writeFlag]
      rfl
    · exact retreatRun c stride reserve (n + 1) hs hr
  have hend : (cfg rows.length).workTapePos 0 = start - stride := by
    change c.workTapePos 0 - ↑(rows.length + 1) * stride = _
    rw [hpos]
    unfold stride entryPos
    push_cast
    ring
  have hstop : ((cfg rows.length).workTapeSymbols 0).isSome = false := by
    change (c.workTapes 0 ((cfg rows.length).workTapePos 0)).isSome = false
    rw [hend]
    simpa [stride] using congrArg Option.isSome hblank
  have loop := runsBetween_whileCond (c := fun _ work => (work 0).isSome) cfg rows.length
    (fun _ => body) (fun _ => 4 * (body + 2)) bodyRun hstop
  have h₃ := shift_extendTapes_run (Fin.castSuccEmb : Fin 3 ↪ Fin 4) (cfg rows.length) stride 1
    (by simpa [cfg, retreatCfg, columnHeads] using hs)
  have hcast : (Fin.castSuccEmb : Fin 3 ↪ Fin 4) 0 = 0 := rfl
  simp only [hcast, SignType.coe_one, mul_one, hend, sub_add_cancel] at h₃
  have hh : { cfg rows.length with workTapePos :=
      (Function.update (cfg rows.length).workTapePos 0 start) } =
      columnHeads c start (c.workTapePos 1 + ((rows.length + 1 : ℕ) : ℤ) * reserve) := by
    refine Cfg.ext rfl rfl rfl (funext fun j => ?_) rfl
    fin_cases j <;> simp [cfg, retreatCfg, columnHeads]
  rw [hh] at h₃
  have run := (first.seq (loop.seq (RunsBetween.of_runFrom h₃))).1
  simpa only [rewindColumn, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id,
    show body + (rows.length * (body + 1) + 1 + (2 * stride + 4)) =
        rewindColumnClock w gap reserve rows.length by
      dsimp only [body, rewindColumnClock, stride]
      ring] using run

/-- The append frontier is also the endpoint for column zero. The same rewind
therefore starts the all-column check directly from the native writer's endpoint. -/
public theorem rewindColumn_run_fromFrontier (c : Cfg 4 Bool Unit input)
    {w reserve : ℕ} (hk : 0 < k) (start : ℤ) (rows : List (WorkTranscriptRow k))
    (hrows : RowsAt w (c.workTapes 0) start rows)
    (hpos : c.workTapePos 0 = entryPos w 0 (rows.length * k) start)
    (hs : WidthAt (c.workTapes 2) (c.workTapePos 2) (2 + 2 * w + columnGap w k))
    (hr : WidthAt (c.workTapes 3) (c.workTapePos 3) reserve)
    (hblank : ∀ z < start, c.workTapes 0 z = none) :
    rewindColumn.runFrom (c.withState (some rewindColumn.q₀))
      (rewindColumnClock w (columnGap w k) reserve rows.length) =
      (columnHeads c start (c.workTapePos 1 + ((rows.length + 1 : ℕ) : ℤ) * reserve)).withState
        none := by
  let i : Fin k := ⟨0, hk⟩
  have hi : entryPos w 0 i start = start := by simp [i, entryPos]
  have hcol : ColumnAt w (columnGap w k) (c.workTapes 0) start i rows := by
    simpa only [hi] using hrows.column i
  have hend : c.workTapePos 0 = entryPos w (columnGap w k) rows.length start := by
    rw [← hi, entryPos_column]
    simpa only [show i.val = 0 from rfl, Nat.add_zero] using hpos
  have hstride : 0 < (2 + 2 * (w : ℤ) + columnGap w k) := by positivity
  have hbefore : start - (2 + 2 * (w : ℤ) + columnGap w k) < start := by omega
  exact rewindColumn_run c i start rows hcol hend hs hr (hblank _ hbefore)

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
