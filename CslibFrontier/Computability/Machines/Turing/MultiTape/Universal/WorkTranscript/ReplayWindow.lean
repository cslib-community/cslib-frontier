/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Column
import CslibFrontier.Computability.Machines.Turing.MultiTape.Locality
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace

/-!
# Replay from fresh regions of the simulated work tape

A column starts at its own blank region. Earlier columns may have written elsewhere
on the same tape. Locality and translation invariance let us use the blank-tape
replay proof at the new origin.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib WorkCell

variable {k : ℕ} {input : List Bool}

/-- A column starts with an empty right tail of the simulation tape, reaching back
far enough to contain every cell the replay might visit. -/
@[expose] public def FreshReplayWindow (w gap rows : ℕ) (cfg : Cfg 5 Bool Unit input) : Prop :=
  ∀ z ≥ cfg.workTapePos 0 - (columnClock w gap rows : ℤ), cfg.workTapes 0 z = none

/-- Replay from a blank region at an arbitrary scratch origin. The head displacement
and preserved right tail permit another independent replay further to the right. -/
public theorem replayTapeFlag_run_fromWindow (c : Cfg 5 Bool Unit input) {w gap : ℕ} (hw : 0 < w)
    (i : Fin k) (rows : List (WorkTranscriptRow k))
    (hwidth : WidthAt (c.workTapes 2) (c.workTapePos 2) w)
    (hgap : WidthAt (c.workTapes 3) (c.workTapePos 3) gap)
    (hcol : ColumnAt w gap (c.workTapes 1) (c.workTapePos 1) i rows)
    (hread : ∀ row ∈ rows, (eSym (row.read i)).length ≤ w)
    (hwrite : ∀ row ∈ rows, ∀ v, (row.action i).1 = some v → (eSym v).length ≤ w)
    (hblank : FreshReplayWindow w gap rows.length c)
    (accepted : Bool)
    (hflag : c.workTapes (Fin.last 4) =
      Function.update (fun _ => none) 0 (if accepted then none else some true))
    (hhead : c.workTapePos (Fin.last 4) = 0) (hout : c.output = []) :
    let t := columnClock w gap rows.length
    let final := replayTapeFlag.runFrom (c.withState (some replayTapeFlag.q₀)) t
    final.Halted ∧ final.inputPos = c.inputPos ∧ final.output = [] ∧
      final.workTapes 1 = c.workTapes 1 ∧ final.workTapes 2 = c.workTapes 2 ∧
      final.workTapes 3 = c.workTapes 3 ∧
      final.workTapePos 1 = entryPos w gap rows.length (c.workTapePos 1) ∧
      final.workTapePos 2 = c.workTapePos 2 ∧ final.workTapePos 3 = c.workTapePos 3 ∧
      final.workTapePos 4 = 0 ∧
      final.workTapes 4 = Function.update (fun _ => none) 0
        (if accepted && checkTape i Tape.blank rows then none else some true) ∧
      |final.workTapePos 0 - c.workTapePos 0| ≤ (t : ℤ) ∧
      ∀ z > c.workTapePos 0 + (t : ℤ), final.workTapes 0 z = none := by
  intro t final
  let src : Cfg 4 Bool Unit input :=
    ⟨c.state, c.inputPos, Function.update (fun j => c.workTapes j.castSucc) 0 (fun _ => none),
      Function.update (fun j => c.workTapePos j.castSucc) 0 0, [accepted]⟩
  let before := flagOutputCfg Bool.not true src
  let δ : Fin 5 → ℤ := Function.update (fun _ => 0) 0 (c.workTapePos 0)
  let started := c.withState (some replayTapeFlag.q₀)
  let reference := (before.withState (some replayTapeFlag.q₀)).shift δ
  let refEnd := replayTapeFlag.runFrom (before.withState (some replayTapeFlag.q₀)) t
  have hblankCell (z : ℤ) : Tape.blank.cellAt z = none := by
    simp [Tape.cellAt, Tape.blank]
  have hinit : src.workTapes 0 = tape w Tape.blank.cellAt := by
    funext z
    simp [src, tape, hblankCell, eSym]
  have href : (replayTapeFlag.runFrom reference t) = refEnd.shift δ :=
    runFrom_shift replayTapeFlag δ (before.withState (some replayTapeFlag.q₀)) t
  let W (j : Fin 5) : Set ℤ := {z | j ≠ 0 ∨ |z - c.workTapePos 0| ≤ (t : ℤ)}
  have castNe (j : Fin 4) (hj : j ≠ 0) : j.castSucc ≠ (0 : Fin 5) :=
    fun h => hj (Fin.castSucc_injective _ h)
  have lastNe : Fin.last 4 ≠ (0 : Fin 5) := by decide
  have hpos : started.workTapePos = reference.workTapePos := by
    funext j
    induction j using Fin.lastCases with
    | last =>
      simp only [started, reference, before, flagOutputCfg, Cfg.shift, Cfg.withState, δ,
        Fin.lastCases_last, Function.update_of_ne lastNe, add_zero]
      exact hhead
    | cast j =>
      by_cases hj : j = 0
      · subst j
        change c.workTapePos 0 = src.workTapePos 0 + δ 0
        simp only [src, δ, Function.update_self, zero_add]
      · simp only [started, reference, before, flagOutputCfg, Cfg.shift, Cfg.withState, src, δ,
          Fin.lastCases_castSucc, Function.update_of_ne hj, Function.update_of_ne (castNe j hj),
          add_zero]
  have htape (j : Fin 5) (z : ℤ) (hz : z ∈ W j) :
      started.workTapes j z = reference.workTapes j z := by
    induction j using Fin.lastCases with
    | last =>
      change c.workTapes (Fin.last 4) z =
        (flagOutputCfg Bool.not true src).workTapes (Fin.last 4) (z - δ (Fin.last 4))
      have hδ : δ (Fin.last 4) = 0 := Function.update_of_ne lastNe _ _
      rw [hδ, sub_zero, hflag]
      simp only [flagOutputCfg, Fin.lastCases_last, src, List.any_cons, List.any_nil, Bool.or_false]
      cases accepted <;> rfl
    | cast j =>
      by_cases hj : j = 0
      · subst j
        have hleft := hblank z (by
          change (0 : Fin 5) ≠ 0 ∨ |z - c.workTapePos 0| ≤ (t : ℤ) at hz
          rcases hz with hn | hh
          · exact (hn rfl).elim
          · have hh' := (abs_le.mp hh).1
            change (c.workTapePos 0 - (t : ℤ)) ≤ z
            omega)
        change c.workTapes 0 z = src.workTapes 0 (z - δ 0)
        simpa only [src, Function.update_self] using hleft
      · simp only [started, reference, before, flagOutputCfg, Cfg.shift, Cfg.withState, src, δ,
          Fin.lastCases_castSucc, Function.update_of_ne hj, Function.update_of_ne (castNe j hj),
          sub_zero]
  have hstart : started.AgreeOn W reference := ⟨rfl, rfl, hpos, htape⟩
  obtain ⟨hend, e, hf, he⟩ := replayTapeFlag.agreeOn_runFrom hstart t fun j z hz => by
    by_cases hj : j = 0
    · subst j
      exact Or.inr hz
    · exact Or.inl hj
  rw [href] at hend he
  have hc := replayTapeFlag_run src hw Tape.blank i rows hwidth hgap hinit
    (by simp [src, Tape.blank]) hcol (by intro z; simp [hblankCell, eSym])
    hread hwrite
  change refEnd.Halted ∧ refEnd.inputPos = c.inputPos ∧ refEnd.output = [] ∧ _ at hc
  obtain ⟨halt, hin, ho, hw₁, hw₂, hw₃, hp₁, hp₂, hp₃, hp₄, hb⟩ := hc
  have eqOutput : final.output = [] := by
    change (refEnd.shift δ).output = reference.output ++ e at he
    have eNil : e = [] := by simpa [Cfg.shift, reference, before, flagOutputCfg, ho] using he.symm
    simpa [started, hout, eNil] using hf
  have wEq (j : Fin 5) (hj : j ≠ 0) : final.workTapes j = refEnd.workTapes j := by
    funext z
    simpa [Cfg.shift, δ, hj] using hend.workTapes_eq j z (Or.inl hj)
  have pEq (j : Fin 5) (hj : j ≠ 0) : final.workTapePos j = refEnd.workTapePos j := by
    simpa [Cfg.shift, δ, hj] using congrFun hend.workTapePos_eq j
  refine ⟨hend.state_eq.trans halt, hend.inputPos_eq.trans hin, eqOutput,
    (wEq 1 (by decide)).trans hw₁, (wEq 2 (by decide)).trans hw₂, (wEq 3 (by decide)).trans hw₃,
    (pEq 1 (by decide)).trans hp₁, (pEq 2 (by decide)).trans hp₂, (pEq 3 (by decide)).trans hp₃,
    (pEq 4 (by decide)).trans hp₄, ?_, replayTapeFlag.workTapePos_runFrom_abs_sub_le started t 0,
    ?_⟩
  · exact (wEq 4 (by decide)).trans (by simpa [src] using hb)
  · intro z hz
    have hdist : (t : ℤ) < |z - started.workTapePos 0| := by
      rw [abs_of_pos (by change 0 < z - c.workTapePos 0; omega)]
      exact lt_sub_iff_add_lt.mpr (by simpa [started, add_comm] using hz)
    exact (replayTapeFlag.workTapes_runFrom_eq_of_outside_window started t 0 z hdist).trans
      (hblank z (by omega))

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
