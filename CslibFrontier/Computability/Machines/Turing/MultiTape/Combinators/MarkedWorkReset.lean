/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordMoves
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run.FirstStep
import Mathlib.Tactic.FinCases

/-!
# Resetting a marked work window

Traverse a marker tape to clear both halves of an interval on a separate work tape.
The marker and the physical input cursor are preserved. The exact run certificate
allows arbitrary cells, including blanks inside the interval.
-/

public section

namespace Turing.MultiTapeTM

/-- Work-window traversal. The marker tape is read twice from left to right. -/
inductive WorkWindowResetState where
  | sweep (right : Bool)
  | rewind (right : Bool)
  | restore
  deriving Fintype

private def workWindowDirection (right : Bool) : SignType :=
  if right then 1 else -1

/-- Clear both halves of a work-tape window and write `initial` at the centre.
The second tape supplies the radius as the length of a contiguous word. -/
def resetMarkedWorkWindow {Symbol : Type*} (initial : Symbol) :
    MultiTapeTM 2 Symbol WorkWindowResetState :=
  ofTr (.sweep true) fun control _ work =>
    match control with
    | .sweep right =>
      let dir := workWindowDirection right
      if (work 1).isSome then
        ⟨0, ![(some none, dir), (none, 1)], none, some (.sweep right)⟩
      else
        ⟨0, ![(some none, -dir), (none, -1)], none, some (.rewind right)⟩
    | .rewind right =>
      let dir := workWindowDirection right
      if (work 1).isSome then
        ⟨0, ![(none, -dir), (none, -1)], none, some (.rewind right)⟩
      else
        ⟨0, ![(none, dir), (none, 1)], none,
          some (if right then .sweep false else .restore)⟩
    | .restore => ⟨0, ![(some (some initial), 0), (none, 0)], none, none⟩

private def workWindowResetCfg {Symbol : Type*} {word : List Symbol}
    (state : Option WorkWindowResetState) (ip : Fin (word.length + 2))
    (data : ℤ → Option Symbol) (marker out : List Symbol) (right : Bool) (pos : ℤ) :
    Cfg 2 Symbol WorkWindowResetState word :=
  ⟨state, ip, ![data, tapeOfList marker], ![(workWindowDirection right : ℤ) * pos, pos], out⟩

private def clearWorkHalf {Symbol : Type*} (data : ℤ → Option Symbol) (right : Bool)
    (steps : ℕ) (cell : ℤ) : Option Symbol :=
  if ∃ j : ℕ, j < steps ∧ cell = (workWindowDirection right : ℤ) * (j : ℤ) then none
  else data cell

private theorem update_clearWorkHalf {Symbol : Type*} (data : ℤ → Option Symbol)
    (right : Bool) (steps : ℕ) :
    Function.update (clearWorkHalf data right steps)
      ((workWindowDirection right : ℤ) * (steps : ℤ)) none =
        clearWorkHalf data right (steps + 1) := by
  funext cell
  rw [Function.update_apply]
  unfold clearWorkHalf
  by_cases he : cell = (workWindowDirection right : ℤ) * (steps : ℤ)
  · rw [ite_eq_left he, ite_eq_left ⟨steps, Nat.lt_succ_self _, he⟩]
  · rw [ite_eq_right he]
    congr 1
    apply propext
    constructor
    · rintro ⟨j, hj, hcell⟩
      exact ⟨j, Nat.lt_succ_of_lt hj, hcell⟩
    · rintro ⟨j, hj, hcell⟩
      have hne : j ≠ steps := fun h => he (h ▸ hcell)
      exact ⟨j, by omega, hcell⟩

private theorem resetMarkedWorkWindow_sweep {Symbol : Type*} {word : List Symbol}
    (initial : Symbol) (ip : Fin (word.length + 2)) (data : ℤ → Option Symbol)
    (marker out : List Symbol) (right : Bool) (steps : ℕ) (hs : steps ≤ marker.length) :
    (resetMarkedWorkWindow initial).runFrom
      (workWindowResetCfg (some (.sweep right)) ip data marker out right 0) steps =
        workWindowResetCfg (some (.sweep right)) ip (clearWorkHalf data right steps)
          marker out right steps := by
  induction steps with
  | zero =>
    have hzero : clearWorkHalf data right 0 = data := by
      funext z
      simp [clearWorkHalf]
    rw [hzero]
    rfl
  | succ steps ih =>
    have hread : tapeOfList marker (steps : ℤ) = some (marker[steps]'(by omega)) := by
      rw [tapeOfList_ofNat]
      exact List.getElem?_eq_getElem (by omega)
    rw [runFrom_succ, ih (by omega), step_of_state rfl]
    simp only [resetMarkedWorkWindow, tr_ofTr, workWindowResetCfg, Cfg.workTapeSymbols,
      Matrix.cons_val_one, Matrix.cons_val_zero, hread, Option.isSome_some, ite_true]
    refine Cfg.ext rfl (by simp [Action.apply]) ?_ ?_ (by simp [Action.apply])
    · funext tape
      fin_cases tape
      · exact update_clearWorkHalf data right steps
      · rfl
    · funext tape
      fin_cases tape
      · change (workWindowDirection right : ℤ) * (steps : ℤ) + (workWindowDirection right : ℤ) =
          (workWindowDirection right : ℤ) * (↑(steps + 1) : ℤ)
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      · simp [Action.apply]

private theorem resetMarkedWorkWindow_rewind {Symbol : Type*} {word : List Symbol}
    (initial : Symbol) (ip : Fin (word.length + 2)) (data : ℤ → Option Symbol)
    (marker out : List Symbol) (right : Bool) (steps : ℕ) (hs : steps ≤ marker.length) :
    (resetMarkedWorkWindow initial).runFrom
      (workWindowResetCfg (some (.rewind right)) ip data marker out right (marker.length - 1))
      steps =
        workWindowResetCfg (some (.rewind right)) ip data marker out right
          ((marker.length : ℤ) - 1 - (steps : ℤ)) := by
  induction steps with
  | zero => simp [runFrom]
  | succ steps ih =>
    let j : ℕ := marker.length - 1 - steps
    have hj : (j : ℤ) = (marker.length : ℤ) - 1 - steps := by omega
    have hread : tapeOfList marker ((marker.length : ℤ) - 1 - steps) =
        some (marker[j]'(by omega)) := by
      rw [← hj, tapeOfList_ofNat]
      exact List.getElem?_eq_getElem (by omega)
    rw [runFrom_succ, ih (by omega), step_of_state rfl]
    simp only [resetMarkedWorkWindow, tr_ofTr, workWindowResetCfg, Cfg.workTapeSymbols,
      Matrix.cons_val_one, Matrix.cons_val_zero, hread, Option.isSome_some, ite_true]
    refine Cfg.ext rfl (by simp [Action.apply]) ?_ ?_ (by simp [Action.apply])
    · funext tape
      fin_cases tape <;> rfl
    · funext tape
      fin_cases tape
      · cases right <;> simp [Action.apply, workWindowDirection] <;> omega
      · simp [Action.apply]; omega

private theorem resetMarkedWorkWindow_half {Symbol : Type*} {word : List Symbol}
    (initial : Symbol) (ip : Fin (word.length + 2)) (data : ℤ → Option Symbol)
    (marker out : List Symbol) (right : Bool) :
    (resetMarkedWorkWindow initial).runFrom
      (workWindowResetCfg (some (.sweep right)) ip data marker out right 0)
      (2 * marker.length + 2) =
        workWindowResetCfg (some (if right then .sweep false else .restore)) ip
          (clearWorkHalf data right (marker.length + 1)) marker out right 0 := by
  let n := marker.length
  have hEnd : tapeOfList marker (n : ℤ) = none :=
    (tapeOfList_eq_none_iff _ _).mpr (Or.inr (by omega))
  have hNeg : tapeOfList marker (-1 : ℤ) = none :=
    (tapeOfList_eq_none_iff _ _).mpr (Or.inl (by omega))
  rw [show 2 * marker.length + 2 = n + 1 + n + 1 by omega, runFrom_succ,
    runFrom_add, runFrom_succ,
    resetMarkedWorkWindow_sweep initial ip data marker out right n le_rfl]
  have hturn :
      (resetMarkedWorkWindow initial).step
        (workWindowResetCfg (some (.sweep right)) ip (clearWorkHalf data right n)
          marker out right (n : ℤ)) =
        workWindowResetCfg (some (.rewind right)) ip (clearWorkHalf data right (n + 1))
          marker out right ((n : ℤ) - 1) := by
    rw [step_of_state rfl]
    simp only [resetMarkedWorkWindow, tr_ofTr, workWindowResetCfg, Cfg.workTapeSymbols,
      Matrix.cons_val_one, Matrix.cons_val_zero, hEnd, Option.isSome_none]
    refine Cfg.ext rfl (by simp [Action.apply]) ?_ ?_ (by simp [Action.apply])
    · funext tape
      fin_cases tape
      · exact update_clearWorkHalf data right n
      · rfl
    · funext tape
      fin_cases tape
      · cases right <;> simp [Action.apply, workWindowDirection] <;> omega
      · simp [Action.apply]; omega
  rw [hturn, resetMarkedWorkWindow_rewind initial ip _ marker out right n le_rfl,
    show (marker.length : ℤ) - 1 - (n : ℤ) = -1 by omega, step_of_state rfl]
  simp only [resetMarkedWorkWindow, tr_ofTr, workWindowResetCfg, Cfg.workTapeSymbols,
    Matrix.cons_val_one, Matrix.cons_val_zero, hNeg, Option.isSome_none]
  refine Cfg.ext rfl (by simp [Action.apply]) ?_ ?_ (by simp [Action.apply])
  · funext tape
    fin_cases tape <;> rfl
  · funext tape
    fin_cases tape
    · cases right <;> simp [Action.apply, workWindowDirection]
    · simp [Action.apply]

/-- A marker word of length `r` suffices to reset an arbitrary tape supported on
`[-r,r]`. The restored cell is at the origin and the marker is ready for another call. -/
theorem runFrom_resetMarkedWorkWindow {Symbol : Type*} {word : List Symbol}
    (initial : Symbol) (ip : Fin (word.length + 2)) (data : ℤ → Option Symbol)
    (marker out : List Symbol)
    (hData : ∀ z, (marker.length : ℤ) < |z| → data z = none) :
    (resetMarkedWorkWindow initial).runFrom
      ⟨some (resetMarkedWorkWindow initial).q₀, ip, ![data, tapeOfList marker], ![0, 0], out⟩
      (4 * marker.length + 5) =
        ⟨none, ip, ![tapeOfList [initial], tapeOfList marker], ![0, 0], out⟩ := by
  change (resetMarkedWorkWindow initial).runFrom
    (workWindowResetCfg (some (.sweep true)) ip data marker out true 0) (4 * marker.length + 5) =
      workWindowResetCfg none ip (tapeOfList [initial]) marker out true 0
  let n := marker.length
  have hclear :
      clearWorkHalf (clearWorkHalf data true (n + 1)) false (n + 1) = fun _ => none := by
    funext z
    by_cases hlo : |z| ≤ (n : ℤ)
    · have hRange := abs_le.mp hlo
      by_cases hneg : z ≤ 0
      · have hindex : ∃ j : ℕ, j < n + 1 ∧
            z = (workWindowDirection false : ℤ) * (j : ℤ) := by
          refine ⟨(-z).toNat, by omega, ?_⟩
          simp [workWindowDirection]
          omega
        exact ite_eq_left hindex
      · have hindex : ∃ j : ℕ, j < n + 1 ∧
            z = (workWindowDirection true : ℤ) * (j : ℤ) := by
          refine ⟨z.toNat, by omega, ?_⟩
          simp [workWindowDirection]
          omega
        change (if _ then none else clearWorkHalf data true (n + 1) z) = none
        rw [show clearWorkHalf data true (n + 1) z = none from ite_eq_left hindex]
        split <;> rfl
    · have hblank := hData z (lt_of_not_ge hlo)
      simp [clearWorkHalf, hblank]
  rw [show 4 * marker.length + 5 = (2 * n + 2) + (2 * n + 2) + 1 by omega,
    runFrom_succ, runFrom_add, resetMarkedWorkWindow_half]
  have hp (s : Option WorkWindowResetState) (tape : ℤ → Option Symbol) :
      workWindowResetCfg s ip tape marker out true 0 =
        workWindowResetCfg s ip tape marker out false 0 := by
    simp [workWindowResetCfg]
  rw [hp, ite_eq_left rfl, resetMarkedWorkWindow_half, ite_eq_right Bool.false_ne_true,
    hclear, step_of_state rfl]
  simp only [resetMarkedWorkWindow, tr_ofTr, workWindowResetCfg]
  refine Cfg.ext rfl (by simp [Action.apply]) ?_ ?_ (by simp [Action.apply])
  · funext tape z
    fin_cases tape
    · by_cases hz : z = 0
      · subst z
        simp [Action.apply, tapeOfList_zero]
      · simp [Action.apply, Function.update_of_ne hz, tapeOfList_cons_of_ne _ _ hz]
    · rfl
  · funext tape
    fin_cases tape <;> simp [Action.apply]

end Turing.MultiTapeTM
