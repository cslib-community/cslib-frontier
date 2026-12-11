/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.CopyBlock
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputHead
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RunsBetween
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.FinCases

/-!
# Writing tagged tape cells at a moving frontier

A source work word uses two stored bits per tape cell, the presence bit followed by its
value. The native writer reads the source once and writes each decoded cell at the current
destination head, including physical blanks. The first blank source tag stops the writer.
The correctness and timing specifications assume the canonical encoding. The writer does
not validate the pairs.
The previously written prefix is left in place, so repeated writes charge only the
new words.
-/

namespace Turing.MultiTapeTM

/-- Write one optional cell per pair of source bits. Tape zero is the source and tape one
is the destination. The input head and emitted output are unchanged. The writer expects
canonical pairs and does not check their validity. -/
@[expose] public def writeTaggedCells : MultiTapeTM 2 Bool (Option Bool) :=
  ofTr none fun phase _ work =>
    match phase with
    | none =>
      match work 0 with
      | none => ⟨0, fun _ => (none, 0), none, none⟩
      | some present => ⟨0, fun i => (none, if i = 0 then 1 else 0), none, some (some present)⟩
    | some present =>
      ⟨0, fun i => (if i = 1 then some (if present then work 0 else none) else none, 1),
        none, some none⟩

namespace WriteTaggedCells

variable {input : List Bool}

private theorem getElem?_tagCells (cells : List (Option Bool)) (i : ℕ) (hi : i < cells.length) :
    (tagCells cells)[2 * i]? = some cells[i].isSome ∧
      (tagCells cells)[2 * i + 1]? = some (cells[i].getD false) := by
  have h (j : ℕ) (hj : j < 2) := List.getElem?_flatMap_mul_add cells peekWord 2
    (fun _ _ => rfl) hi hj
  constructor
  · simpa [tagCells, peekWord, Nat.mul_comm] using h 0 (by decide)
  · simpa [tagCells, peekWord, Nat.mul_comm] using h 1 (by decide)

/-- Tape cells are read relative to the beginning of the source word. -/
private def wordAt (tape : ℤ → Option Bool) (start : ℤ) (word : List Bool) : Prop :=
  ∀ i : ℕ, tape (start + i) = word[i]?

private def progress (c : Cfg 2 Bool Unit input) (cells : List (Option Bool)) (n : ℕ) :
    Cfg 2 Bool (Option Bool) input :=
  ⟨some none, c.inputPos, Function.update c.workTapes 1
    (CopyBlock.writeBlock (c.workTapes 1) (c.workTapePos 1)
      (fun z => cells[z.toNat]?.getD none) n),
    ![c.workTapePos 0 + 2 * n, c.workTapePos 1 + n], c.output⟩

private theorem prefix_zero (c : Cfg 2 Bool Unit input) (cells : List (Option Bool)) :
    progress c cells 0 = c.withState (some writeTaggedCells.q₀) := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · simp [progress, Cfg.withState, Function.update_eq_self]
  · funext i
    fin_cases i <;> simp [progress, Cfg.withState]

private theorem pair (c : Cfg 2 Bool Unit input) (cells : List (Option Bool)) (i : ℕ)
    (hi : i < cells.length) (hsrc : wordAt (c.workTapes 0) (c.workTapePos 0) (tagCells cells)) :
    writeTaggedCells.runFrom (progress c cells i) 2 = progress c cells (i + 1) := by
  let mid : Cfg 2 Bool (Option Bool) input :=
    { progress c cells i with
      state := some (some cells[i].isSome)
      workTapePos := ![c.workTapePos 0 + 2 * i + 1, c.workTapePos 1 + i] }
  have hb₀ : (progress c cells i).workTapeSymbols 0 = some cells[i].isSome := by
    change c.workTapes 0 (c.workTapePos 0 + 2 * i) = _
    have h := hsrc (2 * i)
    rw [(getElem?_tagCells cells i hi).1] at h
    simpa [Nat.cast_mul] using h
  have hb₁ : mid.workTapeSymbols 0 = some (cells[i].getD false) := by
    change c.workTapes 0 (c.workTapePos 0 + 2 * i + 1) = _
    have h := hsrc (2 * i + 1)
    rw [(getElem?_tagCells cells i hi).2] at h
    simpa [Nat.cast_add, Nat.cast_mul, add_assoc] using h
  have hs : writeTaggedCells.step (progress c cells i) = mid := by
    rw [step_of_state (q := none) rfl]
    simp only [writeTaggedCells, tr_ofTr, hb₀]
    refine Cfg.ext rfl (by simp [Action.apply, mid, progress])
      (by simp [Action.apply, mid, progress]) (funext fun j => ?_)
      (by simp [Action.apply, mid, progress])
    fin_cases j <;> simp [Action.apply, mid, progress]
  change writeTaggedCells.runFrom (progress c cells i) (1 + 1) = _
  rw [runFrom_succ, runFrom_one, hs, step_of_state (by rfl)]
  simp only [writeTaggedCells, tr_ofTr, hb₁]
  have hw : (if cells[i].isSome then some (cells[i].getD false) else none) = cells[i] := by
    cases cells[i] <;> rfl
  refine Cfg.ext rfl (by simp [Action.apply, mid, progress]) (funext fun j => ?_)
    (funext fun j => ?_) (by simp [Action.apply, mid, progress])
  · fin_cases j
    · simp [Action.apply, mid, progress]
    · simp only [Action.apply, mid, progress, hw]
      rw [← CopyBlock.writeBlock_succ, Int.toNat_natCast, List.getElem?_eq_getElem hi]
      rfl
  · fin_cases j <;> simp [Action.apply, mid, progress, Nat.cast_succ]
    all_goals omega

private theorem run_prefix (c : Cfg 2 Bool Unit input) (cells : List (Option Bool))
    (hsrc : wordAt (c.workTapes 0) (c.workTapePos 0) (tagCells cells)) (i : ℕ)
    (hi : i ≤ cells.length) :
    writeTaggedCells.runFrom (c.withState (some writeTaggedCells.q₀)) (2 * i) =
      progress c cells i := by
  induction i with
  | zero => exact (prefix_zero c cells).symm
  | succ i ih =>
    rw [Nat.mul_succ, runFrom_add, ih (Nat.le_of_succ_le hi)]
    exact pair c cells i hi hsrc

/-- A tagged word is written in exactly two transitions per cell plus a terminal step. The
source head passes the tagged word and the destination head passes the new cells. Only the
destination interval is written, independent of the length or contents of earlier rows. -/
public theorem run (c : Cfg 2 Bool Unit input) (cells : List (Option Bool))
    (hsrc : ∀ i : ℕ, c.workTapes 0 (c.workTapePos 0 + i) = (tagCells cells)[i]?) :
    writeTaggedCells.runFrom (c.withState (some writeTaggedCells.q₀)) (2 * cells.length + 1) =
      ({ c with
        workTapes := Function.update c.workTapes 1 (CopyBlock.writeBlock
          (c.workTapes 1) (c.workTapePos 1) (fun z => cells[z.toNat]?.getD none) cells.length)
        workTapePos := ![c.workTapePos 0 + 2 * cells.length, c.workTapePos 1 + cells.length]
      }).withState none := by
  have hstop : (progress c cells cells.length).workTapeSymbols 0 = none := by
    have h := hsrc (2 * cells.length)
    rw [← length_tagCells] at h
    simpa [length_tagCells, progress, Cfg.workTapeSymbols, Nat.cast_mul] using h
  rw [runFrom_succ, run_prefix c cells hsrc cells.length le_rfl, step_of_state (q := none) rfl]
  simp only [writeTaggedCells, tr_ofTr, hstop]
  simp [Action.apply, progress, Cfg.withState]

/-- The canonical tagged word first halts after the final blank-tag check. -/
public theorem haltsAt (c : Cfg 2 Bool Unit input) (cells : List (Option Bool))
    (hsrc : ∀ i : ℕ, c.workTapes 0 (c.workTapePos 0 + i) = (tagCells cells)[i]?) :
    writeTaggedCells.HaltsAt (c.withState (some writeTaggedCells.q₀))
      (2 * cells.length + 1) := by
  constructor
  · rw [run c cells hsrc]
    rfl
  · intro j hj hhalt
    have hlast : (writeTaggedCells.runFrom (c.withState (some writeTaggedCells.q₀))
        (2 * cells.length)).Halted := by
      rwa [runFrom_eq_of_halt _ _ (Nat.lt_succ_iff.mp hj) hhalt]
    rw [run_prefix c cells hsrc cells.length le_rfl] at hlast
    simp [Cfg.Halted, progress] at hlast

/-- Use the tagged writer on two selected tapes. The source head passes the tagged word,
the destination head passes the written interval, and the other tapes and heads are untouched. -/
public theorem runsBetween_extendTapes {K : ℕ} (e : Fin 2 ↪ Fin K)
    (c : Cfg K Bool Unit input) (cells : List (Option Bool))
    (hsrc : ∀ i : ℕ, c.workTapes (e 0) (c.workTapePos (e 0) + i) = (tagCells cells)[i]?) :
    RunsBetween (writeTaggedCells.extendTapes e) c
      { c with
        workTapes := Function.update c.workTapes (e 1) (CopyBlock.writeBlock
          (c.workTapes (e 1)) (c.workTapePos (e 1)) (fun z => cells[z.toNat]?.getD none)
          cells.length)
        workTapePos := Function.update (Function.update c.workTapePos (e 0)
          (c.workTapePos (e 0) + 2 * cells.length)) (e 1) (c.workTapePos (e 1) + cells.length) }
      (2 * cells.length + 1) (4 * cells.length + 4 + (K - 2)) := by
  let view := viewCfg e c
  let f := { view with
    workTapes := Function.update view.workTapes 1 (CopyBlock.writeBlock
      (view.workTapes 1) (view.workTapePos 1) (fun z => cells[z.toNat]?.getD none) cells.length)
    workTapePos := ![view.workTapePos 0 + 2 * cells.length, view.workTapePos 1 + cells.length] }
  have h := (RunsBetween.of_runFrom (show _ = f.withState none from run view cells hsrc))
    |>.extendTapes e
  refine ⟨h.1.trans (congrArg (fun q : Cfg K Bool Unit input => q.withState none) ?_), ?_⟩
  · refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) rfl
    · by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        rw [embed_workTapes_embed]
        fin_cases i <;> simp [f, view, viewCfg, e.injective.eq_iff]
      · simp [embed, partialInv_eq_none e hj, Function.update_of_ne (fun he => hj ⟨1, he.symm⟩)]
    · by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        rw [embed_workTapePos_embed]
        fin_cases i <;> simp [f, view, viewCfg, e.injective.eq_iff]
      · simp [embed, partialInv_eq_none e hj, Function.update_of_ne (fun he => hj ⟨0, he.symm⟩),
          Function.update_of_ne (fun he => hj ⟨1, he.symm⟩)]
  · exact h.2.trans (by omega)

end WriteTaggedCells

end Turing.MultiTapeTM
