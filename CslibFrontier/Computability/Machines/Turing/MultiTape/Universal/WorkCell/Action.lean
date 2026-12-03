/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkCell
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView

/-!
# Native write-and-move actions on fixed-width work cells

A transition controller selects a write flag and a direction from one `TapeAct` in
`Act.workTapes`. For a write it places the unary symbol word on scratch tape `1` at zero.
The empty word erases the cell. The write flag distinguishes that case from preserving the cell,
which skips the transfer and permits any scratch contents. The entry mode records the direction
and starting phase. The width and replacement word are stored on the work tapes.

## Main definitions

* `Turing.MultiTapeTM.Universal.WorkCell.applyAction`: the same native transition table with one
  of six entry modes.

## Main results

* `Turing.MultiTapeTM.Universal.WorkCell.applyAction_run`: the exact halting run for a selected
  work-tape action, including the visited intervals and all unchanged tapes and heads.
-/

public section

namespace Turing.MultiTapeTM.Universal.WorkCell

variable {input : List Bool}

private abbrev swapData : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private theorem partialInv_swapData (i : Fin 3) :
    partialInv swapData.toEmbedding i = some (swapData i) :=
  (partialInv_isPartialInv _ _ _).mpr (Equiv.swap_apply_self _ _ _)

private theorem writeFirst_run (c : Cfg 3 Bool Unit input) {w : ℕ} (hw : 0 < w)
    (T : ℤ → Option ℕ) (p : ℤ) (v : Option ℕ)
    (hwidth : WidthAt (c.workTapes 2) (c.workTapePos 2) w)
    (hsrc : c.workTapes 1 = tapeOfList (eSym v)) (hs : c.workTapePos 1 = 0)
    (hdst : c.workTapes 0 = tape w T) (hp : c.workTapePos 0 = w * p) :
    BlockRun (transfer.extendTapes swapData.toEmbedding) c
      { c with workTapes := Function.update c.workTapes 0 (tape w (Function.update T p v)) }
      (2 * w + 3) (transferCells c w) := by
  let view := viewCfg swapData.toEmbedding c
  have h : BlockRun transfer view
      { view with workTapes := Function.update view.workTapes 1 (tape w (Function.update T p v)) }
      (2 * w + 3) (transferCells view w) := write_run view hw T p v hwidth hsrc hs hdst hp
  have hrun (n : ℕ) : (transfer.extendTapes swapData.toEmbedding).runFrom
      (c.withState (some (transfer.extendTapes swapData.toEmbedding).q₀)) n =
      embed swapData.toEmbedding (transfer.runFrom (view.withState (some transfer.q₀)) n)
        c.workTapes c.workTapePos := runFrom_extendTapes ..
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [hrun, h.reaches]
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl
    · have hi : swapData i = 1 ↔ i = 0 := swapData.injective.eq_iff (a := i) (b := 0)
      simp [embed, partialInv_swapData, view, viewCfg, Cfg.withState, Function.update_apply,
        hi, Equiv.swap_apply_self]
    · simp [embed, partialInv_swapData, view, viewCfg, Equiv.swap_apply_self]
  · rw [hrun]
    exact h.haltsAt.1
  · intro n hn hhalt
    apply h.haltsAt.2 n hn
    simpa only [Cfg.Halted, hrun, embed_state] using hhalt
  · intro i
    apply visitedByTapeHead_subset _ _
    intro n hn
    rw [hrun]
    have hmem := h.workTapePos_mem n (swapData i)
    have hi : swapData i = 2 ↔ i = 2 := swapData.injective.eq_iff (a := i) (b := 2)
    have hcells : transferCells view w (swapData i) = transferCells c w i := by
      simp [transferCells, view, viewCfg, Equiv.swap_apply_self, hi]
    simpa only [embed, partialInv_swapData, hcells] using hmem

private abbrev Phase := (Unit ⊕ Bool) ⊕ (Bool ⊕ Bool)

private noncomputable def phase (write : Bool) (d : SignType) : MultiTapeTM 3 Bool Phase :=
  let a := transfer.extendTapes swapData.toEmbedding
  let b := shift d
  a.combine b (handOver b.q₀) (Option.map Sum.inr) (if write then .inl a.q₀ else .inr b.q₀)

/-- The write phase (if selected) followed by a signed move. Changing the entry flag or
movement selects another initial state of the same transition table. -/
noncomputable def applyAction (write : Bool) (d : SignType) :
    MultiTapeTM 3 Bool (SignType × ((Unit ⊕ Bool) ⊕ (Bool ⊕ Bool))) :=
  ofTr (d, (phase write d).q₀) fun (direction, q) inp work =>
    let a := (phase true direction).tr q inp work
    { a with state := a.state.map (direction, ·) }

/-- All entry modes use the same transition table, including after control passes to a move. -/
theorem applyAction_tr_eq (write write' : Bool) (d d' : SignType) :
    (applyAction write d).tr = (applyAction write' d').tr := by
  funext q inp work
  simp only [applyAction, tr_ofTr]

private theorem runFrom_applyAction (write : Bool) (d : SignType)
    (c : Cfg 3 Bool Phase input) (n : ℕ) :
    (applyAction write d).runFrom (c.mapState (Option.map (d, ·))) n =
      ((phase write d).runFrom c n).mapState (Option.map (d, ·)) := by
  have hf : (applyAction write d).Follows (phase write d) (d, ·)
      (.mapState (Option.map (d, ·))) := by
    intro q heads a ha
    rw [← tr_iff.mp ha]
    apply tr_iff.mpr
    simp only [applyAction, tr_ofTr, phase, combine]
    rfl
  exact runFrom_map (hf.stepHom (Cfg.mapState (Option.map (d, ·)))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)) c n

private theorem BlockRun.liftState {S S' : Type} {a : MultiTapeTM 3 Bool S}
    {b : MultiTapeTM 3 Bool S'} {c f : Cfg 3 Bool Unit input} {time : ℕ}
    {cells : Fin 3 → Finset ℤ} (h : BlockRun a c f time cells) (map : S → S')
    (hrun : ∀ n, b.runFrom (c.withState (some b.q₀)) n =
      (a.runFrom (c.withState (some a.q₀)) n).mapState (Option.map map)) :
    BlockRun b c f time cells := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [hrun, h.reaches]
    rfl
  · rw [hrun, h.reaches]
    rfl
  · intro n hn
    rw [hrun]
    exact fun halted => h.haltsAt.2 n hn (Option.map_eq_none_iff.mp halted)
  · intro i
    apply visitedByTapeHead_subset _ _
    intro n _
    rw [hrun]
    exact h.workTapePos_mem n i

/-- The move always scans the width template. A write additionally scans the two data blocks,
including their right boundaries. The transfer and shift intervals meet at the original head
position on each tape. -/
@[expose] def actionCells (c : Cfg 3 Bool Unit input) (w : ℕ) (write : Bool) (d : SignType) :
    Fin 3 → Finset ℤ :=
  if write then fun i => transferCells c w i ∪ shiftCells c w d i else shiftCells c w d

/-- Apply the selected `TapeAct` to the cell at the current signed logical address, then move to
its new address. A write reads its symbol from scratch, preserving the entire scratch tape and the
width template. A replacement word represents a readable symbol whenever its length is at most
`w`, as required by `read_run`. The exact time is at most `4 * w + 7`. -/
theorem applyAction_run (c : Cfg 3 Bool Unit input) {w : ℕ} (hw : 0 < w)
    (T : ℤ → Option ℕ) (p : ℤ) (a : TapeAct)
    (hwidth : WidthAt (c.workTapes 2) (c.workTapePos 2) w)
    (hlogical : c.workTapes 0 = tape w T) (hp : c.workTapePos 0 = w * p)
    (hscratch : ∀ v, a.1 = some v → c.workTapePos 1 = 0 ∧ c.workTapes 1 = tapeOfList (eSym v)) :
    BlockRun (applyAction a.1.isSome a.2) c
      { c with
        workTapes := Function.update c.workTapes 0
          (tape w (a.1.elim T (Function.update T p)))
        workTapePos := Function.update c.workTapePos 0 (w * (p + (a.2 : ℤ))) }
      ((if a.1.isSome then 2 * w + 3 else 0) + (2 * w + 4))
      (actionCells c w a.1.isSome a.2) := by
  refine BlockRun.liftState (a := phase a.1.isSome a.2) ?_ (a.2, ·) ?_
  · rcases a with ⟨write, d⟩
    cases write with
    | none =>
      have hmove : BlockRun (phase false d) c _ _ _ :=
        (move_run c p d hwidth hp).liftState Sum.inr fun n =>
          runFrom_combine_right (c.withState (some (shift d).q₀)) n
      simpa only [Option.isSome_none, Option.elim_none, Bool.false_eq_true, ite_false, zero_add,
        ← hlogical, Function.update_eq_self, actionCells] using hmove
    | some v =>
      obtain ⟨hs, hsrc⟩ := hscratch v rfl
      have hwrite := writeFirst_run c hw T p v hwidth hsrc hs hlogical hp
      let m := { c with
        workTapes := Function.update c.workTapes 0 (tape w (Function.update T p v)) }
      have hwidth' : WidthAt (m.workTapes 2) (m.workTapePos 2) w := by
        simpa only [m, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)] using hwidth
      have hmove := move_run m p d hwidth' hp
      exact hwrite.seq hmove
  · intro n
    exact runFrom_applyAction a.1.isSome a.2 (c.withState (some (phase a.1.isSome a.2).q₀)) n

end Turing.MultiTapeTM.Universal.WorkCell
