/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Zones
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-! # Directions taken by a source work head -/

@[expose] public section

namespace Turing.MultiTapeTM.HennieStearns

variable {k : ℕ} {Symbol State : Type}

/-- The chronological nonstationary moves of work head `i` in the first `n` source steps.
The transition into a halting state contributes its movement; subsequent steps leave the history fixed. -/
noncomputable def moveHistory (tm : MultiTapeTM k Symbol State) (x : List Symbol) : ℕ → Fin k → List Side
  | 0, _ => []
  | n + 1, i =>
    let c := tm.runFrom (tm.initCfg x) n
    let prev := moveHistory tm x n i
    match c.state with
    | none => prev
    | some q =>
      let m := ((tm.tr q c.inputSymbol c.workTapeSymbols).workTapes i).2
      if m ≠ 0 then prev ++ [Side.ofSign m] else prev

theorem moveHistory_prefix_succ (tm : MultiTapeTM k Symbol State) (x : List Symbol)
    (n : ℕ) (i : Fin k) : moveHistory tm x n i <+: moveHistory tm x (n + 1) i := by
  rw [moveHistory]
  dsimp only
  split
  · exact List.prefix_refl _
  · split <;> first | exact List.prefix_append _ _ | exact List.prefix_refl _

theorem length_moveHistory_le (tm : MultiTapeTM k Symbol State) (x : List Symbol)
    (n : ℕ) (i : Fin k) : (moveHistory tm x n i).length ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [moveHistory]
    dsimp only
    split
    · omega
    · split
      · simp only [List.length_append, List.length_singleton]; omega
      · omega

end Turing.MultiTapeTM.HennieStearns
