/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of candidate modules)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower

/-! A zero-work-tape scanner separates the absolute input coordinate from the local head marker. -/

set_option linter.privateModule false

namespace CslibFrontierTests.UniversalInterpreterSpace

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

private def scanner : Desc :=
  ⟨0, 0, [(⟨0, some 0, []⟩, ⟨.pos, [], some 0, some 0⟩),
          (⟨0, none, []⟩, ⟨.pos, [], some 1, none⟩)]⟩

private theorem scanner_run (n j : ℕ) (hj : j ≤ n) :
    run scanner (List.replicate n 0) j = ⟨some 0, j + 1, []⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run_succ, ih (by omega), step_eq_stepWith]
    have hread : inputSymbol (List.replicate n 0) (j + 1) = some 0 := by
      simp [inputSymbol, show n - j = n - (j + 1) + 1 by omega, List.replicate_succ]
    rw [show (⟨some 0, j + 1, []⟩ : SCfg).inputPos = j + 1 from rfl, hread]
    rfl

/-- The original configuration stores arbitrarily many binary digits while the simulated
work space is zero; the new marker has the same constant encoding on every such prefix. -/
example (m : ℕ) :
    let n := 2 ^ m - 1
    let x := List.replicate n 0
    let c := run scanner x n
    simSpace scanner x n = 0 ∧ 2 * (m + 1) ≤ (eCfg c).length ∧
      (eCfg c.withInputMarker).length = (eCfg ⟨some 0, 1, []⟩).length := by
  dsimp only
  rw [scanner_run _ _ le_rfl]
  have h : 0 < 2 ^ m := by positivity
  rw [show 2 ^ m - 1 + 1 = 2 ^ m by omega]
  refine ⟨by simp [simSpace, scanner], ?_, ?_⟩
  · simp only [eCfg_apply, length_encProd, length_encNat_two_pow]
    omega
  · simp [SCfg.withInputMarker, Nat.min_eq_right h]

/-- The right-end blank stops a right move, and output from the halting transition is retained.
The canonical-clock theorem gives an actual finite-state interpreter for this four-symbol output. -/
example :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapeTM k Bool State) (t s : ℕ),
      machine.ComputesInTimeAndSpace
        (eIn (scanner, [0, 0, 0], 2 ^ (cfgSpaceBound (descLen scanner) 3 0 0 + 1)))
        (eOut ([0, 0, 0, 1], true)) t s := by
  obtain ⟨_, k, State, hfinite, machine, h⟩ := exists_inPlace_computes_at_spaceClock
  obtain ⟨t, ht⟩ := h scanner [0, 0, 0] [0, 0, 0, 1] 0 ⟨4, by decide⟩
  exact ⟨k, State, hfinite, machine, t, _, ht⟩

private def emptyTable : Desc := ⟨0, 0, []⟩

private def observeCursor (x : List ℕ) (p : Fin ((eCursorInput (emptyTable, x)).length + 2))
    (m : SignType) : Option (Option Bool ⊕ Unit) × ℕ × List Bool :=
  let machine := MultiTapeMachine.unaryCursor m
  let start := MultiTapeMachine.Config.emptyOracleEquiv.symm
    (wordsCfgAt (eCursorInput (emptyTable, x)) p (some machine.initial) Fin.elim0 [])
  let finish := (machine.step^[20] start).tapes
  (finish.state, finish.inputPos.val, finish.output)

/-- Empty input has two different blanks. The odd run recognizes the left blank, a right move
from it reaches the right blank, and both outward moves clamp. -/
example :
    observeCursor [] 4 0 = (none, 4, [true]) ∧ observeCursor [] 4 (-1) = (none, 4, []) ∧
    observeCursor [] 4 1 = (none, 5, []) ∧ observeCursor [] 5 0 = (none, 5, [false]) ∧
    observeCursor [] 5 1 = (none, 5, []) ∧ observeCursor [] 5 (-1) = (none, 4, []) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Consecutive zero-valued tokens do not introduce spurious left blanks. The symbol two is
crossed in both directions and a nonmoving probe retraces all four encoded true bits. -/
example :
    observeCursor [0, 0, 2] 6 0 = (none, 6, [false]) ∧
    observeCursor [0, 0, 2] 7 1 = (none, 12, []) ∧
    observeCursor [0, 0, 2] 12 0 = (none, 12, [false]) ∧
    observeCursor [0, 0, 2] 12 (-1) = (none, 7, []) := by decide

end CslibFrontierTests.UniversalInterpreterSpace
