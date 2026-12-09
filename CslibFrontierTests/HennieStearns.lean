/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Correct
import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Cost
import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Simulate
import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Track
import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Zones
import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for the Hennie–Stearns simulation

Zoned tracks at their boundaries (the first move of a blank track, which creates a level; a
written symbol followed across a move and back), the cost of a short run of moves, finiteness of
the simulator's states and alphabet, and time and space at the same observation of a halting
machine, a zero-work-tape printer and a perpetually oscillating head. A prepared tape reader
starts away from the origin and appends the symbols read from two nonblank cells to its output.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.HennieStearns

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.HennieStearns

/-! ### Zoned tracks -/

/-- Two moves to the right reach levels `0` and `1`, and a move back to the left level `0`. -/
example : (blankTrack (Symbol := Bool)).cost 0 [.R, .R, .L] = 4 := by decide

/-- The first move of a blank track, with no level created yet, is at level `0`, which the move
creates. -/
example : (blankTrack (Symbol := Bool)).trig 0 .R = 0 := by decide

/-- A symbol written under the head is the nearest symbol on the left after a move to the
right, and the blank on the right comes under the head. -/
example :
    (((blankTrack (Symbol := Bool)).withCenter (some true)).move 0 .R).decode 1 .L 0 = some true ∧
      (((blankTrack (Symbol := Bool)).withCenter (some true)).move 0 .R).center = none := by
  decide

/-- Moving right and back left brings the written symbol back under the head. -/
example :
    ((((blankTrack (Symbol := Bool)).withCenter (some true)).move 0 .R).move 1 .L).center =
      some true := by
  decide

/-- After one move to the right, a second move to the right reaches level `1`, while a move back
to the left is at level `0`. -/
example : ((blankTrack (Symbol := Bool)).move 0 .R).trig 1 .R = 1 ∧
    ((blankTrack (Symbol := Bool)).move 0 .R).trig 1 .L = 0 := by
  decide

/-! ### The machine -/

/-- The simulator of a machine with finitely many states over a finite alphabet has finitely many
states and a finite alphabet. -/
example : Finite (HState 3 (Fin 5)) ∧ Finite (HSym 3 Bool) := ⟨inferInstance, inferInstance⟩

/-- A machine with one work tape that writes `true`, moves right, moves left back to cell `0`, and
emits the symbol it reads there before halting (3 steps). -/
private noncomputable def roundTripMover : MultiTapeTM 1 Bool (Fin 3) :=
  ofTr 0 fun q _ w =>
    match q with
    | 0 => ⟨0, fun _ => (some (some true), 1), none, some 1⟩
    | 1 => ⟨0, fun _ => (none, -1), none, some 2⟩
    | 2 => ⟨0, fun _ => (none, 0), w 0, none⟩

private lemma roundTripMover_run (x : List Bool) :
    (roundTripMover.runFrom (roundTripMover.initCfg x) 3).Halted ∧
      (roundTripMover.runFrom (roundTripMover.initCfg x) 3).output = [true] := by
  have h1 : roundTripMover.runFrom (roundTripMover.initCfg x) 1 =
      ⟨some 1, 1, fun _ => Function.update (fun _ => none) 0 (some true), fun _ => 1, []⟩ := by
    rw [runFrom_one, step_of_state (q := 0) rfl]
    refine Cfg.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) ?_ <;>
      simp [roundTripMover, Action.apply, Cfg.init, MultiTapeNTM.initCfg]
  have h2 : roundTripMover.runFrom (roundTripMover.initCfg x) 2 =
      ⟨some 2, 1, fun _ => Function.update (fun _ => none) 0 (some true), fun _ => 0, []⟩ := by
    rw [runFrom_succ _ 1, h1, step_of_state (q := 1) rfl]
    refine Cfg.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) ?_ <;>
      simp [roundTripMover, Action.apply]
  rw [runFrom_succ _ 2, h2, step_of_state (q := 2) rfl]
  simp [roundTripMover, Action.apply, Cfg.Halted, Cfg.workTapeSymbols]

/-- The simulation theorem applies to `roundTripMover`, which writes to its work tape, moves right
and back left, and emits what it reads: its two-tape simulator halts within
`(80 · 1 + 2) · 4 · (log₂ 4 + 1) = 984` steps with output `[Sum.inl true]`. -/
example (x : List Bool) :
    ∃ T ≤ 984,
      ((hennieStearns roundTripMover).runFrom
        ((hennieStearns roundTripMover).initCfg (x.map Sum.inl)) T).Halted ∧
      ((hennieStearns roundTripMover).runFrom
        ((hennieStearns roundTripMover).initCfg (x.map Sum.inl)) T).output =
        [Sum.inl true] := by
  have ⟨hh, ho⟩ := roundTripMover_run x
  obtain ⟨T, hT, hhalt, hout⟩ := hennieStearns_spec roundTripMover hh
  exact ⟨T, hT.trans (by decide), hhalt, by rw [hout, ho]; rfl⟩

/-- Read the cell under the head on each step, moving left once and then halting. -/
private noncomputable def reader : MultiTapeTM 1 Bool Bool :=
  ofTr true fun q _ w => ⟨0, fun _ => (none, if q then 0 else -1), w 0,
    if q then none else some true⟩

/-- Two neighbouring cells are nonblank, the head starts on the right one, and output already
contains one symbol. -/
private def prepared (b : Bool) : Cfg 1 Bool Bool [] where
  state := some false
  inputPos := 0
  workTapes := fun _ z => if z = -4 then some b else if z = -5 then some (!b) else none
  workTapePos := fun _ => -4
  output := [false]

/-- Starting at cell `−4` with output `[false]`, the reader emits the symbols at cells `−4`
and `−5` in order and halts by the two-step simulation bound. -/
example (b : Bool) :
    ∃ J T, T ≤ 492 ∧
      let physical := (hennieStearns reader).runFrom (recordedCfg (prepared b) J) T
      physical.Halted ∧ physical.output = [Sum.inl false, Sum.inl b, Sum.inl (!b)] := by
  have hfinite (i : Fin 1) : {z | (prepared b).workTapes i z ≠ none}.Finite := by
    refine ((Set.finite_singleton (-5 : ℤ)).insert (-4)).subset fun z hz => ?_
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    simp [prepared, h.1, h.2] at hz
  have h1 : reader.runFrom (prepared b) 1 =
      { prepared b with state := some true, workTapePos := fun _ => -5, output := [false, b] } := by
    rw [runFrom_one, step_of_state (q := false) rfl]
    simp [reader, prepared, Action.apply, Cfg.workTapeSymbols]
  obtain ⟨J, _, prefixes⟩ := hennieStearns_recorded_prefix reader (prepared b) hfinite
  obtain ⟨T, run⟩ := prefixes 2 (fun m hm => by
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · exact Option.some_ne_none _
    · rw [h1]
      exact Option.some_ne_none _)
  have h2 : (reader.runFrom (prepared b) 2).state = none ∧
      (reader.runFrom (prepared b) 2).output = [false, b, !b] := by
    rw [runFrom_succ _ 1, h1, step_of_state (q := true) rfl]
    simp [reader, Action.apply, prepared, Cfg.workTapeSymbols]
  refine ⟨J, T, run.time_le.trans (by decide), ?_, ?_⟩
  · simpa [Cfg.Halted, h2.1] using run.halt
  · simpa only [h2.2, List.map_cons, List.map_nil] using run.output

/-- A source with no work tapes prints one symbol per transition forever. -/
private noncomputable def printer : MultiTapeTM 0 Bool Unit :=
  ofTr () fun _ _ _ => ⟨0, Fin.elim0, some true, some ()⟩

private lemma printer_run (n : ℕ) :
    (printer.runFrom (printer.initCfg []) n).state = some () ∧
      (printer.runFrom (printer.initCfg []) n).output = List.replicate n true := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [runFrom_succ, step_of_state ih.1]
    simp only [printer, tr_ofTr]
    refine ⟨rfl, ?_⟩
    change (printer.runFrom (printer.initCfg []) n).output ++ [true] = _
    rw [ih.2, List.replicate_succ']

/-- The same physical time carries the growing output, time bound and constant visited space. -/
example (n : ℕ) :
    let u := hennieStearns printer
    ∃ t ≥ n, t ≤ 2 * (n + 1) * (Nat.log 2 (n + 1) + 1) ∧
      (u.runFrom (u.initCfg []) t).output = List.replicate n (Sum.inl true) ∧
      (MultiTapeNTM.RunPath.ofDeterministic u (u.initCfg []) t).space ≤ 10 := by
  obtain ⟨t, run⟩ := hennieStearns_prefix
    (x := []) printer (n := n) (fun i _ => by rw [(printer_run i).1]; decide)
  refine ⟨t, run.progress, by simpa using run.time_le, ?_, ?_⟩
  · have hout := run.output
    rw [(printer_run n).2, List.map_replicate] at hout
    exact hout
  · simpa [MultiTapeNTM.RunPath.space] using run.space_le

/-- A head crossing the origin forever visits just two cells. -/
private noncomputable def pendulum : MultiTapeTM 1 Bool Bool :=
  ofTr false fun q _ _ => ⟨0, fun _ => (none, if q then 1 else -1), none, some (!q)⟩

private lemma pendulum_position (n : ℕ) :
    let c := pendulum.runFrom (pendulum.initCfg []) n
    ∃ q : Bool, c.state = some q ∧ c.workTapePos 0 = if q then -1 else 0 := by
  induction n with
  | zero => exact ⟨false, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨q, hq, hp⟩ := ih
    dsimp only
    rw [runFrom_succ, step_of_state hq]
    simp only [pendulum, tr_ofTr]
    refine ⟨!q, rfl, ?_⟩
    change (pendulum.runFrom (pendulum.initCfg []) n).workTapePos 0 + _ = _
    rw [hp]
    cases q <;> decide

/-- On an arbitrarily long run crossing between cells 0 and −1, the simulator visits at most
650 work cells up to the very observation that certifies its amortized clock. -/
example (n : ℕ) :
    let u := hennieStearns pendulum
    ∃ t ≥ n, t ≤ 82 * (n + 1) * (Nat.log 2 (n + 1) + 1) ∧
      (∃ Z J, Rep (pendulum.runFrom (pendulum.initCfg []) n) Z J (u.runFrom (u.initCfg []) t)) ∧
      (MultiTapeNTM.RunPath.ofDeterministic u (u.initCfg []) t).space ≤ 650 := by
  have hs := pendulum.spaceUsedByTape_le_card (pendulum.initCfg []) (t := n) (i := 0)
    (S := {(-1 : ℤ), 0}) (fun m _ => by
      obtain ⟨q, _, hp⟩ := pendulum_position m
      rw [hp]
      cases q <;> decide)
  have hspace : (MultiTapeNTM.RunPath.ofDeterministic pendulum (pendulum.initCfg []) n).space ≤
      2 := by
    simpa [MultiTapeNTM.RunPath.space, Fin.sum_univ_one] using hs
  have live (m : ℕ) : (pendulum.runFrom (pendulum.initCfg []) m).state ≠ none := by
    obtain ⟨q, hq, _⟩ := pendulum_position m
    exact hq ▸ Option.some_ne_none _
  obtain ⟨t, run⟩ := hennieStearns_prefix (x := []) pendulum (n := n) (fun m _ => live m)
  exact ⟨t, run.progress, run.time_le, run.rep (live n), run.space_le.trans (by omega)⟩

end CslibFrontierTests.HennieStearns
