/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.RingElection.Peterson.Confluence
public import CslibFrontier.Computability.Distributed.RingElection.Peterson.Phase
public import CslibFrontier.Computability.Distributed.RingElection.Peterson.Execution

/-!
# All-Active Basic Two-Hop Unidirectional FIFO Ring Election Steps

Umbrella module re-exporting intermediate steps for all-initially-active basic two-hop
unidirectional asynchronous FIFO ring election on `Fin n` (`n ≥ 1`) with injective identifiers
`uid : Fin n → U` from a linear order `U` (steps towards [Peterson][Peterson1982], not the
spontaneous-wakeup or `1.44 n log₂ n` Fibonacci-threshold endpoints of `[Peterson1982]`):

* `CslibFrontier.Computability.Distributed.RingElection.Peterson.Confluence`: local two-hop
  processor machine, asynchronous FIFO ring LTS, one-step FIFO confluence (`twoHopStep_comm`),
  and global confluence (`confluence_of_canonical_terminal`).
* `CslibFrontier.Computability.Distributed.RingElection.Peterson.Phase`: active sub-ring geometry
  (`backLen`, `prevActive`, `nextActive`), two-hop peak halving (`twoHopSurvivors_card_halving`),
  and logarithmic phase bound (`twoHopAllActive_phases_le_log`).
* `CslibFrontier.Computability.Distributed.RingElection.Peterson.Execution`: canonical wave and
  multi-phase simulation transferred across arbitrary asynchronous FIFO schedules
  (`twoHopAllActive_elects_leader`, `twoHopAllActive_execMsgs_eq`, `twoHopAllActive_messages_le`).

## Main definitions

* `Cslib.Distributed.RingElection.TwoHopMsg`, `TwoHopNode`, `TwoHopLocalOut`, `twoHopRecv`:
  untagged two-hop message payloads, processor states, and local transition handler.
* `Cslib.Distributed.RingElection.TwoHopConfig`, `twoHopAllActiveInit`, `twoHopStep`, `twoHopExec`,
  `twoHopLTS`, `twoHopAllActiveExecMsgs`: global FIFO configurations, all-active initial state,
  asynchronous transitions, LTS, and cumulative edge-message counter.
* `Cslib.Distributed.RingElection.backLen`, `prevActive`, `nextActive`, `twoHopSurvivors`,
  `TwoHopPhaseState`, `twoHopAllActivePhase`, `twoHopAllActivePhases`: active-subring combinatorics
  and all-active phase evolution.

## Main results

* `Cslib.Distributed.RingElection.twoHopSurvivors_card_halving`,
  `Cslib.Distributed.RingElection.twoHopAllActive_phase_halving`: per-phase halving steps
  `2 * active_{k + 1} ≤ active_k` whenever `2 ≤ active_k`.
* `Cslib.Distributed.RingElection.twoHopAllActive_phases_le_log`: phase-bound step
  `twoHopAllActivePhases uid ≤ Nat.log 2 n` and convergence to a single active processor.
* `Cslib.Distributed.RingElection.twoHopStep_comm`: one-step FIFO confluence step on `Fin n`.
* `Cslib.Distributed.RingElection.twoHopAllActive_elects_leader`: bounded-termination and
  unique-leader step from `twoHopAllActiveInit uid` across all asynchronous FIFO schedules.
* `Cslib.Distributed.RingElection.twoHopAllActive_execMsgs_eq`,
  `Cslib.Distributed.RingElection.twoHopAllActive_messages_le`: complete-run
  `2 * n * twoHopAllActivePhases uid + n` message-count step and `≤ 2 * n * Nat.log 2 n + n`
  bound step from `twoHopAllActiveInit uid`.

## References

* [G. L. Peterson, *An $O(n \log n)$ Unidirectional Algorithm for the Circular Extrema
  Problem*][Peterson1982]
-/
