/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.RingElection.ChangRoberts.Defs
public import CslibFrontier.Computability.Distributed.RingElection.ChangRoberts.Safety
public import CslibFrontier.Computability.Distributed.RingElection.ChangRoberts.Complexity

/-!
# All-Initiator Unidirectional FIFO Ring Election Steps

Umbrella module re-exporting intermediate steps for unidirectional asynchronous FIFO ring election
on `Fin n` (`n ≥ 1`) with injective identifiers `uid : Fin n → U` when all `n` nodes initiate
simultaneously and the election pass ends upon the maximum-identifier node receiving its own
identifier back (steps towards [Chang and Roberts][ChangRoberts1979], not the arbitrary-initiator
or announcement-pass endpoints of `[ChangRoberts1979]`):

* `CslibFrontier.Computability.Distributed.RingElection.ChangRoberts.Defs`: operational FIFO ring
  model (`CRConfig`, `crAllInit`, `crStep`, `crLTS`, `crExec`, `crAllInitMsgs`) and clockwise arc
  geometry (`arcLen`, `crHops`, `crAllInitTotalMsgs`, `sum_arcLen_eq`).
* `CslibFrontier.Computability.Distributed.RingElection.ChangRoberts.Safety`: safety
  (`crAllInit_isLeader_le`), quiescent characterization (`crAllInit_isLeader_iff_max`), complete-run
  message accounting (`crAllInit_execMsgs_eq_totalMsgs`), and termination (`crAllInit_terminates`).
* `CslibFrontier.Computability.Distributed.RingElection.ChangRoberts.Complexity`: tight worst-case
  `n (n + 1) / 2` bound (`crAllInit_messages_le`, `crAllInit_totalMsgs_rev_eq`), best-case
  `2 n - 1` (`crAllInit_totalMsgs_id_eq`), and exact `n H_n` average-case complexity
  (`crAllInit_avg_totalMsgs_eq`).

## Main definitions

* `Cslib.Distributed.RingElection.CRConfig`, `crAllInit`, `crStep`, `crLTS`, `crExec`: asynchronous
  FIFO configurations, simultaneous all-initiator start state, transitions, and LTS.
* `Cslib.Distributed.RingElection.arcLen`, `crAllInitMsgs`, `crAllInitTotalMsgs`, `crHops`:
  operational and combinatorial message/hop counts for simultaneous all-node initiation.

## Main results

* `Cslib.Distributed.RingElection.crAllInit_isLeader_le`,
  `Cslib.Distributed.RingElection.crAllInit_isLeader_iff_max`,
  `Cslib.Distributed.RingElection.crAllInit_terminates`: safety, quiescent characterization, and
  bounded termination from `crAllInit uid`.
* `Cslib.Distributed.RingElection.crAllInit_execMsgs_eq_totalMsgs`,
  `Cslib.Distributed.RingElection.crAllInit_messages_le`,
  `Cslib.Distributed.RingElection.crAllInit_totalMsgs_rev_eq`,
  `Cslib.Distributed.RingElection.crAllInit_totalMsgs_id_eq`: exact complete-run, worst-case, and
  best-case message bounds.
* `Cslib.Distributed.RingElection.crAllInit_avg_totalMsgs_eq`: `n H_n` permutation-average step for
  `crAllInitTotalMsgs`.

## References

* [E. Chang, R. Roberts, *An Improved Algorithm for Decentralized Extrema-Finding in Circular
  Configurations of Processes*][ChangRoberts1979]
-/
