/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.AsyncByzantine.Bracha.Correctness
public import CslibFrontier.Computability.Distributed.AsyncByzantine.Bracha.Protocol

/-!
# Bracha's asynchronous Byzantine reliable broadcast (`n > 3t`)

Barrel module re-exporting the streamlined three-phase presentation of Bracha's asynchronous
reliable broadcast protocol (`brachaProtocol`, [Bracha1987]), split across:

* `CslibFrontier.Computability.Distributed.AsyncByzantine.Bracha.Protocol`: threshold arithmetic,
  protocol definitions, local transition specifications, and the exact `O(n²)` communication bound
  `brachaSentInTrace_le`.
* `CslibFrontier.Computability.Distributed.AsyncByzantine.Bracha.Correctness`: global inductive
  invariant, `solvesReliableBroadcast_bracha` (`3 * t < n`), and the sharp threshold
  `exists_solvesReliableBroadcast_iff`.

## References

* [G. Bracha, *Asynchronous Byzantine agreement protocols*][Bracha1987]
* [G. Bracha, S. Toueg, *Asynchronous consensus and broadcast protocols*][BrachaToueg1985]
-/
