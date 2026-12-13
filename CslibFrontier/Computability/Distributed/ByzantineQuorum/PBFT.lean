/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ByzantineQuorum.PBFT.Liveness
public import CslibFrontier.Computability.Distributed.ByzantineQuorum.PBFT.Model
public import CslibFrontier.Computability.Distributed.ByzantineQuorum.PBFT.Safety

/-!
# Practical Byzantine Fault Tolerance: Normal-Case and View-Change Multi-Slot SMR Step

Barrel module re-exporting the **ideal-authentication, checkpoint-free intermediate step** toward
the Practical Byzantine Fault Tolerance (`PBFT`) state-machine replication protocol of
[Castro and Liskov][CastroLiskov1999] (§§4.2, 4.4, 4.5, pp. 3–7; extended journal version
[CastroLiskov2002]), split across:

* `CslibFrontier.Computability.Distributed.ByzantineQuorum.PBFT.Model`: quorum thresholds,
  certificates, messages, deterministic `NEW-VIEW` `Oset` selection, transition system, and
  `executeSlotLog`.
* `CslibFrontier.Computability.Distributed.ByzantineQuorum.PBFT.Safety`: within-view
  non-equivocation, cross-view commit preservation, and multi-slot SMR state agreement.
* `CslibFrontier.Computability.Distributed.ByzantineQuorum.PBFT.Liveness`: synchronized
  honest-primary 3-phase liveness and the `Fin 3` (`|P| = 3 * f`) split-brain counterexample.

## References

* [M. Castro, B. Liskov, *Practical Byzantine Fault Tolerance*][CastroLiskov1999]
* [M. Castro, B. Liskov, *Practical Byzantine Fault Tolerance and Proactive
  Recovery*][CastroLiskov2002]
-/
