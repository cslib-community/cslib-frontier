/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.PartialSynchrony.ByzantineProtocol
public import CslibFrontier.Computability.Distributed.PartialSynchrony.ByzantineSafety
public import CslibFrontier.Computability.Distributed.PartialSynchrony.Model
public import CslibFrontier.Computability.Distributed.PartialSynchrony.OmissionSafety

/-!
# Partial synchrony and unconditional pre-GST quorum-locking safety

Barrel module re-exporting deterministic fault-tolerant consensus in the basic round model of
partial synchrony ([Dwork, Lynch and Stockmeyer, §3.1][DworkLynchStockmeyer1988]) and unconditional
pre-`GST` safety for both quorum-locking protocols, split across:

* `CslibFrontier.Computability.Distributed.PartialSynchrony.Model`: basic round model, `IsGST`,
  `SolvesByzantinePartialSync`, `SolvesOmissionPartialSync`, `ownInputProtocol`, quorum-counting
  primitives, `ViewLock`/`ProperReport`/`Proposal`, and `exists_first_some`.
* `CslibFrontier.Computability.Distributed.PartialSynchrony.ByzantineProtocol`: six-subround
  unauthenticated Byzantine quorum-locking protocol (`byzQuorumProtocol`, `3 * t < |P|`).
* `CslibFrontier.Computability.Distributed.PartialSynchrony.ByzantineSafety`: unconditional
  pre-`GST` irrevocability, agreement, and validity for `byzQuorumProtocol`.
* `CslibFrontier.Computability.Distributed.PartialSynchrony.OmissionSafety`: three-subround
  crash/omission quorum-locking protocol (`omissionQuorumProtocol`, `2 * t < |P|`) and its
  unconditional pre-`GST` safety proofs.

## References

* [C. Dwork, N. Lynch, L. Stockmeyer, *Consensus in the presence of partial
  synchrony*][DworkLynchStockmeyer1988]
-/
