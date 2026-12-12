/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.CRDT.Basic
public import CslibFrontier.Computability.Distributed.CRDT.Counters
public import CslibFrontier.Computability.Distributed.CRDT.Sets

/-!
# Replicated Counters and Sets (`GCounter`, `PNCounter`, `TwoPhaseSet`, `ORSet`) & Impossibility

Umbrella module re-exporting concrete state-based (`CvRDT`) and operation-based (`CmRDT`) data
types together with their functional specifications and untagged set impossibility steps toward
#7502 (after Shapiro, Preguiça, Baquero, and Zawirski [ShapiroPreguicaBaqueroZawirski2011],
§§4.1–4.2, pp. 11–12, and [ShapiroPreguicaBaqueroZawirski2011R], §§3.1, 3.3, Specifications 6, 7,
11, 12, 15, pp. 14–16, 21–27):

* `CslibFrontier.Computability.Distributed.CRDT.Counters`: `GCounter` and `PNCounter`.
* `CslibFrontier.Computability.Distributed.CRDT.Sets`: `gsetCvRDT`/`gsetCmRDT`, `TwoPhaseSet`,
  state-based `ORSetCv`, op-based `orsetCmRDT` with `ORSetCausalHistory`, and untagged set
  impossibility.

## Main definitions

* `Cslib.Distributed.CRDT.GCounter`, `Cslib.Distributed.CRDT.PNCounter`,
  `Cslib.Distributed.CRDT.PNCounterOp`.
* `Cslib.Distributed.CRDT.gsetCvRDT`, `Cslib.Distributed.CRDT.gsetCmRDT`,
  `Cslib.Distributed.CRDT.SetOp`, `Cslib.Distributed.CRDT.TwoPhaseSet`.
* `Cslib.Distributed.CRDT.TaggedElem`, `Cslib.Distributed.CRDT.ORSetOp`,
  `Cslib.Distributed.CRDT.ORSetCv`, `Cslib.Distributed.CRDT.ORSetEff`,
  `Cslib.Distributed.CRDT.orsetEffect`, `Cslib.Distributed.CRDT.orsetElements`,
  `Cslib.Distributed.CRDT.orsetCmRDT`, `Cslib.Distributed.CRDT.orsetSurvivingTags`,
  `Cslib.Distributed.CRDT.ORSetCausalHistory`.

## Main results

* `Cslib.Distributed.CRDT.GCounter.cmrdt_effectsCommute`,
  `Cslib.Distributed.CRDT.GCounter.mono_value`,
  `Cslib.Distributed.CRDT.GCounter.value_sup_of_local_counts`.
* `Cslib.Distributed.CRDT.PNCounter.cmrdt_effectsCommute`,
  `Cslib.Distributed.CRDT.PNCounter.value_sup_of_local_counts`.
* `Cslib.Distributed.CRDT.TwoPhaseSet.not_mem_elements_of_le_of_removed`,
  `Cslib.Distributed.CRDT.TwoPhaseSet.remove_wins_concurrent`.
* `Cslib.Distributed.CRDT.ORSetCv.mem_sup_removeObserved_add`,
  `Cslib.Distributed.CRDT.ORSetCv.mem_add_after_removeObserved`.
* `Cslib.Distributed.CRDT.ORSetCausalHistory.concurrentCommute`,
  `Cslib.Distributed.CRDT.ORSetCausalHistory.foldl_eq_survivingTags`,
  `Cslib.Distributed.CRDT.ORSetCausalHistory.mem_elements_iff_causal_add_wins`.
* `Cslib.Distributed.CRDT.not_exists_untagged_finset_merge`,
  `Cslib.Distributed.CRDT.untagged_insert_erase_ne_erase_insert`.

## References

* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *Conflict-free Replicated Data
  Types*][ShapiroPreguicaBaqueroZawirski2011]
* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *A comprehensive study of Convergent and
  Commutative Replicated Data Types*][ShapiroPreguicaBaqueroZawirski2011R]
-/
