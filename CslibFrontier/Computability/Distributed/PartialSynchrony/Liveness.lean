/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.PartialSynchrony.Basic
public import CslibFrontier.Computability.Distributed.PartialSynchrony.Impossibility
public import CslibFrontier.Computability.Distributed.PartialSynchrony.Termination
import Mathlib.Data.Fintype.EquivFin

/-!
# Post-GST deterministic liveness and tight resiliency bounds under partial synchrony

Barrel module combining post-`GST` bounded termination
(`CslibFrontier.Computability.Distributed.PartialSynchrony.Termination`) and tight resiliency lower
bounds (`CslibFrontier.Computability.Distributed.PartialSynchrony.Impossibility`) to establish the
exact solvability characterizations of deterministic consensus under partial synchrony
([Dwork, Lynch and Stockmeyer, Table I, p. 291][DworkLynchStockmeyer1988]).

## Main results

* `Cslib.Distributed.PartialSynchrony.exists_solvesByzantinePartialSync_iff`,
  `Cslib.Distributed.PartialSynchrony.exists_solvesOmissionPartialSync_iff`: sharp characterizations
  `Fintype.card P ≤ 1 ∨ 3 * t < Fintype.card P` and `Fintype.card P ≤ 1 ∨ 2 * t < Fintype.card P`.

## References

* [C. Dwork, N. Lynch, L. Stockmeyer, *Consensus in the presence of partial
  synchrony*][DworkLynchStockmeyer1988]
* [M. Pease, R. Shostak, L. Lamport, *Reaching agreement in the presence of
  faults*][PeaseShostakLamport1980]
* [M. J. Fischer, N. A. Lynch, M. Merritt, *Easy impossibility proofs for distributed consensus
  problems*][FischerLynchMerritt1985]
-/

public section

namespace Cslib.Distributed.PartialSynchrony

/-! ### Sharp resiliency characterizations -/

/-- **Sharp characterization of unauthenticated Byzantine consensus under partial synchrony
(`exists_solvesByzantinePartialSync_iff`,
[Dwork, Lynch and Stockmeyer, Table I, p. 291][DworkLynchStockmeyer1988]):** over any nontrivial
value domain `[Nontrivial V]`, deterministic consensus tolerating `t` unauthenticated Byzantine
faults under partial synchrony is solvable if and only if
`Fintype.card P ≤ 1 ∨ 3 * t < Fintype.card P`. -/
theorem exists_solvesByzantinePartialSync_iff.{u, v} (P : Type u) (V : Type v)
    [Fintype P] [DecidableEq P] [Nontrivial V] (t : ℕ) :
    (∃ (S M : Type v) (π : PartialSyncProtocol P V S M), π.SolvesByzantinePartialSync t) ↔
      Fintype.card P ≤ 1 ∨ 3 * t < Fintype.card P := by
  classical
  refine ⟨fun ⟨_, _, π, hsol⟩ => or_iff_not_imp_left.2 fun h1 =>
    not_le.1 fun h3 => not_solvesByzantinePartialSync π (by omega) h3 hsol, ?_⟩
  rintro (h1 | h3t)
  · have : Subsingleton P := Fintype.card_le_one_iff_subsingleton.1 h1
    exact ⟨V, PUnit.{v + 1}, ownInputProtocol P V, solvesByzantinePartialSync_ownInput t⟩
  · let e := Fintype.equivFin P
    exact ⟨ByzViewState V, ByzViewMsg V,
      byzQuorumProtocol P V (List.ofFn e.symm)
        (rotatingCoordinator (List.ofFn e.symm) (e.symm ⟨0, by omega⟩)) t,
      solvesByzantinePartialSync_byzQuorumProtocol
        (fun p => List.mem_ofFn.2 ⟨e p, e.symm_apply_apply p⟩) _ h3t⟩

/-- **Sharp characterization of crash/omission consensus under partial synchrony
(`exists_solvesOmissionPartialSync_iff`,
[Dwork, Lynch and Stockmeyer, Table I, p. 291][DworkLynchStockmeyer1988]):** over any nontrivial
value domain `[Nontrivial V]`, deterministic consensus tolerating `t` crash/omission faults under
partial synchrony is solvable if and only if `Fintype.card P ≤ 1 ∨ 2 * t < Fintype.card P`. -/
theorem exists_solvesOmissionPartialSync_iff.{u, v} (P : Type u) (V : Type v)
    [Fintype P] [Nontrivial V] (t : ℕ) :
    (∃ (S M : Type v) (π : PartialSyncProtocol P V S M), π.SolvesOmissionPartialSync t) ↔
      Fintype.card P ≤ 1 ∨ 2 * t < Fintype.card P := by
  classical
  refine ⟨fun ⟨_, _, π, hsol⟩ => or_iff_not_imp_left.2 fun h1 =>
    not_le.1 fun h2 => not_solvesOmissionPartialSync π (by omega) h2 hsol, ?_⟩
  rintro (h1 | h2t)
  · have : Subsingleton P := Fintype.card_le_one_iff_subsingleton.1 h1
    exact ⟨V, PUnit.{v + 1}, ownInputProtocol P V,
      (solvesByzantinePartialSync_ownInput t).toOmission⟩
  · let e := Fintype.equivFin P
    exact ⟨OmissionViewState V, OmissionViewMsg V,
      omissionQuorumProtocol P V (List.ofFn e.symm)
        (rotatingCoordinator (List.ofFn e.symm) (e.symm ⟨0, by omega⟩)) t,
      solvesOmissionPartialSync_omissionQuorumProtocol
        (fun p => List.mem_ofFn.2 ⟨e p, e.symm_apply_apply p⟩) _ h2t⟩

end Cslib.Distributed.PartialSynchrony
