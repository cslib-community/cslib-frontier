/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.NNF.Basic
public import CslibFrontier.Computability.Communication.MultiPartition
import CslibFrontier.Computability.Circuit.NNF.Rectangle

/-!
# Disjoint Balanced-Rectangle Partitions for Deterministic Decomposable NNFs

Every deterministic decomposable negation normal form (`d-DNNF`) `C : NNF ι N` over `|ι| ≥ 2`
variables admits a partition of its accepted set `C.toFun ⁻¹' {true}` into `C.size`
**pairwise-disjoint** balanced combinatorial rectangles
(`Cslib.Circuits.NNF.exists_disjoint_balanced_partition`), strengthening the balanced-rectangle
cover theorem `Cslib.Circuits.NNF.exists_isCover` for general DNNFs from a cover to an exact
disjoint partition under `Cslib.Circuits.NNF.IsDeterministic`
[Bova, Capelli, Mengel and Slivovsky][BovaCapelliMengelSlivovsky2016], [Darwiche][Darwiche2001].

The theorem specializes `Cslib.Circuits.DecomposableDAG.exists_disjoint_isCover_card` along the
embedding `Cslib.Circuits.NNF.IsDecomposable.toDecomposableDAG` using
`Cslib.Circuits.NNF.IsDecomposable.isDeterministic_toDecomposableDAG`: the heavy-child descent
follows the heavier child at each large `∧`-gate and the uniquely satisfied child at each large
`∨`-gate, stopping either at a balanced node or at a large `∨`-gate whose satisfied child has scope
strictly below `|ι| / 3`, so determinism makes the stopping node unique for every accepted input.

## Main results

* `Cslib.Circuits.NNF.exists_disjoint_balanced_partition`: every `d-DNNF` `C` over `|ι| ≥ 2`
  variables admits `R : Fin C.size → Set (ι → Bool)` forming a `MultiPartition.IsCover` of
  `C.toFun ⁻¹' {true}` with `Pairwise (Disjoint on R)`.

## References

* [S. Bova, F. Capelli, S. Mengel, F. Slivovsky, *Knowledge compilation meets communication
  complexity*][BovaCapelliMengelSlivovsky2016]
* [A. Darwiche, *Decomposable negation normal form*][Darwiche2001]
-/

public section

namespace Cslib.Circuits.NNF

open Function Cslib.Communication.MultiPartition

variable {ι N : Type*} [DecidableEq ι] [Fintype ι]

/-- **Disjoint balanced-rectangle partition for `d-DNNF`s.** Every deterministic decomposable NNF
(`d-DNNF`) `C : NNF ι N` with literal and constant leaves and node-count size `C.size` over
`|ι| ≥ 2` variables partitions its accepted inputs `C.toFun ⁻¹' {true}` into `C.size`
pairwise-disjoint balanced combinatorial rectangles (`IsCover` together with
`Pairwise (Disjoint on R)`)
[Bova, Capelli, Mengel and Slivovsky][BovaCapelliMengelSlivovsky2016], [Darwiche][Darwiche2001]. -/
theorem exists_disjoint_balanced_partition [Fintype N] {C : NNF ι N}
    (hdec : C.IsDecomposable) (hdet : C.IsDeterministic) (hn : 2 ≤ Fintype.card ι) :
    ∃ R : Fin C.size → Set (ι → Bool),
      IsCover (C.toFun ⁻¹' {true}) R ∧ Pairwise (Disjoint on R) := by
  classical
  rw [← hdec.accepted_toDecomposableDAG]
  exact hdec.toDecomposableDAG.exists_disjoint_isCover_card
    (hdec.isDeterministic_toDecomposableDAG hdet) hn hdec.union_toDecomposableDAG

end Cslib.Circuits.NNF
