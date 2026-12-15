/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.Resizable.RegisterReduce.Layout
public import CslibFrontier.DataStructure.WordRAM.Resizable.RegisterReduce.Simulation
public import CslibFrontier.DataStructure.WordRAM.Resizable.RegisterReduce.StateTransition
public import CslibFrontier.DataStructure.WordRAM.Resizable.RegisterReduce.ObliviousSequence

/-!
# Register-Count Reductions for Resizable Word-RAM Data Structures

Compiles reusable Resizable Word RAM `SubroutineCode B r_ds k_init` implementations and their
certificates (`Resizable.StateTransitionImpl`, `Resizable.Randomized.StateTransitionImpl`, and
`Resizable.Randomized.ObliviousSequenceImpl`) over any basis `B : Basis` of maximum arity at most
`2` simulating `exactAdditive` down to

`resPhysRegs k_init k_in k_out = max 3 (1 + max k_init (max k_in k_out))`

physical registers with **a single persistent register** (`resBase`, i.e.,
`input q = (q ≠ resBase)`).

## Memory and initialization layout

Virtual registers `0 .. r_ds - 1` are parked at `[base + 1, base + 1 + r_ds)` behind a `1`-word
doorstep cell at `base` (restored to `0` at every operation boundary), caller memory `[0, base)` is
untouched, and active suffix words `a ≥ base` and the hardware frontier are shifted up by
`r_ds + 1`. Both resting (`spaceBound`) and intermediate peak (`peakSpaceBound`) footprints increase
by exactly `+ (r_ds + 1)` words.

Initialization runs deterministically in `4 * r_ds + 13` (`O(r_ds)`) prologue instructions
independent of all demonic words written by `.grow`, parking all `k_init` initialization parameters
and zeroing every remaining virtual slot before running the compiled `P.initCode`.

## Main definitions

* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.resPhysRegs`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.resBase`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.resInitParam`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.resIndexedIn`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.resIndexedOut`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.resInitOverhead`: compact register bank
  with `1` persistent register (`resBase`) and closed-form initialization overhead `4 * r_ds + 13`.
* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableSubroutineCode`: compiled
  resizable subroutine code bundle (with `@[simp]` projections for `baseReg`, `initParams`, and
  `input`).
* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.decodeRPhys`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.ResRep`: doorstep state decoder and
  physical representation invariant.
* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.ExecStepsAbove`: lower-bounded
  specialization of `Resizable.Randomized.ExecStepsBy` for arbitrary relocatable `base`.
* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableStateTransition`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableStateTransitionBaseZero`:
  deterministic `Resizable.StateTransitionImpl` reductions.
* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableRandStateTransition`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableRandStateTransitionBaseZero`:
  randomized `Resizable.Randomized.StateTransitionImpl` reductions (preserving `Seed`, `seedLaw`,
  `seedSlack`, and `singleState` verbatim).
* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableObliviousSequence`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableObliviousSequenceBaseZero`:
  oblivious sequence `Resizable.Randomized.ObliviousSequenceImpl` reductions (preserving `Latent`
  and `S.Contract` verbatim).

## Main results

* `Resizable.RegisterReduce.reduceResizableSubroutineCode_not_readsWidth`: the register-count
  reduction introduces no width-reading instructions.
* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.ExecStepsAbove.of_base_zero`: every
  `Resizable.Randomized.ExecSteps` automatically satisfies `ExecStepsAbove` at `base = 0`.

## Implementation notes

This umbrella module re-exports four cohesive submodules under
`CslibFrontier.DataStructure.WordRAM.Resizable.RegisterReduce`:
`Layout` (compact register bank, doorstep decoder `decodeRPhys`, `ResRep`, state constructors, and
indexing lemmas), `Simulation` (`reduceResizableSubroutineCode` and demonic/distributional doorstep
simulation), `StateTransition` (deterministic and randomized `StateTransitionImpl` reductions), and
`ObliviousSequence` (`ExecStepsAbove` and `ObliviousSequenceImpl` reductions).
-/
