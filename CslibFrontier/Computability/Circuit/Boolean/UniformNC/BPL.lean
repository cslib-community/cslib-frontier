/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.GapL

/-!
# Borodin–Cook–Pippenger simulation `BPL ⊆ L`-uniform `NC²`

Derives the classical unconditional simulation **`BPL ⊆ L`-uniform `NC²`** (and its nonuniform
corollary **`BPL ⊆ NC²`**) on native fair-coin multi-tape Turing machines (`Cslib.Complexity.BPL`)
and fan-in-2 De Morgan circuits (`Cslib.Circuits.Boolean.LogspaceUniformNC 2`)
[Borodin, Cook and Pippenger][BorodinCookPippenger1983], [Arora and Barak][AroraBarak09],
[Vollmer][Vollmer1999].

The inclusion factors directly through unbounded-error probabilistic logspace `PL`:
`Cslib.Complexity.BPL_subset_PL` embeds bounded-error probabilistic logspace into `PL`, and
`Cslib.Circuits.Boolean.PL_subset_LUniformNC_two` places `PL` inside `L`-uniform `NC²`.

Together with `Cslib.Circuits.Boolean.LogspaceUniformNC` and
`Cslib.Circuits.Boolean.LogspaceUniformNCAll`, this gives the canonical unconditional inclusions:

`LogspaceUniformNC 1 ⊆ L ⊆ RL ⊆ BPL ⊆ PL ⊆ LogspaceUniformNC 2 ⊆ … ⊆ LogspaceUniformNCAll`
`⊆ P ∩ PolyL` and `LogspaceUniformNCAll ⊊ DSPACE id ⊆ PSPACE`.

## Main results

* `Cslib.Circuits.Boolean.BPL_subset_LogspaceUniformNC_two`: **`BPL ⊆ L`-uniform `NC²`**.
* `Cslib.Circuits.Boolean.BPL_subset_NC_two`: **`BPL ⊆ NC²`** (nonuniform).

## References

* [A. Borodin, S. Cook, N. Pippenger, *Parallel Computation for Well-Endowed Rings and
  Space-Bounded Probabilistic Machines*][BorodinCookPippenger1983]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Complexity _root_.Turing.MultiTapeTM

/-- **Borodin–Cook–Pippenger simulation: `BPL ⊆ L`-uniform `NC²`**
[Borodin, Cook and Pippenger][BorodinCookPippenger1983], [Arora and Barak][AroraBarak09],
[Vollmer][Vollmer1999]. -/
theorem BPL_subset_LogspaceUniformNC_two : BPL encBits ⊆ LogspaceUniformNC 2 :=
  BPL_subset_PL.trans PL_subset_LUniformNC_two

/-- **`BPL ⊆ NC²`**: randomized logarithmic space with bounded two-sided error is contained in
nonuniform `NC²` [Borodin, Cook and Pippenger][BorodinCookPippenger1983]. -/
theorem BPL_subset_NC_two : BPL encBits ⊆ NC 2 :=
  BPL_subset_LogspaceUniformNC_two.trans LogspaceUniformDepthClass.subset_depthClass

end Cslib.Circuits.Boolean
