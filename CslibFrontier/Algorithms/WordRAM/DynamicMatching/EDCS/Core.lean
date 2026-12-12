/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Spec
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Layout
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Primitives
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.DLList
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Invariants
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.HandlePool
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.UnlinkFree

-- Retained for downstream `import all` clients (`EDCS.Maintenance`) that rely on `WP.execWithin`
-- and `wram_exec` via `EDCS.Core`.
import CslibFrontier.Computability.WordRAM.SymbolicExec -- shake: keep

/-!
# Core Specification and Word-RAM Layout for Dynamic EDCS Matching

Umbrella module re-exporting the parameter regime, relational state-transition specification,
Word-RAM memory layout, reusable data-structure primitives, representation invariants,
initialization routine, and handle-pool / doubly-linked-list subroutines for deterministic fully
dynamic `(3/2 + ε)`-approximate maximum bipartite matching via an **Edge-Degree Constrained
Subgraph (EDCS)** (Bernstein–Stein, ICALP 2015 / SODA 2016; Assadi–Bernstein, SOSA 2019), lazy
periodic epoch rebuilding (Gupta–Peng, FOCS 2013), and truncated `K`-phase Hopcroft–Karp
augmentation ([HopcroftKarp1973]; [CLRS2009], Problem 26-6).

The pure combinatorial EDCS definitions, approximation/sparsity bounds, `3/2` sharpness witness,
truncated Hopcroft–Karp guarantee, and lazy epoch preservation lemma are reused from
`CslibFrontier.Algorithms.Lean.MaxFlow.EDCS`. The charge definitions (`insertCharge`,
`deleteCharge`, `charge`) specify the target amortized cost budgets whose `Basis.standard`
Word-RAM maintenance and end-to-end amortized runtime certificates are assembled in the follow-up
modules `EDCS.Maintenance` and `EDCS`.

## Submodules

* `EDCS.Core.Spec`: `Params`, `balancedParams`, `balancedParams_approx`, `balancedParams_charge_le`,
  `AbstractState`, `Op`, `spec`, `initState`, and `charge`.
* `EDCS.Core.Layout`: 48-register allocation, 58-word header slots, contiguous array base
  addresses (`aUEnd` .. `aHK`, `ptrSlotVal`), and header/array load-store step combinators.
* `EDCS.Core.Primitives`: finite-range pigeonhole and potential sum-update identities, guarded
  work-stack (`StackInv`, `pushStackCode`), and swap-with-last active-vertex set (`ActInv`,
  `actAddCode`, `actRemCode`).
* `EDCS.Core.DLList`: 1-based doubly-linked chains (`DLChain`, `optSucc`) and prepend/unlink
  subroutines (`dlInsertCode`, `dlUnlinkCode`).
* `EDCS.Core.Invariants`: memory invariants (`HdrInv`, `PoolInv`, `SubgraphInv`, `EDCSMaintInv`,
  `MatchInv`, `EpochInv`, `QuiescentInv`, `Rep`), exact integer potentials (`memPotMaint`,
  `memPotEpoch`, `memPot`), combinatorial EDCS/matching bridges, and congruence lemmas (`*.of_eq`).
* `EDCS.Core.Init`: `O(1)` memory-span allocation (`allocSpanCode`) and fresh header initialization
  (`initSetupCode`, `exec_initSetupCode`).
* `EDCS.Core.HandlePool`: shared edge-operation frame helpers, handle allocation, and
  `G`-adjacency linking (`allocAndLinkGCode`, `exec_allocAndLinkGCode`).
* `EDCS.Core.UnlinkFree`: `G`-adjacency unlinking and handle recycling (`unlinkAndFreeGCode`,
  `exec_unlinkAndFreeGCode`).

## Implementation notes

This file re-exports the split `EDCS.Core.*` submodules via `public import` so downstream clients
(`EDCS.Maintenance`, `EDCS`, and tests) keep a stable single import path while the underlying
definitions and proofs compile in parallel across focused submodules. The private import of
`CslibFrontier.Computability.WordRAM.SymbolicExec` is retained for existing `import all` clients
(`EDCS.Maintenance`) that depend on `WP.execWithin` and `wram_exec` through `EDCS.Core`.

## References

* [J. E. Hopcroft and R. M. Karp, *An n^{5/2} Algorithm for Maximum Matchings in Bipartite
  Graphs*][HopcroftKarp1973]
* [D. König, *Gráfok és mátrixok*][Koenig1931]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 17 & Problem 26-6][CLRS2009]
* [J. C. Reynolds, *Separation Logic: A Logic for Shared Mutable Data Structures*][Reynolds2002]
-/
