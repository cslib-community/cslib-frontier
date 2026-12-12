/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.CuckooPseudoforestAndTabulation.CuckooPseudoforest
public import CslibFrontier.DataStructure.Dictionary.CuckooPseudoforestAndTabulation.SimpleTabulation
public import CslibFrontier.DataStructure.Dictionary.CuckooPseudoforestAndTabulation.LinearProbing
public import CslibFrontier.DataStructure.Dictionary.CuckooPseudoforestAndTabulation.AffineBitHash

/-!
# Cuckoo Pseudoforest Characterizations, Simple Tabulation Dichotomy, and `3`-Wise Linear Probing

Strictly zero-`Real`, zero-`Complex`, zero-`noncomputable` characterizations in dictionary hashing,
complementing `CuckooHashing` ([PaghRodler2004]), `DoubleTabulation` ([Thorup2013]), and
`LinearProbing.FiveWise` ([PaghPaghRuzic2009]).

This umbrella module re-exports four self-contained submodules under
`CslibFrontier/DataStructure/Dictionary/CuckooPseudoforestAndTabulation/`:

1. **`CuckooPseudoforest`** ([Hakimi1965], [FotakisPaghSandersSpirakis2005],
   [DietzfelbingerWeidling2007], [PaghRodler2004]): 3-way Hall–Hakimi characterization of
   capacitated `(d, b)`-cuckoo hypergraphs (`isCapacitatedPlaceable_tfae`), 4-way computable
   connected-component pseudoforest characterization for `(2, 1)`-cuckoo multigraphs including
   self-loops and parallel edges (`isCuckooPlaceable_iff_pseudoforest`), dynamic single-key
   insertion dichotomy (`isCuckooPlaceable_insert_iff`), and bipartite two-table specialization
   (`twoTableCuckoo_iff_card_le_add`).
2. **`SimpleTabulation`** ([PatrascuThorup2012]): downward-closed exact `k`-wise independence for
   `k ≤ 3` and `1 ≤ c` over every finite `AddCommGroup` (`isExactKWiseSimpleTab_of_le_three`),
   exact `IsEvenQuad` `4`-tuple dichotomy over elementary abelian `2`-groups
   (`simpleTab_fourTuple_dichotomy`), and general `4`-wise classification
   `1 ≤ c ∧ (c = 1 ∨ Fintype.card α ≤ 1)` (`isExactFourWiseSimpleTab_iff`).
3. **`LinearProbing`** (cf. [PaghPaghRuzic2009], [PatrascuThorup2010]): Knuth insertion-order
   invariance (`linearProbeOccupiedList_perm`) and the cyclic-interval overflow pigeonhole lemma
   (`mem_linearProbeOccupiedList_of_overflow`).
4. **`AffineBitHash`** (cf. [PatrascuThorup2010]): exact `3`-wise independence of Boolean affine
   hashing (`affineBitHash_threeWise`), explicit `3 / 4`-load key set
   (`threeQuarterKeyList_spec`), and exact `1 + (b - 3) / 256` (`Ω(log₂ m)`) average linear-probing
   probe lower bound (`affineBitHash_linearProbing_omega_log`).

## Implementation notes

* Every submodule preserves strict `assert_not_exists Real` and `assert_not_exists Complex` guards
  and expresses probabilistic/combinatorial statements via exact integer fiber cardinalities.
* `CuckooPseudoforest`, `SimpleTabulation`, and `LinearProbing` are mutually independent; only
  `AffineBitHash` imports `LinearProbing` (for `linearProbingProbes`, `cyclicSlot_add`,
  `le_skipOccupiedAux_of_forall_mem`, and `mem_linearProbeOccupiedList_of_overflow`).
* All public declarations remain in `Cslib.DataStructure.Dictionary.CuckooAndTabulation`, so
  downstream importers of this umbrella module see the complete API with no namespace change.

## References

* [Hakimi1965]
* [PaghRodler2004]
* [FotakisPaghSandersSpirakis2005]
* [DietzfelbingerWeidling2007]
* [PaghPaghRuzic2009]
* [PatrascuThorup2010]
* [PatrascuThorup2012]
* [Thorup2013]
-/

assert_not_exists Real
assert_not_exists Complex
