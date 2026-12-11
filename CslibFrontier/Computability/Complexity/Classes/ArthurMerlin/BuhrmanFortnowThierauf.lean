/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE.CircuitLowerBound
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.PSPACEinMA

/-!
# Unconditional `MAEXP ⊄ P/poly` (Buhrman–Fortnow–Thierauf 1998)

This module proves the unconditional nonrelativizing circuit lower bound
`¬ MAEXP encBits ⊆ PPolyOn encBits` [BuhrmanFortnowThierauf1998] directly on the canonical
`Turing.MultiTapeTM` and non-uniform De Morgan Boolean circuit (`PPolyOn` / `SIZE`, counting all
gates under `Cslib.Circuits.Boolean.interpretation`) models.

## Proof outline

Assuming `MAEXP encBits ⊆ PPolyOn encBits`:

1. `PSPACE encBits ⊆ PPolyOn encBits` via `Cslib.Complexity.PSPACE_subset_MAEXP`.
2. `PSPACE encBits ⊆ MA encBits` via the `PSPACE = IP` collapse
   `Cslib.Complexity.EasyWitness.PSPACE_subset_MA_of_PSPACE_subset_PPoly`
   [LundFortnowKarloffNisan1992], [Shamir1992], [BabaiFortnowNisanWigderson1993],
   [ImpagliazzoKabanetsWigderson2002].
3. `EXPSPACE encBits ⊆ MAEXP encBits` by exponential padding
   (`Cslib.Complexity.EXPSPACE_subset_MAEXP_of_PSPACE_subset_MA`).
4. Combining with `MAEXP encBits ⊆ PPolyOn encBits` yields `EXPSPACE encBits ⊆ PPolyOn encBits`,
   contradicting `Cslib.Complexity.not_EXPSPACE_subset_PPolyOn` (realized by the lexicographically
   first truth table exceeding `2 ^ n / (n + 1)` De Morgan gates,
   `Cslib.Complexity.shannonHardLanguage`).

The proof is existential by dichotomy: it shows that some language in `MAEXP encBits` escapes
`SIZE (fun n => c * (n + 1) ^ k)` for all `c k : ℕ` without exhibiting a single unconditional
language independent of the case split.

## Main results

* `Cslib.Complexity.not_MAEXP_subset_PPolyOn`: unconditional `¬ MAEXP encBits ⊆ PPolyOn encBits`.
* `Cslib.Complexity.exists_mem_MAEXP_notMem_SIZE_poly`: unconditional fixed-polynomial circuit
  lower bound `∃ L : Language Bool, (L : Set (List Bool)) ∈ MAEXP encBits ∧`
  `∀ c k, L ∉ SIZE (fun n => c * (n + 1) ^ k)`.

## References

* [H. Buhrman, L. Fortnow, T. Thierauf, *Nonrelativizing Separations*][BuhrmanFortnowThierauf1998]
* [C. Lund, L. Fortnow, H. Karloff, N. Nisan, *Algebraic methods for interactive proof
  systems*][LundFortnowKarloffNisan1992]
* [A. Shamir, *IP = PSPACE*][Shamir1992]
* [L. Babai, L. Fortnow, N. Nisan, A. Wigderson, *BPP has subexponential time simulations unless
  EXPTIME has publishable proofs*][BabaiFortnowNisanWigderson1993]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

public section

namespace Cslib.Complexity

open Circuits.Boolean _root_.Turing.MultiTapeTM

/-- **Buhrman–Fortnow–Thierauf theorem (`MAEXP ⊄ P/poly`)** [BuhrmanFortnowThierauf1998]:
unconditionally, exponential-time Merlin–Arthur `MAEXP encBits` is not contained in non-uniform
polynomial-size De Morgan circuits `PPolyOn encBits`. -/
theorem not_MAEXP_subset_PPolyOn : ¬ MAEXP encBits ⊆ PPolyOn encBits := by
  intro hMA_PPoly
  have hPSPACE_MA : PSPACE encBits ⊆ MA encBits :=
    EasyWitness.PSPACE_subset_MA_of_PSPACE_subset_PPoly fun L hL =>
      mem_PPolyOn_encBits_iff.mp (hMA_PPoly (PSPACE_subset_MAEXP hL))
  have hEXPSPACE_MAEXP : EXPSPACE encBits ⊆ MAEXP encBits :=
    EXPSPACE_subset_MAEXP_of_PSPACE_subset_MA hPSPACE_MA
  exact not_EXPSPACE_subset_PPolyOn (hEXPSPACE_MAEXP.trans hMA_PPoly)

/-- Fixed-polynomial `SIZE` form of Buhrman–Fortnow–Thierauf's theorem
[BuhrmanFortnowThierauf1998]: some language in `MAEXP encBits` escapes
`SIZE (fun n => c * (n + 1) ^ k)` over non-uniform De Morgan circuits for every `c k : ℕ`. -/
theorem exists_mem_MAEXP_notMem_SIZE_poly :
    ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ MAEXP encBits ∧
        ∀ c k : ℕ, L ∉ SIZE fun n => c * (n + 1) ^ k := by
  have hex : ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ MAEXP encBits ∧ (L : Set (List Bool)) ∉ PPolyOn encBits := by
    by_contra! hall
    exact not_MAEXP_subset_PPolyOn fun A hA => hall A hA
  obtain ⟨L, hL_MA, hL_notP⟩ := hex
  refine ⟨L, hL_MA, fun c k hSIZE => hL_notP (mem_PPolyOn_encBits_iff.mpr
    (mem_PPoly_iff_exists_mem_SIZE.mpr ⟨max c k, SIZE_mono (fun n => ?_) hSIZE⟩))⟩
  exact Nat.mul_le_mul (le_max_left c k) (Nat.pow_le_pow_right n.succ_pos (le_max_right c k))

end Cslib.Complexity
