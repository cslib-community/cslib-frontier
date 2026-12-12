/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.PSPACEinMA
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.PH.Meyer
import CslibFrontier.Computability.Complexity.Problems.BoundedHalting

/-!
# `EXP = MA` if `EXP ⊆ P/poly`

If every language in `EXP` is in `P/poly`, then `EXP = MA`
[Babai, Fortnow and Lund][BabaiFortnowLund1991],
[Babai, Fortnow, Nisan and Wigderson][BabaiFortnowNisanWigderson1993],
[Arora and Barak, Lemma 16.24, web draft 2007-01-08][AroraBarak07]. By Meyer's theorem
(`Cslib.Complexity.EXP_eq_SigmaP_two_of_EXP_subset_PPoly`), `EXP = Σ₂ᵖ ⊆ PSPACE`; since
`PSPACE ⊆ EXP ⊆ P/poly`, the interactive proofs of problems in `PSPACE` can be replaced by
Merlin–Arthur protocols
(`Cslib.Complexity.EasyWitness.PSPACE_subset_MA_of_PSPACE_subset_PPoly`). The reverse inclusion
`MA ⊆ Σ₂ᵖ ⊆ EXP` holds unconditionally.

## Main results

* `Cslib.Complexity.EXP_eq_MA_of_EXP_subset_PPoly`: if every language in `EXP` is in `P/poly`,
  then `EXP = MA`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, 2007 web draft][AroraBarak07]
* [L. Babai, L. Fortnow, C. Lund, *Non-deterministic exponential time has two-prover interactive
  protocols*][BabaiFortnowLund1991]
* [L. Babai, L. Fortnow, N. Nisan, A. Wigderson, *BPP has subexponential time simulations unless
  EXPTIME has publishable proofs*][BabaiFortnowNisanWigderson1993]
-/

public section

namespace Cslib.Complexity

open Cslib.Circuits.Boolean Turing.MultiTapeTM

/-- **`EXP = MA` if `EXP ⊆ P/poly`** [Babai, Fortnow and Lund][BabaiFortnowLund1991],
[Babai, Fortnow, Nisan and Wigderson][BabaiFortnowNisanWigderson1993],
[Arora and Barak, Lemma 16.24, web draft 2007-01-08][AroraBarak07]. Holds for every instance
encoding `enc` via `BoundedHalting.polyTimeHard_EXP`. -/
theorem EXP_eq_MA_of_EXP_subset_PPoly
    (h : ∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ PPoly)
    {α : Type} (enc : α ↪ List Bool) : EXP enc = MA enc := by
  have hBits : EXP encBits = MA encBits := by
    refine Set.Subset.antisymm ?_ (MA_subset_SigmaP_two.trans (SigmaP_subset_EXP 2))
    rw [EXP_eq_SigmaP_two_of_EXP_subset_PPoly h]
    exact (SigmaP_subset_PSPACE 2).trans
      (EasyWitness.PSPACE_subset_MA_of_PSPACE_subset_PPoly fun L hL =>
        h L (PSPACE_subset_EXP hL))
  have hBH : BoundedHalting ∈ MA encBits := hBits ▸ BoundedHalting.mem_EXP
  exact Set.Subset.antisymm
    (fun _ hA => (BoundedHalting.polyTimeHard_EXP enc _ hA).mem_MA hBH)
    (MA_subset_SigmaP_two.trans (SigmaP_subset_EXP 2))

end Cslib.Complexity
