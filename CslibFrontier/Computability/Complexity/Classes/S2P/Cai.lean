/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.S2P
public import CslibFrontier.Computability.Complexity.Problems.SAT

import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.PH.Kannan
import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton

/-!
# Cai–Sengupta collapse of PH to S₂P and fixed-polynomial circuit lower bounds in S₂P

Jin-Yi Cai ([Cai][Cai2007], crediting the direct `Π₂ ⊆ S₂P` collapse to Samik Sengupta)
strengthened the Karp–Lipton theorem ([Karp and Lipton][KarpLipton1980]) from `Σ₂` to symmetric
alternation `S₂P` ([Canetti][Canetti1996]; [Russell and Sundaram][RussellSundaram1998]), and
combining that collapse with Kannan's `Σ₃` hard-language argument ([Kannan][Kannan1981];
[Kannan][Kannan1982]) strengthens Kannan's fixed-polynomial circuit lower bound from `Σ₂ ∩ Π₂` to
`S₂P`:

1. **Sengupta's collapse (`Π₂ ⊆ S₂P` under `SAT ∈ P/poly`)**: `KarpLipton.exists_symmetric_verifier`
   in `CslibFrontier/Computability/Complexity/Classes/PH/KarpLipton.lean` builds a single symmetric
   polynomial-time verifier for every `A ∈ Π₂` using `SAT.search` with advice circuits. This yields
   `PiP_two_subset_S2P_of_SAT` directly, and by complement closure of `S₂P` and Karp–Lipton
   (`PH_eq_SigmaP_two_of_SAT`), collapses the entire polynomial hierarchy to `S₂P`
   (`PH_eq_S2P_of_SAT`, `PH_eq_S2P_of_NP_subset_PPoly`).
2. **Unconditional Cai–Sengupta circuit lower bound (`S₂P ⊄ SIZE(O(n ^ k))`)**: obtained as the
   direct corollary of Sengupta's collapse (`PH_eq_S2P_of_SAT`, [Cai][Cai2007]) and Kannan's
   theorem ([Kannan][Kannan1981]; [Kannan][Kannan1982]; `Cslib.Complexity.Kannan.language`). For
   every `k`, if `SAT ∈ P/poly` then `PH = S₂P` places `Kannan.language k ∈ Σ₃ ⊆ PH` inside `S₂P`;
   otherwise `encCNF '' SAT ∈ NP ⊆ S₂P` itself has no `O(n ^ k)`-size circuits
   (`Kannan.image_SAT_notMem_SIZE_of_not_mem_PPolyOn`).

## Main results

* `Cslib.Complexity.PiP_two_subset_S2P_of_SAT`, `Cslib.Complexity.S2P_eq_SigmaP_two_of_SAT`: under
  `SAT ∈ P/poly`, `Π₂ ⊆ S₂P` and `S₂P = Σ₂`.
* `Cslib.Complexity.PH_eq_S2P_of_SAT`, `Cslib.Complexity.PH_eq_S2P_of_NP_subset_PPoly`:
  **Cai–Sengupta theorem**, `NP ⊆ P/poly ⇒ PH = S₂P`.
* `Cslib.Complexity.exists_mem_S2P_notMem_SIZE`: **unconditional fixed-polynomial circuit lower
  bound in `S₂P`**, sharpening Kannan's theorem from `Σ₂ ∩ Π₂` to `S₂P`.

## References

* [J.-Y. Cai, *$S_2^p \subseteq \mathrm{ZPP}^{\mathrm{NP}}$*][Cai2007]
* [R. Canetti, *More on BPP and the polynomial-time hierarchy*][Canetti1996]
* [A. Russell and R. Sundaram, *Symmetric Alternation Captures BPP*][RussellSundaram1998]
* [R. M. Karp, R. J. Lipton, *Some connections between nonuniform and uniform complexity
  classes*][KarpLipton1980]
* [R. Kannan, *Circuit-size lower bounds and non-reducibility to sparse sets*, technical memo
  MIT/LCS/TM-205][Kannan1981]
* [R. Kannan, *Circuit-size lower bounds and non-reducibility to sparse sets*][Kannan1982]
-/

public section

namespace Cslib.Complexity

open Circuits.Boolean Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-! ### Collapse of `PH` to `S₂P` under `SAT ∈ P/poly` -/

/-- **Sengupta's collapse (`Π₂ ⊆ S₂P` under `SAT ∈ P/poly`)** ([Cai][Cai2007], crediting
S. Sengupta; sharpening [Karp and Lipton][KarpLipton1980]). Derived directly from the shared
symmetric Karp–Lipton verifier `KarpLipton.exists_symmetric_verifier`. -/
theorem PiP_two_subset_S2P_of_SAT (hSAT : SAT ∈ PPolyOn encCNF) (enc : α ↪ List Bool) :
    PiP 2 enc ⊆ S2P enc := fun _ hA =>
  KarpLipton.exists_symmetric_verifier hSAT hA

/-- Under `SAT ∈ P/poly`, `S₂P = Σ₂`, for every encoding of instances ([Cai][Cai2007]). -/
theorem S2P_eq_SigmaP_two_of_SAT (hSAT : SAT ∈ PPolyOn encCNF) (enc : α ↪ List Bool) :
    S2P enc = SigmaP 2 enc :=
  Set.Subset.antisymm S2P_subset_SigmaP_two fun _ hA =>
    compl_mem_S2P_iff.1 (PiP_two_subset_S2P_of_SAT hSAT enc (compl_mem_PiP_of_mem_SigmaP hA))

/-- **Cai–Sengupta theorem (`SAT ∈ P/poly ⇒ PH = S₂P`)** ([Cai][Cai2007], crediting S. Sengupta;
sharpening [Karp and Lipton][KarpLipton1980]). If `SAT` has circuits of polynomial size, the
polynomial hierarchy collapses to `S₂P`, for every encoding of instances. -/
theorem PH_eq_S2P_of_SAT (hSAT : SAT ∈ PPolyOn encCNF) : PH enc = S2P enc :=
  (PH_eq_SigmaP_two_of_SAT hSAT).trans (S2P_eq_SigmaP_two_of_SAT hSAT enc).symm

/-- **Cai–Sengupta theorem (`NP ⊆ P/poly ⇒ PH = S₂P`)** ([Cai][Cai2007]). If every bitstring
problem in `NP` lies in `P/poly`, then `PH = S₂P`, for every encoding of instances. -/
theorem PH_eq_S2P_of_NP_subset_PPoly (h : NP encBits ⊆ PPolyOn encBits) :
    PH enc = S2P enc :=
  PH_eq_S2P_of_SAT (NP_subset_PPolyOn_iff_SAT.1 h)

/-! ### Unconditional fixed-polynomial circuit lower bounds in `S₂P` -/

open Kannan in
/-- **Unconditional fixed-polynomial circuit lower bound in `S₂P` (`S₂P ⊄ SIZE(O(n ^ k))`)**:
for every `k : ℕ`, some language in `S₂P` has no Boolean circuits of size `O(n ^ k)`.

Derived as the direct corollary of Sengupta's collapse (`PH_eq_S2P_of_SAT`, [Cai][Cai2007]) and
Kannan's `Σ₃` hard-language argument ([Kannan][Kannan1981]; [Kannan][Kannan1982]), sharpening
`exists_mem_SigmaP_two_inter_PiP_two_notMem_SIZE` from `Σ₂ ∩ Π₂` to `S₂P`: if `SAT ∈ P/poly`, then
`PH = S₂P` places `Kannan.language k ∈ Σ₃ ⊆ PH` in `S₂P`; otherwise `encCNF '' SAT ∈ NP ⊆ S₂P`
itself has no `O(n ^ k)`-size circuits (`Kannan.image_SAT_notMem_SIZE_of_not_mem_PPolyOn`). -/
theorem exists_mem_S2P_notMem_SIZE (k : ℕ) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ S2P encBits ∧
      ∀ c, L ∉ SIZE fun n => c * (n + 1) ^ k := by
  by_cases hSAT : SAT ∈ PPolyOn encCNF
  · refine ⟨language k, ?_, language_notMem_SIZE k⟩
    rw [← PH_eq_S2P_of_SAT (enc := encBits) hSAT]
    exact SigmaP_subset_PH 3 (language_mem_SigmaP_three k)
  · exact ⟨encCNF '' SAT, NP_subset_S2P image_SAT_mem_NP,
      image_SAT_notMem_SIZE_of_not_mem_PPolyOn hSAT k⟩

end Cslib.Complexity
