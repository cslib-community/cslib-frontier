/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Derandomization
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Problems.SAT

import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.BPP.PHCollapse
import CslibFrontier.Computability.Complexity.Classes.PH.SipserLautemann
import CslibFrontier.Computability.Complexity.Classes.RP.Collapse
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import Mathlib.Tactic.Positivity

/-!
# Self-reducibility collapses of `BPP`, `PH`, and `MA`

This module formalizes structural collapse consequences of `NP ⊆ BPP` and worst-case `E` circuit
lower bounds for Merlin–Arthur derandomization:

1. **Ko (1982) complement collapse (`NP encCNF ⊆ BPP encCNF ⇒ coNP = coRP`)** [Ko1982],
   [AroraBarak09]: direct complement consequence of `Cslib.Complexity.RP_eq_NP_of_NP_subset_BPP`
   (`CslibFrontier/Computability/Complexity/Classes/RP/Collapse.lean`).
2. **Zachos (1988) `NP encCNF ⊆ BPP encCNF ⇒ PH = Σ₂ = BPP = MA = AM`** [Zachos1988],
   [AroraBarak09]: combining `Cslib.Complexity.RP_eq_NP_of_NP_subset_BPP` with `RP ⊆ BPP` upgrades
   the single-encoding hypothesis `NP encCNF ⊆ BPP encCNF` to `NP encBits ⊆ BPP encBits`, whereupon
   `Cslib.Complexity.PH_eq_BPP_of_NP_encBits_subset_BPP`
   (`CslibFrontier/Computability/Complexity/Classes/BPP/PHCollapse.lean`) collapses `PH = BPP` for
   every encoding. Sandwiching `Σ₂`, `AM`, and `MA` between `BPP` and `PH` yields
   `PH = Σ₂ = BPP = MA = AM` alongside `NP = RP` and `coNP = coRP`.
3. **Impagliazzo–Wigderson (1997) worst-case `E` hardness ⇒ `MA = NP`**
   [ImpagliazzoWigderson1997], [SudanTrevisanVadhan2001], [AroraBarak07]: combines the
   Reed–Muller–Hadamard worst-case-to-average-case hardness amplification in
   `CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime` with
   `Cslib.Complexity.MA_eq_NP_of_isAverageCaseHard`.

## Main results

* `Cslib.Complexity.coNP_eq_coRP_of_NP_subset_BPP`: Ko (1982),
  `NP encCNF ⊆ BPP encCNF ⇒ coNP = coRP`.
* `Cslib.Complexity.PH_eq_BPP_of_NP_subset_BPP`: Zachos (1988), `NP encCNF ⊆ BPP encCNF ⇒ PH = BPP`.
* `Cslib.Complexity.collapse_lattice_of_NP_subset_BPP`: full collapse lattice
  `PH = Σ₂ = BPP = MA = AM`, `NP = RP`, `coNP = coRP` under `NP encCNF ⊆ BPP encCNF`.
* `Cslib.Complexity.MA_eq_NP_of_eventually_two_pow_le_complexity`: worst-case `2 ^ (γ n)` circuit
  hardness in `E` collapses `MA = NP`.

## References

* [K.-I. Ko, *Some Observations on the Probabilistic Algorithms and NP-Hard Problems*][Ko1982]
* [S. Zachos, *Probabilistic Quantifiers and Games*][Zachos1988]
* [R. Impagliazzo, A. Wigderson, *P = BPP if E requires exponential circuits: Derandomizing the
  XOR lemma*][ImpagliazzoWigderson1997]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft
  2007-01-08][AroraBarak07]
-/

public section

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM

variable {α : Type}

/-! ### Part 1: Ko (1982) complement collapse (`NP ⊆ BPP ⇒ coNP = coRP`) -/

/-- **Ko's theorem (1982), complement form** [Ko1982], [AroraBarak09]: if `NP ⊆ BPP` on CNF
formulas, then `coNP = coRP` for every instance encoding. -/
theorem coNP_eq_coRP_of_NP_subset_BPP (h : NP encCNF ⊆ BPP encCNF) (enc : α ↪ List Bool) :
    coNP enc = coRP enc := by
  ext A
  rw [mem_coNP, mem_coRP, (RP_eq_NP_of_NP_subset_BPP h enc).symm]

/-! ### Part 2: Zachos (1988) `NP ⊆ BPP ⇒ PH = Σ₂ = BPP = MA = AM` -/

/-- **Zachos's theorem (1988): `NP ⊆ BPP ⇒ PH = BPP`** [Zachos1988], [AroraBarak09]: if `NP ⊆ BPP`
on CNF formulas, then the entire polynomial hierarchy collapses to `BPP` for every instance
encoding. -/
theorem PH_eq_BPP_of_NP_subset_BPP (h : NP encCNF ⊆ BPP encCNF) (enc : α ↪ List Bool) :
    PH enc = BPP enc :=
  PH_eq_BPP_of_NP_encBits_subset_BPP
    ((RP_eq_NP_of_NP_subset_BPP h encBits) ▸ RP_subset_BPP)

/-- **Full collapse lattice under `NP ⊆ BPP`** [Ko1982], [Zachos1988], [AroraBarak09]: if
`NP ⊆ BPP` on CNF formulas, then `PH = Σ₂ = BPP = MA = AM`, `NP = RP`, and `coNP = coRP` for
every instance encoding. -/
theorem collapse_lattice_of_NP_subset_BPP (h : NP encCNF ⊆ BPP encCNF) (enc : α ↪ List Bool) :
    PH enc = SigmaP 2 enc ∧ PH enc = BPP enc ∧ NP enc = RP enc ∧
      coNP enc = coRP enc ∧ MA enc = BPP enc ∧ AM enc = BPP enc := by
  have hPH_BPP : PH enc = BPP enc := PH_eq_BPP_of_NP_subset_BPP h enc
  have hPH_Sigma2 : PH enc = SigmaP 2 enc :=
    Set.Subset.antisymm (hPH_BPP ▸ BPP_subset_SigmaP_two) (SigmaP_subset_PH 2)
  have hAM_BPP : AM enc = BPP enc :=
    Set.Subset.antisymm (AM_subset_PH.trans hPH_BPP.subset) BPP_subset_AM
  have hMA_BPP : MA enc = BPP enc :=
    Set.Subset.antisymm (MA_subset_AM.trans hAM_BPP.subset) BPP_subset_MA
  exact ⟨hPH_Sigma2,
    hPH_BPP,
    (RP_eq_NP_of_NP_subset_BPP h enc).symm,
    coNP_eq_coRP_of_NP_subset_BPP h enc,
    hMA_BPP,
    hAM_BPP⟩

/-! ### Part 3: Impagliazzo–Wigderson (1997) worst-case `E` hardness ⇒ `MA = NP` -/

/-- **Impagliazzo–Wigderson (1997) + Babai `MA = NP` from worst-case `E` hardness**
[ImpagliazzoWigderson1997], [SudanTrevisanVadhan2001], [AroraBarak07]: if some language `L ∈ E`
requires De Morgan circuits of size `2 ^ (γ n)` at all sufficiently large input lengths `n` for
some `γ > 0`, then `MA enc = NP enc` for every instance encoding `enc`. -/
theorem MA_eq_NP_of_eventually_two_pow_le_complexity {L : Language Bool}
    (hL : (L : Set (List Bool)) ∈ E encBits) {γ : ℝ} (hγ : 0 < γ)
    (hard : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ (γ * n) ≤ Circuits.complexity Circuits.Boolean.interpretation
        (Circuits.single (L.slice n)))
    (enc : α ↪ List Bool) : MA enc = NP enc :=
  MA_eq_NP_of_isAverageCaseHard
    (HardnessEncoding.encodedLanguage_mem_E hL (HardnessEncoding.blockFactor γ))
    (c := HardnessEncoding.hardnessDivisor γ)
    (by unfold HardnessEncoding.hardnessDivisor; positivity)
    (by simpa only [HardnessEncoding.slice_encodedLanguage] using
      HardnessEncoding.eventually_isAverageCaseHard_encodedSlice hγ hard)
    enc

end Cslib.Complexity
