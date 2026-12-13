/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.Basic
import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.PLToGapL
import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.GapLToPL

/-!
# GapL, exact logspace counting (`C=L`), and probabilistic logspace (`PL`)

This umbrella module re-exports `Cslib.Complexity.GapL`, `Cslib.Complexity.CeqL`,
`Cslib.Complexity.coCeqL`, `Cslib.Complexity.PL`, and the semiring/ring closure laws of `SharpL`
and `GapL`, and combines both directions of the Allender–Ogihara characterization
**`A ∈ PL enc ↔ ∃ g ∈ GapL enc, ∀ a, a ∈ A ↔ 0 < g a`** [AllenderOgihara1996],
[FennerFortnowKurtz1994], [Gill1977].

## Main definitions

* `Cslib.Complexity.SharpL.subsemiring`: `#L` as a subsemiring of `α → ℕ`.
* `Cslib.Complexity.GapL`: differences of two `SharpL` functions.
* `Cslib.Complexity.GapL.subring`: `GapL` as a subring of `α → ℤ`.
* `Cslib.Complexity.CeqL`, `Cslib.Complexity.coCeqL`: exact logspace counting `C_=L` and its
  complement class `coC_=L`.
* `Cslib.Complexity.PL`: unbounded-error probabilistic logarithmic space on all-branches-halting
  `MultiTapePTM` (`PL(poly)`, #474).

## Main results

* `Cslib.Complexity.SharpL.zero_mem`, `SharpL.one_mem`, `SharpL.add_mem`, `SharpL.mul_mem`,
  `SharpL.indicator_mem_of_mem_NL`.
* `Cslib.Complexity.GapL.zero_mem`, `GapL.one_mem`, `GapL.natCast_mem`,
  `GapL.neg_mem`, `GapL.add_mem`, `GapL.mul_mem`.
* `Cslib.Complexity.mem_CeqL_iff_exists_SharpL`, `mem_coCeqL_iff_exists_GapL`, `union_mem_CeqL`,
  `inter_mem_CeqL`, `NL_subset_CeqL`.
* `Cslib.Complexity.BPL_subset_PL`, `exists_polyClock_of_mem_PL`,
  `mem_PL_iff_exists_GapL`, `mem_PL_iff_exists_SharpL`, `CeqL_subset_PL`, `compl_mem_PL`.

## Implementation notes

The development is split across cohesive submodules under
`CslibFrontier/Computability/Complexity/Classes/LogSpace/GapL/`:

* `SharpLAdd`: constant and additive closure of `#L` (`constCTM`, `extendTapes`, `alternative`).
* `SharpLMul`: multiplicative closure of `#L` (`mulCTM`, three-phase output-monitored composition
  with zero-extra-space input rewind) and `SharpL.subsemiring`.
* `Basic`: definitions and algebraic/inclusion properties of `GapL`, `CeqL`, `coCeqL`, and `PL`.
* `PLToGapL`: Direction 1 (`PL ⊆ (GapL > 0)`) via clocked compact-configuration query machines.
* `QueryMachineProb`: exact fair-coin acceptance probability (`nqmProb`) for compiled
  `NondeterministicQueryMachine`s (`Native.table`).
* `BranchSucc`: logspace-computable compact-graph branch successors and uniform polynomial clocks
  for counting machines.
* `GapLToPL`: Direction 2 (`(GapL > 0) ⊆ PL`) via the bias-comparing fair-coin query machine
  `gapPosNQM`.

## References

* [E. Allender, M. Ogihara, *Relationships among PL, #L, and the determinant*, RAIRO Theoretical
  Informatics and Applications 30(1):1–21, 1996][AllenderOgihara1996]
* [S. Fenner, L. Fortnow, S. Kurtz, *Gap-definable counting classes*, JCSS 48(1):116–148,
  1994][FennerFortnowKurtz1994]
* [J. Gill, *Computational complexity of probabilistic Turing machines*, SIAM J. Comput.
  6(4):675–695, 1977][Gill1977]
-/

public section

namespace Cslib.Complexity

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-- **Allender–Ogihara characterization of `PL`**: a language belongs to native probabilistic
logarithmic space `PL` iff it is the strict positivity set `{a | 0 < g a}` of some `GapL` function
[AllenderOgihara1996]. -/
theorem mem_PL_iff_exists_GapL :
    A ∈ PL enc ↔ ∃ g ∈ GapL enc, ∀ a, a ∈ A ↔ 0 < g a :=
  ⟨exists_GapL_of_mem_PL, fun ⟨_, ⟨f₁, hf₁, f₂, hf₂, hg⟩, hA⟩ =>
    mem_PL_of_exists_SharpL_lt hf₁ hf₂ fun a => by simpa [hg a, sub_pos] using hA a⟩

/-- A language is in `PL` iff membership is strict inequality `f₂ a < f₁ a` of two `#L` counts
[AllenderOgihara1996]. -/
theorem mem_PL_iff_exists_SharpL :
    A ∈ PL enc ↔ ∃ f₁ ∈ SharpL enc, ∃ f₂ ∈ SharpL enc, ∀ a, a ∈ A ↔ f₂ a < f₁ a :=
  mem_PL_iff_exists_GapL.trans
    ⟨fun ⟨_, ⟨f₁, hf₁, f₂, hf₂, hg⟩, hA⟩ =>
      ⟨f₁, hf₁, f₂, hf₂, fun a => by simpa [hg a, sub_pos] using hA a⟩,
     fun ⟨f₁, hf₁, f₂, hf₂, hA⟩ =>
      ⟨_, GapL.natCast_sub_natCast_mem hf₁ hf₂, fun a => by simpa [sub_pos] using hA a⟩⟩

/-- **`C=L ⊆ PL`**: for integer `g`, `g a = 0 ↔ 0 < 1 - g a ^ 2`
[AllenderOgihara1996]. -/
theorem CeqL_subset_PL : CeqL enc ⊆ PL enc := by
  rintro A ⟨g, hg, hA⟩
  refine mem_PL_iff_exists_GapL.mpr
    ⟨1 - g * g, GapL.sub_mem GapL.one_mem (GapL.mul_mem hg hg), fun a => ?_⟩
  simp only [hA a, Pi.sub_apply, Pi.one_apply, Pi.mul_apply]
  exact ⟨fun h => by simp [h],
    fun _ => by nlinarith [sq_nonneg (g a - 1), sq_nonneg (g a + 1)]⟩

/-- **`PL` is closed under complement**: for integer `g`, `g a ≤ 0 ↔ 0 < 1 - 2 * g a`
[AllenderOgihara1996]. -/
theorem compl_mem_PL (hA : A ∈ PL enc) : Aᶜ ∈ PL enc := by
  obtain ⟨g, hg, hA⟩ := mem_PL_iff_exists_GapL.mp hA
  refine mem_PL_iff_exists_GapL.mpr
    ⟨1 - (g + g), GapL.sub_mem GapL.one_mem (GapL.add_mem hg hg), fun a => ?_⟩
  simp only [Set.mem_compl_iff, hA a, Pi.sub_apply, Pi.one_apply, Pi.add_apply]
  omega

end Cslib.Complexity
