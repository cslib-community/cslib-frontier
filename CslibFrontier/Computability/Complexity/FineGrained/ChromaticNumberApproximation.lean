/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSearchPowerTime
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.ChromaticNumber
import CslibFrontier.Computability.Complexity.FineGrained.GraphProblems

/-!
# Vertex-count lower bounds for chromatic-number approximation

A proper coloring using fewer than four colors certifies 3-colorability. A search algorithm
with approximation factor below `4/3` must return such a coloring on a 3-colorable input
whenever it succeeds. Checking the output at color bound three gives a 3-coloring decider
with the same power in the running time.

## Main definitions

* `Cslib.Complexity.ApproximatesChromaticNumberInPowerExpTime`: a time bound for returning an
  approximate coloring as a list of colors.

## Main results

* `Cslib.Complexity.chromaticNumber_approximation_power_lower_bounds`: the deterministic and
  bounded-error lower bounds at factors below `4/3`.
-/

public section

namespace Cslib.Complexity

open PromiseProblem Turing.MultiTapeTM

/-- An approximate coloring assigns bounded colors to the declared vertices, with distinct
colors on adjacent vertices. Color labels are read from the output list at their vertex's first
occurrence, defaulting to zero for a missing entry. The clock counts declared vertex entries
and bounds seed preparation and every run. -/
@[expose] def ApproximatesChromaticNumberInPowerExpTime (ρ ε p : ℝ) : Prop :=
  SearchesWithErrorInPowerExpTime Set.univ
    (fun (G : Graph) (cs : List ℕ) =>
      ∃ k : ℕ, ChromaticNumber.checkColoring (⟨G, k⟩, cs) = true ∧
        (k : ℝ) ≤ ρ * G.induced.chromaticNumber.toNat)
    encGraph (encList encNat) ε (fun G => G.vertices.length) p

private def checkThreeColors (x : Graph × List ℕ) : Bool :=
  ChromaticNumber.checkColoring (⟨x.1, 3⟩, x.2)

private theorem solvesThreeColoring_of_approximatesChromaticNumber {ρ p : ℝ} {E : ErrorModel}
    (hρ : ρ < 4 / 3) (h : ApproximatesChromaticNumberInPowerExpTime ρ E.yesErr p) :
    SolvesWithErrorInPowerExpTime (ofSet ThreeColoring) encGraph E
      (fun G => G.vertices.length) p := by
  refine SearchesWithErrorInPowerExpTime.solvesWithError h (Set.subset_univ _)
    (test := checkThreeColors) (by fun_prop [checkThreeColors]) ?_ ?_
  · intro G hG cs hcs
    obtain ⟨k, hcoloring, hbound⟩ := hcs
    have hχ : G.induced.chromaticNumber ≤ (3 : ℕ) :=
      mem_ChromaticNumber_iff_chromaticNumber_le.1 hG
    have hχ' : G.induced.chromaticNumber.toNat ≤ 3 := ENat.toNat_le_toNat hχ (by simp)
    have hk : (k : ℝ) < 4 := calc
      (k : ℝ) ≤ ρ * G.induced.chromaticNumber.toNat := hbound
      _ ≤ max ρ 0 * 3 := mul_le_mul (le_max_left _ _) (by exact_mod_cast hχ')
        (Nat.cast_nonneg _) (le_max_right _ _)
      _ < 4 := by linarith [max_lt hρ (by norm_num : (0 : ℝ) < 4 / 3)]
    have hk' : k ≤ 3 := by
      have : k < 4 := by exact_mod_cast hk
      omega
    obtain ⟨hlt, hadj⟩ := (ChromaticNumber.checkColoring_iff (⟨G, k⟩, cs)).1 hcoloring
    exact (ChromaticNumber.checkColoring_iff (⟨G, 3⟩, cs)).2
      ⟨fun v hv => (hlt v hv).trans_le hk', hadj⟩
  · intro G hG cs
    cases hcheck : checkThreeColors (G, cs)
    · rfl
    · obtain ⟨hlt, hadj⟩ := (ChromaticNumber.checkColoring_iff (⟨G, 3⟩, cs)).1 hcheck
      exact (hG (mem_KColoring_iff.2 ⟨colorOf G cs, hlt, hadj⟩)).elim

/-- Under SH and randomized SH, deterministic and bounded-error algorithms, respectively, cannot
return a coloring with approximation factor `ρ < 4/3` at any positive power below one in the
declared vertex count, with polynomial overhead in the graph encoding length. -/
theorem chromaticNumber_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : ρ < 4 / 3) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesChromaticNumberInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesChromaticNumberInPowerExpTime ρ (1 / 3) p) := by
  constructor
  · intro hSH happrox
    exact hSH.not_decidableInPowerExpTime_ThreeColoring_vertices hp hp'
      (solvesWithErrorInPowerExpTime_deterministic_iff.1
        (solvesThreeColoring_of_approximatesChromaticNumber (E := ErrorModel.deterministic) hρ
          happrox))
  · intro hrSH happrox
    exact hrSH.not_solvesWithErrorInPowerExpTime_ThreeColoring_vertices hp hp'
      (solvesThreeColoring_of_approximatesChromaticNumber (E := ErrorModel.bounded) hρ happrox)

end Cslib.Complexity
