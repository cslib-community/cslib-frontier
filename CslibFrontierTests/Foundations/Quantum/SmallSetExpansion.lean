/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.SmallSetExpansion
import Mathlib.Tactic.Linarith

/-!
# Client Witnesses for `SmallSetExpansion`

Concrete finite-dimensional witnesses exercising `HasSmallSetBoundaryExpansionZ`,
`HasSmallSetBoundaryExpansionX`, the soundness-vs-small-set-expansion separation family
`soundnessSeparationCSSCode`, soundness-free Markov concentration
(`one_sub_le_sum_diagProbZ_lowSyndromeSetZ`, `one_sub_le_sum_diagProbX_lowSyndromeSetX`),
and the ABN22 low-syndrome clustering theorems (`exists_smallSet_clustersZ`,
`exists_smallSet_clustersX`).
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.SmallSetExpansion

open Cslib.Quantum Finset

/-- On `soundnessSeparationCSSCode 4` (an 8-qubit CSS code), small-set boundary expansion holds at
radius `β = 2` with unit rate `γ = 1` in both sectors, while global `Z`/`X`-soundness cannot exceed
`1 / 2` (in particular, `¬ HasSoundnessZ (3 / 4)`). -/
theorem soundnessSeparation_witness :
    let C := soundnessSeparationCSSCode 4
    C.HasSmallSetBoundaryExpansionZ 2 1 ∧
      C.HasSmallSetBoundaryExpansionX 2 1 ∧
      ¬ C.HasSoundnessZ (3 / 4) ∧
      ¬ C.HasSoundnessX (3 / 4) := by
  intro C
  refine ⟨soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionZ (k := 4) (by omega),
    soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionX (k := 4) (by omega),
    fun h => ?_, fun h => ?_⟩
  · have hle : (3 / 4 : ℝ) ≤ 2 / (4 : ℝ) :=
      soundnessSeparationCSSCode_soundnessZ_le (k := 4) (by omega) h
    linarith
  · have hle : (3 / 4 : ℝ) ≤ 2 / (4 : ℝ) :=
      soundnessSeparationCSSCode_soundnessX_le (k := 4) (by omega) h
    linarith

/-- Soundness-free Markov concentration and ABN22 clustering (`β = 2`, `r = 1`, `γ = 1`) on
`soundnessSeparationCSSCode 4` and `|0^8⟩⟨0^8|`. -/
theorem smallSet_clustering_and_markov_witness :
    let C := soundnessSeparationCSSCode 4
    let ρ := pureState (ket (0 : Fin (2 * 4) → Bool))
    (1 - ((4 + 4 : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ / (1 / 2 : ℝ) ≤
        ∑ z ∈ C.lowSyndromeSetZ (1 / 2), diagProbZ ρ z) ∧
      (1 - ((4 + 4 : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ / (1 / 2 : ℝ) ≤
        ∑ x ∈ C.lowSyndromeSetX (1 / 2), diagProbX ρ x) ∧
      (∃ (T : ℕ) (K : Fin T → Finset (Fin (2 * 4) → Bool)),
        0 < T ∧
        Finset.univ.biUnion K = C.lowSyndromeSetZ (1 * (1 : ℝ) / 2) ∧
        (∀ i j : Fin T, i ≠ j → Disjoint (K i) (K j)) ∧
        (∀ i j : Fin T, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, 2 < hammingDist x y) ∧
        (∀ i : Fin T,
          #(K i) ≤ Nat.card C.stabX * #{e : Fin (2 * 4) → Bool | hammingNorm e ≤ 1})) ∧
      (∃ (T : ℕ) (K : Fin T → Finset (Fin (2 * 4) → Bool)),
        0 < T ∧
        Finset.univ.biUnion K = C.lowSyndromeSetX (1 * (1 : ℝ) / 2) ∧
        (∀ i j : Fin T, i ≠ j → Disjoint (K i) (K j)) ∧
        (∀ i j : Fin T, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, 2 < hammingDist x y) ∧
        (∀ i : Fin T,
          #(K i) ≤ Nat.card C.stabZ * #{e : Fin (2 * 4) → Bool | hammingNorm e ≤ 1})) := by
  intro C ρ
  have hρ : IsDensityMatrix ρ := isDensityMatrix_pureState (norm_ket _)
  have hExpZ : C.HasSmallSetBoundaryExpansionZ 2 1 :=
    soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionZ (k := 4) (by omega)
  have hExpX : C.HasSmallSetBoundaryExpansionX 2 1 :=
    soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionX (k := 4) (by omega)
  exact ⟨C.one_sub_le_sum_diagProbZ_lowSyndromeSetZ hρ (by norm_num),
    C.one_sub_le_sum_diagProbX_lowSyndromeSetX hρ (by norm_num),
    by simpa only [Nat.cast_one] using
      C.exists_smallSet_clustersZ (r := 1) hExpZ zero_lt_one (by omega),
    by simpa only [Nat.cast_one] using
      C.exists_smallSet_clustersX (r := 1) hExpX zero_lt_one (by omega)⟩

end CslibFrontierTests.Foundations.Quantum.SmallSetExpansion
