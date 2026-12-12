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
`HasSmallSetBoundaryExpansionX`, the tight `2 * β = dZ` / `2 * β = dX` boundary of
`hasSmallSetBoundaryExpansionZ_of_hasSoundnessZ` and
`hasSmallSetBoundaryExpansionX_of_hasSoundnessX` on the `[[4, 2, 2]]` CSS code, the
soundness-vs-small-set-expansion separation family `soundnessSeparationCSSCode`, soundness-free
Markov concentration (`one_sub_le_sum_diagProbZ_lowSyndromeSetZ`,
`one_sub_le_sum_diagProbX_lowSyndromeSetX`), and the ABN22 low-syndrome clustering theorems
(`exists_smallSet_clustersZ`, `exists_smallSet_clustersX`).
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.SmallSetExpansion

open Cslib.Quantum Finset Matrix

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
  refine ⟨soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionZ (k := 4),
    soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionX (k := 4),
    fun h => ?_, fun h => ?_⟩
  · have hle : (3 / 4 : ℝ) ≤ 2 / (4 : ℝ) :=
      soundnessSeparationCSSCode_soundnessZ_le (k := 4) (by omega) h
    linarith
  · have hle : (3 / 4 : ℝ) ≤ 2 / (4 : ℝ) :=
      soundnessSeparationCSSCode_soundnessX_le (k := 4) (by omega) h
    linarith

/-- Soundness-free Markov concentration and ABN22 clustering (`β = 2`, `r = 1`, `γ = 1`) on
`soundnessSeparationCSSCode 4`, evaluated on a zero-energy CSS ground state `ρ` where the Markov
lower bound equals `1 > 0` in both the `Z`- and `X`-bases. -/
theorem smallSet_clustering_and_markov_witness :
    let C := soundnessSeparationCSSCode 4
    (∃ ρ : Matrix (Fin (2 * 4) → Bool) (Fin (2 * 4) → Bool) ℂ,
      IsDensityMatrix ρ ∧
      C.toCheckHamiltonian.energy ρ = 0 ∧
      1 - ((4 + 4 : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ / (1 / 2 : ℝ) = 1 ∧
      1 - ((4 + 4 : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ / (1 / 2 : ℝ) ≤
        ∑ z ∈ C.lowSyndromeSetZ (1 / 2), diagProbZ ρ z ∧
      1 - ((4 + 4 : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ / (1 / 2 : ℝ) ≤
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
  intro C
  obtain ⟨ρ, hρ, hE⟩ := C.toCheckHamiltonian_frustrationFree.exists_zero_energy_densityMatrix
  have hExpZ : C.HasSmallSetBoundaryExpansionZ 2 1 :=
    soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionZ (k := 4)
  have hExpX : C.HasSmallSetBoundaryExpansionX 2 1 :=
    soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionX (k := 4)
  refine ⟨⟨ρ, hρ, hE, ?_,
      C.one_sub_le_sum_diagProbZ_lowSyndromeSetZ hρ (by norm_num),
      C.one_sub_le_sum_diagProbX_lowSyndromeSetX hρ (by norm_num)⟩,
    by simpa only [Nat.cast_one] using
      C.exists_smallSet_clustersZ (r := 1) hExpZ zero_lt_one (by omega),
    by simpa only [Nat.cast_one] using
      C.exists_smallSet_clustersX (r := 1) hExpX zero_lt_one (by omega)⟩
  rw [hE]
  norm_num

/-- Tight `2 * β = dZ` / `2 * β = dX` boundary witness for
`hasSmallSetBoundaryExpansionZ_of_hasSoundnessZ` and
`hasSmallSetBoundaryExpansionX_of_hasSoundnessX` on the `[[4, 2, 2]]` CSS code
(`dZ = dX = 2`, `β = 1`, `sZ = sX = 4`, giving rate `4 · 1 / 4 = 1`). -/
theorem soundness_to_smallSet_tight_boundary_witness :
    let C : CSSCode 4 1 1 :=
      { hx := fun _ _ => true, hz := fun _ _ => true, orth := fun _ _ => by decide }
    C.HasDistanceZ 2 ∧
      C.HasSoundnessZ 4 ∧
      C.HasSmallSetBoundaryExpansionZ 1 1 ∧
      C.HasSmallSetBoundaryExpansionX 1 1 := by
  intro C
  have hDZ : C.HasDistanceZ 2 := by
    intro z hz hnot
    have hne : z ≠ 0 := fun h => hnot (h ▸ C.stabX.zero_mem)
    have hsyn : C.hz *ᵥ z = 0 := Cslib.Code.mem_parityCheckCode.mp hz
    exact (by decide : ∀ v : Fin 4 → Bool, v ≠ 0 → C.hz *ᵥ v = 0 → 2 ≤ hammingNorm v) z hne hsyn
  have hSZ : C.HasSoundnessZ 4 := by
    intro z
    by_cases hz : z ∈ C.codeZ
    · rw [(codeDist_eq_zero_iff C.codeZ z).mpr hz]
      simp only [Nat.cast_zero, mul_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hnz : C.hz *ᵥ z ≠ 0 := fun h => hz (Cslib.Code.mem_parityCheckCode.mpr h)
      have hflip : C.hz *ᵥ (z + Pi.single 0 true) = 0 ∧
          hammingDist z (z + Pi.single 0 true) ≤ 1 ∧ hammingNorm (C.hz *ᵥ z) = 1 :=
        (by decide : ∀ v : Fin 4 → Bool, C.hz *ᵥ v ≠ 0 →
          C.hz *ᵥ (v + Pi.single 0 true) = 0 ∧
            hammingDist v (v + Pi.single 0 true) ≤ 1 ∧ hammingNorm (C.hz *ᵥ v) = 1) z hnz
      have hcd : codeDist C.codeZ z ≤ 1 :=
        (codeDist_le C.codeZ (Cslib.Code.mem_parityCheckCode.mpr hflip.1)).trans hflip.2.1
      have hcd_r : (codeDist C.codeZ z : ℝ) ≤ 1 := by exact_mod_cast hcd
      rw [hflip.2.2, Nat.cast_one, Nat.cast_ofNat]
      linarith
  have hrate : (4 : ℝ) * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 := by norm_num
  have hExpZ : C.HasSmallSetBoundaryExpansionZ 1 1 :=
    hrate ▸ C.hasSmallSetBoundaryExpansionZ_of_hasSoundnessZ (by omega) hDZ (by omega : 2 * 1 ≤ 2)
      hSZ
  have hExpX : C.HasSmallSetBoundaryExpansionX 1 1 :=
    hrate ▸ C.hasSmallSetBoundaryExpansionX_of_hasSoundnessX (by omega) hDZ (by omega : 2 * 1 ≤ 2)
      hSZ
  exact ⟨hDZ, hSZ, hExpZ, hExpX⟩

end CslibFrontierTests.Foundations.Quantum.SmallSetExpansion
