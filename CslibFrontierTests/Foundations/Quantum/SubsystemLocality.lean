/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.SubsystemLocality
public import CslibFrontierTests.Foundations.Quantum.GeometricLocality
public import CslibFrontierTests.Foundations.Quantum.SubsystemCode

/-!
# Client Witnesses for `SubsystemLocality`

Concrete finite-dimensional witnesses exercising `LocalSubsystemCode.ofOpenBoundary`,
`LocalStabilizerCode.toLocalSubsystemCode`, `subsystem_bravyi_terhal_distance_bound`,
`isBareCorrectable_toricBox`, `bravyi_subsystem_tradeoff_nat`, `bravyi_subsystem_tradeoff_2d`,
and `bravyi_subsystem_tradeoff` on both the 2×2 Bacon–Shor `[[4, 1, 1, 2]]` non-stabilizer
subsystem code and the embedded `[[4, 2, 2]]` local stabilizer code.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.SubsystemLocality

open Cslib.Quantum
open CslibFrontierTests.Foundations.Quantum.GeometricLocality
open CslibFrontierTests.Foundations.Quantum.SubsystemCode

/-- Embedding of the 2×2 Bacon–Shor `[[4, 1, 1, 2]]` non-stabilizer subsystem code onto the `2 × 2`
grid (`r = 1`, `ρ = 1`). -/
@[expose] def baconShor4Local2D : LocalSubsystemCode 2 2 1 1 4 :=
  LocalSubsystemCode.ofOpenBoundary baconShor4 baconShor4Gens rfl
    (fun q => ![⟨q.val / 2, by omega⟩, ⟨q.val % 2, by omega⟩])
    (fun x => by
      have hcard : ∀ y : Fin 2 → Fin 2,
          (Finset.univ.filter fun q : Fin 4 =>
            (![⟨q.val / 2, by omega⟩, ⟨q.val % 2, by omega⟩] : Fin 2 → Fin 2) = y).card ≤ 1 := by
        decide
      exact hcard x)
    (fun _ _ u _ v _ => by
      have hdist : ∀ a b : Fin 4,
          openLinfDist
            (![⟨a.val / 2, by omega⟩, ⟨a.val % 2, by omega⟩] : Fin 2 → Fin 2)
            (![⟨b.val / 2, by omega⟩, ⟨b.val % 2, by omega⟩] : Fin 2 → Fin 2) ≤ 1 := by
        decide
      exact hdist u v)

/-- 2D subsystem Bravyi–Terhal and Bravyi (2011) tradeoff witnesses on the non-stabilizer
2×2 Bacon–Shor local subsystem code. -/
theorem baconShor4_2d_subsystem_locality_witness :
    0 < bravyiSubsystemConst 2 1 1 ∧
      2 ≤ 1 * (2 * 1 + 1) * 2 ^ (2 - 1) ∧
      baconShor4Local2D.code.logicalDim * 2 ≤ bravyiSubsystemConst 2 1 1 * 4 ∧
      (baconShor4Local2D.code.logicalDim : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / ((2 - 1 : ℕ) : ℝ)) ≤
        ((1 * (2 * 2 * 1 + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((2 - 1 : ℕ) : ℝ)) *
          ((8 * 2 * (1 + 1) : ℕ) : ℝ) * (4 : ℝ) := by
  have hBS := baconShor4_subsystem_witness
  have hk : 0 < baconShor4Local2D.code.logicalDim := hBS.2.1
  have hD : baconShor4Local2D.code.HasDistance 2 := hBS.2.2.2.2.1
  exact ⟨by dsimp [bravyiSubsystemConst]; omega,
    subsystem_bravyi_terhal_distance_bound baconShor4Local2D hk hD,
    bravyi_subsystem_tradeoff_2d baconShor4Local2D hD,
    bravyi_subsystem_tradeoff baconShor4Local2D le_rfl hD⟩

/-- Canonical stabilizer-to-subsystem embedding (`toLocalSubsystemCode`) and non-empty
`isBareCorrectable_toricBox` witness. -/
theorem stabilizer_to_subsystem_locality_witness :
    let sub422 := code422Local2D.toLocalSubsystemCode
    sub422.code.logicalDim = code422Local2D.code.logicalDim ∧
      ∃ C : LocalSubsystemCode 1 2 0 1 2,
        (C.qubitsIn (toricBox (fun _ => (0 : Fin 2)) 1)).Nonempty ∧
        C.code.IsBareCorrectable (C.qubitsIn (toricBox (fun _ => (0 : Fin 2)) 1)) := by
  intro sub422
  refine ⟨code422Local2D.code.toSubsystemCode_logicalDim, ?_⟩
  rcases toricBox_correctability_witness with ⟨C, hne, hcorr⟩
  refine ⟨C.toLocalSubsystemCode, hne, ?_⟩
  exact C.code.toSubsystemCode_isBareCorrectable_iff _ |>.mpr hcorr

end CslibFrontierTests.Foundations.Quantum.SubsystemLocality
