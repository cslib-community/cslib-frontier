/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.HPV.BlockTrajectory

/-!
# Tests for `BlockTrajectory`
-/

namespace CslibFrontierTests.Computability.Complexity.HPV.BlockTrajectory

open Cslib.Complexity.HPV

/-- Non-vacuous check of `hybridSavitchHPVEnvelope_div_logb_le` at `t = 16`. -/
example :
    hybridSavitchHPVEnvelope 16 (16 / Real.logb 2 16) ≤
      16 * Real.logb 2 (Real.logb 2 16) / Real.logb 2 16 :=
  hybridSavitchHPVEnvelope_div_logb_le (by norm_num)

/-- Concrete 1-epoch, 1-tape `EpochSystem` verifying `contraction_liveFactorGraph` counts the
unique accepting witness (`w 0 = true`) on the zero schedule. -/
example :
    let S : EpochSystem 1 1 Bool Bool Bool :=
      { initControl := false
        blankBlock := false
        stepEpoch := fun _ we _ win =>
          { nextControl := we
            shift := fun _ => 0
            outWindow := win }
        isAccept := id }
    let τ : Turing.MultiTapePTM.Schedule 1 1 := fun _ _ => 0
    let code : Bool → Fin 1 → Bool := fun b _ => b
    (S.liveFactorGraph τ code code).contraction = 1 := by
  intro S τ code
  have hinj : Function.Injective code := fun a b h => congrFun h 0
  rw [S.contraction_liveFactorGraph τ hinj hinj]
  have hfilt :
      (Finset.univ.filter fun w : Fin 1 → Bool => S.accepts w = true ∧ S.trajectory w = τ) =
        {fun _ => true} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hacc, _⟩
      funext i
      fin_cases i
      simpa [S, EpochSystem.accepts, EpochSystem.runUpTo, EpochSystem.stepGlobal] using hacc
    · rintro rfl
      refine ⟨rfl, ?_⟩
      funext e head
      fin_cases e
      rfl
  rw [hfilt, Finset.card_singleton]

end CslibFrontierTests.Computability.Complexity.HPV.BlockTrajectory
