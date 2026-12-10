/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.BeimelOrlovCeiling

/-!
# Beimel–Orlov Linear Ceiling: Client Tests

Boundary tests for
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.BeimelOrlovCeiling`:

1. `n = 1` with `AccessStructure.all (Fin 1)`: checks `pairSumVecLE 1 ∈ SubspaceRankCone 2`,
   `IsSecretSharingPolymatroid`, and the tightened `boVecLE_shareRatio_le` bound at `c = 3`
   (`shareRatio ≤ 4` and `1 / 4 ≤ infoRate`).
2. `n = 1` with `¬ Γ.authorized Finset.univ` (`AccessStructure.threshold (Fin 1) 2`, where
   strictly off-diagonal `pairsLT` / `boVec_shareRatio_le` cannot apply): exercises
   `boVecLE_shareRatio_le` at fractional `0 < c = 1 / 2 < 1` (`shareRatio ≤ 3 / 2`) and
   `beimel_orlov_linear_ceiling` without requiring `Γ.authorized Finset.univ`, checking
   `4`-subset `SubspaceRankCone 4` pullbacks, `ingletonExpr`, and `kinserExpr (4 ≤ 5)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.SecretSharingBeimelOrlovCeiling

open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability.PMF

/-- Edge-case `n = 1` check: `pairsLE 1` includes the diagonal `(0, 0)` (`pairSumVecLE`),
yielding `shareRatio ≤ 4` and `1 / 4 ≤ infoRate` on `AccessStructure.all (Fin 1)`. -/
example :
    let Γ := AccessStructure.all (Fin 1)
    let h := boVecLE 3 Γ
    pairSumVecLE 1 ∈ SubspaceRankCone 2 ∧
      IsSecretSharingPolymatroid Γ h ∧
      shareRatio (by decide : 0 < 1) h ≤ 4 ∧
      (1 : ℝ) / 4 ≤ infoRate (by decide : 0 < 1) h := by
  intro Γ h
  have hempty : ¬ Γ.authorized ∅ := by simp [Γ, AccessStructure.all]
  have hsr := boVecLE_shareRatio_le (by decide : 0 < 1) (by norm_num : (0 : ℝ) < 3) Γ
  refine ⟨pairSumVecLE_mem_subspaceRankCone 1,
    boVecLE_isSecretSharingPolymatroid (by norm_num : (1 : ℝ) ≤ 3) hempty, ?_, ?_⟩
  · norm_num at hsr; exact hsr.1
  · norm_num at hsr; simpa [one_div] using hsr.2

/-- Boundary test for `n = 1` and `¬ Γ.authorized Finset.univ` (`AccessStructure.threshold
(Fin 1) 2`): exercises `boVecLE_shareRatio_le` at `0 < c = 1 / 2 < 1` (`shareRatio ≤ 3 / 2`) and
`beimel_orlov_linear_ceiling` with only `¬ Γ.authorized ∅` (`4`-variable pullbacks and
`kinserExpr (by decide : 4 ≤ 5)`). -/
example (f5 : Fin 5 → Finset (Fin 2)) :
    let Γ := AccessStructure.threshold (Fin 1) 2
    shareRatio (by decide : 0 < 1) (boVecLE (1 / 2) Γ) ≤ (3 : ℝ) / 2 ∧
      ∃ h : Finset (Fin 2) → ℝ,
        IsSecretSharingPolymatroid Γ h ∧
        shareRatio (by decide : 0 < 1) h ≤ 4 ∧
        (1 : ℝ) / 4 ≤ infoRate (by decide : 0 < 1) h ∧
        0 ≤ kinserExpr (by decide : 4 ≤ 5) (fun S => h (S.biUnion f5)) := by
  intro Γ
  have hempty : ¬ Γ.authorized ∅ := by simp [Γ, AccessStructure.threshold]
  have hfrac :=
    boVecLE_shareRatio_le (by decide : 0 < 1) (by norm_num : (0 : ℝ) < 1 / 2) Γ
  norm_num at hfrac
  obtain ⟨h, hss, hsr, hir, _, _, _, hk5⟩ :=
    beimel_orlov_linear_ceiling (by decide : 0 < 1) hempty
  norm_num at hsr hir
  exact ⟨hfrac.1, h, hss, hsr, by simpa [one_div] using hir, hk5 f5⟩

end CslibFrontierTests.Crypto.SecretSharingBeimelOrlovCeiling
