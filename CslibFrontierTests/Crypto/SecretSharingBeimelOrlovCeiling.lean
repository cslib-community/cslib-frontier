/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.BeimelOrlovCeiling
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.VamosLowerBounds

/-!
# Beimel–Orlov Linear Ceiling: Client Tests

Exercises the public surface of
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.BeimelOrlovCeiling` on concrete
access structures:

1. Edge-case single-party sharing (`n = 1`, `AccessStructure.all (Fin 1)`): diagonal-inclusive
   `boVecLE 3` yields a secret-sharing polymatroid with `shareRatio ≤ 4` and `1 / 4 ≤ infoRate`.
2. Five-party majority threshold (`n = 5`, `AccessStructure.threshold (Fin 5) 3`):
   `beimel_orlov_linear_ceiling` gives `shareRatio ≤ 20`, `1 / 20 ≤ infoRate`, `4`-subset pullbacks
   in `SubspaceRankCone 4 ⊆ AlmostEntropicCone 4`, nonnegativity of Ingleton, Zhang–Yeung, and
   Matúš's first/second families, and `5`-subset `kinserExpr (by decide : 4 ≤ 5)`.
3. Seven-party Vámos port `vamosV6Access`: simultaneous lower bound `19 / 17 ≤ shareRatio`
   (`VamosLowerBounds`) and universal Beimel–Orlov ceiling `shareRatio ≤ 28` on a concrete
   secret-sharing polymatroid whose `4`-subset pullbacks lie in `SubspaceRankCone 4` and whose
   `5`-subset pullbacks obey Kinser's `I_5`.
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
  have hsr := boVecLE_shareRatio_le (by decide : 0 < 1) (by norm_num : (1 : ℝ) ≤ 3) Γ
  refine ⟨pairSumVecLE_mem_subspaceRankCone 1,
    boVecLE_isSecretSharingPolymatroid (by norm_num : (1 : ℝ) ≤ 3) hempty, ?_, ?_⟩
  · norm_num at hsr; exact hsr.1
  · norm_num at hsr; simpa [one_div] using hsr.2

/-- Majority threshold `threshold (Fin 5) 3` (`n = 5`): direct nonnegativity of Ingleton,
`SubspaceRankCone 4` / `AlmostEntropicCone 4` pullbacks, and `kinserExpr (by decide : 4 ≤ 5)`
on `boVecLE 3`. -/
example (f4 : Fin 4 → Finset (Fin 6)) (f5 : Fin 5 → Finset (Fin 6))
    (A B C D : Finset (Fin 6)) :
    let Γ := AccessStructure.threshold (Fin 5) 3
    let h := boVecLE 3 Γ
    (fun S : Finset (Fin 4) => h (S.biUnion f4)) ∈ SubspaceRankCone 4 ∧
      (fun S : Finset (Fin 4) => h (S.biUnion f4)) ∈ AlmostEntropicCone 4 ∧
      0 ≤ ingletonExpr h C D A B ∧
      0 ≤ kinserExpr (by decide : 4 ≤ 5) (fun S => h (S.biUnion f5)) := by
  intro Γ h
  have hempty : ¬ Γ.authorized ∅ := by simp [Γ, AccessStructure.threshold]
  exact ⟨boVec3_pullback4_mem_subspaceRankCone hempty f4,
    boVec3_pullback4_mem_almostEntropic hempty f4,
    boVec3_ingleton_nonneg Γ A B C D,
    boVec3_kinserExpr_five_nonneg Γ f5⟩

/-- Universal master ceiling `beimel_orlov_linear_ceiling` instantiated on `threshold (Fin 5) 3`:
witnesses `shareRatio ≤ 20`, `1 / 20 ≤ infoRate`, all `4`-variable Zhang–Yeung and Matúš
inequalities, and Kinser's `5`-subspace inequality `I_5`. -/
example :
    let Γ := AccessStructure.threshold (Fin 5) 3
    ∃ h : Finset (Fin 6) → ℝ,
      IsSecretSharingPolymatroid Γ h ∧
      shareRatio (by decide : 0 < 5) h ≤ 20 ∧
      (1 : ℝ) / 20 ≤ infoRate (by decide : 0 < 5) h ∧
      (∀ f : Fin 4 → Finset (Fin 6),
        (fun S => h (S.biUnion f)) ∈ SubspaceRankCone 4 ∧
          (fun S => h (S.biUnion f)) ∈ AlmostEntropicCone 4) ∧
      (∀ A B C D : Finset (Fin 6),
        0 ≤ zhangYeungExpr h A B C D ∧
        ∀ s : ℕ, 0 ≤ matusFirstExpr s h A B C D ∧ 0 ≤ matusSecondExpr s h A B C D) ∧
      (∀ f : Fin 5 → Finset (Fin 6),
        0 ≤ kinserExpr (by decide : 4 ≤ 5) (fun S => h (S.biUnion f))) := by
  intro Γ
  have hnt : Γ.IsNontrivial := ⟨by simp [Γ, AccessStructure.threshold], by
    simp [Γ, AccessStructure.threshold]⟩
  obtain ⟨h, hss, hsr, hir, hsub, _, hns, hk5⟩ :=
    beimel_orlov_linear_ceiling (by decide : 0 < 5) hnt
  refine ⟨h, hss, by norm_num at hsr; exact hsr, by norm_num at hir; exact hir, hsub,
    fun A B C D => ⟨(hns A B C D).2.1, fun s => (hns A B C D).2.2 s⟩, hk5⟩

/-- Interaction between Vámos lower bounds (`VamosLowerBounds`) and the universal Beimel–Orlov
linear ceiling on `vamosV6Access` (`n = 7`, `shareRatio ≤ 28`). -/
example :
    ∃ h : Finset (Fin 8) → ℝ,
      IsSecretSharingPolymatroid vamosV6Access h ∧
      shareRatio (by decide : 0 < 7) h ≤ 28 ∧
      (∀ f : Fin 4 → Finset (Fin 8),
        (fun S => h (S.biUnion f)) ∈ AlmostEntropicCone 4) ∧
      (∀ f : Fin 5 → Finset (Fin 8),
        0 ≤ kinserExpr (by decide : 4 ≤ 5) (fun S => h (S.biUnion f))) := by
  obtain ⟨h, hss, hsr, _, hsub, _, _, hk5⟩ :=
    beimel_orlov_linear_ceiling (by decide : 0 < 7) (vamosPortAccess_isNontrivial (Equiv.swap 2 7))
  exact ⟨h, hss, by norm_num at hsr; exact hsr, fun f => (hsub f).2, hk5⟩

end CslibFrontierTests.Crypto.SecretSharingBeimelOrlovCeiling
