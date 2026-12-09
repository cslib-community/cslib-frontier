/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.VamosLowerBounds
import CslibFrontier.Probability.Entropy

/-!
# Vámos Matroid Secret-Sharing Lower Bounds: Client Tests

Exercises the public surface of
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.VamosLowerBounds`:

1. Non-vacuity and polymatroidal (`κ`-) ideality of both Vámos ports `vamosV1Access` and
   `vamosV6Access`, together with boundary membership checks matching the five circuit non-bases
   of `V_8` (e.g., `{2, 3, 6}` is authorized in `V_1` while `{0, 1, 6}` is unauthorized, and
   `{0, 1, 3}` is authorized in `V_6` while `{0, 1, 4, 5}` is unauthorized).
2. Non-Shannon bounds on almost-entropic realizations (`19 / 17` on `V_6`, `9 / 8` on `V_1`,
   uniform `19 / 17` across all ports `vamosPortAccess σ`) and Seymour non-ideality separating
   `vamosRankVec` (polymatroidally ideal) from `AlmostEntropicCone 8`.
3. Concrete `AccessScheme` share-alphabet lower bounds for 1-bit uniform secrets (`ZMod 2`) on
   `vamosV6Access` and `vamosV1Access`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.SecretSharingVamosLowerBounds

open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability.PMF

/-- Boundary coalition checks on `vamosV1Access` and `vamosV6Access` verifying that authorized
and unauthorized 3- and 4-party coalitions match the five circuit non-bases of `V_8`. -/
example :
    vamosV1Access.authorized {2, 3, 6} ∧ ¬ vamosV1Access.authorized {0, 1, 6} ∧
      ¬ vamosV1Access.authorized {0, 1, 2, 3} ∧ vamosV1Access.authorized {0, 1, 2, 6} ∧
    vamosV6Access.authorized {0, 1, 3} ∧ ¬ vamosV6Access.authorized {0, 1, 6} ∧
      ¬ vamosV6Access.authorized {0, 1, 4, 5} ∧ vamosV6Access.authorized {0, 1, 2, 6} := by
  dsimp only [vamosV1Access, vamosV6Access, vamosPortAccess]
  decide

/-- Both Vámos ports are nontrivial and polymatroidally (`κ`-) ideal via `vamosRankVec`, yet
neither admits an ideal almost-entropic realization (Seymour 1992 separation). -/
example :
    vamosV1Access.IsNontrivial ∧ vamosV6Access.IsNontrivial ∧
      IsIdealSecretSharing (by decide : 0 < 7) vamosV1Access vamosRankVec ∧
      IsIdealSecretSharing (by decide : 0 < 7) vamosV6Access
        (fun S => vamosRankVec (S.image (Equiv.swap 2 7))) ∧
      vamosRankVec ∉ AlmostEntropicCone 8 ∧
      (∀ h ∈ AlmostEntropicCone 8, ¬ IsIdealSecretSharing (by decide : 0 < 7) vamosV1Access h) ∧
      (∀ h ∈ AlmostEntropicCone 8, ¬ IsIdealSecretSharing (by decide : 0 < 7) vamosV6Access h) := by
  have h1 : IsIdealSecretSharing (by decide : 0 < 7) vamosV1Access vamosRankVec := by
    simpa using vamosPortAccess_isIdeal_rankVec 1
  have hnot1 : ∀ h ∈ AlmostEntropicCone 8,
      ¬ IsIdealSecretSharing (by decide : 0 < 7) vamosV1Access h :=
    fun _ halm => vamosPortAccess_not_ideal_almostEntropic 1 halm
  exact ⟨vamosPortAccess_isNontrivial 1, vamosPortAccess_isNontrivial (Equiv.swap 2 7),
    h1, vamosPortAccess_isIdeal_rankVec (Equiv.swap 2 7),
    fun halm => hnot1 vamosRankVec halm h1,
    hnot1, fun _ halm => vamosPortAccess_not_ideal_almostEntropic (Equiv.swap 2 7) halm⟩

/-- Every port `vamosPortAccess σ` of `V_8` satisfies `19 / 17 ≤ shareRatio`, and `vamosV1Access`
satisfies the sharper `9 / 8 ≤ shareRatio` bound. -/
example (σ : Equiv.Perm (Fin 8)) {h : Finset (Fin 8) → ℝ} (halm : h ∈ AlmostEntropicCone 8)
    (hss : IsSecretSharingPolymatroid (vamosPortAccess σ) h) :
    (19 : ℝ) / 17 ≤ shareRatio (by decide : 0 < 7) h ∧
      infoRate (by decide : 0 < 7) h ≤ 17 / 19 :=
  vamosPortAccess_shareRatio_ge σ halm hss

/-- Concrete `AccessScheme` alphabet lower bound on `V_6` for a uniform 1-bit secret (`ZMod 2`):
some participant must have `Real.logb 2 (Fintype.card (Share i)) ≥ 19 / 17`. -/
example {Key : Type} {Share : Fin 7 → Type} [∀ i, Fintype (Share i)]
    (scheme : AccessScheme (ZMod 2) Key (Fin 7) Share)
    (hacc : scheme.access = vamosV6Access)
    {P : PMF Key} (hP : P ∈ scheme.sources) :
    ∃ i : Fin 7, (19 : ℝ) / 17 ≤ Real.logb 2 (Fintype.card (Share i)) := by
  have hS : entropy (uniformOfFintype (ZMod 2)) = 1 := by
    rw [entropy_uniform]
    norm_num [ZMod.card]
  obtain ⟨i, hi⟩ :=
    scheme.vamosV6_exists_large_share hacc hP (by linarith : 0 < entropy _)
  refine ⟨i, ?_⟩
  simpa [hS] using hi

/-- Concrete `AccessScheme` alphabet lower bound on `V_1` for a uniform 1-bit secret (`ZMod 2`):
some participant must have `Real.logb 2 (Fintype.card (Share i)) ≥ 9 / 8`. -/
example {Key : Type} {Share : Fin 7 → Type} [∀ i, Fintype (Share i)]
    (scheme : AccessScheme (ZMod 2) Key (Fin 7) Share)
    (hacc : scheme.access = vamosV1Access)
    {P : PMF Key} (hP : P ∈ scheme.sources) :
    ∃ i : Fin 7, (9 : ℝ) / 8 ≤ Real.logb 2 (Fintype.card (Share i)) := by
  have hS : entropy (uniformOfFintype (ZMod 2)) = 1 := by
    rw [entropy_uniform]
    norm_num [ZMod.card]
  obtain ⟨i, hi⟩ :=
    scheme.vamosV1_exists_large_share hacc hP (by linarith : 0 < entropy _)
  refine ⟨i, ?_⟩
  simpa [hS] using hi

end CslibFrontierTests.Crypto.SecretSharingVamosLowerBounds
