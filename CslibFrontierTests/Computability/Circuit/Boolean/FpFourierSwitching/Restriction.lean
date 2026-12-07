/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.Restriction

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.Restriction`
-/

namespace Cslib.Circuits.Boolean.FpFourierSwitching.Tests

open Finset

/-- Concrete count of `𝔽_3` restrictions on `4` variables with `2` free coordinates:
`C(4, 2) * 3 ^ 2 = 54`. -/
example : #(withFree 3 4 2) = 54 := by
  rw [card_withFree]
  decide

/-- Concrete two-stage double counting on `𝔽_3^3` from `ℓ₁ = 2` to `ℓ₂ = 1` for an arbitrary
predicate. -/
example (P : FpRestrict 3 3 → Prop) [DecidablePred P] :
    ∑ ρ₁ ∈ withFree 3 3 2, #((withFreeExt ρ₁ 1).filter P) =
      2 * #((withFree 3 3 1).filter P) := by
  simpa using sum_card_filter_withFreeExt (p := 3) (n := 3) (ℓ₁ := 2) (ℓ₂ := 1) (by decide) P

/-- Concrete `(J, z)`-to-`withFree` bridge on `𝔽_3^3` with `1` free variable. -/
example (P : FpRestrict 3 3 → Prop) [DecidablePred P] :
    ∑ J ∈ (univ : Finset (Fin 3)).powersetCard 1,
      #(univ.filter fun z : Fin 3 → ZMod 3 => P (outside J z)) =
      3 * #((withFree 3 3 1).filter P) := by
  simpa using sum_card_filter_outside (p := 3) (n := 3) 1 P

/-- Concrete `fill` / `outside` boundary check on `𝔽_3^2`: free coordinate `0` takes `x`, fixed
coordinate `1` takes `z`. -/
example :
    fill (outside ({(0 : Fin 2)} : Finset (Fin 2)) (fun _ => (2 : ZMod 3)))
        (fun _ => (1 : ZMod 3)) 0 = (1 : ZMod 3) ∧
      fill (outside ({(0 : Fin 2)} : Finset (Fin 2)) (fun _ => (2 : ZMod 3)))
        (fun _ => (1 : ZMod 3)) 1 = (2 : ZMod 3) := by
  decide

/-- Concrete `card_filter_withFree_step` exercise without `B₁ ⊆ withFree p n ℓ₁`: taking
`B₁ = {fun _ => some 0}` (0 free coords, outside `withFree 2 2 1`) and `P` requiring both
coordinates fixed to `0` (`M = 2, G₁ = 1, G₂ = 1`). -/
example :
    2 * #((withFree 2 2 0).filter fun ρ => ρ 0 = some 0 ∧ ρ 1 = some 0) ≤
      (1 + 1) * #(withFree 2 2 0) :=
  card_filter_withFree_step (p := 2) (n := 2) (ℓ₁ := 1) (ℓ₂ := 0) (M := 2) (G₁ := 1) (G₂ := 1)
    (by decide) (by decide) {fun _ => some 0} (fun ρ => ρ 0 = some 0 ∧ ρ 1 = some 0)
    (by decide) (by decide)

end Cslib.Circuits.Boolean.FpFourierSwitching.Tests
