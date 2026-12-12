/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.AllOrNothing.Concrete
public import Mathlib.FieldTheory.Finite.Basic
import CslibFrontier.Probability.PMF.Uniform

/-!
# Tests for Information-Theoretic All-or-Nothing Transforms

Executable `decide +kernel` checks over `ZMod 7` and `ZMod 3`, non-vacuous positive and negative
`IsLinearOneAONT` boundary witnesses (including singular matrices `0`, `offDiagOnes (ZMod 7) 1`,
and `offDiagOnes (ZMod 3) 4`, as well as invertible zero-inverse-entry cases
`offDiagOnes (ZMod 7) 2`, `offDiagOnes (ZMod 3) 5`, and `naivePad7`), and sharp
`|O| = 2 > r = 1` distinguishability witnesses on `observedDist`. All fixtures are hoisted to
`@[expose] def` in lowerCamelCase.
-/

public section

namespace CslibFrontierTests.Crypto.AllOrNothing

open Cslib.Crypto Cslib.Crypto.Primitives.AllOrNothing Cslib.Probability
open scoped Matrix

/-- Three distinct evaluation points in `ZMod 7` for the `(k = 2, r = 1)` sharpness check. -/
@[expose] def evalPts3Mod7 : Fin 3 → ZMod 7 := ![0, 1, 2]

/-- Explicit inverse of `revVandermonde evalPts3Mod7` over `ZMod 7`. -/
@[expose] def revVand3Inv7 : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  ![![4, 6, 4], ![2, 2, 3], ![1, 0, 0]]

/-- Naive single-mask additive padding `(m₀, m₁, r) ↦ (m₀ + r, m₁ + r, r)` over `ZMod 7`. -/
@[expose] def naivePad7 : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  ![![1, 0, 1], ![0, 1, 1], ![0, 0, 1]]

/-- Explicit inverse of `naivePad7` over `ZMod 7` (where `6 = -1`). -/
@[expose] def naivePadInv7 : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  ![![1, 0, 6], ![0, 1, 6], ![0, 0, 1]]

/-- Observed output subset `{0, 1}` of size `2 > r = 1` inside `Fin 3`. -/
@[expose] def obsFirstTwo3 : Finset (Fin 3) := {0, 1}

/-- Sample 2-block message over `ZMod 7`. -/
@[expose] def msg7A : Fin 2 → ZMod 7 := ![1, 4]

/-- Alternate 2-block message over `ZMod 7` with different block difference and sum. -/
@[expose] def msg7B : Fin 2 → ZMod 7 := ![5, 2]

/-- Sample 1-block randomness over `ZMod 7`. -/
@[expose] def rand1Mod7 : Fin 1 → ZMod 7 := ![4]

/-- Sample 2-block vector over `ZMod 7` for the `s = 2` zero-diagonal-inverse witness. -/
@[expose] def vec2Mod7 : Fin 2 → ZMod 7 := ![5, 3]

/-- Sample 5-block vector over `ZMod 3` for the `(5 : ZMod 3) - 2 = 0` leakage witness. -/
@[expose] def vec5Mod3 : Fin 5 → ZMod 3 := ![2, 1, 0, 2, 1]

/-- Local primality witness for `3`. -/
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Local primality witness for `7`. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Executable round-trip inversion (`instDecidableEqInput` positive and negative branches),
singular `s = 1` collapse, `offDiagOnes` `s = 2` (mod `7`) and `s = 5` (mod `3`) deterministic
leakage, naive additive padding difference and coordinate leaks, and `|O| = 2 > r = 1` leakage on
`revVandermonde evalPts3Mod7`. -/
theorem roundtrip_and_leakage_decide :
    invertWith (offDiagOnesInv (ZMod 7) 3)
        (transform (offDiagOnes (ZMod 7) 3) msg7A rand1Mod7) = ⟨msg7A, rand1Mod7⟩ ∧
    invertWith (offDiagOnesInv (ZMod 7) 3)
        (transform (offDiagOnes (ZMod 7) 3) msg7A rand1Mod7) ≠ ⟨msg7B, rand1Mod7⟩ ∧
    invertWith revVand3Inv7 (transform (revVandermonde evalPts3Mod7) msg7A rand1Mod7) =
      ⟨msg7A, rand1Mod7⟩ ∧
    offDiagOnes (ZMod 7) 1 = 0 ∧
    offDiagOnesInv (ZMod 7) 2 0 0 = 0 ∧
    recoverCoord (offDiagOnesInv (ZMod 7) 2) 0 0
        (puncture 0 (offDiagOnes (ZMod 7) 2 *ᵥ vec2Mod7)) = vec2Mod7 0 ∧
    offDiagOnesInv (ZMod 3) 5 0 0 = 0 ∧
    recoverCoord (offDiagOnesInv (ZMod 3) 5) 0 0
        (puncture 0 (offDiagOnes (ZMod 3) 5 *ᵥ vec5Mod3)) = vec5Mod3 0 ∧
    (∀ r : Fin 1 → ZMod 7,
      transform naivePad7 msg7A r 0 - transform naivePad7 msg7A r 1 = msg7A 0 - msg7A 1) ∧
    naivePadInv7 1 0 = 0 ∧
    recoverCoord naivePadInv7 1 0 (puncture 0 (naivePad7 *ᵥ ![1, 4, 3])) = 4 ∧
    (∀ r : Fin 1 → ZMod 7,
      transform (revVandermonde evalPts3Mod7) msg7A r 1 -
        transform (revVandermonde evalPts3Mod7) msg7A r 0 = msg7A 0 + msg7A 1) := by
  decide +kernel

private theorem observedDist_ne_of_diff {M : Matrix (Fin 3) (Fin 3) (ZMod 7)}
    {m₁ m₂ : Fin 2 → ZMod 7} {c₁ c₂ : ZMod 7} (hc : c₁ ≠ c₂)
    (h₁ : ∀ r : Fin 1 → ZMod 7, transform (k := 2) (r := 1) M m₁ r 0 -
      transform (k := 2) (r := 1) M m₁ r 1 = c₁)
    (h₂ : ∀ r : Fin 1 → ZMod 7, transform (k := 2) (r := 1) M m₂ r 0 -
      transform (k := 2) (r := 1) M m₂ r 1 = c₂) :
    observedDist (k := 2) (r := 1) M obsFirstTwo3 m₁ ≠
      observedDist (k := 2) (r := 1) M obsFirstTwo3 m₂ := by
  intro heq
  have hmem : (fun i : obsFirstTwo3 => transform (k := 2) (r := 1) M m₁ 0 i.val) ∈
      (observedDist (k := 2) (r := 1) M obsFirstTwo3 m₁).support := by
    rw [observedDist, PMF.mem_support_map_iff]
    exact ⟨0, PMF.mem_support_uniformOfFintype 0, rfl⟩
  rw [heq, observedDist, PMF.mem_support_map_iff] at hmem
  obtain ⟨r, _, hr⟩ := hmem
  have h0 : transform (k := 2) (r := 1) M m₂ r 0 = transform (k := 2) (r := 1) M m₁ 0 0 :=
    congrFun hr ⟨0, by decide⟩
  have h1 : transform (k := 2) (r := 1) M m₂ r 1 = transform (k := 2) (r := 1) M m₁ 0 1 :=
    congrFun hr ⟨1, by decide⟩
  have heqc : c₂ = c₁ := by
    rw [← h₂ r, h0, h1, h₁ 0]
  exact hc heqc.symm

/-- Positive and negative `IsLinearOneAONT` boundary witnesses: `offDiagOnes (ZMod 7) 3` and
`offDiagOnes (ZMod 3) 6` satisfy `IsLinearOneAONT`, whereas singular matrices
(`0 : Matrix (Fin 3) (Fin 3) (ZMod 7)`, `offDiagOnes (ZMod 7) 1`, and `offDiagOnes (ZMod 3) 4`)
and invertible zero-inverse-entry matrices (`offDiagOnes (ZMod 7) 2`, `offDiagOnes (ZMod 3) 5`,
and `naivePad7`) do not. -/
theorem linear_one_aont_boundaries :
    IsLinearOneAONT (offDiagOnes (ZMod 7) 3) ∧
    IsLinearOneAONT (offDiagOnes (ZMod 3) 6) ∧
    ¬ IsLinearOneAONT (0 : Matrix (Fin 3) (Fin 3) (ZMod 7)) ∧
    ¬ IsLinearOneAONT (offDiagOnes (ZMod 7) 1) ∧
    ¬ IsLinearOneAONT (offDiagOnes (ZMod 3) 4) ∧
    ¬ IsLinearOneAONT (offDiagOnes (ZMod 7) 2) ∧
    ¬ IsLinearOneAONT (offDiagOnes (ZMod 3) 5) ∧
    ¬ IsLinearOneAONT naivePad7 := by
  have hpadMulR : naivePad7 * naivePadInv7 = 1 := by decide
  have hpadInv : naivePad7⁻¹ = naivePadInv7 := Matrix.inv_eq_right_inv hpadMulR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isLinearOneAONT_offDiagOnes_iff (by decide)).mpr ⟨by decide, by decide⟩
  · exact (isLinearOneAONT_offDiagOnes_iff (by decide)).mpr ⟨by decide, by decide⟩
  · intro h
    obtain ⟨hdet, _⟩ := h
    simp only [Matrix.det_zero] at hdet
    exact not_isUnit_zero hdet
  · intro h
    obtain ⟨hs1, _⟩ := (isLinearOneAONT_offDiagOnes_iff (by decide)).mp h
    exact hs1 (by decide)
  · intro h
    obtain ⟨hs1, _⟩ := (isLinearOneAONT_offDiagOnes_iff (by decide)).mp h
    exact hs1 (by decide)
  · intro h
    obtain ⟨_, hs2⟩ := (isLinearOneAONT_offDiagOnes_iff (by decide)).mp h
    exact hs2 (by decide)
  · intro h
    obtain ⟨_, hs2⟩ := (isLinearOneAONT_offDiagOnes_iff (by decide)).mp h
    exact hs2 (by decide)
  · intro h
    obtain ⟨_, hnz⟩ := (isLinearOneAONT_iff naivePad7).mp h
    have h10 := hnz 1 0
    rw [hpadInv] at h10
    exact h10 (by decide)

/-- Sharp `|O| = 2 > r = 1` distinguishability for `naivePad7` and `revVandermonde evalPts3Mod7`,
complementing `observedDist_eq_uniform` when `|O| ≤ r`. -/
theorem observedDist_sharp_distinguishability :
    observedDist (k := 2) (r := 1) naivePad7 obsFirstTwo3 msg7A ≠
      observedDist (k := 2) (r := 1) naivePad7 obsFirstTwo3 msg7B ∧
    observedDist (k := 2) (r := 1) (revVandermonde evalPts3Mod7) obsFirstTwo3 msg7A ≠
      observedDist (k := 2) (r := 1) (revVandermonde evalPts3Mod7) obsFirstTwo3 msg7B :=
  ⟨observedDist_ne_of_diff (c₁ := 4) (c₂ := 3) (by decide) (by decide) (by decide),
    observedDist_ne_of_diff (c₁ := 2) (c₂ := 0) (by decide) (by decide) (by decide)⟩

/-- Concrete coordinate-secrecy witnesses for `indistinguishableWithin_oneAontCoordGame_offDiagOnes`
with `(s : F) - 2 = 0` on off-diagonal coordinates (`s = 2`, `ZMod 3`, `i = 0 ≠ j₀ = 1`) and over
the non-field commutative ring `ZMod 4` on diagonal coordinates (`s = 3`, `(3 : ZMod 4) - 2 = 1`),
contrasting with the diagonal `recoverCoordDist` refutation at `s = 2`, `i = j₀ = 0`. -/
theorem offDiagOnes_concrete_coordSecrecy_boundaries :
    Game.IndistinguishableWithin
      (oneAontRealGame (fun _ => offDiagOnes (ZMod 3) 2) (fun _ => 0) (fun _ => 1))
      (oneAontIdealGame (fun _ => ZMod 3) (fun _ => 2) (fun _ => 1))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (oneAontRealGame (fun _ => offDiagOnes (ZMod 4) 3) (fun _ => 0) (fun _ => 0))
      (oneAontIdealGame (fun _ => ZMod 4) (fun _ => 3) (fun _ => 0))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
      (oneAontRealGame (fun _ => offDiagOnes (ZMod 3) 2) (fun _ => 0) (fun _ => 0))
      (oneAontIdealGame (fun _ => ZMod 3) (fun _ => 2) (fun _ => 0))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact indistinguishableWithin_oneAontCoordGame_offDiagOnes
      (fun _ => ZMod 3) (fun _ => 2) (fun _ => 0) (fun _ => 1)
      (fun _ h => absurd h (by decide)) (fun _ (_ : Unit) _ => True)
  · exact indistinguishableWithin_oneAontCoordGame_offDiagOnes
      (fun _ => ZMod 4) (fun _ => 3) (fun _ => 0) (fun _ => 0)
      (fun _ _ => (by decide : ((3 : ℕ) : ZMod 4) - 2 = 1) ▸ isUnit_one)
      (fun _ (_ : Unit) _ => True)
  · exact not_indistinguishableWithin_oneAontCoordGame_offDiagOnes_of_eq_two
      (fun _ => ZMod 3) (fun _ => 2) (fun _ => 0)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) (n := 0) (r₀ := ())
      rfl trivial (by
        have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
        rw [hcard]
        norm_num)

end CslibFrontierTests.Crypto.AllOrNothing
