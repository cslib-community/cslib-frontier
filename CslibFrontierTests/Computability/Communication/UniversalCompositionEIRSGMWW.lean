/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.UniversalCompositionEIRSGMWW

/-!
# Tests for `UniversalCompositionEIRSGMWW`

Strict-`module` ordinary-`import` client tests exercising concrete instances of the main definitions
and theorems in `CslibFrontier.Computability.Communication.UniversalCompositionEIRSGMWW`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.UniversalCompositionEIRSGMWW

open Finset Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Communication

/-- Concrete round-trip evaluation of `krwIterInputPairEquiv` and `krwIterOutputPairEquiv` on
`(m, n) = (2, 2)`, together with `ecomplexity_krwIterUniversalRel_pair_eq`. -/
example :
    krwIterOutputPairEquiv 2 2 (.cons (0 : Fin 2) (.cons (1 : Fin 2) .nil)) = (0, 1) ∧
    (krwIterInputPairEquiv 2 2)
      ((krwIterInputPairEquiv 2 2).symm (fun _ => false, fun _ _ => true)) =
      (fun _ => false, fun _ _ => true) ∧
    Protocol.ecomplexity (KRWIterUniversalRel [2, 2]) Set.univ Set.univ =
      Protocol.ecomplexity (KRWUniversalCompose 2 2) Set.univ Set.univ :=
  ⟨by simp, by simp, ecomplexity_krwIterUniversalRel_pair_eq 2 2⟩

/-- Concrete instantiation of the Walsh–Fourier–Hoffman non-equality tensor bound
`card_mul_card_le_of_forall_exists_eq` at `(t, n) = (2, 2)` and the per-leaf cross-fiber bound
`card_inter_fiber_le_of_krwUniversalCompose` on a valid singleton leaf. -/
example :
    let A : Finset (Fin 2 → BitString 2) := {fun _ _ => false}
    let B : Finset (Fin 2 → BitString 2) := {fun _ _ => false}
    A.card * B.card * (2 ^ 2 - 1) ^ 2 ≤ (2 ^ (2 * 2)) ^ 2 := by
  intro A B
  refine card_mul_card_le_of_forall_exists_eq (t := 2) (n := 2) A B ?_
  intro X hX Y hY
  simp only [A, B, Finset.mem_singleton] at hX hY
  exact ⟨0, by rw [hX, hY]⟩

/-- Concrete non-vacuous instantiation of `card_inter_fiber_le_of_krwUniversalCompose` on a valid
leaf of `KRWUniversalCompose 2 2` where Alice's and Bob's outer strings differ at coordinate `0`. -/
example :
    let u : BitString 2 := fun _ => false
    let v : BitString 2 := fun i => decide (i = 0)
    let W₀ : Fin 2 → BitString 2 := fun _ _ => false
    let A : Set (BitString 2 × (Fin 2 → BitString 2)) := {(u, W₀)}
    let B : Set (BitString 2 × (Fin 2 → BitString 2)) := {(v, W₀)}
    (Finset.univ.filter fun W : Fin 2 → BitString 2 => (u, W) ∈ A ∧ (v, W) ∈ B).card *
      (2 ^ 2 - 1) ≤ 2 * 2 ^ (2 * 2) := by
  intro u v W₀ A B
  have hrect : ∀ a ∈ A, ∀ b ∈ B, KRWUniversalCompose 2 2 a b (0, 0) := by
    rintro a rfl b rfl
    rw [krwUniversalCompose_iff]
    rintro ⟨_, hcons⟩
    exact absurd rfl (hcons 0 (by decide))
  exact card_inter_fiber_le_of_krwUniversalCompose hrect (by decide : u ≠ v)

/-- Concrete derangement and Hamming-1 tiling and communication-depth lower bounds for
`KRWUniversalCompose 4 3`: `8 ≤ relTilingNumber`, `16 ≤ relTilingNumber`, `3 ≤ CC`, and `4 ≤ CC`. -/
example :
    (8 : ℕ∞) ≤ relTilingNumber (KRWUniversalCompose 4 3) Set.univ Set.univ ∧
    (16 : ℕ∞) ≤ relTilingNumber (KRWUniversalCompose 4 3) Set.univ Set.univ ∧
    (3 : ℕ∞) ≤ Protocol.ecomplexity (KRWUniversalCompose 4 3) Set.univ Set.univ ∧
    (4 : ℕ∞) ≤ Protocol.ecomplexity (KRWUniversalCompose 4 3) Set.univ Set.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using two_pow_pred_le_relTilingNumber_krwUniversalCompose (m := 4) (n := 3)
  · simpa using mul_two_pow_pred_le_relTilingNumber_krwUniversalCompose (m := 4) (n := 3)
  · simpa using pred_le_ecomplexity_krwUniversalCompose_left (m := 4) (n := 3)
  · have h := clog_add_sub_one_le_ecomplexity_krwUniversalCompose (m := 4) (n := 3)
    have h4 : Nat.clog 2 4 + 3 - 1 = 4 := by decide
    simpa only [h4, Nat.cast_ofNat] using h

/-- Concrete GMWW17 / Koroth–Meir instantiation on `f (x : BitString 2) = x 0 ^^ x 1` and `n = 2`
(where `2 * m = 4 = 2 ^ n`), checking `minLeafCount`, `ecomplexity`, and Spira depth bounds. -/
example :
    let f : BooleanFunction 2 := fun x => x 0 ^^ x 1
    ((4 * formulaSize f : ℕ) : ℕ∞) ≤
      (8 : ℕ) * Protocol.minLeafCount (KWUniversalCompose f 2) Set.univ Set.univ ∧
    ((Nat.clog 2 (formulaSize f) + 2 : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (KWUniversalCompose f 2) Set.univ Set.univ + (4 : ℕ∞) ∧
    (formulaDepth f : ℝ) / 4 + 2 ≤
      ((Protocol.ecomplexity (KWUniversalCompose f 2) Set.univ Set.univ).toNat : ℝ) + 4 := by
  intro f
  have hsurj : Function.Surjective f := by
    intro b
    cases b
    · exact ⟨fun _ => false, by decide⟩
    · exact ⟨fun i => decide (i = 0), by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using two_pow_mul_formulaSize_le_mul_minLeafCount_kwUniversalCompose (m := 2) (n := 2)
      (by decide) f
  · have h := clog_formulaSize_add_le_ecomplexity_kwUniversalCompose (m := 2) (n := 2) hsurj
    have h4 : Nat.clog 2 (4 * 2) + 1 = 4 := by decide
    simpa only [h4, Nat.cast_ofNat] using h
  · have h := formulaDepth_div_four_add_le_ecomplexity_kwUniversalCompose (m := 2) (n := 2)
      (by decide) hsurj
    have h4 : Nat.clog 2 (4 * 2) + 1 = 4 := by decide
    simpa only [h4, Nat.cast_ofNat] using h

/-- Concrete diagonal specialization (`n = m`) of the unconditional EIRS01 / Håstad–Wigderson
asymptotic lower bounds on `KRWUniversalCompose` and `KRWIterUniversalRel [m, m]`. -/
example :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      ((M₀ + M₀ : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (KRWIterUniversalRel [M₀, M₀]) Set.univ Set.univ +
          ((Nat.clog 2 (12 * M₀ ^ 2) + 1 : ℕ) : ℕ∞) := by
  obtain ⟨M₀, hM₀⟩ := exists_add_le_ecomplexity_krwIterUniversalRel_pair
  refine ⟨max M₀ 1, le_max_right _ _,
    hM₀ (max M₀ 1) (le_max_left _ _) (max M₀ 1)⟩

end CslibFrontierTests.Computability.Communication.UniversalCompositionEIRSGMWW
