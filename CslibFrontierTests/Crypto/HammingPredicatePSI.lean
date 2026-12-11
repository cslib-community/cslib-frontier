/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.HammingPredicatePSI
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Tactic.NormNum

/-!
# Tests for Hamming Fuzzy PSI via Inner-Product Predicate Encryption

Concrete `n = 4, θ = 1, p = 11` and wrap-around `p = 3 ≤ n = 4` witnesses exercising
`Cslib.Crypto.Protocols.HammingPredicatePSI`:

1. Encoding dimension `1 + 4 + 6 = 11` (`MonomialIdx 4 2`) and exact inner-product zero/nonzero
   separation across Hamming distances `0..4`.
2. Arbitrary-overlap correctness (`directIPEPSI_eq_fuzzyInter`, `hammingIPEPSI_map_snd`) on a
   dense overlapping sender set `X = [0000, 0001, 0010]` and receiver set `Y = [0011, 1100, 0000]`.
3. Concrete match-multiplicity separation between `directView` (statistical distance `1`,
   `directView_not_simulatable_of_matchMultiplicity_ne`) and `hammingIPEPSI` (identical
   distributions when `fuzzyBit` agrees despite multiplicities `2 ≠ 1`), plus the `p = 3 ≤ n = 4`
   wrap-around false positive.
-/

public section

namespace CslibFrontierTests.Crypto.HammingPredicatePSI

open Cslib.Crypto.Protocols.HammingPredicatePSI
open scoped Cslib.Probability.PMF

/-- Concrete sender set `X₁ = [0000, 0001, 0010]` with pairwise-intersecting `1`-balls. -/
@[expose] def senderSet1 : Fin 3 → Fin 4 → Bool :=
  ![![false, false, false, false], ![false, false, false, true], ![false, false, true, false]]

/-- Concrete sender set `X₂ = [0001, 1111, 1110]` with the same `1`-ball indicator at `0011` as
`senderSet1`, but multiplicity `1` instead of `2`. -/
@[expose] def senderSet2 : Fin 3 → Fin 4 → Bool :=
  ![![false, false, false, true], ![true, true, true, true], ![true, true, true, false]]

/-- Concrete receiver query points `Y = [0011, 1100, 0000]`. -/
@[expose] def receiverSet : Fin 3 → Fin 4 → Bool :=
  ![![false, false, true, true], ![true, true, false, false], ![false, false, false, false]]

/-- Concrete `n = 4, θ = 1, p = 11` witness checking encoding dimension `11`, distance `0..4`
threshold separation, dense overlapping correctness of both `directIPEPSI` and `hammingIPEPSI`, and
the `p = 3 ≤ n = 4` wrap-around false positive. -/
theorem witness_bn26_n4_theta1_p11 :
    Fintype.card (MonomialIdx 4 2) = 11 ∧
    hammingIPEVecX (p := 11) 1 ![false, false, false, false] ⬝ᵥ
      hammingIPEVecY 1 ![false, false, false, false] = 0 ∧
    hammingIPEVecX (p := 11) 1 ![false, false, false, false] ⬝ᵥ
      hammingIPEVecY 1 ![false, false, false, true] = 0 ∧
    hammingIPEVecX (p := 11) 1 ![false, false, false, false] ⬝ᵥ
      hammingIPEVecY 1 ![false, false, true, true] ≠ 0 ∧
    hammingIPEVecX (p := 11) 1 ![false, false, false, false] ⬝ᵥ
      hammingIPEVecY 1 ![false, true, true, true] ≠ 0 ∧
    hammingIPEVecX (p := 11) 1 ![false, false, false, false] ⬝ᵥ
      hammingIPEVecY 1 ![true, true, true, true] ≠ 0 ∧
    (∀ i i' : Fin 3, hammingDist (senderSet1 i) (senderSet1 i') ≤ 2 * 1) ∧
    directIPEPSI 11 1 senderSet1 receiverSet = {0, 2} ∧
    fuzzyInter senderSet1 receiverSet 1 = {0, 2} ∧
    matchMultiplicity senderSet1 receiverSet 1 = ![2, 0, 3] ∧
    (∀ j : Fin 3, (hammingIPEPSI 11 1 senderSet1 (receiverSet j)).map Prod.snd =
      PMF.pure (decide (j ∈ ({0, 2} : Finset (Fin 3))))) ∧
    hammingDist ![false, false, false, false] ![true, true, true, false] = 3 ∧
    1 < hammingDist ![false, false, false, false] ![true, true, true, false] ∧
    (hammingThresholdPoly 3 1).eval
      (hammingDist ![false, false, false, false] ![true, true, true, false] : ZMod 3) = 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hiff := fun y ↦ dotProduct_hammingIPE_eq_zero_iff (p := 11) (by norm_num) (by norm_num) 1
    ![false, false, false, false] y
  have hfi : fuzzyInter senderSet1 receiverSet 1 = {0, 2} := by decide
  have hd : hammingDist ![false, false, false, false] ![true, true, true, false] = 3 := by decide
  refine ⟨by rw [card_monomialIdx_eq]; decide, (hiff _).2 (by decide), (hiff _).2 (by decide),
    fun h ↦ absurd ((hiff _).1 h) (by decide), fun h ↦ absurd ((hiff _).1 h) (by decide),
    fun h ↦ absurd ((hiff _).1 h) (by decide), by decide,
    (directIPEPSI_eq_fuzzyInter (by norm_num) (by norm_num) 1 _ _).trans hfi, hfi, by decide,
    fun j ↦ hfi ▸ hammingIPEPSI_map_snd (by norm_num) (by norm_num) 1 _ _ j, hd,
    by rw [hd]; norm_num, by rw [hd]; exact eval_natCast_self_hammingThresholdPoly 1⟩

/-- Concrete multiplicity-leakage separation (`n = 4, θ = 1, p = 11`): `senderSet1` and
`senderSet2` share the same fuzzy intersection bit at `0011` (`matchMultiplicity` `2 ≠ 1`), so
their direct views have statistical distance `1` (no simulator has error `< 1 / 2`) while their
aggregated `hammingIPEPSI` views coincide. -/
theorem directView_vs_hammingIPEPSI_n4_theta1_p11 :
    let y : Fin 4 → Bool := ![false, false, true, true]
    fuzzyInter senderSet1 ![y] 1 = fuzzyInter senderSet2 ![y] 1 ∧
    matchMultiplicity senderSet1 ![y] 1 0 = 2 ∧
    matchMultiplicity senderSet2 ![y] 1 0 = 1 ∧
    dist (directView 11 1 senderSet1 y) (directView 11 1 senderSet2 y) = 1 ∧
    (∀ (sim : PMF (Fin 3 → Bool)) (ε : ℝ),
      dist (directView 11 1 senderSet1 y) sim ≤ ε →
      dist (directView 11 1 senderSet2 y) sim ≤ ε → 1 / 2 ≤ ε) ∧
    hammingIPEPSI 11 1 senderSet1 y = hammingIPEPSI 11 1 senderSet2 y := by
  intro y
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hne : (Finset.univ.filter fun i ↦ hammingDist (senderSet1 i) y ≤ 1).card ≠
      (Finset.univ.filter fun i ↦ hammingDist (senderSet2 i) y ≤ 1).card := by decide
  exact ⟨by decide, by decide, by decide,
    directView_dist_eq_one_of_matchMultiplicity_ne (by norm_num) (by norm_num) 1 hne,
    fun sim _ h₁ h₂ ↦
      directView_not_simulatable_of_matchMultiplicity_ne (by norm_num) (by norm_num) 1 hne sim
        h₁ h₂,
    hammingIPEPSI_eq_of_fuzzyBit_eq (by norm_num) (by norm_num) 1 (by decide)⟩

end CslibFrontierTests.Crypto.HammingPredicatePSI
