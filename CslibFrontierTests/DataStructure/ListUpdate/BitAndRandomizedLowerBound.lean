/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.ListUpdate.BitAndRandomizedLowerBound

/-!
# Client tests for `CslibFrontier.DataStructure.ListUpdate.BitAndRandomizedLowerBound`

Exercises concrete non-vacuous witnesses for:
- Reingold–Westbrook–Sleator `BIT` `(7/4, 0)`-competitiveness (`bit`, `bitBehavioral`),
  any-initial-state competitiveness, and separation from every deterministic strategy at `Fin 8`;
- Teia's finite-`n` and asymptotic `3/2` randomized list-update lower bounds on `Fin 2` and
  general `β` across both mixed and behavioural strategies;
- Sleator–Tarjan `Transpose` non-competitiveness on `Fin 4`;
- `#guard_msgs in #print axioms` audits for every public headline theorem.
-/

public section

namespace CslibFrontierTests.DataStructure.ListUpdate.BitAndRandomizedLowerBound

open Cslib.DataStructure.ListUpdate Cslib.DataStructure.ListUpdate.BitRWS
open Cslib.DataStructure.Online Finset
open scoped BigOperators ENNReal

/-! ## 1. Concrete `BIT` witnesses -/

/-- Canonical two-element arrangement `[0, 1]` on `Fin 2`. -/
abbrev arr2 : List (Fin 2) := [0, 1]

private theorem isArrangement_arr2 : IsArrangement arr2 := by
  refine ⟨by decide, fun x => by fin_cases x <;> simp [arr2]⟩

theorem witness_expectedCost_bitBehavioral_eq :
    (bitBehavioral (Fin 2)).expectedCost arr2 [1, 0, 1] =
      RandStrategy.expectedCost (bit (Fin 2)) arr2 [1, 0, 1] :=
  expectedCost_bitBehavioral_eq isArrangement_arr2 [1, 0, 1]

theorem witness_bit_competitiveness :
    RandStrategy.IsCompetitive (bit (Fin 3)) (7 / 4) 0 ∧
      (bitBehavioral (Fin 3)).IsCompetitive (7 / 4) 0 :=
  ⟨bit_isCompetitive (Fin 3), bitBehavioral_isCompetitive (Fin 3)⟩

theorem witness_bit_anyInit :
    RandStrategy.expectedCost (bit (Fin 2)) arr2 [1, 0] ≤
      (7 / 4 : ℝ≥0∞) * (problem (Fin 2)).scheduleCost arr2.reverse [1, 0]
        [arr2.reverse, arr2.reverse] +
        (3 : ℝ≥0∞) * ((Fintype.card (Fin 2) * (Fintype.card (Fin 2) - 1) : ℕ) : ℝ≥0∞) / 4 :=
  bit_isCompetitiveFrom_anyInit isArrangement_arr2 isArrangement_arr2.reverse
    ⟨⟨isArrangement_arr2.reverse, isArrangement_arr2.reverse⟩,
      ⟨isArrangement_arr2.reverse, isArrangement_arr2.reverse⟩, trivial⟩

theorem witness_bit_beats_deterministic :
    RandStrategy.IsCompetitive (bit (Fin 8)) (7 / 4) 0 ∧
      ∀ (A : DetStrategy (problem (Fin 8))) (b : ℕ),
        ¬ RandStrategy.IsCompetitive (PMF.pure A) (7 / 4) b :=
  bit_beats_every_deterministic (by decide)

/-! ## 2. Concrete Teia witnesses -/

theorem witness_teia_phase_cost :
    2 * ∑ u : Fin 2 → Bool,
        (problem (Fin 2)).scheduleCost arr2 (teiaPhaseReqs arr2 u) (teiaPhaseSchedule arr2 u) =
      40 := by
  rw [two_mul_sum_teiaPhaseSchedule_cost isArrangement_arr2]
  decide

theorem witness_teia_amortized_mtf :
    4 * (4 * inversions ((mtf (Fin 2)).project arr2) arr2 + 22) ≤
      4 * ∑ u : Fin 2 → Bool,
        ((mtf (Fin 2)).costFrom arr2 (teiaPhaseReqs arr2 u) +
          inversions ((mtf (Fin 2)).project ((mtf (Fin 2)).runMem arr2 (teiaPhaseReqs arr2 u)))
            (teiaPhaseEnd arr2 u)) := by
  have h := teiaPhase_amortized_lower_bound (mtf (Fin 2)) isArrangement_arr2 isArrangement_arr2
  rw [Fintype.card_fin] at h
  exact h

theorem witness_not_isCompetitive_teia_fin2 (μ : RandStrategy (problem (Fin 2)))
    (B : BehavioralStrategy (problem (Fin 2))) :
    ¬ RandStrategy.IsCompetitive μ 1 5 ∧ ¬ B.IsCompetitive 1 5 := by
  have hlt : (1 : ℝ≥0∞) < ((3 * Fintype.card (Fin 2) + 5 : ℕ) : ℝ≥0∞) /
      ((2 * (Fintype.card (Fin 2) + 3) : ℕ) : ℝ≥0∞) := by
    rw [Fintype.card_fin, ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num))
      (Or.inl (ENNReal.natCast_ne_top _))]
    norm_num
  exact ⟨not_isCompetitive_rand_of_lt_teia (by decide) μ hlt ENNReal.ofNat_ne_top,
    not_isCompetitive_behavioral_of_lt_teia (by decide) B hlt ENNReal.ofNat_ne_top⟩

theorem witness_teia_three_halves :
    ∃ n₀ : ℕ, ∀ (β : Type) [Fintype β] [DecidableEq β], n₀ ≤ Fintype.card β →
      (∀ (μ : RandStrategy (problem β)) {b : ℝ≥0∞}, b ≠ ⊤ →
        ¬ RandStrategy.IsCompetitive μ (4 / 3) b) ∧
      (∀ (B : BehavioralStrategy (problem β)) {b : ℝ≥0∞}, b ≠ ⊤ →
        ¬ B.IsCompetitive (4 / 3) b) := by
  refine exists_card_not_isCompetitive_of_lt_three_halves ?_
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
    ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul,
    ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
  norm_num

/-! ## 3. Concrete `Transpose` witness -/

theorem witness_transpose_not_competitive :
    ¬ (transposeStrategy (Fin 4)).IsCompetitive 2 10 :=
  transposeStrategy_not_isCompetitive_of_lt (by decide) (by decide)

/-! ## 4. Axiom audits for every public headline theorem -/

/--
info: 'Cslib.DataStructure.ListUpdate.BitRWS.expectedCost_bitBehavioral_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms expectedCost_bitBehavioral_eq

/--
info: 'Cslib.DataStructure.ListUpdate.BitRWS.bitPotential_triangle' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bitPotential_triangle

/--
info: 'Cslib.DataStructure.ListUpdate.BitRWS.stepCost_add_bitPotential_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepCost_add_bitPotential_eq

/--
info: 'Cslib.DataStructure.ListUpdate.BitRWS.four_mul_expectedCost_bit_add_three_mul_length_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms four_mul_expectedCost_bit_add_three_mul_length_le

/--
info: 'Cslib.DataStructure.ListUpdate.BitRWS.bit_isCompetitive' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bit_isCompetitive

/--
info: 'Cslib.DataStructure.ListUpdate.BitRWS.bitBehavioral_isCompetitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bitBehavioral_isCompetitive

/--
info: 'Cslib.DataStructure.ListUpdate.BitRWS.bit_isCompetitiveFrom_anyInit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bit_isCompetitiveFrom_anyInit

/--
info: 'Cslib.DataStructure.ListUpdate.BitRWS.bit_beats_every_deterministic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bit_beats_every_deterministic

/--
info: 'Cslib.DataStructure.ListUpdate.validSchedule_teiaSchedule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms validSchedule_teiaSchedule

/--
info: 'Cslib.DataStructure.ListUpdate.two_mul_sum_teiaPhaseSchedule_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_sum_teiaPhaseSchedule_cost

/--
info: 'Cslib.DataStructure.ListUpdate.teiaPhase_amortized_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms teiaPhase_amortized_lower_bound

/--
info: 'Cslib.DataStructure.ListUpdate.not_isCompetitive_rand_of_lt_teia' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_isCompetitive_rand_of_lt_teia

/--
info: 'Cslib.DataStructure.ListUpdate.not_isCompetitive_behavioral_of_lt_teia' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_isCompetitive_behavioral_of_lt_teia

/--
info: 'Cslib.DataStructure.ListUpdate.exists_card_not_isCompetitive_of_lt_three_halves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_card_not_isCompetitive_of_lt_three_halves

/--
info: 'Cslib.DataStructure.ListUpdate.transposeStrategy_not_isCompetitive_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transposeStrategy_not_isCompetitive_of_lt

end CslibFrontierTests.DataStructure.ListUpdate.BitAndRandomizedLowerBound
