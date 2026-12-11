/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (checks the frontier’s maximin-share counterexamples)

import CslibFrontier.GameTheory.FairDivision.Indivisible.MMSExistence
import CslibFrontier.GameTheory.FairDivision.Indivisible.MMSFourAgents
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Clients for uniform MMS hardness and exact-MMS semantics -/

open Cslib.GameTheory.FairDivision.Indivisible
open Cslib.GameTheory.FairDivision.Indivisible.MMSAsymptotic

-- The first admissible population uses the actual logarithmic code length.
example : populationLength 65536 = 1088 ∧ populationDummies 65536 = 63358 := by decide

-- The agent and item types are the actual source construction, not placeholders.
example : Fintype.card (HighGood (populationLength 65536) (populationDummies 65536)) = 65536 :=
  card_population _ (by decide)

-- Exact MMS cannot be promised even with an explicitly quantified item budget.
example : ¬ GoodsExistenceBudget 65536 75776 ∧ ¬ ChoresExistenceBudget 65536 75776 :=
  ⟨not_goodsExistenceBudget _ (by decide), not_choresExistenceBudget _ (by decide)⟩

-- One agent receives everything, for every competing complete partition.
example (v : Fin 1 → Fin 3 → ℝ) : GoodsMMSAllocation v (fun _ => 0) ∧
    ChoresMMSAllocation v (fun _ => 0) := by
  have hp (p : Fin 3 → Fin 1) : p = fun _ => 0 := by funext g; exact Fin.eq_zero _
  constructor <;> intro i p <;> fin_cases i <;> rw [hp p] <;> exact ⟨0, le_rfl⟩

-- Two identical agents, two unit items: giving everything to the first agent
-- fails both exact-MMS notions. The identity partition witnesses each failure.
example : ¬ GoodsMMSAllocation (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) (fun _ => 0) := by
  intro h
  obtain ⟨j, hj⟩ := h 1 id
  fin_cases j <;>
    norm_num [bundleValue, assignmentFiber, Finset.sum_filter, Fin.sum_univ_two,
      Finset.filter_eq'] at hj

example : ¬ ChoresMMSAllocation (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) (fun _ => 0) := by
  intro h
  obtain ⟨j, hj⟩ := h 0 id
  fin_cases j <;>
    norm_num [bundleValue, assignmentFiber, Finset.sum_filter, Fin.sum_univ_two,
      Finset.filter_eq'] at hj

-- The real-exponent corollary applies to 17n^(-1/3), not just integer powers.
example : ∃ N : ℕ, ∀ n ≥ N, (17 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) < populationGap n :=
  inverse_polynomial_lt_gap _ _ (by norm_num) (by norm_num)

-- This concrete allocation attains minimum utility 20, so the bound is sharp.
example : let a : MMSImpossibility.Allocation :=
    ![0, 0, 0, 1, 0, 1, 2, 2, 2, 3, 3]
    (fun i => MMSImpossibility.value (MMSImpossibility.agentType i)
      ((BundleAllocation.ofAssignment a).bundle i)) = ![22, 20, 20, 24] := by decide

-- A threshold above 21 fails for every four-way partition, not just the witnesses.
example : ¬ MMSImpossibility.Guarantees true 22 := by
  rw [MMSImpossibility.guarantees_iff]
  decide

-- Source parameter k=8, 110 dummy goods: 128 agents and 168 actual items.
example : Fintype.card (Good 8 110) = 168 := by rw [card_goods]

-- A matched pair and a mismatched pair are genuinely distinguished by the model.
example :
    lowWeight 8 (Sum.inl 3) + lowWeight 8 (Sum.inr (Sum.inl 3)) = 1088 ∧
    lowWeight 8 (Sum.inl 3) + lowWeight 8 (Sum.inr (Sum.inl 4)) ≠ 1088 := by decide

-- The parameterized integer valuations and costs are strictly positive on all items.
example (S : Finset (Fin 16)) (g : Good 8 110) :
    0 < goodsValue 8 110 S g ∧ 0 < choreCost 8 110 S g :=
  ⟨goodsValue_pos _ _ (by decide) S g, choreCost_pos _ _ (by decide) S g⟩

-- Source chores instance: the first source partition attains maximum cost 93.
example : let a : MMSImpossibility.Allocation :=
    ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3]
    (fun i => MMSChores.cost (MMSImpossibility.agentType i)
      ((BundleAllocation.ofAssignment a).bundle i)) =
      ![90, 90, 93, 81] := by decide

-- A chores MMS cost cap below 90 is impossible for every complete partition.
example : ¬ MMSChores.Caps true 89 := by
  rw [MMSChores.caps_iff]
  decide

-- An actual source type (four one-bits out of eight) has exact MMS in both senses.
example (t : ℤ) :
    (MMSAsymptotic.Guarantees 8 110 {1, 3, 5, 7, 8, 10, 12, 14} t ↔
      t ≤ 104448) ∧
    (MMSAsymptotic.Caps 8 110 {1, 3, 5, 7, 8, 10, 12, 14} t ↔
      104448 ≤ t) := by
  constructor
  · exact MMSAsymptotic.guarantees_iff 8 110 _ (by decide) (by decide) t
  · exact MMSAsymptotic.caps_iff 8 110 _ (by decide) (by decide) t

-- Z has T-H, not 3T/4; the distinction matters for k greater than one.
example : weight 8 110 (Sum.inr (Sum.inl 0)) = 33728 := by decide

-- The codeword-to-label API discharges the weight invariant for an actual balanced word.
example (t : ℤ) :
    MMSAsymptotic.Guarantees 8 110
      (labelSet (fun h => decide (h.val < 4))) t ↔ t ≤ 104448 :=
  balanced_guarantees_iff 110 _ (by decide) (by decide) t

-- The balanced encoder really doubles Hamming distance, including opposite words.
example : MMSCodes.balance ![false, true, false] =
    ![false, true, false, true, false, true] := by decide

example : hammingDist
    (MMSCodes.balance ![false, true, false])
    (MMSCodes.balance ![true, false, true]) = 6 := by decide

-- A full population, rather than an assumed codebook, has a quantified item budget.
example : Fintype.card (Good 1088 63358) = 70976 := by rw [card_goods]
