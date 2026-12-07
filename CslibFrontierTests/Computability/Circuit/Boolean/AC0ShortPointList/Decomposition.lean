/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.Decomposition

/-!
# Tests for `AC0ShortPointList.Decomposition`

Concrete witnesses exercising `widthClosure`, `widthClosure_subset_of_cnf`,
`exists_pointList_partition` (including the `b = 0` boundary), `sum_choose_mul_two_pow_le`, and
`exists_pointList_partition_eps`.
-/

public section

namespace Cslib.Tests.Circuits.Boolean.AC0ShortPointList.Decomposition

open Cslib.BitString Cslib.Circuits.Boolean.AC0ShortPointList Cslib.Logic.PL Finset

example : widthClosure 1 (∅ : Finset (BitString 2)) = ∅ := rfl

-- On 2 bits, `{01, 10}` has width-1 closure equal to all of `{0, 1}²` (every single coordinate
-- takes both values), whereas its width-2 closure stays `{01, 10}`.
example :
    let a : BitString 2 := ![false, true]
    let b : BitString 2 := ![true, false]
    (![false, false] : BitString 2) ∈ widthClosure 1 {a, b} ∧
    (![false, false] : BitString 2) ∉ widthClosure 2 {a, b} := by
  intro a b
  constructor
  · rw [mem_widthClosure_iff]
    intro U hU
    by_cases h0 : (0 : Fin 2) ∈ U
    · refine ⟨a, mem_insert_self a {b}, fun i hi => ?_⟩
      have hi0 : i = 0 := by
        by_contra hne
        have : 2 ≤ #U := by
          have hsub : ({0, i} : Finset (Fin 2)) ⊆ U := insert_subset h0 (singleton_subset_iff.2 hi)
          have h2 : #({0, i} : Finset (Fin 2)) = 2 := card_pair (Ne.symm hne)
          exact h2.ge.trans (card_le_card hsub)
        omega
      subst hi0
      rfl
    · refine ⟨b, mem_insert_of_mem (mem_singleton_self b), fun i hi => ?_⟩
      match i with
      | ⟨0, _⟩ => exact absurd hi h0
      | ⟨1, _⟩ => rfl
  · rw [mem_widthClosure_iff]
    intro h
    obtain ⟨p, hp, hpeq⟩ := h univ (by decide)
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · have := hpeq 1 (mem_univ 1); revert this; decide
    · have := hpeq 0 (mem_univ 0); revert this; decide

-- Concrete `widthClosure_subset_of_cnf`: `H = (x₀ ∨ x₁)` (width 2) is preserved by
-- `widthClosure 2`.
example :
    let H : CNF (Fin 2) := [[(0, true), (1, true)]]
    ∀ x ∈ widthClosure 2 ({![true, false], ![false, true]} : Finset (BitString 2)),
      H.eval x = true := by
  intro H x hx
  exact widthClosure_subset_of_cnf (b := 2) (H := H)
    (fun c hc => by simp only [H, List.mem_singleton] at hc; subst hc; decide)
    (fun a ha => by
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> decide) hx

-- Concrete `b = 0` boundary of `exists_pointList_partition` on a satisfiable empty CNF.
example :
    ∃ (R : ℕ) (A : Fin R → Finset (BitString 2)),
      R ≤ ∑ j ∈ range (2 / 1 + 1), (2 : ℕ).choose j * 2 ^ j ∧
      (∀ i : Fin R, 1 ≤ #(A i) ∧ #(A i) ≤ 1 ∧ ∀ a ∈ A i, CNF.eval a ([] : CNF (Fin 2)) = true) ∧
      (∀ i j : Fin R, i ≠ j → Disjoint (widthClosure 0 (A i)) (widthClosure 0 (A j))) ∧
      ∀ x : BitString 2,
        CNF.eval x ([] : CNF (Fin 2)) = true ↔ ∃ i : Fin R, x ∈ widthClosure 0 (A i) := by
  simpa using exists_pointList_partition (m := 2) (b := 0) (C := 1) le_rfl [] (by simp)

-- Concrete numerical check of `sum_choose_mul_two_pow_le` at `m = 4, C = 2`.
example :
    ((∑ j ∈ range (4 / 2 + 1), (4 : ℕ).choose j * 2 ^ j : ℕ) : ℝ) ≤
      ((8 * (2 : ℕ) : ℝ) ^ (((2 : ℕ) : ℝ)⁻¹)) ^ 4 :=
  sum_choose_mul_two_pow_le (m := 4) (C := 2) (by omega)

end Cslib.Tests.Circuits.Boolean.AC0ShortPointList.Decomposition
