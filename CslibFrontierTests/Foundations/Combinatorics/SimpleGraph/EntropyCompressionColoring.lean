/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.EntropyCompressionColoring
import Mathlib.Tactic.FinCases

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.SimpleGraph.EntropyCompressionColoring`

Strict-`module` client checks verifying:
* zero `Real` and zero `Complex` dependency (`assert_not_exists Real`, `assert_not_exists Complex`);
* concrete evaluations of `shortestSquareSuffix`, `gkmRun`, and `Cslib.Word.IsSquareFree`;
* positive and negative boundary checks on `IsNonrepetitiveGraphColoring`;
* concrete non-vacuous witnesses exercising `card_gkmRun_fail_le`,
  `exists_nonrepetitive_path_listColoring`, `not_exists_nonrepetitive_bool_fin_four`, and
  `exists_nonrepetitive_graph_listColoring` across `Δ = 0, 1, 2, 3`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.EntropyCompressionColoring

open Cslib.Combinatorics.SimpleGraph Cslib.Word

/-! ### 1. Concrete evaluations of `shortestSquareSuffix`, `gkmRun`, and `IsSquareFree` -/

/-- Concrete boundary evaluations of `shortestSquareSuffix`. -/
theorem witness_shortestSquareSuffix :
    shortestSquareSuffix ([] : List ℕ) = 0 ∧
    shortestSquareSuffix ([0, 1, 2, 0, 2, 1, 0] : List ℕ) = 0 ∧
    shortestSquareSuffix ([0, 0] : List ℕ) = 1 ∧
    shortestSquareSuffix ([0, 1, 0, 1] : List ℕ) = 2 ∧
    shortestSquareSuffix ([2, 0, 1, 0, 1] : List ℕ) = 2 ∧
    shortestSquareSuffix ([0, 1, 1] : List ℕ) = 1 := by
  decide

/-- Concrete execution traces of `gkmRun` showing zero-retraction and square-retraction steps. -/
theorem witness_gkmRun :
    let L : Fin 4 → Fin 4 → ℕ := fun _ c => c.val
    gkmRun L ([0, 1, 2, 0] : List (Fin 4)) = ([0, 1, 2, 0], [0, 0, 0, 0]) ∧
    gkmRun L ([0, 1, 0, 1, 2] : List (Fin 4)) = ([0, 1, 2], [0, 0, 0, 2, 0]) ∧
    gkmRun L ([0, 0, 1] : List (Fin 4)) = ([0, 1], [0, 1, 0]) := by
  decide

/-- Positive and negative `Cslib.Word.IsSquareFree` boundary checks. -/
theorem witness_isSquareFree_boundaries :
    IsSquareFree ([0, 1, 2, 0, 2, 1, 0] : List ℕ) ∧
    ¬ IsSquareFree ([0, 1, 0, 1] : List ℕ) := by
  refine ⟨?_, ?_⟩
  · rw [isSquareFree_iff_forall_slice]
    have hfin : ∀ (i : Fin 7) (k : Fin 4), 0 < k.val → i.val + 2 * k.val ≤ 7 →
        ∃ j : Fin 4, j.val < k.val ∧
          ([0, 1, 2, 0, 2, 1, 0] : List ℕ)[i.val + j.val]? ≠
            ([0, 1, 2, 0, 2, 1, 0] : List ℕ)[i.val + k.val + j.val]? := by
      decide
    intro i k hk hlen
    have hlen' : i + 2 * k ≤ 7 := by
      simpa only [List.length_cons, List.length_nil] using hlen
    obtain ⟨j, hj, hne⟩ := hfin ⟨i, by omega⟩ ⟨k, by omega⟩ hk hlen'
    dsimp only at hj hne
    refine ⟨j.val, hj, fun heq => hne ?_⟩
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), heq]
  · rw [isSquareFree_iff_forall_slice]
    intro h
    obtain ⟨j, hj, hne⟩ := h 0 2 (by omega) (by decide)
    match j, hj with
    | 0, _ => exact hne rfl
    | 1, _ => exact hne rfl
    | j + 2, hj => omega

/-! ### 2. Concrete witnesses for GKM Catalan bound, Thue choice, and `P_4` impossibility -/

/-- Non-vacuous witness instantiating `card_gkmRun_fail_le` at `n = 2, M = 3`. -/
theorem witness_card_gkmRun_fail_le :
    let L : Fin 2 → Fin 4 → ℕ := fun i c => 4 * i.val + c.val
    ((Finset.univ : Finset (Fin 3 → Fin 4)).filter fun u =>
      (gkmRun L (List.ofFn u)).1.length < 2).card * (3 + 1) ≤
        Nat.choose (2 * 3) 3 * (4 ^ 2 - 1) := by
  intro L
  refine card_gkmRun_fail_le (M := 3) L fun i a b h => ?_
  dsimp only [L] at h
  exact Fin.ext (by omega)

/-- Non-vacuous witness instantiating `exists_nonrepetitive_path_listColoring` on `Fin 5`. -/
theorem witness_exists_nonrepetitive_path_listColoring :
    let L : Fin 5 → Finset ℕ := fun i => {i.val, i.val + 1, i.val + 2, i.val + 3}
    ∃ c : Fin 5 → ℕ, (∀ i, c i ∈ L i) ∧ IsSquareFree (List.ofFn c) := by
  intro L
  exact exists_nonrepetitive_path_listColoring L fun i => by fin_cases i <;> decide

/-- `P_4` `2`-color impossibility and explicit failing `Bool` coloring witness. -/
theorem witness_not_exists_nonrepetitive_bool_fin_four :
    ¬ (∃ c : Fin 4 → Bool, IsSquareFree (List.ofFn c)) ∧
      ¬ IsSquareFree (List.ofFn (fun i : Fin 4 => decide (i.val % 2 = 0))) := by
  refine ⟨not_exists_nonrepetitive_bool_fin_four, fun h =>
    not_exists_nonrepetitive_bool_fin_four ⟨_, h⟩⟩

/-! ### 3. Positive and negative witnesses for Rosenfeld graph list coloring (`Δ = 0, 1, 2, 3`) -/

/-- Negative witness: a monochromatic edge fails `IsNonrepetitiveGraphColoring`. -/
theorem witness_not_isNonrepetitiveGraphColoring_const :
    ¬ IsNonrepetitiveGraphColoring (⊤ : SimpleGraph (Fin 2)) (fun _ => (0 : ℕ)) := by
  intro h
  obtain ⟨j, hj⟩ := h 1 (by decide) id Function.injective_id fun t => by
    fin_cases t
    decide
  exact hj rfl

/-- Non-vacuous witness instantiating `exists_nonrepetitive_graph_listColoring` at `Δ = 0`. -/
theorem witness_graph_listColoring_deg0 :
    let G : SimpleGraph (Fin 3) := ⊥
    let L : Fin 3 → Finset ℕ := fun v => {v.val, v.val + 10}
    ∃ c : Fin 3 → ℕ, (∀ v, c v ∈ L v) ∧ IsNonrepetitiveGraphColoring G c := by
  intro G L
  exact exists_nonrepetitive_graph_listColoring G (Δ := 0)
    (fun v => by fin_cases v <;> decide) L (fun v => by fin_cases v <;> decide)

/-- Non-vacuous witness instantiating `exists_nonrepetitive_graph_listColoring` at `Δ = 1`. -/
theorem witness_graph_listColoring_deg1 :
    let G : SimpleGraph (Fin 4) :=
      { Adj := fun u v => (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
          (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2)
        symm := ⟨fun _ _ h => by omega⟩
        loopless := ⟨fun _ h => by omega⟩ }
    let L : Fin 4 → Finset ℕ := fun v => {v.val, v.val + 1, v.val + 2, v.val + 3}
    ∃ c : Fin 4 → ℕ, (∀ v, c v ∈ L v) ∧ IsNonrepetitiveGraphColoring G c := by
  intro G L
  exact exists_nonrepetitive_graph_listColoring G (Δ := 1)
    (fun v => by fin_cases v <;> decide) L (fun v => by fin_cases v <;> decide)

/-- Non-vacuous witness instantiating `exists_nonrepetitive_graph_listColoring` at `Δ = 2`
(`C_5`). -/
theorem witness_graph_listColoring_deg2 :
    let G : SimpleGraph (Fin 5) :=
      { Adj := fun u v => (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
        symm := ⟨fun _ _ h => by rcases h with h | h <;> [exact Or.inr h; exact Or.inl h]⟩
        loopless := ⟨fun _ h => by omega⟩ }
    let L : Fin 5 → Finset ℕ := fun v => (Finset.range 10).image fun k => k + v.val
    ∃ c : Fin 5 → ℕ, (∀ v, c v ∈ L v) ∧ IsNonrepetitiveGraphColoring G c := by
  intro G L
  exact exists_nonrepetitive_graph_listColoring G (Δ := 2)
    (fun v => by fin_cases v <;> decide) L (fun v => by fin_cases v <;> decide)

/-- Non-vacuous witness instantiating `exists_nonrepetitive_graph_listColoring` at `Δ = 3`
(`K_4`). -/
theorem witness_graph_listColoring_deg3 :
    let G : SimpleGraph (Fin 4) := ⊤
    let L : Fin 4 → Finset ℕ := fun _ => Finset.range 20
    ∃ c : Fin 4 → ℕ, (∀ v, c v ∈ L v) ∧ IsNonrepetitiveGraphColoring G c := by
  intro G L
  exact exists_nonrepetitive_graph_listColoring G (Δ := 3)
    (fun v => by fin_cases v <;> decide) L (fun v => by fin_cases v <;> decide)

end CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.EntropyCompressionColoring
