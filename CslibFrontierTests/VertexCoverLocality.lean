/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.Locality

/-!
# Tests: `k`-Vertex-Cover in a local AC⁰ class

The class form of the `[OS18]` `k`-Vertex-Cover bullet at `k = (log₂ n) ²` and at `k = 1`, the
locality bound read at an input length `n.choose 2` and its non-vacuity there, and the boundary of
the language on the triangle: it has a vertex cover of two vertices and none of one.
-/

namespace CslibFrontierTests.VertexCoverLocality

open Filter Cslib Cslib.Complexity.VertexCover Cslib.Circuits.Boolean Cslib.BitString.Graph

/-- The class form at `C = 2`: depth `117` and locality `(log₂ n) ^ 8`. -/
example : ∃ S : ℕ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, (S m : ℝ) ≤ (m : ℝ) ^ (1 + ε)) ∧
    LocalAC0Class 117 (fun _ => 1) (fun m => Nat.log 2 (Nat.sqrt (2 * m) + 1) ^ 8) (fun _ => 1) S
      (edgeWords fun n => Nat.log 2 n ^ 2) (edgeWords fun n => Nat.log 2 n ^ 2)ᶜ :=
  localAC0Class_edgeWords (C := 2)

/-- The class form at `C = 0`, where `k = 1`: depth `21` and locality `1`. -/
example : ∃ S : ℕ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, (S m : ℝ) ≤ (m : ℝ) ^ (1 + ε)) ∧
    LocalAC0Class 21 (fun _ => 1) (fun _ => 1) (fun _ => 1) S (edgeWords fun _ => 1)
      (edgeWords fun _ => 1)ᶜ := by
  simpa using localAC0Class_edgeWords (C := 0)

/-- At the length of `1048576`-vertex graphs the locality bound is read at `n = 1048576`, and an
oracle gate reads far fewer bits than the input has. -/
example : Nat.sqrt (2 * (1048576 * 1048575 / 2)) + 1 = 1048576 ∧
    Nat.log 2 1048576 ^ 8 < 1048576 * 1048575 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [show 2 * (1048576 * 1048575 / 2) = 1048575 * 1048575 + 1048575 by norm_num,
      Nat.sqrt_add_eq 1048575 (by omega)]
  · rw [show Nat.log 2 1048576 = 20 from Nat.log_pow one_lt_two 20]
    norm_num

/-- The triangle has no vertex cover of one vertex. -/
example : List.ofFn (fun _ : Fin (edgeCount 3) => true) ∉ edgeWords fun _ => 1 := by
  rw [ofFn_mem_edgeWords_iff, graph_true]
  rintro ⟨S, hS, hc⟩
  have h : ∀ T : Finset (Fin 3), T.card ≤ 1 → ¬∀ u v : Fin 3, u ≠ v → u ∈ T ∨ v ∈ T := by decide
  exact h S hS fun u v huv => hc huv

/-- The triangle has a vertex cover of two vertices. -/
example : List.ofFn (fun _ : Fin (edgeCount 3) => true) ∈ edgeWords fun _ => 2 := by
  rw [ofFn_mem_edgeWords_iff, graph_true]
  have h : ∀ T ∈ [({0, 1} : Finset (Fin 3))], ∀ u v : Fin 3, u ≠ v → u ∈ T ∨ v ∈ T := by decide
  exact ⟨{0, 1}, by decide, fun u v huv => h _ (List.mem_singleton_self _) u v huv⟩

end CslibFrontierTests.VertexCoverLocality
