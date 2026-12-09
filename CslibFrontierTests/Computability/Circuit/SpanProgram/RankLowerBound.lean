/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.SpanProgram.RankLowerBound

/-!
# Tests for monotone span program rank bounds, connectivity separation, and submodular ceiling

Concrete witnesses exercising `Cslib.Circuits.MonotoneSpanProgram.size`, Gál's rank-partition and
Hadamard-rank criterion, monotone formula compilation, undirected `stConnectivity` span programs,
and Razborov's submodular witness-rank bounds.
-/

namespace CslibFrontierTests.Computability.Circuit.SpanProgram.RankLowerBound

open Cslib Cslib.Circuits Cslib.Circuits.MonotoneSpanProgram

-- `size`, `size_or`, and `size_and` on concrete 2-party singleton programs.
example :
    ((singleton ℝ (0 : Fin 2)).or (singleton ℝ (1 : Fin 2))).size = 2 ∧
      ((singleton ℝ (0 : Fin 2)).and (singleton ℝ (1 : Fin 2))).size = 2 := by
  simp [size, MonotoneSpanProgram.singleton]

-- Gál's rank partition and Hadamard-rank criterion on `singleton ℝ 0` over `Fin 2`.
example :
    let P := singleton ℝ (0 : Fin 2)
    let x : Unit → Finset (Fin 2) := fun _ => {0}
    let y : Unit → Finset (Fin 2) := fun _ => {1}
    let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1
    (∃ R : Fin 2 → Matrix Unit Unit ℝ,
      (∀ i u v, R i u v ≠ 0 → i ∈ x u ∧ i ∉ y v) ∧
      (∀ i, (R i).rank ≤ P.rowDim i) ∧
      ∑ i : Fin 2, R i = Matrix.of fun _ _ => (1 : ℝ)) ∧
    A.rank ≤ P.size * Finset.univ.sup (fun i : Fin 2 => (posWitnessSlice x y A i).rank) := by
  intro P x y A
  have hx : ∀ u, P.Accepts (x u) := fun _ => by simp [P, x]
  have hy : ∀ v, ¬ P.Accepts (y v) := fun _ => by simp [P, y]
  exact ⟨P.exists_gal_partition x y hx hy,
    P.rank_le_size_mul_sup_rank_posWitnessSlice x y hx hy A⟩

-- Monotone formula simulation on `x₀ ∨ x₁`: compiles to a span program of size ≤ 2.
example :
    ∃ P : MonotoneSpanProgram ℝ (Fin 2),
      P.size ≤ 2 ∧ ¬ P.Accepts ∅ ∧ P.Accepts {0} := by
  let φ : Formula Monotone.signature 2 := Monotone.or (.input 0) (.input 1)
  obtain ⟨P, hsz, hacc⟩ := exists_monotoneSpanProgram_of_formula ℝ φ (by decide)
  refine ⟨P, by simpa [φ, Monotone.or, Fin.sum_univ_two] using hsz, ?_, ?_⟩
  · have h0 := hacc (fun _ => false)
    simpa [φ] using h0
  · have h1 := hacc (fun i => decide (i = 0))
    have hfilt : (Finset.univ.filter fun i : Fin 2 => decide (i = 0) = true) = {0} := by decide
    rw [hfilt] at h1
    exact h1.mpr (by decide)

-- Incidence monotone span program for `stConnectivity` on 3 vertices has size `3.choose 2 = 3`.
example :
    ∃ P : MonotoneSpanProgram ℝ (Fin (BitString.Graph.edgeCount 3)),
      P.size = 3 ∧ ¬ P.Accepts ∅ ∧ P.Accepts Finset.univ := by
  obtain ⟨P, hsz, hacc⟩ :=
    exists_monotoneSpanProgram_stConnectivity ℝ (s := (0 : Fin 3)) (t := (2 : Fin 3)) (by decide)
  refine ⟨P, by rw [hsz, BitString.Graph.edgeCount_eq_choose]; decide, ?_, ?_⟩
  · have h0 := hacc (fun _ => false)
    have hnr :
        ¬ (BitString.Graph.graph (fun _ : Fin (BitString.Graph.edgeCount 3) => false)).Reachable
          (0 : Fin 3) (2 : Fin 3) := by
      rintro ⟨w⟩
      cases w with
      | cons hab _ =>
        have hbit := (BitString.Graph.graph_adj hab.ne).mp hab
        simp at hbit
    have hf : BitString.Graph.stConnectivity (0 : Fin 3) (2 : Fin 3) (fun _ => false) ≠ true := by
      rw [Ne, BitString.Graph.stConnectivity_eq_true]
      exact hnr
    simpa using mt h0.mp hf
  · have h1 := hacc (fun _ => true)
    have hr :
        (BitString.Graph.graph (fun _ : Fin (BitString.Graph.edgeCount 3) => true)).Reachable
          (0 : Fin 3) (2 : Fin 3) :=
      SimpleGraph.Adj.reachable ((BitString.Graph.graph_adj (by decide : (0 : Fin 3) ≠ 2)).mpr rfl)
    have ht : BitString.Graph.stConnectivity (0 : Fin 3) (2 : Fin 3) (fun _ => true) = true :=
      BitString.Graph.stConnectivity_eq_true.mpr hr
    simpa using h1.mpr ht

-- Razborov's submodular witness-rank inequality and `4 N` witness-rank ceiling on a 2 × 2 matrix.
example :
    let x : Fin 2 → Finset (Fin 2) := fun u => {u}
    let y : Fin 2 → Finset (Fin 2) := fun _ => ∅
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    A.rank ≤ 4 * Fintype.card (Fin 2) *
      Finset.univ.sup (fun i : Fin 2 =>
        max (posWitnessSlice x y A i).rank (negWitnessSlice x y A i).rank) := by
  intro x y A
  exact rank_le_four_mul_card_mul_sup_witnessSlice x y
    (fun u _ => (Finset.singleton_nonempty u).ne_empty) A

end CslibFrontierTests.Computability.Circuit.SpanProgram.RankLowerBound
