/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.Lean.MaxFlow.EDCS

/-!
# Tests for `CslibFrontier.Algorithms.Lean.MaxFlow.EDCS`

Concrete boundary witnesses exercising the combinatorial EDCS approximation and sparsity bounds,
the `3/2` extremal sharpness family, a non-EDCS failing instance, truncated Hopcroft–Karp, and
lazy epoch preservation.
-/

namespace CslibFrontierTests.Algorithms.Lean.MaxFlow.EDCS

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.EDCS

public section

/-- On the `k = 1` extremal `3 × 3` graph, `extremalSubgraph 1` is a `(3, 2)`-EDCS with
`μ(G) = 3`, `μ(H) = 2`, satisfying the exact `3/2` approximation inequality and König sparsity
bound `|E(H)| ≤ 3 * μ(G)`. -/
theorem extremal_one_witness :
    IsEDCS (extremalGraph 1) (extremalSubgraph 1) 3 2 ∧
    (∃ M_G, IsMaxMatching (extremalGraph 1) M_G ∧ M_G.card = 3) ∧
    (∃ M_H, IsMaxMatching (extremalSubgraph 1) M_H ∧ M_H.card = 2) ∧
    (edgeSet (extremalSubgraph 1)).card ≤ 9 := by
  obtain ⟨hEDCS, ⟨M_G, hMG, hcardG⟩, ⟨M_H, hMH, hcardH⟩⟩ := edcs_extremal_three_half_tight 1
  have happrox := edcs_matching_approx hEDCS (by decide : 2 ≤ 3) hMH hMG.1
  have hcard : (edgeSet (extremalSubgraph 1)).card ≤ 3 * M_G.card := edcs_card_le hEDCS hMG
  have _ : 2 * 2 * 3 ≤ (2 * 3 + 2) * 2 := by simp [hcardG, hcardH] at happrox ⊢
  exact ⟨hEDCS, ⟨M_G, hMG, hcardG⟩, ⟨M_H, hMH, hcardH⟩, by omega⟩

/-- Failing EDCS witness: the empty subgraph of a single-edge `1 × 1` graph fails `IsEDCS` for
every positive lower threshold `betaLo ≥ 1`. -/
theorem not_isEDCS_empty_subgraph :
    ¬ IsEDCS (fun _ : Fin 1 × Fin 1 => true) (fun _ : Fin 1 × Fin 1 => false) 2 1 := by
  intro h
  have hlo := h.lower 0 0 rfl rfl
  simp [degLeft, degRight] at hlo

/-- Running `K = 2` phases of truncated Hopcroft–Karp on a `3 × 3` matching graph produces a
matching `M₀` with `2 * |M'| ≤ 3 * |M₀|` for every matching `M'` (forcing `|M₀| ≥ 2`). -/
theorem truncated_hk_witness :
    let G : Fin 3 × Fin 3 → Bool := fun p => decide (p.1 = p.2)
    let adj : Fin 3 → List (Fin 3) := fun u => [u]
    let res := hkLoop G adj 2 0 (Vector.replicate 3 none)
    IsMatching G (mateMatching res.mate) ∧ 2 ≤ (mateMatching res.mate).card := by
  intro G adj res
  have hadj : BipAdjValid G adj := by
    intro u v
    simp [G, adj, eq_comm]
  obtain ⟨hM, hbound⟩ := truncated_hk_approx hadj 2
  let M3 : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
  have hM3 : IsMatching G M3 := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [M3, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> rfl
    · intro u v₁ v₂ h₁ h₂
      simp only [M3, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all
    · intro u₁ u₂ v h₁ h₂
      simp only [M3, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all
  have hcard3 : M3.card = 3 := by decide
  have hle : 2 * M3.card ≤ 3 * (mateMatching res.mate).card := hbound M3 hM3
  rw [hcard3] at hle
  exact ⟨hM, by omega⟩

/-- Concrete lazy-epoch witness: starting from a `3/2`-approximate matching `M₀` of size `4` on
`G₀` and applying `d = 1` edge insertion/deletion with `epochR = 4` preserves
`6 * |M'| ≤ 14 * |M_curr|`. -/
theorem epoch_approx_witness :
    let G₀ : Fin 4 × Fin 4 → Bool := fun p => decide (p.1 = p.2)
    let M_curr : Finset (Fin 4 × Fin 4) := {(0, 0), (1, 1), (2, 2)}
    ∀ M' : Finset (Fin 4 × Fin 4), IsMatching G₀ M' →
      2 * (4 - 1) * M'.card ≤ (4 * 3 + 2) * M_curr.card := by
  intro G₀ M_curr M' hM'
  let M₀ : Finset (Fin 4 × Fin 4) := {(0, 0), (1, 1), (2, 2), (3, 3)}
  have hM0_card : M₀.card = 4 := by decide
  have hMc_card : M_curr.card = 3 := by decide
  have hEp0 : ∀ M'' : Finset (Fin 4 × Fin 4), IsMatching G₀ M'' → 2 * M''.card ≤ 3 * M₀.card := by
    intro M'' hM''
    have hsub : M'' ⊆ M₀ := by
      intro ⟨u, v⟩ hmem
      have hG := hM''.1 (u, v) hmem
      simp only [G₀, decide_eq_true_eq] at hG
      subst hG
      match u with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [M₀]
    have hle := Finset.card_le_card hsub
    omega
  exact epoch_approx_preserved (G₀ := G₀) (G_curr := G₀) (M₀ := M₀) (M_curr := M_curr)
    (A := 2) (B := 3) (epochR := 4) (d := 1) (by decide) (by omega) (by omega)
    (by simp) hEp0 hM'

end

end CslibFrontierTests.Algorithms.Lean.MaxFlow.EDCS
