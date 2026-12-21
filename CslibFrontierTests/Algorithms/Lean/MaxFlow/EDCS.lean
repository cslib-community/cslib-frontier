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

/-- On the `k = 1` extremal `3 × 3` graph, `extremalSubgraph 1` is a `(3, 2)`-EDCS with maximum
matchings `M_G` (`|M_G| = 3`) and `M_H` (`|M_H| = 2`) witnessing the `3/2` tightness ratio,
satisfying the EDCS approximation inequality `2 * 2 * |M| ≤ (2 * 3 + 2) * |M_H|` for every
matching `M` of `extremalGraph 1`, and satisfying the König sparsity bound
`|E(H)| ≤ 3 * |M_G|`. -/
theorem extremal_one_witness :
    IsEDCS (extremalGraph 1) (extremalSubgraph 1) 3 2 ∧
    ∃ M_G M_H,
      IsMaxMatching (extremalGraph 1) M_G ∧ M_G.card = 3 ∧
      IsMaxMatching (extremalSubgraph 1) M_H ∧ M_H.card = 2 ∧
      (∀ M, IsMatching (extremalGraph 1) M → 2 * 2 * M.card ≤ (2 * 3 + 2) * M_H.card) ∧
      (edgeSet (extremalSubgraph 1)).card ≤ 3 * M_G.card := by
  obtain ⟨hEDCS, ⟨M_G, hMG, hcardG⟩, ⟨M_H, hMH, hcardH⟩⟩ := edcs_extremal_three_half_tight 1
  exact ⟨hEDCS, M_G, M_H, hMG, hcardG, hMH, hcardH,
    fun _ hM => edcs_matching_approx hEDCS (by decide : 2 ≤ 3) hMH hM,
    edcs_card_le hEDCS hMG⟩

/-- Failing EDCS witness: the empty subgraph of a single-edge `1 × 1` graph fails `IsEDCS` for
every upper threshold `beta` and every positive lower threshold `betaLo ≥ 1`. -/
theorem not_isEDCS_empty_subgraph {beta betaLo : ℕ} (hlo : 1 ≤ betaLo) :
    ¬ IsEDCS (fun _ : Fin 1 × Fin 1 => true) (fun _ : Fin 1 × Fin 1 => false) beta betaLo := by
  intro h
  have hbound := h.lower 0 0 rfl rfl
  have hdeg : degLeft (fun _ : Fin 1 × Fin 1 => false) 0 +
      degRight (fun _ : Fin 1 × Fin 1 => false) 0 = 0 := by decide
  omega

/-- Running `K = 2` phases of truncated Hopcroft–Karp on a `3 × 3` matching graph produces a
matching `M₀` satisfying `2 * |M'| ≤ 3 * |M₀|` for every matching `M'`, forcing `|M₀| ≥ 2`. -/
theorem truncated_hk_witness :
    let G : Fin 3 × Fin 3 → Bool := fun p => decide (p.1 = p.2)
    let adj : Fin 3 → List (Fin 3) := fun u => [u]
    let res := hkLoop G adj 2 0 (Vector.replicate 3 none)
    IsMatching G (mateMatching res.mate) ∧
      (∀ M' : Finset (Fin 3 × Fin 3), IsMatching G M' →
        2 * M'.card ≤ 3 * (mateMatching res.mate).card) ∧
      2 ≤ (mateMatching res.mate).card := by
  intro G adj res
  have hadj : BipAdjValid G adj := by
    intro u v
    simp [G, adj, eq_comm]
  obtain ⟨hM, hbound⟩ := truncated_hk_approx hadj 2
  let M3 : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
  have hM3 : IsMatching G M3 := by decide
  have hcard3 : M3.card = 3 := by decide
  have hle : 2 * M3.card ≤ 3 * (mateMatching res.mate).card := hbound M3 hM3
  exact ⟨hM, hbound, by omega⟩

/-- Concrete lazy-epoch witness: starting from a tight `3/2`-approximate matching `M₀` of size `4`
on a `6`-edge matching graph `G₀` (`Fin 7 × Fin 7`), applying either `d = 1` edge insertion
(`G_ins`, inserting `(6, 6)`) or `d = 1` edge deletion (`G_del`, deleting `(3, 3)` and updating
`M₀` to `M_del` of size `3`) with `epochR = 4` preserves `6 * |M'| ≤ 14 * |M_curr|`. -/
theorem epoch_approx_witness :
    let G₀ : Fin 7 × Fin 7 → Bool := fun ⟨u, v⟩ => decide (u = v ∧ u.val < 6)
    let M₀ : Finset (Fin 7 × Fin 7) := {(0, 0), (1, 1), (2, 2), (3, 3)}
    let G_ins : Fin 7 × Fin 7 → Bool := fun p => G₀ p || decide (p = (6, 6))
    let G_del : Fin 7 × Fin 7 → Bool := fun p => G₀ p && decide (p ≠ (3, 3))
    let M_del : Finset (Fin 7 × Fin 7) := {(0, 0), (1, 1), (2, 2)}
    IsMatching G_ins M₀ ∧
      (edgeSet G_ins \ edgeSet G₀).card = 1 ∧ (edgeSet G₀ \ edgeSet G_ins).card = 0 ∧
      (∀ M' : Finset (Fin 7 × Fin 7), IsMatching G_ins M' →
        2 * (4 - 1) * M'.card ≤ (4 * 3 + 2) * M₀.card) ∧
    IsMatching G_del M_del ∧
      (edgeSet G_del \ edgeSet G₀).card = 0 ∧ (edgeSet G₀ \ edgeSet G_del).card = 1 ∧
      (∀ M' : Finset (Fin 7 × Fin 7), IsMatching G_del M' →
        2 * (4 - 1) * M'.card ≤ (4 * 3 + 2) * M_del.card) := by
  intro G₀ M₀ G_ins G_del M_del
  have hM0_card : M₀.card = 4 := by decide
  have hMd_card : M_del.card = 3 := by decide
  have hG0_card : (edgeSet G₀).card = 6 := by decide
  have hIns_add : (edgeSet G_ins \ edgeSet G₀).card = 1 := by decide
  have hIns_del : (edgeSet G₀ \ edgeSet G_ins).card = 0 := by decide
  have hDel_add : (edgeSet G_del \ edgeSet G₀).card = 0 := by decide
  have hDel_del : (edgeSet G₀ \ edgeSet G_del).card = 1 := by decide
  have hEp0 : ∀ M'' : Finset (Fin 7 × Fin 7), IsMatching G₀ M'' → 2 * M''.card ≤ 3 * M₀.card := by
    intro M'' hM''
    have hsub : M'' ⊆ edgeSet G₀ := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM''.1 e he⟩
    have hle := Finset.card_le_card hsub
    omega
  refine ⟨by decide, hIns_add, hIns_del, fun M' hM' => ?_,
    by decide, hDel_add, hDel_del, fun M' hM' => ?_⟩
  · exact epoch_approx_preserved (G₀ := G₀) (G_curr := G_ins) (M₀ := M₀) (M_curr := M₀)
      (A := 2) (B := 3) (epochR := 4) (d := 1) (by decide) (by omega) (by omega)
      (by omega) hEp0 hM'
  · exact epoch_approx_preserved (G₀ := G₀) (G_curr := G_del) (M₀ := M₀) (M_curr := M_del)
      (A := 2) (B := 3) (epochR := 4) (d := 1) (by decide) (by omega) (by omega)
      (by omega) hEp0 hM'

end

end CslibFrontierTests.Algorithms.Lean.MaxFlow.EDCS
