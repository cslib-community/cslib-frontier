/-
Copyright (c) 2026 Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Cherepanov
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.SmallSetExpansion
import Mathlib.Tactic.FinCases

/-!
# Client and non-vacuity tests for `SmallSetExpansionHypothesis`

Concrete positive, negative, and client witnesses for
`CslibFrontier.Computability.Complexity.Problems.SmallSetExpansion`:

* Concrete positive (`2 K₂`, `1`-regular on `4` vertices) and negative (`K₄`, `3`-regular on `4`
  vertices) promise witnesses for `smallSetExpansionGap (1 / 3) (1 / 2)`.
* Client checks of `smallSetExpansionGap_mem_PromiseNP`,
  `SmallSetExpansionHypothesis.P_eq_NP_iff_forall_mem_PromiseP`, and
  `SmallSetExpansionHypothesis.exists_notMem_PromiseP_of_P_ne_NP`.
-/

set_option linter.privateModule false

open Cslib.Complexity Turing.MultiTapeTM

namespace Cslib.Tests.SmallSetExpansion

private def fin4Equiv (edges : List (ℕ × ℕ)) :
    Fin 4 ≃ {v // v ∈ ({ vertices := [0, 1, 2, 3], edges := edges } : Graph).vertices} where
  toFun i := ⟨i.val, by
    change i.val ∈ ([0, 1, 2, 3] : List ℕ)
    fin_cases i <;> decide⟩
  invFun := fun ⟨u, hu⟩ => ⟨u, by
    change u ∈ ([0, 1, 2, 3] : List ℕ) at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> decide⟩
  left_inv i := by ext; rfl
  right_inv u := by ext; rfl

private theorem card_four_vertices (edges : List (ℕ × ℕ)) :
    Fintype.card {v // v ∈ ({ vertices := [0, 1, 2, 3], edges := edges } : Graph).vertices} = 4 :=
  Fintype.card_of_bijective (fin4Equiv edges).bijective

private theorem degree_induced_four (edges : List (ℕ × ℕ))
    (u : {v // v ∈ ({ vertices := [0, 1, 2, 3], edges := edges } : Graph).vertices}) :
    ({ vertices := [0, 1, 2, 3], edges := edges } : Graph).induced.degree u =
      ((Finset.univ : Finset (Fin 4)).filter fun j =>
        ({ vertices := [0, 1, 2, 3], edges := edges } : Graph).adjBool u.val j.val).card := by
  let G : Graph := { vertices := [0, 1, 2, 3], edges := edges }
  rw [SimpleGraph.degree, ← Finset.card_map (fin4Equiv edges).symm.toEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
    Finset.mem_filter, Finset.mem_univ, true_and, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨w, hadj, rfl⟩
    exact hadj
  · intro hadj
    exact ⟨fin4Equiv edges j, hadj, (fin4Equiv edges).symm_apply_apply j⟩

private theorem card_interedges_four (edges : List (ℕ × ℕ))
    (S : Finset {v // v ∈ ({ vertices := [0, 1, 2, 3], edges := edges } : Graph).vertices}) :
    (({ vertices := [0, 1, 2, 3], edges := edges } : Graph).induced.interedges S Sᶜ).card =
      (((Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4))).filter fun ij =>
        decide (ij.1 ∈ S.map (fin4Equiv edges).symm.toEmbedding) &&
          !decide (ij.2 ∈ S.map (fin4Equiv edges).symm.toEmbedding) &&
          ({ vertices := [0, 1, 2, 3], edges := edges } : Graph).adjBool
            ij.1.val ij.2.val).card := by
  let G : Graph := { vertices := [0, 1, 2, 3], edges := edges }
  let T : Finset (Fin 4) := S.map (fin4Equiv edges).symm.toEmbedding
  refine Finset.card_bij
    (fun uv _ => ((fin4Equiv edges).symm uv.1, (fin4Equiv edges).symm uv.2))
    (fun uv huv => ?_)
    (fun uv₁ _ uv₂ _ heq => ?_)
    (fun ij hij => ?_)
  · obtain ⟨h1, h2, hadj⟩ := G.induced.mem_interedges_iff.1 huv
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    have hadj_val :
        G.toSimpleGraph.Adj ((fin4Equiv edges).symm uv.1).val ((fin4Equiv edges).symm uv.2).val :=
      Graph.induced_adj.1 hadj
    simp [G, h1, Finset.mem_compl.1 h2, hadj_val]
  · exact Prod.ext ((fin4Equiv edges).symm.injective (Prod.mk.inj heq).1)
      ((fin4Equiv edges).symm.injective (Prod.mk.inj heq).2)
  · obtain ⟨_, hcond⟩ := Finset.mem_filter.1 hij
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, Graph.adjBool_eq_true_iff] at hcond
    obtain ⟨⟨hT1, hT2⟩, hadj⟩ := hcond
    refine ⟨(fin4Equiv edges ij.1, fin4Equiv edges ij.2),
      G.induced.mk_mem_interedges_iff.2 ⟨?_, ?_, hadj⟩, by simp⟩
    · obtain ⟨w, hwS, hw⟩ := Finset.mem_map.1 hT1
      have hweq : w = fin4Equiv edges ij.1 := by
        simpa using congrArg (fin4Equiv edges) hw
      exact hweq ▸ hwS
    · refine Finset.mem_compl.2 fun hS2 => hT2 ?_
      exact Finset.mem_map.2 ⟨fin4Equiv edges ij.2, hS2, (fin4Equiv edges).symm_apply_apply ij.2⟩

/-- Two disjoint copies of `K₂` (`1`-regular on `4` vertices) lie in
`(smallSetExpansionGap (1 / 3) (1 / 2)).yes` (witnessed by `{0, 1}` with expansion `0`). -/
example :
    ({ graph := { vertices := [0, 1, 2, 3], edges := [(0, 1), (2, 3)] }, degree := 1 } :
      RegularGraphInstance) ∈ (smallSetExpansionGap (1 / 3) (1 / 2)).yes := by
  let edges : List (ℕ × ℕ) := [(0, 1), (2, 3)]
  have hcard4 := card_four_vertices edges
  refine ⟨⟨by decide, fun u => ?_, by rw [hcard4]; norm_num⟩, ?_⟩
  · rw [degree_induced_four edges u]
    have hi : ∃ i : Fin 4, fin4Equiv edges i = u := ⟨_, (fin4Equiv edges).apply_symm_apply u⟩
    obtain ⟨i, rfl⟩ := hi
    fin_cases i <;> decide
  · let S : Finset {v // v ∈ ({ vertices := [0, 1, 2, 3], edges := edges } : Graph).vertices} :=
      ({0, 1} : Finset (Fin 4)).map (fin4Equiv edges).toEmbedding
    have hScard : S.card = 2 := by rw [Finset.card_map]; decide
    refine ⟨S, by rw [hcard4, hScard]; norm_num, by rw [hcard4, hScard]; norm_num, ?_⟩
    simp only [normalizedEdgeExpansion]
    rw [card_interedges_four edges S, hScard]
    have hT : S.map (fin4Equiv edges).symm.toEmbedding = ({0, 1} : Finset (Fin 4)) := by
      ext i
      simp [S]
    rw [hT]
    have hzero :
        (((Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4))).filter fun ij =>
          decide (ij.1 ∈ ({0, 1} : Finset (Fin 4))) &&
            !decide (ij.2 ∈ ({0, 1} : Finset (Fin 4))) &&
            ({ vertices := [0, 1, 2, 3], edges := edges } : Graph).adjBool ij.1.val ij.2.val).card =
          0 := by decide
    rw [hzero]
    norm_num

/-- Complete graph `K₄` (`3`-regular on `4` vertices) lies in
`(smallSetExpansionGap (1 / 3) (1 / 2)).no` (every nonempty `S` of size `≤ 2` has expansion
`≥ 2 / 3`). -/
example :
    ({ graph := { vertices := [0, 1, 2, 3],
                  edges := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] },
       degree := 3 } : RegularGraphInstance) ∈
      (smallSetExpansionGap (1 / 3) (1 / 2)).no := by
  let edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  have hcard4 := card_four_vertices edges
  refine ⟨⟨by decide, fun u => ?_, by rw [hcard4]; norm_num⟩, by norm_num, fun S hSne hSle => ?_⟩
  · rw [degree_induced_four edges u]
    have hi : ∃ i : Fin 4, fin4Equiv edges i = u := ⟨_, (fin4Equiv edges).apply_symm_apply u⟩
    obtain ⟨i, rfl⟩ := hi
    fin_cases i <;> decide
  · let T : Finset (Fin 4) := S.map (fin4Equiv edges).symm.toEmbedding
    have hTcard : T.card = S.card := Finset.card_map _
    have hTpos : 1 ≤ T.card := hTcard ▸ hSne.card_pos
    have hTle2 : T.card ≤ 2 := by
      rw [hcard4] at hSle
      have hq : (S.card : ℚ) ≤ 2 := by linarith
      exact hTcard ▸ (by exact_mod_cast hq)
    have hall : ∀ U ∈ (Finset.univ : Finset (Fin 4)).powerset,
        1 ≤ U.card → U.card ≤ 2 →
        2 * U.card ≤
          (((Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4))).filter fun ij =>
            decide (ij.1 ∈ U) && !decide (ij.2 ∈ U) &&
              ({ vertices := [0, 1, 2, 3], edges := edges } : Graph).adjBool
                ij.1.val ij.2.val).card := by
      decide
    have hbound := hall T (Finset.mem_powerset.2 (Finset.subset_univ T)) hTpos hTle2
    simp only [normalizedEdgeExpansion]
    rw [card_interedges_four edges S, ← hTcard]
    have hdT_pos : (0 : ℚ) < (3 : ℕ) * T.card := by
      have : 0 < T.card := hTpos
      positivity
    rw [show (1 : ℚ) - 1 / 3 = 2 / 3 by norm_num, div_le_div_iff₀ (by norm_num) hdT_pos]
    have hcast : ((2 * T.card : ℕ) : ℚ) ≤
        ((((Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4))).filter fun ij =>
          decide (ij.1 ∈ T) && !decide (ij.2 ∈ T) &&
            ({ vertices := [0, 1, 2, 3], edges := edges } : Graph).adjBool
              ij.1.val ij.2.val).card : ℚ) := by
      exact_mod_cast hbound
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hcast ⊢
    linarith

/-- Every `smallSetExpansionGap η δ` with `0 ≤ η` and `0 ≤ δ` lies in `PromiseNP`, and under
`SmallSetExpansionHypothesis` and `P ≠ NP` separates `PromiseNP` from `PromiseP`. -/
example (hSSE : SmallSetExpansionHypothesis) (hPNP : P encBits ≠ NP encBits) :
    smallSetExpansionGap (1 / 4) (1 / 4) ∈ PromiseNP encRegularGraphInstance ∧
    (P encBits = NP encBits ↔
      ∀ η : ℚ, 0 < η → η < 1 / 2 → ∀ δ : ℚ, 0 < δ → δ ≤ 1 / 2 →
        smallSetExpansionGap η δ ∈ PromiseP encRegularGraphInstance) ∧
    ∃ δ : ℚ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      smallSetExpansionGap (1 / 4) δ ∈ PromiseNP encRegularGraphInstance ∧
      smallSetExpansionGap (1 / 4) δ ∉ PromiseP encRegularGraphInstance :=
  ⟨smallSetExpansionGap_mem_PromiseNP (by norm_num) (by norm_num),
    hSSE.P_eq_NP_iff_forall_mem_PromiseP,
    hSSE.exists_notMem_PromiseP_of_P_ne_NP hPNP (by norm_num) (by norm_num)⟩

end Cslib.Tests.SmallSetExpansion
