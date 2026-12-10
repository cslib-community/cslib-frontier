/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Frege.PHPSwitching

/-!
# Client tests for the Matching and Pigeonhole Switching Lemma (`PHPSwitching`)

Exercises the public interface of `CslibFrontier.Logics.Propositional.Frege.PHPSwitching` from a
strict `module` client using ordinary `import` (no `import all`, no `native_decide`):

* Exact leaf soundness (`canonTree_leaf_true_iff`, `canonTree_leaf_false_iff`) on `K_{2,1}` for a
  single-matching disjunction `[δ]` and for the empty disjunction `[]`.
* Concrete non-vacuous instantiation of `card_bad_canonTree_mul_pow_le`, `two_pow_mul_card_bad_le`,
  and `exists_extension_canonTree_height_lt` on `K_{n+33, n+32}` (`r = 1, ℓ = 1, s = 1`) for a
  nonempty family `ℱ = {[δ]}`.
* Boundary checks at `s = 0`, `r = 0, ℓ = ρ₀.freeRight.card`, and `ℓ > n` (confirming no
  `ℕ`-truncation in `two_pow_mul_card_bad_le`).
* Generic `card_bad_canonTree_ofSize_mul_pow_le` check on a non-bipartite complete graph
  `⊤ : SimpleGraph (Fin 3)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.Frege.PHPSwitching

open Cslib.Logic.PL.PHP

/-! ### Leaf soundness of `canonTree` on `K_{2,1}` -/

private def pair00 (m n : ℕ) [NeZero m] [NeZero n] : PartialMatching (bipartiteGraph m n) :=
  PartialMatching.empty.insertEdge (toLex (Sum.inl 0)) (toLex (Sum.inr 0))
    (bipartiteGraph_adj_inl_inr 0 0) (PartialMatching.empty_toFun _) (PartialMatching.empty_toFun _)

/-- Every `true`-leaf of `canonTree [δ]` extends `δ`, every `false`-leaf is inconsistent with `δ`,
and `canonTree []` has no `true`-leaves. -/
example :
    let δ : PartialMatching (bipartiteGraph 2 1) := pair00 2 1
    let ρ₀ : PartialMatching (bipartiteGraph 2 1) := PartialMatching.empty
    let T := canonTree [δ] ρ₀
    (∀ π, (π, true) ∈ MatchingTree.leaves ρ₀ T → π.Extends δ) ∧
    (∀ π, (π, false) ∈ MatchingTree.leaves ρ₀ T → ¬ π.Consistent δ) ∧
    (∀ π, (π, true) ∉ MatchingTree.leaves ρ₀ (canonTree [] ρ₀)) := by
  intro δ ρ₀ T
  refine ⟨fun π hmem => ?_, fun π hmem => ?_, fun π hmem => ?_⟩
  · obtain ⟨δ', hδ', hExt⟩ := (canonTree_leaf_true_iff hmem).mp rfl
    simp only [List.mem_singleton] at hδ'
    subst hδ'
    exact hExt
  · exact (canonTree_leaf_false_iff hmem).mp rfl δ (List.mem_singleton.mpr rfl)
  · obtain ⟨δ', hδ', -⟩ := (canonTree_leaf_true_iff hmem).mp rfl
    cases hδ'

/-! ### Non-vacuous switching witness on `K_{n+33, n+32}` -/

/-- Non-vacuous instantiation of the counting bound, `2 ^ (-s)` fraction bound, and simultaneous
union-bound collapse on `K_{k+1, k}` (`k = n + 32, r = 1, ℓ = 1, s = 1`) for
`ℱ = {[pair00 (k + 1) k]}`. -/
example (n : ℕ) :
    let ρ₀ : PartialMatching (bipartiteGraph (n + 32 + 1) (n + 32)) := PartialMatching.empty
    let F : List (PartialMatching (bipartiteGraph (n + 32 + 1) (n + 32))) :=
      [pair00 (n + 32 + 1) (n + 32)]
    ((ρ₀.extensions (n + 32) 1).filter fun ρ => 2 ≤ (canonTree F ρ).height).card * (n + 32) ≤
      (ρ₀.extensions (n + 32) 1).card * 8 ∧
    2 * ((ρ₀.extensions (n + 32) 1).filter fun ρ => 2 ≤ (canonTree F ρ).height).card ≤
      (ρ₀.extensions (n + 32) 1).card ∧
    ∃ ρ ∈ ρ₀.extensions (n + 32) 1, (canonTree F ρ).height < 2 := by
  intro ρ₀ F
  have hF : ∀ π ∈ F, π.size ≤ 1 := by
    intro π hπ
    simp only [F, List.mem_singleton] at hπ
    subst hπ
    have hsz := PartialMatching.size_insertEdge
      (PartialMatching.empty : PartialMatching (bipartiteGraph (n + 32 + 1) (n + 32)))
      (bipartiteGraph_adj_inl_inr 0 0) (PartialMatching.empty_toFun _)
      (PartialMatching.empty_toFun _)
    rw [PartialMatching.size_empty] at hsz
    exact hsz.le
  have hfree : ρ₀.freeRight.card = n + 32 := by simp [ρ₀]
  have hsub : n + 32 - 1 + 1 = n + 32 := by omega
  have hcount := card_bad_canonTree_mul_pow_le (ρ₀ := ρ₀) (ℓ := 1) (s := 1) (r := 1) hF
  have hfrac := two_pow_mul_card_bad_le (ρ₀ := ρ₀) (ℓ := 1) (s := 1) (r := 1) hF (by omega)
  have hℱ : ∀ G ∈ ({F} : Finset _), ∀ π ∈ G, π.size ≤ 1 := by
    intro G hG
    simp only [Finset.mem_singleton] at hG
    exact hG ▸ hF
  obtain ⟨ρ, hρ, hlt⟩ := exists_extension_canonTree_height_lt (ρ₀ := ρ₀) (ℓ := 1) (s := 1) (r := 1)
    hℱ (by simp) (by omega) (by omega)
  refine ⟨?_, ?_, ρ, hρ, hlt F (Finset.mem_singleton_self F)⟩
  · simpa [hfree, hsub] using hcount
  · simpa using hfrac

/-! ### Boundary checks at `s = 0`, `r = 0`, and `ℓ > n` -/

/-- Boundary check: `s = 0`, `r = 0` at full `ℓ = 2` on `K_{3,2}`, and `ℓ = 3 > 2` (empty). -/
example :
    let ρ₀ : PartialMatching (bipartiteGraph (2 + 1) 2) := PartialMatching.empty
    let F0 : List (PartialMatching (bipartiteGraph (2 + 1) 2)) := [PartialMatching.empty]
    ((ρ₀.extensions 2 2).filter fun ρ => 2 * 0 ≤ (canonTree F0 ρ).height).card *
        (ρ₀.freeRight.card - 2 + 1) ^ 0 ≤
      (ρ₀.extensions 2 2).card * (2 * 0 * (2 * (2 + 1)) ^ 2) ^ 0 ∧
    2 * ((ρ₀.extensions 2 2).filter fun ρ => 2 * 1 ≤ (canonTree F0 ρ).height).card ≤
      (ρ₀.extensions 2 2).card ∧
    2 * ((ρ₀.extensions 2 3).filter fun ρ => 2 * 1 ≤ (canonTree F0 ρ).height).card ≤
      (ρ₀.extensions 2 3).card ∧
    ∃ ρ ∈ ρ₀.extensions 2 2, (canonTree F0 ρ).height < 2 * 1 := by
  intro ρ₀ F0
  have hF0 : ∀ π ∈ F0, π.size ≤ 0 := by
    intro π hπ
    simp only [F0, List.mem_singleton] at hπ
    subst hπ
    simp
  have hfree : ρ₀.freeRight.card = 2 := by simp [ρ₀]
  have hs0 := card_bad_canonTree_mul_pow_le (ρ₀ := ρ₀) (ℓ := 2) (s := 0) (r := 0) hF0
  have hr0 := two_pow_mul_card_bad_le (ρ₀ := ρ₀) (ℓ := 2) (s := 1) (r := 0) hF0 (by simp)
  have hgt := two_pow_mul_card_bad_le (ρ₀ := ρ₀) (ℓ := 3) (s := 1) (r := 0) hF0 (by simp)
  have hℱ0 : ∀ G ∈ ({F0} : Finset _), ∀ π ∈ G, π.size ≤ 0 := by
    intro G hG
    simp only [Finset.mem_singleton] at hG
    exact hG ▸ hF0
  obtain ⟨ρ, hρ, hlt⟩ := exists_extension_canonTree_height_lt (ρ₀ := ρ₀) (ℓ := 2) (s := 1) (r := 0)
    hℱ0 (by simp) (by omega) (by simp)
  exact ⟨hs0, by simpa using hr0, by simpa using hgt, ρ, hρ, hlt F0 (Finset.mem_singleton_self F0)⟩

/-- Generic switching lemma instantiated on the non-bipartite complete graph `K₃`. -/
example :
    let ρ₀ : PartialMatching (⊤ : SimpleGraph (Fin 3)) := .empty
    let e01 : PartialMatching (⊤ : SimpleGraph (Fin 3)) := ρ₀.insertEdge 0 1 (by decide) rfl rfl
    ((ρ₀.extensionsOfSize 0).filter fun ρ => 2 * 1 ≤ (canonTree [e01] ρ).height).card * 1 ^ 1 ≤
      (ρ₀.extensionsOfSize 0).card * (2 * 1 * 2 * 2 * 3) ^ 1 := by
  intro ρ₀ e01
  have hF : ∀ π ∈ [e01], π.size ≤ 1 := by
    intro π hπ
    simp only [List.mem_singleton] at hπ
    subst hπ
    simpa [ρ₀] using (PartialMatching.size_insertEdge ρ₀ (u := 0) (v := 1) (by decide) rfl rfl).le
  have hdeg : ∀ ρ ∈ ρ₀.extensionsOfSize 0, ∀ e ∈ ρ.freeEdges,
      (ρ.freeNeighbors e.1).card ≤ 2 ∧ (ρ.freeNeighbors e.2).card ≤ 2 := by
    intro ρ _ e _
    have hle : ∀ v : Fin 3, (ρ.freeNeighbors v).card ≤ 2 := fun v => by
      have hsub : ρ.freeNeighbors v ⊆ Finset.univ.erase v := fun u hu =>
        Finset.mem_erase.mpr ⟨(PartialMatching.mem_freeNeighbors_iff.mp hu).1.symm,
          Finset.mem_univ u⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    exact ⟨hle e.1, hle e.2⟩
  have hM : ∀ ρ ∈ ρ₀.extensionsOfSize 0, ρ.freeEdges.card ≤ 3 := by
    intro ρ _
    have hsub : ρ.freeEdges ⊆ Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2 := fun _ he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (PartialMatching.mem_freeEdges_iff.mp he).1⟩
    exact (Finset.card_le_card hsub).trans (by decide)
  have h := card_bad_canonTree_ofSize_mul_pow_le (ρ₀ := ρ₀) (k := 0) (s := 1) hF hdeg hM
  simpa [ρ₀] using h

end CslibFrontierTests.Logics.Propositional.Frege.PHPSwitching
