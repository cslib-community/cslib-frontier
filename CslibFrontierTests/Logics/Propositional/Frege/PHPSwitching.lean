/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Frege.PHPSwitching

/-!
# Client tests for the Pigeonhole Switching Lemma (`PHPSwitching`)

Exercises the public interface of `CslibFrontier.Logics.Propositional.Frege.PHPSwitching` from a
strict `module` client using ordinary `import` (no `import all`, no `native_decide`):

* Exact leaf soundness (`canonTree_leaf_true_iff`, `canonTree_leaf_false_iff`) on `PHP^2_1` for a
  single-matching disjunction `[δ]` and for the empty disjunction `[]`.
* Concrete non-vacuous instantiation of `card_bad_canonTree_mul_pow_le`, `two_pow_mul_card_bad_le`,
  and `exists_extension_canonTree_height_lt` on `PHP^{n+33}_{n+32}` (`r = 1, ℓ = 1, s = 1`) for a
  nonempty family `ℱ = {[δ]}`.
* Boundary checks at `s = 0` and at `r = 0, ℓ = ρ₀.freeHoles.card` (where `2 * ℓ > freeHoles.card`),
  verifying the minimal hypotheses of `card_bad_canonTree_mul_pow_le`, `two_pow_mul_card_bad_le`,
  and `exists_extension_canonTree_height_lt`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.Frege.PHPSwitching

open Cslib.Logic.PL.PHP

/-! ### Leaf soundness of `canonTree` on `PHP^2_1` -/

private def pair00 (m n : ℕ) [NeZero m] [NeZero n] : PartialMatching m n :=
  PartialMatching.empty.insert 0 0 (fun _ h => by cases h)

/-- Every `true`-leaf of `canonTree [δ]` extends `δ`, every `false`-leaf is inconsistent with `δ`,
and `canonTree []` has no `true`-leaves. -/
example :
    let δ : PartialMatching 2 1 := pair00 2 1
    let T := canonTree [δ] PartialMatching.empty
    (∀ π, (π, true) ∈ MatchingTree.leaves PartialMatching.empty T → π.Extends δ) ∧
    (∀ π, (π, false) ∈ MatchingTree.leaves PartialMatching.empty T → ¬ π.Consistent δ) ∧
    (∀ π, (π, true) ∉ MatchingTree.leaves PartialMatching.empty
      (canonTree ([] : List (PartialMatching 2 1)) PartialMatching.empty)) := by
  intro δ T
  refine ⟨fun π hmem => ?_, fun π hmem => ?_, fun π hmem => ?_⟩
  · obtain ⟨δ', hδ', hExt⟩ := (canonTree_leaf_true_iff hmem).mp rfl
    simp only [List.mem_singleton] at hδ'
    subst hδ'
    exact hExt
  · exact (canonTree_leaf_false_iff hmem).mp rfl δ (List.mem_singleton.mpr rfl)
  · obtain ⟨δ', hδ', -⟩ := (canonTree_leaf_true_iff hmem).mp rfl
    cases hδ'

/-! ### Non-vacuous switching witness on `PHP^{n+33}_{n+32}` -/

/-- Non-vacuous instantiation of the counting bound, `2 ^ (-s)` fraction bound, and simultaneous
union-bound collapse on `PHP^{k+1}_k` (`k = n + 32, r = 1, ℓ = 1, s = 1`) for
`ℱ = {[pair00 (k + 1) k]}`. -/
example (n : ℕ) :
    let ρ₀ : PartialMatching (n + 32 + 1) (n + 32) := PartialMatching.empty
    let F : List (PartialMatching (n + 32 + 1) (n + 32)) := [pair00 (n + 32 + 1) (n + 32)]
    ((ρ₀.extensions 1).filter fun ρ => 2 ≤ (canonTree F ρ).height).card * (n + 32) ≤
      (ρ₀.extensions 1).card * 8 ∧
    2 * ((ρ₀.extensions 1).filter fun ρ => 2 ≤ (canonTree F ρ).height).card ≤
      (ρ₀.extensions 1).card ∧
    ∃ ρ ∈ ρ₀.extensions 1, (canonTree F ρ).height < 2 := by
  intro ρ₀ F
  have hF : ∀ π ∈ F, π.size ≤ 1 := by
    intro π hπ
    simp only [F, List.mem_singleton] at hπ
    subst hπ
    have hsz := PartialMatching.size_insert (PartialMatching.empty (m := n + 32 + 1) (n := n + 32))
      (i := 0) (j := 0) rfl (fun _ h => by cases h)
    simpa [pair00] using hsz.le
  have hfree : ρ₀.freeHoles.card = n + 32 := by simp [ρ₀]
  have hsub : n + 32 - 1 + 1 = n + 32 := by omega
  have hcount := card_bad_canonTree_mul_pow_le (ρ₀ := ρ₀) (ℓ := 1) (s := 1) (r := 1)
    hF le_rfl (by omega)
  have hfrac := two_pow_mul_card_bad_le (ρ₀ := ρ₀) (ℓ := 1) (s := 1) (r := 1)
    hF le_rfl (by omega)
  have hℱ : ∀ G ∈ ({F} : Finset _), ∀ π ∈ G, π.size ≤ 1 := by
    intro G hG
    simp only [Finset.mem_singleton] at hG
    exact hG ▸ hF
  have hex := exists_extension_canonTree_height_lt (ρ₀ := ρ₀) (ℓ := 1) (s := 1) (r := 1)
    hℱ (by simp) le_rfl (by omega) (by omega)
  obtain ⟨ρ, hρ, hlt⟩ := hex
  refine ⟨?_, ?_, ρ, hρ, hlt F (Finset.mem_singleton_self F)⟩
  · simpa [hfree, hsub] using hcount
  · simpa using hfrac

/-! ### Boundary checks at `s = 0` and `r = 0, ℓ = freeHoles.card` -/

/-- Boundary check: `s = 0` requires no `1 ≤ s` guard, and `r = 0` holds at full `ℓ = 2` on
`PHP^3_2` (even though `2 * ℓ = 4 > 2 = ρ₀.freeHoles.card`). -/
example :
    let ρ₀ : PartialMatching (2 + 1) 2 := PartialMatching.empty
    let F0 : List (PartialMatching (2 + 1) 2) := [PartialMatching.empty]
    ((ρ₀.extensions 2).filter fun ρ => 2 * 0 ≤ (canonTree F0 ρ).height).card *
        (ρ₀.freeHoles.card - 2 + 1) ^ 0 ≤
      (ρ₀.extensions 2).card * (2 * 0 * (2 * (2 + 1)) ^ 2) ^ 0 ∧
    2 * ((ρ₀.extensions 2).filter fun ρ => 2 * 1 ≤ (canonTree F0 ρ).height).card ≤
      (ρ₀.extensions 2).card ∧
    ∃ ρ ∈ ρ₀.extensions 2, (canonTree F0 ρ).height < 2 * 1 := by
  intro ρ₀ F0
  have hF0 : ∀ π ∈ F0, π.size ≤ 0 := by
    intro π hπ
    simp only [F0, List.mem_singleton] at hπ
    subst hπ
    simp
  have hfree : ρ₀.freeHoles.card = 2 := by simp [ρ₀]
  have hs0 := card_bad_canonTree_mul_pow_le (ρ₀ := ρ₀) (ℓ := 2) (s := 0) (r := 0)
    hF0 (Nat.zero_le 2) (by omega)
  have hr0 := two_pow_mul_card_bad_le (ρ₀ := ρ₀) (ℓ := 2) (s := 1) (r := 0)
    hF0 (by decide) (by simp)
  have hℱ0 : ∀ G ∈ ({F0} : Finset _), ∀ π ∈ G, π.size ≤ 0 := by
    intro G hG
    simp only [Finset.mem_singleton] at hG
    exact hG ▸ hF0
  have hex := exists_extension_canonTree_height_lt (ρ₀ := ρ₀) (ℓ := 2) (s := 1) (r := 0)
    hℱ0 (by simp) (by decide) (by omega) (by simp)
  obtain ⟨ρ, hρ, hlt⟩ := hex
  exact ⟨hs0, by simpa using hr0, ρ, hρ, hlt F0 (Finset.mem_singleton_self F0)⟩

end CslibFrontierTests.Logics.Propositional.Frege.PHPSwitching
