/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.Sunflower.IndexedDecomposition
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option linter.privateModule false

/-!
# Strict Client Tests for `Cslib.Combinatorics.Sunflower.IndexedDecomposition`

Exercises `exists_independent_of_card_filter_le`, `exists_disjointPetals_of_freq_lt_sharp`,
`exists_disjointPetals_of_freq_lt`, `exists_indexedSunflowerDecomposition` (forcing both the
full-core `ℓ = c` branch and the disjoint-petals `ℓ < c` branch), exact-cardinality selection,
`min_card_ge_of_schedule`, and the `@[simp]` / `scoped grind` API.
-/

namespace CslibFrontierTests.Foundations.Combinatorics.IndexedDecomposition

open Finset
open Cslib.Combinatorics.Sunflower.IndexedDecomposition
open scoped Cslib.Combinatorics.Sunflower.IndexedDecomposition

/-- Concrete 4-cycle adjacency relation on `Fin 4` (every vertex has degree `2`). -/
private def cycle4Adj (i j : Fin 4) : Prop :=
  (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val

private instance : DecidableRel cycle4Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Greedy independent set witness on `C₄`: `4 ≤ (2 + 1) * I'.card` forces `2 ≤ I'.card`. -/
example : ∃ I' ⊆ (Finset.univ : Finset (Fin 4)),
    2 ≤ I'.card ∧ ∀ i ∈ I', ∀ j ∈ I', ¬ cycle4Adj i j := by
  have hirr : ∀ i : Fin 4, ¬ cycle4Adj i i := by decide
  have hsym : ∀ i j : Fin 4, cycle4Adj i j → cycle4Adj j i := by decide
  have hdeg : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      ((Finset.univ : Finset (Fin 4)).filter (cycle4Adj i)).card ≤ 2 := by decide
  obtain ⟨I', hsub, hcard, hindep⟩ := exists_independent_of_card_filter_le hirr hsym hdeg
  have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  exact ⟨I', hsub, by omega, hindep⟩

/-- Concrete Claim 6 witness: 4 sets `{0, i + 1}` (`c = 2`, shared core `S = {0}` of size `1`,
outside elements appear `< 2` times) yield a full size-4 disjoint-petals subset via the sharp
`(c - t) * (p - 2) + 1 = 1` bound and size `≥ 2` via the standard `(c - t) * (p - 1) + 1 = 2`
bound. -/
example :
    (∃ I' ⊆ (Finset.univ : Finset (Fin 4)),
      4 ≤ I'.card ∧
      ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (({0, i.val + 1} : Finset ℕ) \ {0})
        (({0, j.val + 1} : Finset ℕ) \ {0})) ∧
    (∃ I' ⊆ (Finset.univ : Finset (Fin 4)),
      (2 : ℝ) ≤ (I'.card : ℝ) ∧
      ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (({0, i.val + 1} : Finset ℕ) \ {0})
        (({0, j.val + 1} : Finset ℕ) \ {0})) := by
  let A : Fin 4 → Finset ℕ := fun i => {0, i.val + 1}
  have hS_card : ({0} : Finset ℕ).card = 1 := by decide
  have hS_sub : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ({0} : Finset ℕ) ⊆ A i := by decide
  have hA_card : ∀ i ∈ (Finset.univ : Finset (Fin 4)), (A i).card ≤ 2 := by decide
  have hfreq : ∀ a : ℕ, a ∉ ({0} : Finset ℕ) →
      ((Finset.univ : Finset (Fin 4)).filter (fun i => a ∈ A i)).card < 2 := by
    intro a ha
    have ha0 : a ≠ 0 := fun h => ha (mem_singleton.2 h)
    have hsub : (Finset.univ : Finset (Fin 4)).filter (fun i => a ∈ A i) ⊆
        (Finset.univ : Finset (Fin 4)).filter (fun i => i.val + 1 = a) := by
      intro i hi
      have hmem := (mem_filter.1 hi).2
      simp only [A, mem_insert, mem_singleton] at hmem
      exact mem_filter.2 ⟨mem_univ i, (hmem.resolve_left ha0).symm⟩
    have hle : ((Finset.univ : Finset (Fin 4)).filter (fun i => i.val + 1 = a)).card ≤ 1 := by
      refine card_le_one.2 fun i hi j hj => ?_
      have hi' := (mem_filter.1 hi).2
      have hj' := (mem_filter.1 hj).2
      exact Fin.ext (by omega)
    have hlt := card_le_card hsub
    omega
  obtain ⟨I₁, hsub₁, hcard₁, hdisj₁⟩ :=
    exists_disjointPetals_of_freq_lt_sharp hS_card hS_sub hA_card hfreq
  obtain ⟨I₂, hsub₂, hcard₂, hdisj₂⟩ :=
    exists_disjointPetals_of_freq_lt_real hS_card hS_sub hA_card hfreq
  have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  refine ⟨⟨I₁, hsub₁, ?_, hdisj₁⟩, ⟨I₂, hsub₂, ?_, hdisj₂⟩⟩
  · simp only [h4] at hcard₁; omega
  · have hden : ((2 - 1) * (2 - 1) + 1 : ℕ) = 2 := by decide
    have h4' : (((Finset.univ : Finset (Fin 4)).card : ℕ) : ℝ) = 4 := by rw [h4]; norm_num
    have hden' : ((((2 - 1) * (2 - 1) + 1 : ℕ) : ℕ) : ℝ) = 2 := by rw [hden]; norm_num
    rw [h4', hden'] at hcard₂
    linarith

/-- Non-vacuity witness forcing the **full-core branch (`ℓ = c = 2`)** of Lemma 2: on `Fin 10`
with constant family `A i = {0, 1}` and schedule `m = ![10, 4, 2]`, every
`IndexedSunflowerDecomposition` must satisfy `coreSize = 2`, `indices.card = 2`, and
`∀ i ∈ indices, A i = core`. -/
example :
    ∃ D : IndexedSunflowerDecomposition 2 (Finset.univ : Finset (Fin 10))
        (fun _ => ({0, 1} : Finset ℕ)) ![10, 4, 2],
      D.coreSize = 2 ∧ D.indices.card = 2 ∧ ∀ i ∈ D.indices, ({0, 1} : Finset ℕ) = D.core := by
  let A : Fin 10 → Finset ℕ := fun _ => {0, 1}
  let m : Fin 3 → ℕ := ![10, 4, 2]
  have hA : ∀ i ∈ (Finset.univ : Finset (Fin 10)), (A i).card ≤ 2 := by decide
  have hm0 : m 0 ≤ (Finset.univ : Finset (Fin 10)).card := by decide
  obtain ⟨D⟩ := exists_indexedSunflowerDecomposition (c := 2) (A := A) (m := m) hA hm0
  have hfull : D.coreSize = 2 := by
    by_contra hne
    have hlt : D.coreSize < 2 := lt_of_le_of_ne D.coreSize_le hne
    have hcard_le_one : D.indices.card ≤ 1 := by
      refine card_le_one.2 fun i hi j hj => ?_
      by_contra hij
      have hd := D.disjoint_petals_of_coreSize_lt hlt hi hj hij
      have hne_petal : (({0, 1} : Finset ℕ) \ D.core).Nonempty := by
        have hsub : D.core ⊆ ({0, 1} : Finset ℕ) := D.core_subset i hi
        have hpos : 0 < (({0, 1} : Finset ℕ) \ D.core).card := by
          rw [card_sdiff_of_subset hsub, D.card_core]
          have h2 : ({0, 1} : Finset ℕ).card = 2 := by decide
          omega
        exact card_pos.1 hpos
      obtain ⟨x, hx⟩ := hne_petal
      exact Finset.disjoint_left.1 hd hx hx
    have hsharp := D.schedule_le_sharp_mul_card_indices hlt
    have hcase : D.coreSize = 0 ∨ D.coreSize = 1 := by omega
    rcases hcase with h0 | h1
    · simp only [h0, m] at hsharp; norm_num at hsharp; omega
    · simp only [h1, m] at hsharp; norm_num at hsharp; omega
  exact ⟨D, hfull, D.card_indices_eq_of_coreSize_eq hfull,
    fun i hi => D.apply_eq_core_of_coreSize_eq hfull hi⟩

/-- Non-vacuity witness forcing the **disjoint-petals branch (`ℓ < c = 2`)** of Lemma 2: on
`Fin 6` with `A i = {0, i.val + 1}` and schedule `m = ![6, 3, 2]`, every decomposition satisfies
`coreSize < 2` with pairwise disjoint petals `A i \ core` and `2 ≤ indices.card`. -/
example :
    ∃ D : IndexedSunflowerDecomposition 2 (Finset.univ : Finset (Fin 6))
        (fun i => ({0, i.val + 1} : Finset ℕ)) ![6, 3, 2],
      D.coreSize < 2 ∧ 2 ≤ D.indices.card ∧
      ∀ i ∈ D.indices, ∀ j ∈ D.indices, i ≠ j →
        Disjoint (({0, i.val + 1} : Finset ℕ) \ D.core)
          (({0, j.val + 1} : Finset ℕ) \ D.core) := by
  let A : Fin 6 → Finset ℕ := fun i => {0, i.val + 1}
  let m : Fin 3 → ℕ := ![6, 3, 2]
  have hA : ∀ i ∈ (Finset.univ : Finset (Fin 6)), (A i).card ≤ 2 := by decide
  have hm0 : m 0 ≤ (Finset.univ : Finset (Fin 6)).card := by decide
  obtain ⟨D⟩ := exists_indexedSunflowerDecomposition (c := 2) (A := A) (m := m) hA hm0
  have hlt : D.coreSize < 2 := by
    by_contra hge
    have heq : D.coreSize = 2 := by have := D.coreSize_le; omega
    have h2 : D.indices.card = 2 := D.card_indices_eq_of_coreSize_eq heq
    have hone : 1 < D.indices.card := by omega
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 hone
    have hAi := D.apply_eq_core_of_coreSize_eq heq hi
    have hAj := D.apply_eq_core_of_coreSize_eq heq hj
    have hAeq : ({0, i.val + 1} : Finset ℕ) = {0, j.val + 1} := hAi.trans hAj.symm
    have hmem : i.val + 1 ∈ ({0, j.val + 1} : Finset ℕ) := by
      rw [← hAeq]; exact mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h0 | h1
    · omega
    · exact hij (Fin.ext (by omega))
  have hcard : 2 ≤ D.indices.card := by
    have hsharp := D.schedule_le_sharp_mul_card_indices hlt
    have hcase : D.coreSize = 0 ∨ D.coreSize = 1 := by omega
    rcases hcase with h0 | h1
    · simp only [h0, m] at hsharp; norm_num at hsharp; omega
    · simp only [h1, m] at hsharp; norm_num at hsharp; omega
  exact ⟨D, hlt, hcard, fun i hi j hj hij => D.disjoint_petals_of_coreSize_lt hlt hi hj hij⟩

/-- Uniform floor witness for `min_card_ge_of_schedule` across a 2-key family (`ν = 2`,
`m = ![24, 6, 2]`). -/
example :
    ∃ (D : ∀ k : Fin 2, IndexedSunflowerDecomposition 2 (Finset.univ : Finset (Fin 24))
        (fun i => if k.val = 0 then ({0, 1} : Finset ℕ) else {0, i.val + 1}) ![24, 6, 2]),
      2 ≤ (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty
        (fun k => (D k).indices.card) := by
  let A : Fin 2 → Fin 24 → Finset ℕ := fun k i =>
    if k.val = 0 then {0, 1} else {0, i.val + 1}
  let m : Fin 3 → ℕ := ![24, 6, 2]
  have hA : ∀ k, ∀ i ∈ (Finset.univ : Finset (Fin 24)), (A k i).card ≤ 2 := by
    intro k i _
    by_cases hk : k.val = 0
    · simp only [A, hk, ite_true]; decide
    · simp only [A, hk, ite_false]
      exact (card_insert_le _ _).trans (by simp)
  have hm0 : m 0 ≤ (Finset.univ : Finset (Fin 24)).card := by decide
  have hm_pos : ∀ t : Fin 2, 1 ≤ m t.succ := by
    intro t; fin_cases t <;> simp [m]
  have hlast : 2 ≤ m (Fin.last 2) := by decide
  have hstep : ∀ t : Fin 2, (2 - t.val) * m t.succ * 2 ≤ m t.castSucc := by
    intro t; fin_cases t <;> simp [m]
  let D : ∀ k : Fin 2, IndexedSunflowerDecomposition 2 (Finset.univ : Finset (Fin 24))
      (A k) m := fun k =>
    Classical.choice (exists_indexedSunflowerDecomposition (c := 2) (A := A k) (m := m) (hA k) hm0)
  exact ⟨D, min_card_ge_of_schedule D Finset.univ_nonempty hm_pos hlast hstep⟩

/-- Exact-cardinality selection witnesses for both the sharp denominator
(`exists_indexedSunflowerDecomposition_exactCard`) and relaxed `(c - ℓ + 1)` denominator
(`exists_indexedSunflowerDecomposition_exactCard_add_one`). -/
example :
    (∃ ℓ ≤ 2, ∃ (S : Finset ℕ) (I : Finset (Fin 6)),
      S.card = ℓ ∧ I ⊆ Finset.univ ∧ (∀ i ∈ I, S ⊆ ({0, i.val + 1} : Finset ℕ)) ∧
      ((ℓ = 2 ∧ I.card = 2 ∧ ∀ i ∈ I, ({0, i.val + 1} : Finset ℕ) = S) ∨
        (∃ hlt : ℓ < 2,
          I.card = (![6, 4, 2] : Fin 3 → ℕ) ⟨ℓ, by omega⟩ /
            ((2 - ℓ) * (![6, 4, 2] : Fin 3 → ℕ) ⟨ℓ + 1, by omega⟩) ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (({0, i.val + 1} : Finset ℕ) \ S)
            (({0, j.val + 1} : Finset ℕ) \ S)) ∧
          ∃ J ⊆ Finset.univ, I ⊆ J ∧ J.card = (![6, 4, 2] : Fin 3 → ℕ) ⟨ℓ, by omega⟩ ∧
            ∀ i ∈ J, S ⊆ ({0, i.val + 1} : Finset ℕ)))) ∧
    (∃ ℓ ≤ 2, ∃ (S : Finset ℕ) (I : Finset (Fin 6)),
      S.card = ℓ ∧ I ⊆ Finset.univ ∧ (∀ i ∈ I, S ⊆ ({0, i.val + 1} : Finset ℕ)) ∧
      ((ℓ = 2 ∧ I.card = 2 ∧ ∀ i ∈ I, ({0, i.val + 1} : Finset ℕ) = S) ∨
        (∃ hlt : ℓ < 2,
          I.card = (![6, 4, 2] : Fin 3 → ℕ) ⟨ℓ, by omega⟩ /
            ((2 - ℓ + 1) * (![6, 4, 2] : Fin 3 → ℕ) ⟨ℓ + 1, by omega⟩) ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (({0, i.val + 1} : Finset ℕ) \ S)
            (({0, j.val + 1} : Finset ℕ) \ S)) ∧
          ∃ J ⊆ Finset.univ, I ⊆ J ∧ J.card = (![6, 4, 2] : Fin 3 → ℕ) ⟨ℓ, by omega⟩ ∧
            ∀ i ∈ J, S ⊆ ({0, i.val + 1} : Finset ℕ)))) := by
  have hA : ∀ i ∈ (Finset.univ : Finset (Fin 6)), ({0, i.val + 1} : Finset ℕ).card ≤ 2 := by decide
  have hm0 : (![6, 4, 2] : Fin 3 → ℕ) 0 ≤ (Finset.univ : Finset (Fin 6)).card := by decide
  have hm_pos : ∀ t : Fin 2, 1 ≤ (![6, 4, 2] : Fin 3 → ℕ) t.succ := by
    intro t; fin_cases t <;> decide
  exact ⟨exists_indexedSunflowerDecomposition_exactCard hA hm0 hm_pos,
    exists_indexedSunflowerDecomposition_exactCard_add_one hA hm0 hm_pos⟩

/-- Exercise `@[simp]` and `scoped grind` / `scoped grind_pattern` API on
`IndexedSunflowerDecomposition`. -/
example {ι α : Type*} [DecidableEq α] {c : ℕ} {I₀ : Finset ι} {A : ι → Finset α}
    {m : Fin (c + 1) → ℕ} (D : IndexedSunflowerDecomposition c I₀ A m) :
    D.core.card = D.coreSize := by
  simp

example {ι α : Type*} [DecidableEq α] {c : ℕ} {I₀ : Finset ι} {A : ι → Finset α}
    {m : Fin (c + 1) → ℕ} (D : IndexedSunflowerDecomposition c I₀ A m) :
    D.core.card ≤ c := by
  grind

end CslibFrontierTests.Foundations.Combinatorics.IndexedDecomposition
