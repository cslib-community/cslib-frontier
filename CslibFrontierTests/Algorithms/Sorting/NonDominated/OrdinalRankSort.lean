/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Sorting.NonDominated.OrdinalRankSort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Client tests for non-dominated sorting and `OrdinalRankSort`

Concrete witnesses exercising Pareto dominance, `paretoRank`, valid permutation matrices,
`rankOrdinal`, `rankOrdinalDupSafe`, `rankIntersect`, `domSetIntersect`, `argmaxOrdRank`,
`rankSet_after_rankIntStep`, `rankOrdTotalUpdates`, and `rankOrdTotalIters` across empty/singleton
and `M = 0` boundaries, distinct bi-objective fronts, duplicate populations, and 3D reversed
objectives.
-/

public section

namespace CslibFrontierTests.Algorithms.Sorting.NonDominated.OrdinalRankSort

open Cslib.Algorithms.Sorting.NonDominated

/-- Empty-population boundary (`N = 0`): zero updates and zero inner iterations. -/
example :
    let P : Fin 2 → Equiv.Perm (Fin 0) := fun _ => Equiv.refl _
    rankOrdTotalUpdates Nat.two_pos P = 0 ∧ rankOrdTotalIters Nat.two_pos P = 0 := by
  intro P
  exact ⟨by decide, by decide⟩

/-- Singleton-population boundary (`N = 1`): rank `0`, zero updates, zero inner iterations. -/
example :
    let P : Fin 2 → Equiv.Perm (Fin 1) := fun _ => Equiv.refl _
    rankOrdinal Nat.two_pos P 0 = 0 ∧
      rankIntersect Nat.two_pos P 0 = 0 ∧
      rankOrdTotalUpdates Nat.two_pos P = 0 ∧
      rankOrdTotalIters Nat.two_pos P = 0 := by
  intro P
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Four-point bi-objective population: a 2-point front `{(0, 2), (2, 0)}` of rank 0, dominated by
`(3, 3)` of rank 1, dominated by `(4, 4)` of rank 2. Exercises exact `paretoRank` agreement for both
`rankOrdinal` and `rankIntersect`, `mem_domSetIntersect_iff`, `le_ordRankMatrix_argmaxOrdRank`,
`argmaxOrdRank_minimizes_successors`, `rankSet_after_rankIntStep`, exact update accounting
(`0 + 0 + 1 + 2 = 3`), and worst-case iteration bound. -/
example :
    let S : Fin 4 → Fin 2 → ℕ := ![![0, 2], ![2, 0], ![3, 3], ![4, 4]]
    let P : Fin 2 → Equiv.Perm (Fin 4) := fun k => if k = 0 then Equiv.refl _ else Equiv.swap 0 1
    let rank0 : Fin 4 → ℕ := fun _ => 0
    rankOrdinal Nat.two_pos P = paretoRank S ∧
      rankIntersect Nat.two_pos P = paretoRank S ∧
      (∀ i : Fin 4, rankOrdinal Nat.two_pos P i = ![0, 0, 1, 2] i) ∧
      (∀ i : Fin 4, rankIntersect Nat.two_pos P i = ![0, 0, 1, 2] i) ∧
      ((2 : Fin 4) ∈ domSetIntersect Nat.two_pos P rank0 0 ↔
        rank0 0 = rank0 2 ∧ ParetoDom (S 0) (S 2)) ∧
      rankSet (rankIntStep Nat.two_pos P rank0 0) 0 =
        rankSet rank0 0 \ rankIntDomSet Nat.two_pos P rank0 0 ∧
      rankSet (rankIntStep Nat.two_pos P rank0 0) 1 =
        rankSet rank0 1 ∪ rankIntDomSet Nat.two_pos P rank0 0 ∧
      ordRankMatrix P 0 0 ≤ ordRankMatrix P (argmaxOrdRank Nat.two_pos P 0) 0 ∧
      (Finset.univ.filter fun j =>
        ordRankMatrix P (argmaxOrdRank Nat.two_pos P 0) 0 <
          ordRankMatrix P (argmaxOrdRank Nat.two_pos P 0) j).card ≤
        (Finset.univ.filter fun j => ordRankMatrix P 0 0 < ordRankMatrix P 0 j).card ∧
      rankOrdTotalUpdates Nat.two_pos P = ∑ j : Fin 4, paretoRank S j ∧
      rankOrdTotalUpdates Nat.two_pos P = 3 ∧
      rankOrdTotalUpdates Nat.two_pos P ≤ rankOrdTotalIters Nat.two_pos P ∧
      rankOrdSuccessors Nat.two_pos P 0 = [2, 3] ∧
      rankOrdInnerIters Nat.two_pos P 0 = 2 ∧
      rankOrdTotalIters Nat.two_pos P = 5 ∧
      rankOrdTotalIters Nat.two_pos P ≤ 6 := by
  intro S P rank0
  have hS : Function.Injective S := by decide
  have hP : IsValidPermMatrix S P := by
    refine ⟨by decide, fun k a b hab => ?_⟩
    have h : ∀ (k : Fin 2) (u v : Fin 4), ((∀ l : Fin 2, S u l ≤ S v l) ∧ S u ≠ S v) →
        (P k).symm u < (P k).symm v := by decide
    exact h k a b hab
  have hstep := rankSet_after_rankIntStep Nat.two_pos P rank0 0
  exact ⟨rankOrdinal_eq_paretoRank Nat.two_pos S hS P hP,
    rankIntersect_eq_paretoRank Nat.two_pos S hS P hP,
    by decide, by decide,
    mem_domSetIntersect_iff Nat.two_pos S hS P hP rank0 0 2,
    hstep.1, hstep.2,
    le_ordRankMatrix_argmaxOrdRank Nat.two_pos P 0 0,
    argmaxOrdRank_minimizes_successors Nat.two_pos P 0 0,
    rankOrdTotalUpdates_eq_sum_paretoRank Nat.two_pos S hS P hP,
    by decide,
    rankOrdTotalUpdates_le_rankOrdTotalIters Nat.two_pos P,
    by decide, by decide, by decide,
    rankOrdTotalIters_le Nat.two_pos P⟩

/-- Duplicate-safe sorting (`rankOrdinalDupSafe_eq_paretoRank`) assigns equal rank `0` to two
identical points `(1, 1)` and rank `1` to `(2, 2)`, whereas duplicate-unsafe `rankOrdinal` wrongly
assigns rank `1` to the second `(1, 1)` (negative boundary control); identical permutations attain
the tight worst-case bound `N * (N - 1) / 2 = 3`. -/
example :
    let S : Fin 3 → Fin 2 → ℕ := ![![1, 1], ![1, 1], ![2, 2]]
    let P : Fin 2 → Equiv.Perm (Fin 3) := fun _ => Equiv.refl _
    rankOrdinalDupSafe Nat.two_pos S P = paretoRank S ∧
      (∀ i : Fin 3, rankOrdinalDupSafe Nat.two_pos S P i = ![0, 0, 1] i) ∧
      rankOrdinal Nat.two_pos P 1 = 1 ∧
      rankOrdTotalIters Nat.two_pos P = 3 := by
  intro S P
  have hP : IsValidPermMatrix S P := by
    refine ⟨by decide, fun k a b hab => ?_⟩
    have h : ∀ (k : Fin 2) (u v : Fin 3), ((∀ l : Fin 2, S u l ≤ S v l) ∧ S u ≠ S v) →
        (P k).symm u < (P k).symm v := by decide
    exact h k a b hab
  exact ⟨rankOrdinalDupSafe_eq_paretoRank Nat.two_pos S P hP,
    by decide, by decide,
    rankOrdTotalIters_eq_of_all_eq Nat.two_pos P fun _ => rfl⟩

/-- Generalized 3D single-front reversed-objective bound (`rankOrdTotalIters_le_of_revPerm`):
objectives `1` and `2` are reverses of a non-identity permutation `σ = Equiv.swap 0 2` while
objective `0` is arbitrary; `rankOrdTotalIters ≤ 4 ^ 2 / 4 = 4`. -/
example :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    let P : Fin 3 → Equiv.Perm (Fin 4) :=
      ![Equiv.swap 1 3, σ, Fin.revPerm.trans σ]
    rankOrdTotalIters (by decide : 0 < 3) P ≤ 4 ^ 2 / 4 := by
  intro σ P
  exact rankOrdTotalIters_le_of_revPerm (by decide : 0 < 3) P (k₀ := 1) (k₁ := 2) rfl

/-! ### Pareto dominance, `paretoRank`, and degenerate `N = 0` / `M = 0` boundaries -/

example : paretoRank (![![0, 2], ![2, 0], ![1, 2], ![2, 2]] : Fin 4 → Fin 2 → ℕ) = ![0, 0, 1, 2] :=
  let samplePop : Fin 4 → Fin 2 → ℕ := ![![0, 2], ![2, 0], ![1, 2], ![2, 2]]
  (paretoRank_unique samplePop ![0, 0, 1, 2]
    (fun i j ⟨hle, hne⟩ => by
      have h0 := hle 0; have h1 := hle 1
      fin_cases i <;> fin_cases j <;> simp_all [samplePop])
    (fun i r hr => by
      fin_cases i
      · simp at hr
      · simp at hr
      · cases hr
        exact ⟨0, ⟨fun k => by fin_cases k <;> decide, by decide⟩, rfl⟩
      · cases hr
        exact ⟨2, ⟨fun k => by fin_cases k <;> decide, by decide⟩, rfl⟩)).symm

-- Duplicate-vector boundary: ordinal ranks separate identical points while `ParetoDom` requires
-- strict inequality (`S i ≠ S j`).
example :
    let dupPop : Fin 3 → Fin 2 → ℕ := ![![0, 0], ![0, 0], ![1, 1]]
    ∃ P : Fin 2 → Equiv.Perm (Fin 3), IsValidPermMatrix dupPop P ∧
      ¬ ParetoDom (dupPop 0) (dupPop 1) ∧
      ParetoDom (dupPop 0) (dupPop 2) ∧
      (∀ k, ordRankMatrix P k 0 < ordRankMatrix P k 2) ∧
      IsParetoOptimal dupPop (P 0 0) := by
  intro dupPop
  obtain ⟨P, hP⟩ := exists_validPermMatrix dupPop
  have h02 : ParetoDom (dupPop 0) (dupPop 2) :=
    ⟨fun k => by fin_cases k <;> decide, by decide⟩
  refine ⟨P, hP, fun h => h.2 rfl, h02,
    ((paretoDom_iff_forall_ordRank_lt_and_ne dupPop P hP 0 2).mp h02).1,
    isParetoOptimal_perm_zero (by decide) dupPop P hP 0⟩

-- Degenerate boundaries (`N = 0` and `M = 0`): showing `0 < M` is necessary.
example :
    (∃ P : Fin 2 → Equiv.Perm (Fin 0), IsValidPermMatrix (fun i : Fin 0 => Fin.elim0 i :
      Fin 0 → Fin 2 → ℕ) P) ∧
    (∀ (S : Fin 1 → Fin 0 → ℕ) (P : Fin 0 → Equiv.Perm (Fin 1)),
      ¬ ParetoDom (S 0) (S 0) ∧ ∀ k : Fin 0, ordRankMatrix P k 0 < ordRankMatrix P k 0) :=
  ⟨exists_validPermMatrix _, fun S _ => ⟨paretoDom_irrefl (S 0), fun k => Fin.elim0 k⟩⟩

end CslibFrontierTests.Algorithms.Sorting.NonDominated.OrdinalRankSort
