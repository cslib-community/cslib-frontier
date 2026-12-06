/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Algorithms.Sorting.NonDominated.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Tests for Pareto dominance, non-dominated sorting ranks, and ordinal rank matrices -/

namespace CslibFrontierTests.Algorithms.Sorting.NonDominated.Basic

open Cslib.Algorithms.Sorting.NonDominated

-- Concrete 4-point bi-objective population:
--   S 0 = (0, 2), S 1 = (2, 0)  [front 0]
--   S 2 = (1, 2)                [front 1, dominated by S 0]
--   S 3 = (2, 2)                [front 2, dominated by S 0, S 1, S 2]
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

-- Every finite population over a linear order has a valid permutation matrix whose ordinal ranks
-- recover Pareto dominance on distinct points.
example :
    let samplePop : Fin 4 → Fin 2 → ℕ := ![![0, 2], ![2, 0], ![1, 2], ![2, 2]]
    ∃ P : Fin 2 → Equiv.Perm (Fin 4), IsValidPermMatrix samplePop P ∧
      (∀ i j, ParetoDom (samplePop i) (samplePop j) ↔
        ∀ k, ordRankMatrix P k i < ordRankMatrix P k j) := by
  intro samplePop
  obtain ⟨P, hP⟩ := exists_validPermMatrix samplePop
  have hinj : Function.Injective samplePop := fun i j h => by
    have h0 := congrFun h 0; have h1 := congrFun h 1
    fin_cases i <;> fin_cases j <;> simp_all [samplePop]
  exact ⟨P, hP, paretoDom_iff_forall_ordRank_lt_of_injective (by decide) samplePop hinj P hP⟩

-- Duplicate-vector boundary: with S 0 = S 1 = (0, 0) and S 2 = (1, 1), ordinal ranks separate
-- S 0 and S 1 while `ParetoDom` holds only when `S i ≠ S j` (negative vs positive polarity).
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

-- Degenerate boundaries: empty population (`N = 0`) admits a valid permutation matrix, and with
-- `M = 0` objectives the coordinatewise ordinal-rank condition holds vacuously while `ParetoDom`
-- fails (showing `0 < M` is necessary in `paretoDom_iff_forall_ordRank_lt_of_injective`).
example :
    (∃ P : Fin 2 → Equiv.Perm (Fin 0), IsValidPermMatrix (fun i : Fin 0 => Fin.elim0 i :
      Fin 0 → Fin 2 → ℕ) P) ∧
    (∀ (S : Fin 1 → Fin 0 → ℕ) (P : Fin 0 → Equiv.Perm (Fin 1)),
      ¬ ParetoDom (S 0) (S 0) ∧ ∀ k : Fin 0, ordRankMatrix P k 0 < ordRankMatrix P k 0) :=
  ⟨exists_validPermMatrix _, fun S _ => ⟨paretoDom_irrefl (S 0), fun k => Fin.elim0 k⟩⟩

end CslibFrontierTests.Algorithms.Sorting.NonDominated.Basic
