/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CuttingPlanes.CoefficientSize
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for `CuttingPlanes.CoefficientSize`

Exercises `Ineq` norm/weight/bit-length measures, `Clause` weight bounds, proof-level
`maxWeight`/`maxSupport`/`bitSize`, and concrete `PHP^2_1` bit-size refutation witnesses.
-/

namespace CslibFrontierTests.Logics.Propositional.CuttingPlanes.CoefficientSize

open Cslib.Logic.PL Cslib.Logic.PL.CuttingPlanes

example :
    let I : Ineq (Fin 2) := ⟨Finsupp.single 0 3 + Finsupp.single 1 (-5), 7⟩
    I.l1Norm = 8 ∧ I.maxCoeff = 5 ∧ I.maxWeight = 7 ∧ I.bitLength = 11 := by
  intro I
  have hsup : I.coeff.support = {0, 1} := by
    ext v; fin_cases v <;> simp [I, Finsupp.mem_support_iff]
  have hmc : I.maxCoeff = 5 := by
    rw [Ineq.maxCoeff, hsup, Finset.sup_insert, Finset.sup_singleton]; simp [I]
  refine ⟨?_, hmc, ?_, ?_⟩
  · rw [Ineq.l1Norm_eq_sum, hsup, Finset.sum_pair (by decide)]; simp [I]
  · rw [Ineq.maxWeight, hmc]; decide
  · rw [Ineq.bitLength, Finsupp.sum, hsup, Finset.sum_pair (by decide)]
    simp only [I, Finsupp.add_apply, Finsupp.single_apply]
    norm_num [show Nat.log 2 7 = 2 by decide, show Nat.log 2 3 = 1 by decide,
      show Nat.log 2 5 = 2 by decide]

example :
    let c : Clause (Fin 2) := [(0, true), (1, false)]
    c.toIneq.maxCoeff ≤ 1 ∧ c.toIneq.maxWeight ≤ 3 ∧ c.toIneq.l1Norm ≤ 2 := by
  intro c
  have hw : c.width = 2 := by decide
  exact ⟨c.maxCoeff_toIneq_le, c.maxWeight_toIneq_le.trans (by omega),
    c.l1Norm_toIneq_le.trans (by omega)⟩

example :
    let ls : List (Ineq (Fin 1)) := [Ineq.nonneg 0, Ineq.leOne 0, Ineq.contra]
    maxWeight ls = 1 ∧ maxSupport ls = 1 ∧ bitSize ls = 10 ∧
      bitSize ls ≤ ls.length * ((maxSupport ls + 1) * (Nat.log 2 (maxWeight ls) + 2)) := by
  intro ls
  refine ⟨by simp [ls], by simp [ls, maxSupport, Ineq.nonneg, Ineq.leOne, Ineq.contra],
    by simp [ls], bitSize_le ls⟩

example :
    RefutableInSizeAndWeight (CNF.pigeonhole 2 1).toIneqs 18 5 ∧
      RefutableInBitSize (CNF.pigeonhole 2 1).toIneqs 216 := by
  refine ⟨by simpa using refutableInSizeAndWeight_pigeonhole (m := 2) (n := 1) (by decide), ?_⟩
  have h := refutableInBitSize_pigeonhole (m := 2) (n := 1) (by decide)
  rw [show (1 + 1) * (2 + 1) ^ 2 * ((2 * 1 + 1) * (Nat.log 2 (2 * 2 + 1) + 2)) = 216 by
    rw [show Nat.log 2 (2 * 2 + 1) = 2 by decide]; decide] at h
  exact h

end CslibFrontierTests.Logics.Propositional.CuttingPlanes.CoefficientSize
