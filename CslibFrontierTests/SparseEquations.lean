/-
Copyright (c) 2026 Samuel Schlesinger, Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Anton Kovsharov
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.SparseIncidence
import CslibFrontier.Logics.Propositional.CNF.SparseParityCounter
import CslibFrontier.Computability.Complexity.FineGrained.SparseCountingScale

/-!
# Tests for sparse `𝔽₂` polynomial equations, incidence expansion, and counters

Concrete `decide` checks, boundary controls, and sharpness witnesses across:
- `CslibFrontier.Foundations.BooleanAnalysis.SparseEquations`
- `CslibFrontier.Foundations.BooleanAnalysis.SparseIncidence`
- `CslibFrontier.Logics.Propositional.CNF.SparseParityCounter`
- `CslibFrontier.Computability.Complexity.FineGrained.SparseCountingScale`
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SparseEquations

section Equations

open Cslib.BitString Finset

/-- Equation `x₀ x₁ + 1 = 0` on `Fin 2 → Bool`: only `(true, true)` is a root over `𝔽₂`. -/
private def testEq0 : Finset (Finset (Fin 2)) := {{0, 1}, ∅}

/-- Equation `x₀ + x₁ = 0` on `Fin 2 → Bool`: `(false, false)` and `(true, true)` are roots. -/
private def testEq1 : Finset (Finset (Fin 2)) := {{0}, {1}}

/-- Concrete 2-equation system `{testEq0, testEq1}` on `Fin 2 → Bool` with unique common zero
`(true, true)`. -/
private def testSys : Fin 2 → Finset (Finset (Fin 2))
  | 0 => testEq0
  | 1 => testEq1

/-- Evaluation, unique common zero, and heavy-variable threshold on `testSys`. -/
example :
    monomialSum ℤ testEq0 (fun _ => true) = 2 ∧
    monomialSum (ZMod 2) testEq0 (fun _ => true) = 0 ∧
    commonZeroCount (univ : Finset (Fin 2)) testSys = 1 ∧
    heavyVars univ univ (fun i => equationScope (testSys i)) 1 = {0, 1} := by
  decide

/-- Edge cases: empty equation set has `2 ^ 2 = 4` common zeros, while `{∅}` (`1 = 0`) has `0`. -/
example : commonZeroCount (∅ : Finset (Fin 2)) testSys = 4 :=
  commonZeroCount_empty testSys

example :
    commonZeroCount ({0} : Finset (Fin 1)) (fun _ => ({∅} : Finset (Finset (Fin 2)))) = 0 :=
  commonZeroCount_eq_zero_of_singleton_empty (mem_singleton_self 0) rfl

/-- Modulo-`2` cancellation under `restrictMonomials`: `b 0 = true` cancels `{0, 1}` and `{1}`,
while `b 0 = false` retains `{{1}}`. -/
example :
    restrictMonomials ({0} : Finset (Fin 2)) (fun _ => true)
      ({{0, 1}, {1}} : Finset (Finset (Fin 2))) = ∅ ∧
    restrictMonomials ({0} : Finset (Fin 2)) (fun _ => false)
      ({{0, 1}, {1}} : Finset (Finset (Fin 2))) = {{1}} := by
  decide

end Equations

section Incidence

open Cslib.BitString Finset Polynomial

private def g (x : Fin 2 → Bool) : ℤ :=
  1 + 2 * (if x 0 then 1 else 0) + 3 * (if x 0 && x 1 then 1 else 0)

/-- Kernel-checked `subsetMobius`, `incidenceWeight`, and `incidenceSum` truncation (`K = 2` vs
`K = 1` dropping `{0, 1}`). -/
example :
    subsetMobius (fun T : Finset (Fin 2) => ((#T : ℤ)) ^ 2) univ = 2 ∧
    subsetMobius (fun T : Finset (Fin 2) => ((#T : ℤ)) ^ 2) {0} = 1 ∧
    incidenceWeight (R := ℤ) (fun _ : Fin 1 => ({0} : Finset (Fin 3))) = 4 ∧
    (∑ x : Fin 2 → Bool, g x = 11) ∧
    incidenceSum (fun _ : Fin 1 => (univ : Finset (Fin 2)))
      (fun _ => subsetMobius fun T => g fun v => decide (v ∈ T)) 2 = 11 ∧
    incidenceSum (fun _ : Fin 1 => (univ : Finset (Fin 2)))
      (fun _ => subsetMobius fun T => g fun v => decide (v ∈ T)) 1 = 8 := by
  decide

private def incSys : Fin 2 → Finset (Finset (Fin 2))
  | 0 => {{0, 1}, ∅}
  | 1 => {{0}, {1}}

/-- Exact recovery (D.2) for `incSys` at `ℓ = 3`, `k = 2`, `K = 12` modulo `8`. -/
example :
    (∑ j ∈ range 3, (incidenceSum (fun i => equationScope (incSys i))
      (fun i => parityCoeff 3 (incSys i)) 12).coeff j) % 2 ^ 3 = 1 := by
  rw [emod_sum_eq_commonZeroCount_of_modEq incSys (fun _ => subset_rfl) (k := 2)
    (by decide) (by decide) (by decide) _ fun _ _ => Int.ModEq.refl _]
  decide

end Incidence

section ParityCounter

open Finset Cslib.BitString Cslib.Logic.PL

private def testCNF : CNF (Fin 2) :=
  [[(0, true), (1, false)], [(1, true)]]

private noncomputable def testRows : List (Fin testCNF.length → Bool) :=
  [Pi.single ⟨0, by decide⟩ true, Pi.single ⟨1, by decide⟩ true]

private def testCNFUnusedVar : CNF (Fin 3) :=
  [[(0, true), (1, false)], [(1, true)]]

private noncomputable def testRowsUnusedVar : List (Fin testCNFUnusedVar.length → Bool) :=
  [Pi.single ⟨0, by decide⟩ true, Pi.single ⟨1, by decide⟩ true]

/-- Full two-row parity system: unique model and `0` false positives. -/
example :
    testCNF.modelCountOn Finset.univ = 1 ∧
    commonZeroCount univ (testCNF.parityRowSystem testRows) = 1 ∧
    #{σ : Fin 2 → Bool |
      testCNF.eval σ = false ∧ PassesTests testCNF.violations testRows σ} = 0 := by
  rw [testCNF.commonZeroCount_parityRowSystem testRows]
  decide

/-- Empty parity rows: all `4` assignments pass (`1` satisfying + `3` falsifying). -/
example :
    commonZeroCount univ (testCNF.parityRowSystem []) = 4 ∧
    #{σ : Fin 2 → Bool | testCNF.eval σ = false ∧ PassesTests testCNF.violations [] σ} = 3 := by
  rw [testCNF.commonZeroCount_parityRowSystem []]
  decide

/-- Single clause-0 parity row: `3` common zeros (`1` satisfying + `2` falsifying). -/
example :
    commonZeroCount univ (testCNF.parityRowSystem [Pi.single ⟨0, by decide⟩ true]) = 3 ∧
    #{σ : Fin 2 → Bool | testCNF.eval σ = false ∧
      PassesTests testCNF.violations [Pi.single ⟨0, by decide⟩ true] σ} = 2 := by
  rw [testCNF.commonZeroCount_parityRowSystem [Pi.single ⟨0, by decide⟩ true]]
  decide

/-- Unused declared variable `2 : Fin 3` doubles both `modelCountOn` and `commonZeroCount`. -/
example :
    testCNFUnusedVar.modelCountOn Finset.univ = 2 ∧
    commonZeroCount univ (testCNFUnusedVar.parityRowSystem testRowsUnusedVar) = 2 := by
  rw [testCNFUnusedVar.commonZeroCount_parityRowSystem testRowsUnusedVar]
  decide

end ParityCounter

section CountingScale

open Cslib.Complexity.SubexponentialSAT.ReplacementParams
open Cslib.Complexity.SubexponentialSAT.SparseCountingScale

example :
    [Nat.clog 2 0, Nat.clog 2 1, Nat.clog 2 2, Nat.clog 2 3, Nat.clog 2 4,
      Nat.clog 2 5, Nat.clog 2 16, Nat.clog 2 20, Nat.clog 2 64, Nat.clog 2 1024] =
      [0, 0, 1, 2, 2, 3, 4, 5, 6, 10] ∧
    [2, 3, 4, 5, 16, 20, 64, 1024].map (fun n => Nat.clog 2 (Nat.clog 2 n)) =
      [0, 1, 1, 2, 2, 3, 3, 4] ∧
    leafOccurrenceBound 5 3 2 = 180 ∧
    leafOccurrenceBound 7 1 10 = 7 := by
  decide

example : [numGroups 0, numGroups 2, numGroups 3, numGroups 4, numGroups 20, numGroups 1024] =
    [0, 0, 1, 1, 0, 0] := by
  simp only [List.cons.injEq, and_true]
  exact ⟨numGroups_of_lt_three (by decide), numGroups_of_lt_three (by decide),
    (numGroups_eq_iff (by decide)).mpr (by decide),
    (numGroups_eq_iff (by decide)).mpr (by decide),
    (numGroups_eq_iff (by decide)).mpr (by decide),
    (numGroups_eq_iff (by decide)).mpr (by decide)⟩

/-- Non-monotonicity witness: `numGroups` drops from `2` at `2 ^ 524288` back to `1` at
`2 ^ 524289` when `ν_n` steps from `19` to `20`. -/
example : numGroups (2 ^ 524288) = 2 ∧ numGroups (2 ^ 524289) = 1 := by
  refine ⟨(numGroups_eq_iff ?_).mpr ?_, (numGroups_eq_iff ?_).mpr ?_⟩ <;>
    (rw [Nat.clog_pow 2 _ one_lt_two]; decide)

/-- Sharpness of the permanent threshold `640000 ≤ Nat.clog 2 n`. -/
example : numGroups (2 ^ 639999) = 1 ∧ numGroups (2 ^ 640000) = 2 := by
  refine ⟨(numGroups_eq_iff ?_).mpr ?_, (numGroups_eq_iff ?_).mpr ?_⟩ <;>
    (rw [Nat.clog_pow 2 _ one_lt_two]; decide)

end CountingScale

end CslibFrontierTests.SparseEquations
