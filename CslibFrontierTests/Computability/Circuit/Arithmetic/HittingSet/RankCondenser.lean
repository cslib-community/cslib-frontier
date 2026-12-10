/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.RankCondenser
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Tests for Folded Wronskian Lossless Rank Condensers

Concrete checks in characteristic zero (`ℚ`) and positive characteristic (`ZMod 5`) exercising
`foldedWronskianMatrix`, `foldedWronskianPolyMatrix`, `det_foldedWronskianPolyMatrix_ne_zero`,
`isLosslessRankCondenser_foldedWronskianMatrix`, `span_eval_foldedWronskian_eq`,
`injective_two_pow_of_charZero`, and `exists_injective_pow_of_finite`.
-/

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.HittingSet.RankCondenser

open Cslib.Circuits.Arithmetic
open scoped Polynomial

/-- Over `ℚ` (`CharZero`), `ω = 2` yields a lossless rank condenser `foldedWronskianMatrix 2 3 4`
for all subspaces of dimension at most `3`. -/
example : IsLosslessRankCondenser (foldedWronskianMatrix (2 : ℚ) 3 4) :=
  isLosslessRankCondenser_foldedWronskianMatrix (injective_two_pow_of_charZero 4)

/-- Over `ZMod 5` (characteristic `5`, `N = 4 < 5`), there exists `ω : ZMod 5` whose folded
Wronskian matrix `foldedWronskianMatrix ω 2 4` is a lossless rank condenser. -/
example :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ ω : ZMod 5, IsLosslessRankCondenser (foldedWronskianMatrix ω 2 4) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨ω, hω⟩ := exists_injective_pow_of_finite (F := ZMod 5) (N := 4) (by decide)
  exact ⟨ω, isLosslessRankCondenser_foldedWronskianMatrix hω⟩

/-- Concrete evaluation of `foldedWronskianMatrix (2 : ℚ) 2 3` at entry `(1, 2)`:
`(2 ^ 1 * X) ^ 2 = 4 * X ^ 2`. -/
example : foldedWronskianMatrix (2 : ℚ) 2 3 1 2 = Polynomial.C 4 * Polynomial.X ^ 2 := by
  simp only [foldedWronskianMatrix, Matrix.of_apply, Fin.val_one, Fin.val_two]
  norm_num

/-- Non-vanishing folded Wronskian determinant for the linearly independent family `(1, X)` over
`ℚ`. -/
example : (foldedWronskianPolyMatrix (2 : ℚ) ![1, Polynomial.X]).det ≠ 0 := by
  have hli : LinearIndependent ℚ (![1, Polynomial.X] : Fin 2 → ℚ[X]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) hg
    have h1 := congrArg (fun p : ℚ[X] => p.coeff 1) hg
    simp [Fin.sum_univ_two, Polynomial.smul_eq_C_mul] at h0 h1
    fin_cases i <;> assumption
  refine det_foldedWronskianPolyMatrix_ne_zero (N := 2) (injective_two_pow_of_charZero 2) hli ?_
  intro k
  fin_cases k <;> simp

/-- Span preservation under transcendental folded-Wronskian evaluations in `RatFunc ℚ`. -/
example :
    let P : Fin 2 → ℚ[X] := ![1, Polynomial.X]
    Submodule.span (RatFunc ℚ) (Set.range fun j : Fin 2 =>
        fun a : Fin 2 => Polynomial.eval₂ RatFunc.C (RatFunc.C ((2 : ℚ) ^ (j : ℕ)) * RatFunc.X)
          (P a)) =
      Submodule.span (RatFunc ℚ)
        (Set.range fun e : ℕ => fun a : Fin 2 => RatFunc.C ((P a).coeff e)) := by
  intro P
  refine span_eval_foldedWronskian_eq (K := RatFunc ℚ) RatFunc.C (t := RatFunc.X) ?_
    (r := 2) (N := 2) (by decide) (injective_two_pow_of_charZero 2) P ?_
  · intro p hp hev
    have hmap : Polynomial.eval₂ RatFunc.C (RatFunc.X : RatFunc ℚ) p =
        algebraMap ℚ[X] (RatFunc ℚ) p := by
      rw [← RatFunc.algebraMap_comp_C, ← RatFunc.algebraMap_X, ← Polynomial.hom_eval₂,
        Polynomial.eval₂_C_X]
    exact hp (RatFunc.algebraMap_injective ℚ (hmap.symm.trans (hev.trans (map_zero _).symm)))
  · intro a
    fin_cases a <;> simp [P]

end CslibFrontierTests.Computability.Circuit.Arithmetic.HittingSet.RankCondenser
