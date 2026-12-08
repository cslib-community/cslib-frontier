/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

-- The executable example unfolds the evaluator and its term fold.
import all CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial
import CslibFrontier.Computability.PCP.BinaryAlphabetConstraint
import CslibFrontier.Computability.PolyTime.BinaryFieldInterpolation
import Mathlib.Tactic.FinCases

/-! A checked binary-field constraint evaluation with repeated and absent variables, and
interpolation with a missing value and an over-width evaluation point. The alphabet
membership constraint is also checked at two different answer slots. -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPBinaryFieldPolynomial

open Cslib Cslib.BinaryField

-- In GF(4), at variables X and 1, evaluate x₀² + x₁ + 1 + x₃₀₀.
-- The absent variable contributes zero and X² reduces to X + 1.
example :
    evalPolynomialWords (powerMulTable [true, true, true])
      [⟨[true], [0, 0]⟩, ⟨[true], [1]⟩, ⟨[true], []⟩, ⟨[true], [300]⟩]
      [[false, true], [true]] = [true, true] := rfl

local instance : Fact (Irreducible (polyOfBits ([true, true] ++ [true]))) := ⟨by
  change Irreducible (polyOfBits (7 : ℕ).bits)
  rw [polyOfBits_bits]
  exact (isIrreducibleCode_iff 7).mp (by decide)⟩

-- Interpolate at zero and the generator of GF(4). Horner returns zero at the node with a
-- missing value and one at the over-width alias of zero.
example :
    let coefficients := interpolateWords [true, true] [[], [false, true]] [[true]]
    fieldOfBits (modulusBasis [true, true])
      (evalCoefficientWords [true, true] coefficients [false, true]) = 0 ∧
    fieldOfBits (modulusBasis [true, true])
      (evalCoefficientWords [true, true] coefficients [false, false, true]) = 1 := by
  intro coefficients
  have hnodes : Function.Injective (fun i : Fin 2 =>
      fieldOfBits (modulusBasis [true, true]) ([[], [false, true]].getD i [])) := by
    intro i j hij
    have hcoord := congrArg (fun x => (modulusBasis [true, true]).repr x (1 : Fin 2)) hij
    rw [repr_fieldOfBits, repr_fieldOfBits] at hcoord
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact ((by decide : ¬ _) hcoord).elim
  have heval := eval_interpolateWords [true, true] [[], [false, true]] [[true]] hnodes
  refine ⟨?_, ?_⟩
  · have hmissing := heval 1
    change _ = fieldOfBits (modulusBasis [true, true]) [] at hmissing
    rw [fieldOfBits_nil] at hmissing
    rw [fieldOfBits_evalCoefficientWords]
    exact hmissing
  · have halias : fieldOfBits (modulusBasis [true, true]) [false, false, true] =
        fieldOfBits (modulusBasis [true, true]) [] := by
      rw [fieldOfBits_modulusBasis, fieldOfBits_nil]
      change AdjoinRoot.mk _ (polyOfBits [false, false]) = 0
      rw [show polyOfBits [false, false] = 0 from polyOfBits_replicate_false 2, map_zero]
    have hone : fieldOfBits (modulusBasis [true, true]) [true] = 1 := by
      rw [fieldOfBits_modulusBasis]
      change AdjoinRoot.mk _ (polyOfBits [true]) = 1
      rw [show polyOfBits [true] = 1 by
        simp [polyOfBits_cons, polyOfBits_nil, BitString.bitEquiv_symm_true], map_one]
    have hsupplied := heval 0
    change _ = fieldOfBits (modulusBasis [true, true]) [true] at hsupplied
    rw [hone] at hsupplied
    rw [fieldOfBits_evalCoefficientWords, halias]
    exact hsupplied

-- In GF(4) the same alphabet accepts the zero in slot 17 and rejects the one in slot 18.
private theorem alphabetMembershipTerms_selects_slot :
    let decode := fieldOfBits (modulusBasis [true, true])
    let x := fun i : ℕ => decode (if i = 18 then [true] else [])
    let compare := fun i => MvPolynomial.eval x (polynomialOfTerms (modulusBasis [true, true])
      (PCP.alphabetMembershipTerms [true, true] [[], [false, true]] i))
    compare 17 = 0 ∧ compare 18 ≠ 0 := by
  intro decode x compare
  have hcompare := PCP.eval_polynomialOfTerms_alphabetMembershipTerms
    [true, true] [[], [false, true]]
  refine ⟨(hcompare 17 x).mpr ?_, fun h => ?_⟩
  · exact List.mem_map.mpr ⟨[], List.mem_cons_self, rfl⟩
  obtain ⟨word, hword, hdec⟩ := List.mem_map.mp ((hcompare 18 x).mp h)
  change decode word = decode [true] at hdec
  have hcoord := congrArg (fun y => (modulusBasis [true, true]).repr y (0 : Fin 2)) hdec
  dsimp only [decode] at hcoord
  rw [repr_fieldOfBits, repr_fieldOfBits] at hcoord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hword
  rcases hword with rfl | rfl
  · exact (by decide : ¬ _) hcoord
  · exact (by decide : ¬ _) hcoord

end CslibFrontierTests.PCPBinaryFieldPolynomial
