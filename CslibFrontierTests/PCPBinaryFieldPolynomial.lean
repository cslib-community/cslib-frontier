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
import CslibFrontier.Computability.PCP.BinaryTernaryConstraint
import CslibFrontier.Computability.PCP.TernaryPredicateTable
import CslibFrontier.Computability.PolyTime.BinaryFieldAddressTerms
import CslibFrontier.Computability.PolyTime.BinaryFieldInterpolation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-! Checked binary-field constraint evaluation with repeated and absent variables, and
interpolation with a missing value and an over-width evaluation point. The fixtures also
cover term products, alphabet membership, ternary predicates with repeated slots,
and address selection. -/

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

-- In GF(4), multiplying (X x₀ + 1) by X x₁ replaces X² with X + 1.
example :
    mulTerms (powerMulTable [true, true, true])
      [⟨[false, true], [0]⟩, ⟨[true], []⟩] [⟨[false, true], [1]⟩] =
      [⟨[true, true], [0, 1]⟩, ⟨[false, true], [1]⟩] := rfl

-- The constant word represents one modulo X² and modulo 1.
example : fieldOfBits (modulusBasis [false, false]) [true] = 1 ∧
    fieldOfBits (modulusBasis []) [true] = 1 :=
  ⟨fieldOfBits_modulusBasis_one _, fieldOfBits_modulusBasis_one _⟩

local instance : Fact (Irreducible (polyOfBits ([true, true] ++ [true]))) := ⟨by
  change Irreducible (polyOfBits (7 : ℕ).bits)
  rw [polyOfBits_bits]
  exact (isIrreducibleCode_iff 7).mp (by decide)⟩

private theorem decode_overWidth_zero :
    fieldOfBits (modulusBasis [true, true]) [false, false, true] =
      fieldOfBits (modulusBasis [true, true]) [] := by
  apply (modulusBasis [true, true]).repr.injective
  apply DFunLike.ext _ _
  intro i
  rw [repr_fieldOfBits, repr_fieldOfBits]
  fin_cases i <;> rfl

private theorem distinct_gf4_nodes : Function.Injective (fun i : Fin 2 =>
    fieldOfBits (modulusBasis [true, true]) ([[], [false, true]].getD i [])) := by
  intro i j hij
  have hcoord := congrArg (fun x => (modulusBasis [true, true]).repr x (1 : Fin 2)) hij
  rw [repr_fieldOfBits, repr_fieldOfBits] at hcoord
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact ((by decide : ¬ _) hcoord).elim

-- Select the slice x₀ at the zero address and the constant one at the generator address.
example :
    let decode := fieldOfBits (modulusBasis [true, true])
    let nodes : List (List Bool) := [[], [false, true]]
    let slices : List (List PolynomialTerm) := [[⟨[true], [0]⟩], [⟨[true], []⟩]]
    let terms := addressedTerms [true, true] nodes 1 slices
    let values (i : Fin 2) (j : ℕ) :=
      if j = 1 then decode (nodes.getD i []) else decode [false, true]
    MvPolynomial.eval (values 0) (polynomialOfTerms (modulusBasis [true, true]) terms) =
      decode [false, true] ∧
    MvPolynomial.eval (values 1) (polynomialOfTerms (modulusBasis [true, true]) terms) = 1 := by
  intro decode nodes slices terms values
  have hselect (i : Fin 2) := eval_addressedTerms [true, true] nodes 1 slices i (values i)
    distinct_gf4_nodes rfl
  constructor
  · rw [hselect 0]
    change MvPolynomial.eval (values 0)
      (polynomialOfTerms (modulusBasis [true, true]) [⟨[true], [0]⟩]) = decode [false, true]
    simp only [polynomialOfTerms_eq_sum, List.map_cons, List.map_nil, List.sum_singleton,
      List.prod_singleton]
    rw [fieldOfBits_modulusBasis_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, one_mul]
    rfl
  · rw [hselect 1]
    change MvPolynomial.eval (values 1)
      (polynomialOfTerms (modulusBasis [true, true]) [⟨[true], []⟩]) = 1
    simp only [polynomialOfTerms_eq_sum, List.map_cons, List.map_nil, List.sum_singleton,
      List.prod_nil]
    rw [mul_one, MvPolynomial.eval_C, fieldOfBits_modulusBasis_one]

-- Interpolate at zero and the generator of GF(4). Horner returns zero at the node with a
-- missing value and one at the over-width alias of zero.
example :
    let coefficients := interpolateWords [true, true] [[], [false, true]] [[true]]
    fieldOfBits (modulusBasis [true, true])
      (evalCoefficientWords [true, true] coefficients [false, true]) = 0 ∧
    fieldOfBits (modulusBasis [true, true])
      (evalCoefficientWords [true, true] coefficients [false, false, true]) = 1 := by
  intro coefficients
  have heval := eval_interpolateWords [true, true] [[], [false, true]] [[true]] distinct_gf4_nodes
  refine ⟨?_, ?_⟩
  · have hmissing := heval 1
    change _ = fieldOfBits (modulusBasis [true, true]) [] at hmissing
    rw [fieldOfBits_nil] at hmissing
    rw [fieldOfBits_evalCoefficientWords]
    exact hmissing
  · have hsupplied := heval 0
    change _ = fieldOfBits (modulusBasis [true, true]) [true] at hsupplied
    rw [fieldOfBits_modulusBasis_one] at hsupplied
    rw [fieldOfBits_evalCoefficientWords, decode_overWidth_zero]
    exact hsupplied

-- In GF(4) an over-width X² word in the alphabet is decoded as zero. It accepts zero in
-- slot 17 and rejects X + 1 in slot 18, the value of the full residue of X².
private theorem alphabetMembershipTerms_selects_slot :
    let decode := fieldOfBits (modulusBasis [true, true])
    let x := fun i : ℕ => decode (if i = 18 then [true, true] else [])
    let compare := fun i => MvPolynomial.eval x (polynomialOfTerms (modulusBasis [true, true])
      (PCP.alphabetMembershipTerms [true, true] [[false, false, true]] i))
    compare 17 = 0 ∧ compare 18 ≠ 0 := by
  intro decode x compare
  have hcompare := PCP.eval_polynomialOfTerms_alphabetMembershipTerms
    [true, true] [[false, false, true]]
  refine ⟨(hcompare 17 x).mpr ?_, fun h => ?_⟩
  · exact List.mem_map.mpr ⟨[false, false, true], List.mem_cons_self, decode_overWidth_zero⟩
  obtain ⟨word, hword, hdec⟩ := List.mem_map.mp ((hcompare 18 x).mp h)
  have hw := List.mem_singleton.mp hword
  subst word
  change decode [false, false, true] = decode [true, true] at hdec
  have hcoord := congrArg (fun y => (modulusBasis [true, true]).repr y (0 : Fin 2)) hdec
  dsimp only [decode] at hcoord
  rw [repr_fieldOfBits, repr_fieldOfBits] at hcoord
  exact (by decide : ¬ _) hcoord

-- Both words decode to zero, so the compiled polynomial has two factors at zero.
example :
    polynomialOfTerms (modulusBasis [true, true])
      (PCP.alphabetMembershipTerms [true, true] [[], [false, false, true]] 18) =
      MvPolynomial.X 18 ^ 2 := by
  rw [PCP.polynomialOfTerms_alphabetMembershipTerms, Lagrange.nodal_eq,
    show ([[], [false, false, true]] : List (List Bool)).length = 1 + 1 from rfl,
    Finset.prod_range_succ _ 1, Finset.prod_range_one]
  change Polynomial.toMvPolynomial 18
    ((Polynomial.X - Polynomial.C (fieldOfBits (modulusBasis [true, true]) [])) *
      (Polynomial.X - Polynomial.C (fieldOfBits (modulusBasis [true, true])
        [false, false, true]))) = _
  rw [decode_overWidth_zero, fieldOfBits_nil, Polynomial.C_0, sub_zero, map_mul,
    Polynomial.toMvPolynomial_X, pow_two]

example :
    let p := polynomialOfTerms (modulusBasis [true, true])
      (PCP.alphabetMembershipTerms [true, true] [[false, false, true]] 18)
    p.degreeOf 18 ≤ 1 ∧ p.degreeOf 17 = 0 := by
  intro p
  have h := fun j => PCP.degreeOf_alphabetMembershipTerms_of_nodup
    [true, true] [[false, false, true]] 18 j (by simp)
  refine ⟨?_, Nat.eq_zero_of_le_zero ?_⟩
  · have hchosen := h 18
    simp only [List.map_cons, List.map_nil] at hchosen
    exact hchosen.trans (@List.toFinset_card_le _ _ _)
  · simpa [p] using h 17

-- Slots 5 and 7 carry zero and the generator, respectively. The third argument reuses slot 5.
private theorem ternary_predicate_repeated_slot :
    let B := modulusBasis [true, true]
    let x := fun i : ℕ => fieldOfBits B (if i = 7 then [false, true] else [])
    let terms := fun row => PCP.ternaryPredicateTerms [true, true] [[], [false, true]]
      ![5, 7, 5] [![1, 0, 0], row]
    MvPolynomial.eval x (polynomialOfTerms B (terms ![0, 1, 0])) = 1 ∧
      MvPolynomial.eval x (polynomialOfTerms B (terms ![0, 1, 1])) = 0 := by
  intro B x terms
  let sample : Fin 3 → Fin 2 := ![0, 1, 0]
  have heval (row : Fin 3 → ℕ) (hnodup : [![1, 0, 0], row].Nodup) :=
    PCP.eval_polynomialOfTerms_ternaryPredicateTerms
    [true, true] [[], [false, true]] ![5, 7, 5] [![1, 0, 0], row] hnodup sample x
    distinct_gf4_nodes (by
      intro i
      fin_cases i <;> rfl)
  exact ⟨(heval ![0, 1, 0] (by decide)).trans (ite_eq_left (by decide)),
    (heval ![0, 1, 1] (by decide)).trans (ite_eq_right (by decide))⟩

-- With two symbols, the slot used twice gets degree at most two. Distinct slots get at most one.
example :
    let p := fun slots => polynomialOfTerms (modulusBasis [true, true])
      (PCP.ternaryPredicateTerms [true, true] [[], [false, true]] slots [![0, 1, 0]])
    (p ![5, 7, 5]).degreeOf 5 ≤ 2 ∧ (p Fin.val).degreeOf 1 ≤ 1 := by
  intro p
  have hcount : (Finset.univ.filter fun i : Fin 3 => 5 = (![5, 7, 5] : Fin 3 → ℕ) i).card = 2 := by
    decide
  refine ⟨?_, PCP.degreeOf_ternaryPredicateTerms_le_of_injective [true, true]
    [[], [false, true]] Fin.val Fin.val_injective [![0, 1, 0]] 1⟩
  have h := PCP.degreeOf_ternaryPredicateTerms_le [true, true]
    [[], [false, true]] ![5, 7, 5] [![0, 1, 0]] 5
  rw [hcount] at h
  exact h

-- The callback rejects [1, 2, 1], but its middle index is outside the alphabet.
example :
    let accepts := fun t : Fin 3 → ℕ => !(t 0 == 1 && t 2 == 1)
    ![1, 0, 1] ∈ PCP.rejectingTernaryTuples 2 accepts ∧
      ![0, 0, 1] ∉ PCP.rejectingTernaryTuples 2 accepts ∧
      ![1, 2, 1] ∉ PCP.rejectingTernaryTuples 2 accepts := by
  intro accepts
  simp only [PCP.mem_rejectingTernaryTuples, accepts]
  decide

end CslibFrontierTests.PCPBinaryFieldPolynomial
