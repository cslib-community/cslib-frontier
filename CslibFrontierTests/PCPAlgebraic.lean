/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.AffineProximityWordCheck
import CslibFrontier.Computability.PCP.BinaryAffineAgreement
import CslibFrontier.Computability.PCP.BinaryAlphabetConstraint
import CslibFrontier.Computability.PCP.BinaryTernaryConstraint
import CslibFrontier.Computability.PCP.ReedSolomonRowsColumns
import CslibFrontier.Computability.PCP.TernaryPredicateTable
import CslibFrontier.Computability.PolyTime.BinaryFieldAddressTerms
import CslibFrontier.Computability.PolyTime.BinaryFieldInterpolation
import CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Algebraic PCP tests (binary-field constraints, affine proximity, and bivariate RS)

Checked examples for binary-field polynomial evaluation and interpolation, alphabet and ternary
constraint compilation, shared-seed affine proximity checks, GF(4) decoded verifier laws, and
bivariate Reed–Solomon row/column agreement.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PCPAlgebraic

open Cslib Cslib.BinaryField Cslib.Code Cslib.PCP Cslib.Probability Polynomial
open scoped Polynomial.Bivariate

/-! ### Binary-field polynomial evaluation, interpolation, and constraint compilation -/

-- In GF(4), at variables X and 1, evaluate x₀² + x₁ + 1 + x₃₀₀.
example :
    evalPolynomialWords (powerMulTable [true, true, true])
      [⟨[true], [0, 0]⟩, ⟨[true], [1]⟩, ⟨[true], []⟩, ⟨[true], [300]⟩]
      [[false, true], [true]] = [true, true] := rfl

-- In GF(4), multiplying (X x₀ + 1) by X x₁ replaces X² with X + 1.
example :
    mulTerms (powerMulTable [true, true, true])
      [⟨[false, true], [0]⟩, ⟨[true], []⟩] [⟨[false, true], [1]⟩] =
      [⟨[true, true], [0, 1]⟩, ⟨[false, true], [1]⟩] := rfl

-- Converting constant-first coefficients expands degree powers in variable 4.
example :
    PolynomialTerm.ofCoefficients 4 [[true], [false, true]] =
      [⟨[true], []⟩, ⟨[false, true], [4]⟩] := rfl

private noncomputable abbrev gf4Modulus := polyOfBits ([true, true] ++ [true])

local instance : Fact (Irreducible gf4Modulus) := ⟨by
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

-- Interpolate at zero and the generator of GF(4), including missing value and over-width alias.
example :
    let coefficients := interpolateWords [true, true] [[], [false, true]] [[true]]
    evalCoefficientWords [true, true] coefficients [false, true] = [false, false] ∧
    evalCoefficientWords [true, true] coefficients [false, false, true] = [true, false] := by
  intro coefficients
  have heval := eval_interpolateWords [true, true] [[], [false, true]] [[true]] distinct_gf4_nodes
  have hbits {a b : List Bool} (hab : ∀ i : Fin 2, a.getD i false = b.getD i false) :
      fieldOfBits (modulusBasis [true, true]) a = fieldOfBits (modulusBasis [true, true]) b := by
    apply (modulusBasis [true, true]).repr.injective
    apply DFunLike.ext _ _
    intro i
    rw [repr_fieldOfBits, repr_fieldOfBits, hab i]
  refine ⟨?_, ?_⟩
  · have hmissing := heval 1
    change eval (fieldOfBits (modulusBasis [true, true]) [false, true])
      (ofCoeffList (coefficients.map (fieldOfBits (modulusBasis [true, true])))) =
      fieldOfBits (modulusBasis [true, true]) [] at hmissing
    rw [← fieldOfBits_eq_iff_of_length (modulusBasis [true, true])
      (length_evalCoefficientWords _ _ _) (b := [false, false]) rfl,
      fieldOfBits_evalCoefficientWords, hmissing]
    exact hbits (fun i => by fin_cases i <;> rfl)
  · have hsupplied := heval 0
    change eval (fieldOfBits (modulusBasis [true, true]) [])
      (ofCoeffList (coefficients.map (fieldOfBits (modulusBasis [true, true])))) =
      fieldOfBits (modulusBasis [true, true]) [true] at hsupplied
    rw [← fieldOfBits_eq_iff_of_length (modulusBasis [true, true])
      (length_evalCoefficientWords _ _ _) (b := [true, false]) rfl,
      fieldOfBits_evalCoefficientWords, decode_overWidth_zero, hsupplied]
    exact hbits (fun i => by fin_cases i <;> rfl)

-- Over-width X² word decodes as zero: accepts slot 17, rejects X + 1 in slot 18.
example :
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

-- Ternary predicate with repeated slot 5 and degree bounds.
example :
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
    distinct_gf4_nodes (by intro i; fin_cases i <;> rfl)
  exact ⟨(heval ![0, 1, 0] (by decide)).trans (ite_eq_left (by decide)),
    (heval ![0, 1, 1] (by decide)).trans (ite_eq_right (by decide))⟩

example :
    let accepts := fun t : Fin 3 → ℕ => !(t 0 == 1 && t 2 == 1)
    ![1, 0, 1] ∈ PCP.rejectingTernaryTuples 2 accepts ∧
      ![0, 0, 1] ∉ PCP.rejectingTernaryTuples 2 accepts ∧
      ![1, 2, 1] ∉ PCP.rejectingTernaryTuples 2 accepts := by
  intro accepts
  simp only [PCP.mem_rejectingTernaryTuples, accepts]
  decide

/-! ### Shared-seed affine proximity check over ZMod 127 -/

private local instance : Fact (Nat.Prime 127) := ⟨by norm_num⟩

private abbrev F127 := ZMod 127

private def domain127 : Finset F127 := {0, 1}

example (x : F127) :
    affineProximityCheck (k := 1) 0 (fun _ => 1) (fun _ => 0) domain127 id
      (fun _ (_ : Unit) _ => true) (fun _ (_ : Unit) _ => true) 0 0 0 () () x = true := by
  simp [affineProximityCheck, affineConstraintEval, vanishingReedSolomonCheck]

example :
    (1 : ℝ) / 200 ≤ ((Cslib.Probability.PMF.uniformOfFintype F127).toOuterMeasure
      {x | affineProximityCheck (k := 1) 1 (fun _ => 1) (fun _ => 0) domain127 id
        (fun _ (_ : Unit) _ => true) (fun _ (_ : Unit) _ => true)
        0 0 0 () () x = false}).toReal := by
  classical
  have hsize : domain127.card = 2 := by decide
  have h := affineProximityCheck_rejection_ge_of_reedSolomonChecks (k := 1) (d := 0)
    (1 : MvPolynomial (Fin 2) F127) (fun _ => 1) (fun _ => 0) (by simp) domain127 (by simp)
    (by simp) (by norm_num [hsize]) (by
      intro A hA
      exact ⟨0, by simp [domain127], by simp [affineConstraintEval]⟩)
    (Cslib.Probability.PMF.uniformOfFintype F127) id (PMF.map_id _)
    (fun _ (_ : Unit) _ => true) (fun _ (_ : Unit) _ => true) 0 0 0 () ()
    (sLabel := 1) (sQuotient := 1)
    (by intro hfar; have h := hfar 0 (Submodule.zero_mem _); simp at h)
    (by intro hfar; have h := hfar 0 (Submodule.zero_mem _); norm_num at h)
  simpa only [min_eq_right (show (1 : ℝ) / 200 ≤ 1 by norm_num)] using h

example (value : F127) :
    OracleComp.evalPure
      (OracleComp.sumPure (OracleComp.sumPure id (fun _ : Unit => ()))
        (OracleComp.sumPure (fun _ => value)
          (OracleComp.sumPure (fun _ => value) (fun _ : Unit => ()))))
      (affineProximityOracleCheck (k := 2) (MvPolynomial.X ((1 : Fin 2).castSucc))
        (fun i => if i = 0 then 1 else 2) (fun i => if i = 0 then 0 else 1)
        {0} id (fun _ => pure true) (fun _ => pure true) (1 : F127)) =
      decide (value = 3) := by
  rw [evalPure_affineProximityOracleCheck]
  norm_num [affineProximityCheck, affineConstraintEval, vanishingReedSolomonCheck, Lagrange.nodal,
    Fin.snoc, Fin.lastCases]

private def proofBit {w : ℕ} (i : Fin w) :
    List Bool → OracleComp ((fun _ : ZMod 2 => ZMod 2) ⊕ₒ
      (fun _ : BitString 0 => BitString w)) Bool :=
  fun _ => OracleComp.liftRight do
    let word ← OracleComp.query (spec := fun _ : BitString 0 => BitString w) Fin.elim0
    return word i

example (B : Module.Basis (Fin 1) (ZMod 2) (ZMod 2)) (bit : Bool) :
    let labelCodec := OracleCodec.bitStrings 0 1
    let quotientCodec := OracleCodec.bitStrings 0 2
    let oracle := fun q => pure
      (OracleComp.sumPure (OracleComp.sumPure (fun _ : ZMod 2 => (0 : ZMod 2))
        (fun _ : BitString 0 => fun _ : Fin 1 => true))
        (OracleComp.sumPure (fun _ : ZMod 2 => (1 : ZMod 2)) (OracleComp.sumPure
          (fun _ : ZMod 2 => (1 : ZMod 2))
          (fun _ : BitString 0 => fun i : Fin 2 => if i = 0 then false else bit))) q)
    ProbComp.eval ((affineProximityWordCheck B labelCodec quotientCodec
        (fun _ => 1) (fun _ => 2) (fun _ => BitString.ofList 1) (fun _ => BitString.ofList 2)
        (k := 0) 1 Fin.elim0 Fin.elim0 {0} 0 0 0 (fun _ => 1)
        (proofBit (0 : Fin 1)) (proofBit (1 : Fin 2))).run
      ((affineProximityOracleCodec B labelCodec quotientCodec).functionOracle oracle)) =
      PMF.pure bit := by
  dsimp only
  rw [eval_run_affineProximityWordCheck, ProbOracleComp.eval_run_eq_evalWith]
  · simp only [ProbComp.eval_pure]
    rw [evalWith_affineProximityRandomCheck]
    simp [affineProximityCheck, affineConstraintEval, vanishingReedSolomonCheck, proofBit,
      Lagrange.nodal, BitString.uniformList_zero]
  · intro q r; exact List.length_ofFn.le
  · intro q r; exact List.length_ofFn.le
  · intro q r; exact BitString.ofList_ofFn r
  · intro q r; exact BitString.ofList_ofFn r

/-! ### Decoded and semantic affine verifier laws over GF(4) -/

section BinaryAffineAgreement

private def gf4Input : BinaryAffineVerifierInput where
  modulusTail := [true, true]
  roots := [[], [true]]
  slots := []
  terms := [⟨[true], [0]⟩]
  labelingWidth := 0
  quotientWidth := 0
  pointWidth := 2

private noncomputable abbrev gf4InputModulus := polyOfBits (gf4Input.modulusTail ++ [true])

local instance : Fact (Irreducible gf4InputModulus) := ⟨by
  change Irreducible (polyOfBits (7 : ℕ).bits)
  rw [polyOfBits_bits]
  exact (isIrreducibleCode_iff 7).mp (by decide)⟩

private theorem gf4OneResidue : AdjoinRoot.mk gf4InputModulus (polyOfBits [true]) = 1 := by simp

private abbrev shiftedInput : BinaryAffineVerifierInput :=
  { gf4Input with roots := [[true]], slots := [⟨[true], [true]⟩], terms := [⟨[true], [0]⟩] }

private noncomputable def typedConstraint : MvPolynomial (Fin 2) (AdjoinRoot gf4InputModulus) :=
  MvPolynomial.X 0

private theorem shiftedTerms : polynomialOfTerms (modulusBasis gf4Input.modulusTail)
    shiftedInput.terms = MvPolynomial.rename Fin.val typedConstraint := by
  rw [polynomialOfTerms_eq_sum]
  simp [typedConstraint, fieldOfBits_modulusBasis_one]

private def shiftedReply (q : Fin 3 × List Bool) : List Bool :=
  if q.1 = 0 then q.2 else if q.1 = 1 then [] else [true]

private noncomputable def shiftedRun : PMF Bool :=
  ProbComp.eval ((binaryAffineRandomCheck (0 : Fin 3) 1 2 (fun _ : Unit => shiftedInput)
    (fun _ => pure true) (fun _ => pure true) ()).run (fun q => pure (shiftedReply q)))

private theorem shiftedLaw : shiftedRun = (BitString.uniformList 2).map (fun tape =>
    decide ((decodeBinaryEvaluationPoint gf4InputModulus 2 tape :
      AdjoinRoot gf4InputModulus) = 1)) := by
  unfold shiftedRun
  have hroots : (shiftedInput.roots.map (AdjoinRoot.mk gf4InputModulus ∘ polyOfBits)).Nodup := by
    change [AdjoinRoot.mk gf4InputModulus (polyOfBits [true])].Nodup
    exact List.nodup_singleton _
  have hroot : (shiftedInput.roots.map (AdjoinRoot.mk gf4InputModulus ∘ polyOfBits)).toFinset =
      {1} := by
    change [AdjoinRoot.mk gf4InputModulus (polyOfBits [true])].toFinset = {1}
    simp
  rw [eval_run_binaryAffineRandomCheck_of_subcheck_agreement (0 : Fin 3) 1 2
    (fun _ : Unit => shiftedInput) (fun _ => pure true) (fun _ => pure true) ()
    typedConstraint shiftedTerms hroots shiftedReply (fun _ => true) (fun _ => true)
    (fun _ _ => by simp only [ProbOracleComp.run_pure, ProbComp.eval_pure])
    (fun _ _ => by simp only [ProbOracleComp.run_pure, ProbComp.eval_pure])]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [shiftedReply, h10, h20, h21, ite_false, ite_true, fieldOfBits_fieldBits,
    fieldOfBits_nil, List.getElem_singleton, gf4OneResidue, fieldOfBits_modulusBasis_one, hroot]
  congr 1
  funext tape
  let x : AdjoinRoot gf4InputModulus := decodeBinaryEvaluationPoint gf4InputModulus 2 tape
  have hindex : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  simp only [affineProximityCheck, vanishingReedSolomonCheck, affineConstraintEval,
    typedConstraint, Bool.true_and, Lagrange.eval_nodal, Finset.prod_singleton, id_eq, mul_one,
    MvPolynomial.eval_X, hindex, Fin.snoc_castSucc, one_mul]
  change (decide (0 = x - 1) && decide (0 = x + 1)) = decide (x = 1)
  have hnodal : (0 = x - 1) ↔ x = 1 := eq_comm.trans sub_eq_zero
  by_cases hx : x = 1
  · have hsum : (1 : AdjoinRoot gf4InputModulus) + 1 = 0 := by
      have h : (1 : ZMod 2) + 1 = 0 := by decide
      simpa only [map_add, map_one, map_zero] using
        congrArg (algebraMap (ZMod 2) (AdjoinRoot gf4InputModulus)) h
    simp [hx, hsum]
  · simp [hnodal, hx]

example : true ∈ shiftedRun.support := by
  rw [shiftedLaw, PMF.mem_support_map_iff]
  refine ⟨[true, false], BitString.mem_support_uniformList_iff.mpr rfl, decide_eq_true ?_⟩
  change AdjoinRoot.mk gf4InputModulus (polyOfBits [true, false]) = 1
  simp

private abbrev rejectionInput : BinaryAffineVerifierInput :=
  { shiftedInput with
    terms := [⟨[true], []⟩]
    labelingWidth := 1
    quotientWidth := 1
    pointWidth := 3 }

noncomputable local instance : Fintype (AdjoinRoot gf4InputModulus) :=
  Fintype.ofEquiv (Fin 2 → Bool) (basisEquivBits (modulusBasis gf4Input.modulusTail)).symm.toEquiv

private theorem oneBitRejection :
    (1 : ℝ) / 200 ≤ ((BitString.uniformList 1).toOuterMeasure
      {seed | seed.headD false = false}).toReal := by
  have hhead : (BitString.uniformList 1).map (·.headD false) = PMF.uniformOfFintype Bool := by
    rw [show 1 = 0 + 1 from rfl, BitString.uniformList_succ, PMF.map_bind]
    simp only [BitString.uniformList_zero, PMF.pure_map, List.headD_cons, PMF.bind_pure]
  have hmass := congrArg (fun m : PMF Bool => (m.toOuterMeasure {false}).toReal) hhead
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply] at hmass
  change ((BitString.uniformList 1).toOuterMeasure
    {seed | seed.headD false = false}).toReal = _ at hmass
  rw [hmass]
  norm_num

example :
    (1 : ℝ) / 200 ≤ ((ProbComp.eval ((binaryAffineRandomCheck (0 : Fin 3) 1 2
      (fun _ : Unit => rejectionInput) (fun p => pure (p.2.headD false))
      (fun p => pure (p.2.headD false)) ()).run (fun _ => pure []))).toOuterMeasure
        {b | b = false}).toReal := by
  let constraint : MvPolynomial (Fin 2) (AdjoinRoot gf4InputModulus) := 1
  have hterms : polynomialOfTerms (modulusBasis gf4Input.modulusTail) rejectionInput.terms =
      MvPolynomial.rename Fin.val constraint := by
    rw [polynomialOfTerms_eq_sum]
    simp [constraint, fieldOfBits_modulusBasis_one]
  have hroots : (rejectionInput.roots.map
      (AdjoinRoot.mk gf4InputModulus ∘ polyOfBits)).Nodup := by
    change [AdjoinRoot.mk gf4InputModulus (polyOfBits [true])].Nodup
    exact List.nodup_singleton _
  have hroot : (rejectionInput.roots.map
      (AdjoinRoot.mk gf4InputModulus ∘ polyOfBits)).toFinset = {1} := by
    change [AdjoinRoot.mk gf4InputModulus (polyOfBits [true])].toFinset = {1}
    simp
  have hbound := binaryAffineRandomCheck_rejection_ge_of_subcheck_agreement (0 : Fin 3) 1 2
    (fun _ : Unit => rejectionInput) (fun p => pure (p.2.headD false))
    (fun p => pure (p.2.headD false)) () (d := 0) (sLabel := 1 / 200) (sQuotient := 1 / 200)
    constraint hterms hroots (by decide) (fun _ => []) (·.headD false) (·.headD false)
    (fun _ _ => by simp only [ProbOracleComp.run_pure, ProbComp.eval_pure])
    (fun _ _ => by simp only [ProbOracleComp.run_pure, ProbComp.eval_pure])
    (fun _ => by simpa only [List.getElem_singleton, gf4OneResidue] using
      (one_ne_zero : (1 : AdjoinRoot gf4InputModulus) ≠ 0))
    (by simp [constraint]) (fun _ => by simp [constraint])
    (by simpa only [hroot, Finset.card_singleton, Nat.sub_self, Nat.mul_zero] using
      (Fintype.card_pos : 0 < Fintype.card (AdjoinRoot gf4InputModulus)))
    (fun _ _ => ⟨1, by simp, by simp [affineConstraintEval, constraint]⟩)
    (fun _ => oneBitRejection) (fun _ => oneBitRejection)
  simpa only [min_self] using hbound

end BinaryAffineAgreement

/-! ### Bivariate Reed–Solomon row/column agreement -/

private local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

-- One inconsistent row gives seven disagreements on a 7-by-11 grid.
example :
    let A : Finset (ZMod 11) := {0, 1, 2, 3, 4, 5, 6}
    let B : Finset (ZMod 11) := Finset.univ
    let rows (y : ZMod 11) : (ZMod 11)[X] := C (if y = 0 then 1 else 0)
    ∃ Q : (ZMod 11)[X][Y], (∀ j, (Q.coeff j).degree < 1) ∧ Q.degree < 1 ∧
      8 ≤ (B.filter fun y => Q.eval (C y) = rows y).card ∧
      5 ≤ (A.filter fun x => Q.map (evalRingHom x) = 0).card := by
  intro A B rows
  have hbad : ((A ×ˢ B).filter fun z =>
      (rows z.2).eval z.1 ≠ (0 : (ZMod 11)[X]).eval z.2).card = 7 := by
    have hfilter : (A ×ˢ B).filter (fun z =>
        (rows z.2).eval z.1 ≠ (0 : (ZMod 11)[X]).eval z.2) =
        (A ×ˢ B).filter (fun z => z.2 = 0) := by
      refine Finset.filter_congr fun z _ => ?_
      by_cases h : z.2 = 0 <;> simp [rows, h]
    rw [hfilter]
    decide
  exact exists_bivariate_agree_on_grid_slices A B rows (fun _ => 0)
    (eX := 3) (eY := 4) (a := 1) (b := 1) (by decide) (by decide)
    (fun _ _ => degree_C_lt) (fun _ _ => by simp) (by decide) (hbad.trans_lt (by decide))

end CslibFrontierTests.PCPAlgebraic
