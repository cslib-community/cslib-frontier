/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.BinaryAffineAgreement

/-! Public clients of the decoded and semantic affine verifier laws over GF(4). -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPBinaryAffineAgreement

open Cslib PCP BinaryField Probability

private def input : BinaryAffineVerifierInput where
  modulusTail := [true, true]
  roots := [[], [true]]
  slots := []
  terms := [⟨[true], [0]⟩]
  labelingWidth := 0
  quotientWidth := 0
  pointWidth := 2

private noncomputable abbrev modulus := polyOfBits (input.modulusTail ++ [true])

local instance : Fact (Irreducible modulus) := ⟨by
  change Irreducible (polyOfBits (BitString.lowBits 3 7))
  rw [polyOfBits_lowBits (by decide : 7 < 2 ^ 3)]
  exact (isIrreducibleCode_iff 7).mp (by decide)⟩

private theorem roots_nodup : (input.roots.map (AdjoinRoot.mk modulus ∘ polyOfBits)).Nodup := by
  change ([AdjoinRoot.mk modulus (polyOfBits []),
    AdjoinRoot.mk modulus (polyOfBits [true])]).Nodup
  simp [polyOfBits_nil]

private theorem oneResidue : AdjoinRoot.mk modulus (polyOfBits [true]) = 1 := by
  simp

private theorem oneCoordinate : fieldOfBits (modulusBasis input.modulusTail) [true] = 1 := by
  rw [fieldOfBits_modulusBasis]
  exact oneResidue

private theorem nodalAt (x : AdjoinRoot modulus) :
    (Lagrange.nodal (input.roots.map (AdjoinRoot.mk modulus ∘ polyOfBits)).toFinset id).eval x =
      x * (x - 1) := by
  rw [Lagrange.eval_nodal]
  simp [input, Function.comp_def, polyOfBits_nil, Finset.prod_insert, zero_ne_one]

private theorem affineAt (x : AdjoinRoot modulus) :
    MvPolynomial.eval (fun i => ([x] : List (AdjoinRoot modulus)).getD i 0)
      (polynomialOfTerms (modulusBasis input.modulusTail) input.terms) = x := by
  rw [polynomialOfTerms_eq_sum]
  change MvPolynomial.eval (fun i => [x].getD i 0)
    ([(MvPolynomial.C (fieldOfBits (modulusBasis input.modulusTail) [true])) *
      ([(MvPolynomial.X (0 : ℕ))].prod)].sum) = x
  simp [oneCoordinate]

private def reply (_ : Bool × List Bool) : List Bool := [false, true]

-- With roots 0 and 1 the nodal factor is x(x - 1). The only affine term is x itself.
-- Both replies represent the generator, which passes both equations at that point.
example :
    (binaryAffineRandomCheck false false true (fun _ : Unit => input)
      (fun _ => pure true) (fun _ => pure true) ()).run (fun q => pure (reply q)) = do
      let tape ← BitString.sampleList 2
      let x : AdjoinRoot modulus := decodeBinaryEvaluationPoint modulus 2 tape
      let value := fieldOfBits (modulusBasis input.modulusTail) [false, true]
      return decide (value = x * (x - 1) * value) && decide (value = x) := by
  rw [run_binaryAffineRandomCheck false false true (fun _ : Unit => input)
    (fun _ => pure true) (fun _ => pure true) () reply roots_nodup]
  simp only [input, ProbOracleComp.run_pure, pure_bind, ite_true, Bool.true_and, reply,
    List.map_nil]
  congr 1
  funext tape
  apply congrArg pure
  let x : AdjoinRoot modulus := decodeBinaryEvaluationPoint modulus 2 tape
  change (decide (_ =
    (Lagrange.nodal (input.roots.map (AdjoinRoot.mk modulus ∘ polyOfBits)).toFinset id).eval x *
      fieldOfBits (modulusBasis input.modulusTail) [false, true]) &&
    decide (_ = MvPolynomial.eval (fun i => [x].getD i 0)
      (polynomialOfTerms (modulusBasis input.modulusTail) input.terms))) = _
  rw [nodalAt, affineAt]
  rfl

private abbrev shiftedInput : BinaryAffineVerifierInput :=
  { input with roots := [[true]], slots := [⟨[true], [true]⟩], terms := [⟨[true], [0]⟩] }

private noncomputable def typedConstraint : MvPolynomial (Fin 2) (AdjoinRoot modulus) :=
  MvPolynomial.X 0

private theorem shiftedTerms : polynomialOfTerms (modulusBasis input.modulusTail)
    shiftedInput.terms = MvPolynomial.rename Fin.val typedConstraint := by
  rw [polynomialOfTerms_eq_sum]
  simp [typedConstraint, oneCoordinate]

private def shiftedReply (q : Fin 3 × List Bool) : List Bool :=
  if q.1 = 0 then q.2 else if q.1 = 1 then [] else [true]

private noncomputable def shiftedRun : PMF Bool :=
  ProbComp.eval ((binaryAffineRandomCheck (0 : Fin 3) 1 2 (fun _ : Unit => shiftedInput)
    (fun _ => pure true) (fun _ => pure true) ()).run (fun q => pure (shiftedReply q)))

-- The nodal check with root 1 forces x = 1. The comparison value is zero, so the
-- shifted label x + 1 passes there, while the point x itself would fail.
private theorem shiftedLaw : shiftedRun = (BitString.uniformList 2).map (fun tape =>
    decide ((decodeBinaryEvaluationPoint modulus 2 tape : AdjoinRoot modulus) = 1)) := by
  unfold shiftedRun
  have hroots : (shiftedInput.roots.map (AdjoinRoot.mk modulus ∘ polyOfBits)).Nodup := by
    change [AdjoinRoot.mk modulus (polyOfBits [true])].Nodup
    exact List.nodup_singleton _
  have hroot : (shiftedInput.roots.map (AdjoinRoot.mk modulus ∘ polyOfBits)).toFinset = {1} := by
    change [AdjoinRoot.mk modulus (polyOfBits [true])].toFinset = {1}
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
    fieldOfBits_nil, List.getElem_singleton, oneResidue, oneCoordinate, hroot]
  congr 1
  funext tape
  let x : AdjoinRoot modulus := decodeBinaryEvaluationPoint modulus 2 tape
  have hindex : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  simp only [affineProximityCheck, vanishingReedSolomonCheck, affineConstraintEval,
    typedConstraint, Bool.true_and, Lagrange.eval_nodal, Finset.prod_singleton, id_eq, mul_one,
    MvPolynomial.eval_X, hindex, Fin.snoc_castSucc, one_mul]
  change (decide (0 = x - 1) && decide (0 = x + 1)) = decide (x = 1)
  have hnodal : (0 = x - 1) ↔ x = 1 := eq_comm.trans sub_eq_zero
  by_cases hx : x = 1
  · have hsum : (1 : AdjoinRoot modulus) + 1 = 0 := by
      have h : (1 : ZMod 2) + 1 = 0 := by decide
      simpa only [map_add, map_one, map_zero] using
        congrArg (algebraMap (ZMod 2) (AdjoinRoot modulus)) h
    simp [hx, hsum]
  · simp [hnodal, hx]

-- The accepting point is reached by a tape of the required width.
example : true ∈ shiftedRun.support := by
  rw [shiftedLaw, PMF.mem_support_map_iff]
  refine ⟨[true, false], BitString.mem_support_uniformList_iff.mpr rfl, decide_eq_true ?_⟩
  change AdjoinRoot.mk modulus (polyOfBits [true, false]) = 1
  simp

private abbrev rejectionInput : BinaryAffineVerifierInput :=
  { shiftedInput with
    terms := [⟨[true], []⟩]
    labelingWidth := 1
    quotientWidth := 1
    pointWidth := 3 }

noncomputable instance : Fintype (AdjoinRoot modulus) :=
  Fintype.ofEquiv (Fin 2 → Bool) (basisEquivBits (modulusBasis input.modulusTail)).symm.toEquiv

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

-- Both callbacks read a fair bit and sometimes accept. The constant constraint 1
-- is unsatisfiable at the single root, and the three-bit point prefix exceeds the basis width.
example :
    (1 : ℝ) / 200 ≤ ((ProbComp.eval ((binaryAffineRandomCheck (0 : Fin 3) 1 2
      (fun _ : Unit => rejectionInput) (fun p => pure (p.2.headD false))
      (fun p => pure (p.2.headD false)) ()).run (fun _ => pure []))).toOuterMeasure
        {b | b = false}).toReal := by
  let constraint : MvPolynomial (Fin 2) (AdjoinRoot modulus) := 1
  have hterms : polynomialOfTerms (modulusBasis input.modulusTail) rejectionInput.terms =
      MvPolynomial.rename Fin.val constraint := by
    rw [polynomialOfTerms_eq_sum]
    simp [constraint, oneCoordinate]
  have hroots : (rejectionInput.roots.map (AdjoinRoot.mk modulus ∘ polyOfBits)).Nodup := by
    change [AdjoinRoot.mk modulus (polyOfBits [true])].Nodup
    exact List.nodup_singleton _
  have hroot : (rejectionInput.roots.map (AdjoinRoot.mk modulus ∘ polyOfBits)).toFinset = {1} := by
    change [AdjoinRoot.mk modulus (polyOfBits [true])].toFinset = {1}
    simp
  have hbound := binaryAffineRandomCheck_rejection_ge_of_subcheck_agreement (0 : Fin 3) 1 2
    (fun _ : Unit => rejectionInput) (fun p => pure (p.2.headD false))
    (fun p => pure (p.2.headD false)) () (d := 0) (sLabel := 1 / 200) (sQuotient := 1 / 200)
    constraint hterms hroots (by decide) (fun _ => []) (·.headD false) (·.headD false)
    (fun _ _ => by simp only [ProbOracleComp.run_pure, ProbComp.eval_pure])
    (fun _ _ => by simp only [ProbOracleComp.run_pure, ProbComp.eval_pure])
    (fun _ => by simpa only [List.getElem_singleton, oneResidue] using
      (one_ne_zero : (1 : AdjoinRoot modulus) ≠ 0))
    (by simp [constraint]) (fun _ => by simp [constraint])
    (by simpa only [hroot, Finset.card_singleton, Nat.sub_self, Nat.mul_zero] using
      (Fintype.card_pos : 0 < Fintype.card (AdjoinRoot modulus)))
    (fun _ _ => ⟨1, by simp, by simp [affineConstraintEval, constraint]⟩)
    (fun _ => oneBitRejection) (fun _ => oneBitRejection)
  simpa only [min_self] using hbound

end CslibFrontierTests.PCPBinaryAffineAgreement
