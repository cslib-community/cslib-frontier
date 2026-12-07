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
  { input with slots := [⟨[true], [true]⟩], terms := [⟨[true], [0]⟩, ⟨[true], [1]⟩] }

private noncomputable def typedConstraint : MvPolynomial (Fin 2) (AdjoinRoot modulus) :=
  MvPolynomial.X 0 + MvPolynomial.X 1

private theorem shiftedTerms : polynomialOfTerms (modulusBasis input.modulusTail)
    shiftedInput.terms = MvPolynomial.rename Fin.val typedConstraint := by
  rw [polynomialOfTerms_eq_sum]
  simp [typedConstraint, oneCoordinate]

private def shiftedReply (q : Bool × List Bool) : List Bool :=
  if q.1 then [true] else q.2

-- The label oracle is the identity on the field, and the constraint uses the label at x + 1
-- and the evaluation point x in different slots.
example :
    ProbComp.eval ((binaryAffineRandomCheck false true true (fun _ : Unit => shiftedInput)
      (fun _ => pure true) (fun _ => pure true) ()).run (fun q => pure (shiftedReply q))) =
      (BitString.uniformList 2).map
        (affineProximityCheck typedConstraint (fun _ => 1) (fun _ => 1)
          (input.roots.map (AdjoinRoot.mk modulus ∘ polyOfBits)).toFinset
          (fun tape => (decodeBinaryEvaluationPoint modulus 2 tape : AdjoinRoot modulus))
          (fun _ (_ : Unit) _ => true) (fun _ (_ : Unit) _ => true)
          id (fun _ => 1) (fun _ => 1) () ()) := by
  rw [eval_run_binaryAffineRandomCheck_of_subcheck_agreement false true true
    (fun _ : Unit => shiftedInput) (fun _ => pure true) (fun _ => pure true) ()
    typedConstraint shiftedTerms roots_nodup shiftedReply (fun _ => true) (fun _ => true)
    (fun _ _ => by simp only [ProbOracleComp.run_pure, ProbComp.eval_pure])
    (fun _ _ => by simp only [ProbOracleComp.run_pure, ProbComp.eval_pure])]
  dsimp only [shiftedReply, Prod.fst, Prod.snd]
  simp only [Bool.false_eq_true, ite_false, ite_true, fieldOfBits_fieldBits]
  simp only [List.getElem_singleton, oneResidue, oneCoordinate]
  rfl

end CslibFrontierTests.PCPBinaryAffineAgreement
