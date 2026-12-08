/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.BinaryAffineVerifier

/-! A public client of the decoded affine verifier law over GF(4). -/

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

private theorem nodalAt (x : AdjoinRoot modulus) :
    (Lagrange.nodal (input.roots.map (AdjoinRoot.mk modulus ∘ polyOfBits)).toFinset id).eval x =
      x * (x - 1) := by
  rw [Lagrange.eval_nodal]
  simp [input, Function.comp_def, polyOfBits_nil, Finset.prod_insert, zero_ne_one]

private theorem affineAt (x : AdjoinRoot modulus) :
    MvPolynomial.eval (fun i => ([x] : List (AdjoinRoot modulus)).getD i 0)
      (polynomialOfTerms (modulusBasis input.modulusTail) input.terms) = x := by
  have hOne : fieldOfBits (modulusBasis input.modulusTail) [true] = 1 := by
    rw [fieldOfBits_modulusBasis]
    change AdjoinRoot.mk modulus (polyOfBits [true]) = 1
    simp
  rw [polynomialOfTerms_eq_sum]
  change MvPolynomial.eval (fun i => [x].getD i 0)
    ([(MvPolynomial.C (fieldOfBits (modulusBasis input.modulusTail) [true])) *
      ([(MvPolynomial.X (0 : ℕ))].prod)].sum) = x
  simp [hOne]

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
  have hroots : (input.roots.map (AdjoinRoot.mk modulus ∘ polyOfBits)).Nodup := by
    change ([AdjoinRoot.mk modulus (polyOfBits []),
      AdjoinRoot.mk modulus (polyOfBits [true])]).Nodup
    simp [polyOfBits_nil]
  rw [run_binaryAffineRandomCheck false false true (fun _ : Unit => input)
    (fun _ => pure true) (fun _ => pure true) () reply hroots]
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

end CslibFrontierTests.PCPBinaryAffineAgreement
