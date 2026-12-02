/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.PolyTime.BinaryField

/-!
# Reading the two symbols in the binary vanishing-code product check

For a fixed random tape, compute the binary evaluation coordinate and query both the
input word and the claimed quotient at that coordinate. Reply reads are capped at the
modulus degree, so the time bound holds even for arbitrary word-oracle replies.
This is the oracle-read phase of the verifier tracked in #8457.

## Main definitions

* `Cslib.PCP.BinaryEvaluationInput`: monic modulus tail, unary prefix width, and tape.
* `Cslib.PCP.BinaryEvaluationInput.readSymbols`: read both symbols on supplied oracle channels.

## Main results

* `Cslib.PCP.BinaryEvaluationInput.isOraclePPTOn_readSymbols`: a strict multitape oracle
  certificate that charges construction of the address and reads of both capped replies.
-/

public section

namespace Cslib.PCP

open Turing.MultiTapeTM Probability

/-- Word inputs to binary evaluation, with the leading one of the modulus implicit. -/
structure BinaryEvaluationInput where
  /-- Lower coefficients of the monic modulus in increasing degree order. -/
  modulusTail : List Bool
  /-- Number of usable tape bits. -/
  width : ℕ
  /-- Coefficients of the input polynomial, constant coefficient first. -/
  tape : List Bool

namespace BinaryEvaluationInput

/-- The raw lower-coefficient word and unary width are each field-framed. The raw tape
is the last field and is unframed. -/
enc_structure enc : BinaryEvaluationInput where
  modulusTail : encBits, width : encUnary, tape : encBits

/-- Read the input and quotient symbols at the field address selected by the tape prefix.
The first call uses `wordChannel` and the second uses `quotientChannel`. Each reply is
read up to the degree of the supplied monic modulus. -/
@[expose] def readSymbols {Op : Type} (wordChannel quotientChannel : Op)
    (input : BinaryEvaluationInput) : WordOracleComp Op (List Bool × List Bool) := do
  let address := modBits (input.modulusTail ++ [true]) (input.tape.take input.width)
  let limit := input.modulusTail.length
  let word ← List.take limit <$> ProbOracleComp.query (wordChannel, address)
  let quotient ← List.take limit <$> ProbOracleComp.query (quotientChannel, address)
  return (word, quotient)

/-- The fixed-tape oracle-read phase is strict oracle PPT. Only a degree-length prefix
of each reply is read, even when the oracle returns a longer word. -/
theorem isOraclePPTOn_readSymbols {Op : Type} [DecidableEq Op] [Finite Op]
    (wordChannel quotientChannel : Op) :
    IsOraclePPTOn enc (encProd encBits encBits) (readSymbols wordChannel quotientChannel) := by
  open ComputableInPolyTime in
  have haddress : ComputableInPolyTime
      (fun p : BinaryEvaluationInput =>
        modBits (p.modulusTail ++ [true]) (p.tape.take p.width)) enc encBits := by
    exact BinaryField.computableInPolyTime_modBits.comp
      (show ComputableInPolyTime
        (fun p : BinaryEvaluationInput => (p.modulusTail ++ [true], p.tape.take p.width))
        enc (encProd encBits encBits) from by fun_prop)
  have hlimit : ComputableInPolyTime
      (fun p : BinaryEvaluationInput => p.modulusTail.length) enc encUnary := by fun_prop
  unfold readSymbols
  refine IsOraclePPTOn.bind_with (middle := encBits)
    (IsOraclePPTOn.query_take wordChannel haddress hlimit) ?_
  exact (IsOraclePPTOn.query_take quotientChannel
    (haddress.comp (.fst _ _)) (hlimit.comp (.fst _ _))).map_with
      (f := fun (p : BinaryEvaluationInput × List Bool) quotient => (p.2, quotient))
      (show ComputableInPolyTime
        (fun p : (BinaryEvaluationInput × List Bool) × List Bool => (p.1.2, p.2))
        (encProd (encProd enc encBits) encBits) (encProd encBits encBits) from by fun_prop)

end BinaryEvaluationInput
end Cslib.PCP
