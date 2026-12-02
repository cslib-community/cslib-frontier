/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.BinaryEvaluationDomain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.PolyTime.BinaryField

/-!
# A multitape certificate for binary evaluation coordinates

The decoder reads a prefix of a tape as binary polynomial coefficients and emits
remainder coefficients for a supplied monic modulus. This gives the coordinate
computation used in the wrapped de Bruijn evaluation domain in #8457.

## Main definitions

* `Cslib.PCP.BinaryEvaluationInput`: the explicit monic modulus tail, unary width, and tape.
* `Cslib.PCP.BinaryEvaluationInput.remainder`: the coefficient word for the selected point.

## Main results

* `Cslib.PCP.BinaryEvaluationInput.computableInPolyTime_remainder`: the encoded computation
  runs in multitape polynomial time.
* `Cslib.PCP.BinaryEvaluationInput.mk_polyOfBits_remainder`: its output represents the
  coordinate selected by the exact uniform decoder.
-/

public section

namespace Cslib.PCP

open Turing.MultiTapeTM ComputableInPolyTime

/-- Word inputs to binary evaluation, with the leading one of the modulus implicit. -/
structure BinaryEvaluationInput where
  /-- Lower coefficients of the monic modulus in increasing degree order. -/
  modulusTail : List Bool
  /-- Number of usable tape bits. -/
  width : ℕ
  /-- Coefficients of the input polynomial, constant coefficient first. -/
  tape : List Bool

namespace BinaryEvaluationInput

/-- The framed lower coefficients, the framed unary width, and the framed tape, in that order. -/
enc_structure enc : BinaryEvaluationInput where
  modulusTail : (encList encBool), width : encUnary, tape : (encList encBool)

/-- Remainder coefficients in increasing degree order, obtained after taking the requested
prefix. Appending a one makes the supplied modulus monic, also for an empty tail. -/
@[expose] def remainder (input : BinaryEvaluationInput) : List Bool :=
  modBits (input.modulusTail ++ [true]) (input.tape.take input.width)

/-- Compute the raw remainder bits from the encoded modulus tail, unary width, and tape. -/
theorem computableInPolyTime_remainder : ComputableInPolyTime remainder enc encBits := by
  have hmodulus : ComputableInPolyTime
      (fun p : BinaryEvaluationInput => p.modulusTail ++ [true]) enc (encList encBool) := by
    fun_prop
  have hprefix : ComputableInPolyTime
      (fun p : BinaryEvaluationInput => p.tape.take p.width) enc (encList encBool) := by
    fun_prop
  exact BinaryField.computableInPolyTime_modBits.comp
    ((listToBits.comp hmodulus).prod (listToBits.comp hprefix))

/-- The coefficient word computed by the machine gives the same quotient-ring element
as the decoder used in the uniformity theorem. -/
theorem mk_polyOfBits_remainder (input : BinaryEvaluationInput) :
    let modulus := polyOfBits (input.modulusTail ++ [true])
    AdjoinRoot.mk modulus (polyOfBits input.remainder) =
      (decodeBinaryEvaluationPoint modulus input.width input.tape : AdjoinRoot modulus) :=
  mk_polyOfBits_modBits input.modulusTail (input.tape.take input.width)

end BinaryEvaluationInput
end Cslib.PCP
