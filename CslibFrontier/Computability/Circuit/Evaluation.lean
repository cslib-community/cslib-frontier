/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Basic
import Batteries.Data.Vector.Lemmas

/-!
# Circuit outputs as a vector of stored values

cslib's `Program.evalVector` evaluates a program in one pass, storing the gate values in an
array-backed vector, and `Program.eval` reads gates from that table, building it once for a
valuation that is bound before several gates are read. `Circuit.evalVector` here does the same
for the designated outputs of a circuit: it evaluates the program once and stores every output.

The vector evaluators compute every gate, including unused gates. Retain `Circuit.evalVector`
explicitly when reading several outputs. This module does not certify a runtime bound.

## Main definitions

* `Cslib.Circuits.Circuit.evalVector`: evaluate all circuit outputs using one gate-value vector.

## Main results

* `Cslib.Circuits.Program.get_evalVector`: the stored values agree with `Program.eval`.
* `Cslib.Circuits.Circuit.get_evalVector`: the stored outputs agree with `Circuit.eval`.
-/

@[expose] public section

namespace Cslib.Circuits

universe v u

namespace Program

/-- The stored gate values agree with the functional evaluator. -/
@[simp] theorem get_evalVector {σ : Signature.{v}} {inputCount : Nat} {U : Type u}
    {gateCount : Nat} (p : Program σ inputCount gateCount) (i : Interpretation σ U)
    (x : Fin inputCount → U) : (p.evalVector i x).get = p.eval i x :=
  funext fun j => p.evalVector_getElem i x j

end Program

namespace Circuit

/-- Evaluate all circuit outputs using one vector of stored gate values. Retain the result to
read several outputs without reevaluating the program. This also evaluates unused gates. -/
def evalVector {σ : Signature.{v}} {inputCount outputCount : Nat} {U : Type u}
    (c : Circuit σ inputCount outputCount) (i : Interpretation σ U) (x : Fin inputCount → U) :
    Vector U outputCount :=
  let gates := c.program.evalVector i x
  Vector.ofFn (fun j => Wire.elim x gates.get (c.outputs j))

/-- The stored output values agree with the functional evaluator. -/
@[simp] theorem get_evalVector {σ : Signature.{v}} {inputCount outputCount : Nat} {U : Type u}
    (c : Circuit σ inputCount outputCount) (i : Interpretation σ U) (x : Fin inputCount → U) :
    (c.evalVector i x).get = c.eval i x := by
  funext j
  simp [evalVector, Circuit.eval, Program.trace]

end Circuit

end Cslib.Circuits
