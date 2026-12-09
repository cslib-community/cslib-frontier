/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Tableau.UniformMultiOutput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Tests for uniform multi-output De Morgan circuit compilation

Concrete instantiation checks for
`Cslib.Circuits.Boolean.Tableau.exists_uniformMultiOutputCircuit`: compiling a two-input,
two-output bit-lookup oracle `((x, j), idx) ↦ idx.getD j false` yields a uniform family of
circuits whose `j`-th output wire evaluates to `idx j` and whose size satisfies the polynomial
bound.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.Tableau.UniformMultiOutput

open Cslib Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau

/-- Compiling the two-bit identity oracle produces a two-input, two-output De Morgan circuit
family evaluating each output wire `j : Fin 2` to `idx j` with polynomial size. -/
example :
    ∃ (D : ∀ _x : List Bool, Circuit Boolean.signature 2 2) (C : ℕ),
      ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode ∧
      (∀ x, (D x).size ≤ C * (x.length + 1) ^ C + C) ∧
      (∀ x (idx : BitString 2) (j : Fin 2),
        (D x).eval Boolean.interpretation idx j = idx j) := by
  have hidx : ComputableInPolyTime (fun p : (List Bool × ℕ) × List Bool => p.2)
      (encProd (encProd encBits encUnary) encBits) encBits :=
    ComputableInPolyTime.snd _ _
  have hj : ComputableInPolyTime (fun p : (List Bool × ℕ) × List Bool => p.1.2)
      (encProd (encProd encBits encUnary) encBits) encUnary :=
    (ComputableInPolyTime.snd encBits encUnary).comp (ComputableInPolyTime.fst _ _)
  have hf : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × List Bool => p.2.getD p.1.2 false)
      (encProd (encProd encBits encUnary) encBits) encBool :=
    ComputableInPolyTime.bitsGetDWithInput hidx hj false
  obtain ⟨D, C, hcode, hsize, heval⟩ := exists_uniformMultiOutputCircuit
    (fun _ => 2) (fun _ => 2)
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 2) _ hf
  refine ⟨D, C, hcode, hsize, fun x idx j => ?_⟩
  rw [heval x idx j]
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

end CslibFrontierTests.Computability.Circuit.Boolean.Tableau.UniformMultiOutput
