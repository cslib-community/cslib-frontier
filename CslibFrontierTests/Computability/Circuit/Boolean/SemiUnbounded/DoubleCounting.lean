/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.DoubleCounting

/-!
# Client Witnesses for `SemiUnbounded.DoubleCounting`

Concrete 1-gate `LayeredSemiUnboundedCircuit` witness exercising `minWeight` and `dfsPotential`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.SemiUnbounded.DoubleCounting

open Cslib.Circuits.Boolean LayeredSemiUnboundedCircuit

/-- A single-leaf true circuit at layer `0`. -/
@[expose] def leafTrueCircuit : LayeredSemiUnboundedCircuit Unit where
  layer _ := 0
  kind _ := .leaf true
  orChild _ _ := False
  layer_andUnary h := nomatch h
  layer_andBinary h := nomatch h
  layer_orChild _ h := False.elim h

theorem leafTrueCircuit_dfsPotential :
    leafTrueCircuit.dfsPotential () [] = 1 :=
  rfl

theorem leafTrueCircuit_eval : leafTrueCircuit.Eval () :=
  (leafTrueCircuit.eval_iff_nonempty_proofTree ()).mpr ⟨.leaf rfl⟩

theorem leafTrueCircuit_minWeight_le :
    leafTrueCircuit.minWeight (fun _ => 0) leafTrueCircuit_eval ≤ 0 :=
  leafTrueCircuit.minWeight_le (fun _ => 0) leafTrueCircuit_eval (.leaf rfl)

end CslibFrontierTests.Computability.Circuit.Boolean.SemiUnbounded.DoubleCounting
