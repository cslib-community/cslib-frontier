/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Languages.Probabilistic.Sum.Lift

/-!
# Polynomial-time guarded word-oracle substitution

A uniform oracle program can use a stateless handler that answers rejected requests locally.
The accepted handler may call the external oracle. Its oracle-PPT certificate supplies the
reply-length bound for open substitution.

## Main results

* `Cslib.Probability.IsOraclePPT.interpret_wordGuard`: strict oracle-PPT composition through a
  word guard.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Guarded stateless substitution preserves uniform oracle PPT. The accepted branch uses
its own oracle-PPT handler, and the rejected branch answers locally with the empty word. -/
theorem IsOraclePPT.interpret_wordGuard {External result : Type} [DecidableEq External]
    {output : result ↪ List Bool} {program : ℕ → List Bool → WordOracleComp Unit result}
    (hprogram : IsOraclePPT output program) {valid : ℕ → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun a : ℕ × List Bool => valid a.1 a.2)
      (encProd encUnary encBits) encBool)
    {call : ℕ × List Bool → WordOracleComp External (List Bool)}
    (hcall : IsOraclePPTOn (encProd encUnary encBits) encBits call)
    {handler : ℕ → Unit × List Bool → WordOracleComp External (List Bool)}
    (hdef : ∀ n req, handler n req = if valid n req.2 then call (n, req.2) else pure []) :
    IsOraclePPT output (fun n aux => OracleComp.interpret
      (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k)) (handler n))
      (program n aux)) := by
  let EIn := encHandlerCall (encProd encUnary encBits) encUnit encUnit
  have hinput : ComputableInPolyTime
      (fun c : (ℕ × List Bool) × ((Unit × List Bool) × Unit) => (c.1.1, c.2.1.2))
      EIn (encProd encUnary encBits) := by
    dsimp only [EIn, encHandlerCall]
    fun_prop
  have hhandler : IsOraclePPTOn EIn encBits
      (fun c : (ℕ × List Bool) × ((Unit × List Bool) × Unit) => handler c.1.1 c.2.1) := by
    have : Finite External := hcall.finite_operations
    simp only [hdef]
    exact IsOraclePPTOn.cond (hvalid.comp hinput) (hcall.preprocess hinput) (by fun_prop)
  have hlift := hhandler.map_with (f := fun c reply => (reply, c.2.2))
    (output := encProd encBits encUnit) (by
      dsimp only [EIn, encHandlerCall]
      fun_prop)
  apply IsOraclePPTOn.isOraclePPT
  convert (hprogram.on.run_interpret_preprocess_open_of_state_le
    (operationEncoding := encUnit) (stateEncoding := encUnit)
    (handler := fun caller req (state : Unit) => (·, state) <$> handler caller.1 req)
    (prepare := id) ComputableInPolyTime.id' hlift (.const ())
    (.const (encUnit ()).length) (fun _ state => by
      cases state
      exact le_rfl)).map
    (.fst output encUnit) using 1
  funext a
  rw [OracleComp.run_interpret_sumHandler_readOnly]
  simp

end Cslib.Probability
