/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PopulationCount.PolyTime
public import CslibFrontier.Computability.Circuit.Boolean.Comparison.OrderPolyTime
public import CslibFrontier.Computability.Circuit.Boolean.WordConstant.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Native generation of the threshold comparison

A unary-width loop generates the existing linear-size comparator, and binary digit selection
generates its constant threshold word. Together with the population-count generator these give
a native polynomial-time certificate for the full linear-size threshold circuit.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM ComputableInPolyTime

/-- A native polynomial-time compiler for the whole linear-size threshold circuit. The number
of inputs and the cutoff are supplied in unary; all output circuit references are binary. -/
theorem computableInPolyTime_linearThresholdCircuit :
    ComputableInPolyTime (fun p : ℕ × ℕ => (linearThresholdCircuit p.1 p.2).code)
      (encProd encUnary encUnary) encCode := by
  have hn' : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encProd encUnary encUnary) encNat :=
    by polytime
  have hw : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.clog 2 (p.1 + 1) + 1)
      (encProd encUnary encUnary) encUnary := by
    have _ := unary_clog_const 2
    polytime
  have hp := computableInPolyTime_compCode hn' (computableInPolyTime_leCircuit.comp hw)
    (computableInPolyTime_appendCode hn'
      (computableInPolyTime_wordConstCode hn' hw (unary_to_binary.comp (snd encUnary encUnary)))
      (computableInPolyTime_populationCountCircuit.comp (fst encUnary encUnary)))
  refine (ite_decide (condition := fun p : ℕ × ℕ => p.2 ≤ p.1) (by polytime) hp
    (no := fun p : ℕ × ℕ => ([(Op.const false, [])], [p.1])) (by polytime)).of_enc_eq fun p => ?_
  dsimp only [linearThresholdCircuit, Function.comp_apply]
  split_ifs with hq
  · rw [← compCode_code, ← appendCode_code, ← wordConstCode_eq]
  · rfl

end Cslib.Circuits.Boolean
