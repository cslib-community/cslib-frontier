/-
Copyright (c) 2026 Uladzislau Artsemyeu, Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu, Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.MCSP.Restrictions
import CslibFrontier.Computability.MCSP.CommunicationCut
import CslibFrontier.Computability.MCSP.NTIME
import CslibFrontier.Computability.MCSP.PolynomialBarrier
import CslibFrontier.Computability.MCSP.TwoCornerStructure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Tests for MCSP lower bounds, communication cuts, and bounded-degree polynomial barriers

Concrete witnesses exercising `mcspSquare`, `descriptionBitBound`, `CornerCertificates`,
`crossingWires`, `isDegFn`, and `rmDim`.
-/

set_option linter.privateModule false

namespace Cslib.MCSP.Tests.MCSPLowerBounds

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Communication
open Cslib.MCSP.Restrictions Cslib.MCSP.CommunicationCut Cslib.MCSP.PolynomialBarrier

example : mcspSquare 1 (fun i => i == 1) = true := by
  rw [mcspSquare_eq_true_iff]
  let c : Circuit signature 1 1 := ⟨.empty, fun _ => Wire.input 0⟩
  have hc : c.Computes interpretation
      (single ((MCSP.truthTable 1).symm (fun i => i == 1))) := by
    intro x
    funext o
    have hx : x = fun _ => x 0 := funext fun i => congrArg x (Fin.eq_zero i)
    have h0 : x 0 = ((BitString.equivFin 1 x == 1) : Bool) := by
      rw [hx]
      cases x 0 <;> decide
    simpa [c, Circuit.eval, single, MCSP.truthTable] using h0
  exact (complexity_le_of_computes c hc).trans (by simp [c])

example : descriptionBitBound 16 = 5397 := by decide

private def sampleCertProg : Program signature 2 2 :=
  ((Program.empty : Program signature 2 0).gate
      ⟨Boolean.Op.and, fun i => if i = 0 then Wire.input 0 else Wire.input 1⟩).gate
    ⟨Boolean.Op.or, fun i => if i = 0 then Wire.gate ⟨0, by decide⟩ else Wire.input 0⟩

example : CornerCertificates.selectedPins Boolean.Op.and (fun _ => false) = {0} := by decide

example (x : BitString 2)
    (agree : ∀ i ∈ CornerCertificates.cornerInputs sampleCertProg (.gate ⟨1, by decide⟩) true,
      x i = true) :
    sampleCertProg.trace interpretation x (.gate ⟨1, by decide⟩) = true := by
  refine CornerCertificates.agrees_on_cornerInputs sampleCertProg (.gate ⟨1, by decide⟩) true ?_
    x agree
  decide

private def andGateProg : Program signature 2 1 :=
  (Program.empty : Program signature 2 0).gate
    ⟨Boolean.Op.and, fun i => if i = 0 then Wire.input 0 else Wire.input 1⟩

private def andOwner : Wire 2 1 → Bool
  | .input 0 => true
  | .input 1 => false
  | .gate 0 => true

example : (crossingWires andGateProg andOwner).card = 1 := by
  have hEq : crossingWires andGateProg andOwner = {Wire.input 1} := by
    ext w
    rw [mem_crossingWires, Finset.mem_singleton]
    revert w
    decide
  rw [hEq, Finset.card_singleton]

example : isDegFn 1 3 (fun z => z 0 ^^ z 1 ^^ z 2) = true := by decide
example : isDegFn 2 3 (fun z => (z 0 && z 1) ^^ z 2) = true := by decide
example : isDegFn 2 3 (monomial3 3 (by decide)) = false := by decide
example : rmDim 2 32 = 529 := by decide

end Cslib.MCSP.Tests.MCSPLowerBounds

/-! ## MCSPNTIME.lean and MCSPTwoCornerStructure.lean (non-vacuity & circuit witnesses) -/

section
namespace Cslib.MCSP.Tests.NTIMEAndTwoCorner

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM
open Cslib.MCSP.Restrictions Cslib.MCSP.Restrictions.CornerCertificates
open Cslib.MCSP.TwoCornerStructure

example (k : ℕ) :
    ∃ K, (GapMCSP.yesSet (fun m => m ^ k) : Set (List Bool)) ∈
      NTIME encBits fun n => (n + 1) * (Nat.log 2 n + 1) ^ K :=
  GapMCSP.exists_yesSet_mem_NTIME_polylog (ComputableInPolyTime.unary_pow k)

private def constTrueCircuit (n : ℕ) : Circuit signature n 1 where
  program := Program.empty.gate ⟨.const true, Fin.elim0⟩
  outputs _ := .gate 0

example :
    (needInputs (constTrueCircuit 1).program ((constTrueCircuit 1).outputs 0) false).card +
      (needInputs (constTrueCircuit 1).program ((constTrueCircuit 1).outputs 0) true).card +
      slack (constTrueCircuit 1).program ((constTrueCircuit 1).outputs 0) = 2 :=
  needInputs_add_slack_eq (constTrueCircuit 1).program ((constTrueCircuit 1).outputs 0) rfl rfl

end Cslib.MCSP.Tests.NTIMEAndTwoCorner
end
