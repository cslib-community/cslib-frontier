/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.BoundaryAppendProgram
public import CslibFrontier.Computability.PolyTime.Graph.RotationSystem.Reindex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BlockMove
import CslibFrontier.Tactic.PolyTime

/-!
# Native ordered-probe append table computation

The four block lengths are computed in unary from actual body and boundary lists.
The two supplied tables, their entries, corner indices and reindex maps remain binary.
The certificate covers malformed tables as well; accepted-source correctness separately
identifies this actual output with the structural probe-center splice.
-/

public section

namespace Cslib.Complexity.CSP.OrderedBoundary

open Graph Turing.MultiTapeTM

/-- Compute the actual raw append table in native polynomial time. Unary count witnesses
fund the output list; binary table entries never fund any loop. -/
theorem computableInPolyTime_appendRawCertificate {α : Type} {input : α ↪ List Bool}
    {leftBody leftPorts rightBody rightPorts : α → ℕ}
    {left right : α → RotationCertificate}
    (hlb : ComputableInPolyTime leftBody input encUnary)
    (hlp : ComputableInPolyTime leftPorts input encUnary)
    (hrb : ComputableInPolyTime rightBody input encUnary)
    (hrp : ComputableInPolyTime rightPorts input encUnary)
    (hl : ComputableInPolyTime left input encRotationCertificate)
    (hr : ComputableInPolyTime right input encRotationCertificate) :
    ComputableInPolyTime (fun x => appendRawCertificate (leftBody x) (leftPorts x)
      (rightBody x) (rightPorts x) (left x) (right x)) input encRotationCertificate := by
  have := @RotationCertificate.computableInPolyTime_swapSuccessors
  have := @RotationCertificate.computableInPolyTime_reindex
  have := @ComputableInPolyTime.natBlockMove'
  polytime [appendRawCertificate]

end Cslib.Complexity.CSP.OrderedBoundary
