/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.AtomProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time atom/probe rotation certificate

The input count is unary. The output has exactly four entries per argument, with each
entry computed using binary arithmetic. The occurrence initializer supplies this count
from the length of the scope list.
-/

public section

namespace Cslib.Complexity.CSP.OrderedBoundary

open Graph Turing.MultiTapeTM

/-- Construct the complete numeric atom/probe table in plain polynomial time from a unary
argument count. Binary arithmetic never supplies the range clock. -/
theorem computableInPolyTime_atomBoundaryCertificate :
    ComputableInPolyTime atomBoundaryCertificate encUnary encRotationCertificate := by
  polytime [atomBoundaryCertificate, atomBoundaryEntry]

end Cslib.Complexity.CSP.OrderedBoundary
