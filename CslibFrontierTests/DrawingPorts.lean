/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Problems.SAT.ExactOne.DrawingFinitePolyTime

/-! # Indexed collar ports

The matcher constrains only present source exits. Completion preserves those exits and fills
the unused port deterministically, even when an unused prescribed exit repeats a present one.
-/

open Cslib.Complexity.SAT.ExactOne

-- The absent third prescription does not constrain the candidate collar.
example : portsMatch 2 3 1 3 ⟨3, 1, 0⟩ = true :=
  (portsMatch_iff 2 3 1 3 ⟨3, 1, 0⟩).mpr (by decide)

-- The same candidate is rejected when the third prescription is present.
example : portsMatch 3 3 1 3 ⟨3, 1, 0⟩ = false := by decide

-- The first matching collar completes the two distinct prescribed exits.
example : choosePorts 2 3 1 3 = ⟨3, 1, 0⟩ := by decide

-- A client recovers the present indexed port through the matcher API.
example : (choosePorts 2 3 1 3).side 1 = 1 :=
  choosePorts_matches 2 3 1 3 (by decide) 1 (by decide)

-- Checked encoding-preservation witnesses: `encLocalIncidence`, `encPortAssignment`, and
-- `encProfilePorts` preserve the exact encoded words of the former tuple encodings.
example (e : Cslib.Complexity.SAT.LocalIncidence) :
    DrawingFinitePolyTime.encLocalIncidence e =
      Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Cslib.Orthogonal.encRoute)
        (e.clauseIndex, e.variableIndex, e.route) := rfl

example (s : PortAssignment) :
    DrawingFinitePolyTime.encPortAssignment s =
      Turing.MultiTapeTM.encFinite (Fin 4 × Fin 4 × Fin 4) (s.side0, s.side1, s.side2) := rfl

example (p : ClauseProfile) (s : PortAssignment) :
    DrawingFinitePolyTime.encProfilePorts (p, s) =
      Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encFinite ClauseProfile)
        (Turing.MultiTapeTM.encFinite (Fin 4 × Fin 4 × Fin 4))
        (p, s.side0, s.side1, s.side2) := rfl
