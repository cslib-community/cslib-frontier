/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time collision checks on lists

A list of digest-message pairs contains a collision when two different messages share a digest.
The check scans pairs and compares their coordinates. Both coordinates may use arbitrary
readable encodings with lawful equality tests.
-/

public section

namespace Cslib

open Turing.MultiTapeTM

/-- Check whether two entries agree in their first (digest) coordinate and differ in their
second (message) coordinate. -/
@[expose] def hasDistinctCollision {Y M : Type} [BEq Y] [BEq M] (seen : List (Y × M)) : Bool :=
  seen.any fun p => seen.any fun q => (p.1 == q.1) && (p.2 != q.2)

/-- Testing the two coordinates of every pair of entries is polynomial-time. -/
theorem polyTime_hasDistinctCollision {Y M : Type} [BEq Y] [LawfulBEq Y] [BEq M] [LawfulBEq M]
    (encY : Y ↪ List Bool) (encM : M ↪ List Bool) :
    ComputableInPolyTime hasDistinctCollision (encList (encProd encY encM)) encBool := by
  polytime [hasDistinctCollision]

end Cslib
