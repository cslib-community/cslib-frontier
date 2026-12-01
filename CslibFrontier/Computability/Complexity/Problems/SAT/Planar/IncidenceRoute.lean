/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal

/-!
# Labelled clause-to-variable incidence routes

A `SAT.IncidenceRoute V` records a clause index, a variable label in `V`, and the orthogonal
polygonal route connecting them in a fixed planar-SAT gadget drawing (`Crossover`,
`PairedCrossover`, `OrdinaryRing`).

## Main definitions

* `Cslib.Complexity.SAT.IncidenceRoute`: clause-to-variable incidence route record.
* `Cslib.Complexity.SAT.IncidenceRoute.commonEndpoints`: permitted shared-endpoint contacts.
-/

@[expose] public section

namespace Cslib.Complexity.SAT

open Orthogonal

/-- A clause-to-variable incidence route with variable labels in `V`. -/
@[ext]
structure IncidenceRoute (V : Type*) where
  /-- Zero-based clause index in the gadget's formula and clause-position table. -/
  clause : ℕ
  /-- Incident variable label. -/
  var : V
  /-- Orthogonal polygonal route from the clause vertex to the variable vertex. -/
  route : Route
  deriving DecidableEq, Repr

namespace IncidenceRoute

/-- Permitted contacts between two incidence routes: their shared clause or variable endpoints. -/
def commonEndpoints {V : Type*} [DecidableEq V] (clausePos : ℕ → Point) (varPos : V → Point)
    (e f : IncidenceRoute V) : List Point :=
  (if e.clause = f.clause then [clausePos e.clause] else []) ++
    (if e.var = f.var then [varPos e.var] else [])

/-- Shared-endpoint contacts are symmetric in the two incidence routes. -/
theorem commonEndpoints_comm {V : Type*} [DecidableEq V]
    (clausePos : ℕ → Point) (varPos : V → Point) (e f : IncidenceRoute V) :
    e.commonEndpoints clausePos varPos f = f.commonEndpoints clausePos varPos e := by
  unfold commonEndpoints
  split_ifs <;> simp_all [eq_comm]

end IncidenceRoute

end Cslib.Complexity.SAT
