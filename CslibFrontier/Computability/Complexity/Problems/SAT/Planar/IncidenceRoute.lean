/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal
public import CslibFrontier.Foundations.Geometry.Orthogonal.Separation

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

/-- Per-route geometric validity specification for a fixed gadget drawing inside `[lo, hi]²` with
`nClauses` clauses. -/
def LocalSpec {V : Type*} (nClauses : ℕ) (lo hi : ℤ) (clausePos : ℕ → Point) (varPos : V → Point)
    (e : IncidenceRoute V) : Prop :=
  (e.clause < nClauses ∧ e.route.head? = some (clausePos e.clause) ∧
    e.route.getLast? = some (varPos e.var)) ∧ IsOrthogonal e.route ∧
  (∀ p ∈ e.route, lo ≤ p.1 ∧ p.1 ≤ hi ∧ lo ≤ p.2 ∧ p.2 ≤ hi) ∧ e.route.Nodup ∧
  ∀ a ∈ e.route.consecutivePairs, ∀ b ∈ e.route.consecutivePairs, a ≠ b →
    segmentContactCheck (consecutiveContact a b) a.1 a.2 b.1 b.2 = true

instance {V : Type*} (nClauses : ℕ) (lo hi : ℤ) (clausePos : ℕ → Point) (varPos : V → Point)
    (e : IncidenceRoute V) : Decidable (LocalSpec nClauses lo hi clausePos varPos e) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Combined Boolean row check for one incidence route: local geometry inside `[lo, hi]²`, ordered
pairwise contacts, non-incident variable avoidance, and non-incident clause avoidance. -/
def rowCheck {V : Type*} [DecidableEq V] (nClauses : ℕ) (lo hi : ℤ) (clausePos : ℕ → Point)
    (varPos : V → Point) (vars : List V) (routes : List (IncidenceRoute V))
    (e : IncidenceRoute V) : Bool :=
  decide (LocalSpec nClauses lo hi clausePos varPos e) &&
    (routes.all (fun f => decide (f.clause < e.clause) || e == f ||
        routeContactCheck (e.commonEndpoints clausePos varPos f) e.route f.route) &&
    (vars.all (fun v => v == e.var || routeContactCheck [] e.route [varPos v]) &&
    (List.finRange nClauses).all (fun i =>
      i.val == e.clause || routeContactCheck [] e.route [clausePos i])))

/-- Extract local geometry, pairwise contacts, and non-incident avoidance from passing `rowCheck`
on every route in `routes`. -/
theorem checks_of_rowCheck {V : Type*} [DecidableEq V] {nClauses : ℕ} {lo hi : ℤ}
    {clausePos : ℕ → Point} {varPos : V → Point} {vars : List V} {routes : List (IncidenceRoute V)}
    (hvars : ∀ v, v ∈ vars)
    (h : ∀ e ∈ routes, rowCheck nClauses lo hi clausePos varPos vars routes e = true) :
    (∀ e ∈ routes, LocalSpec nClauses lo hi clausePos varPos e) ∧
    (∀ e ∈ routes, ∀ f ∈ routes, e ≠ f →
      routeContactCheck (e.commonEndpoints clausePos varPos f) e.route f.route = true) ∧
    (∀ e ∈ routes, ∀ v, v ≠ e.var → routeContactCheck [] e.route [varPos v] = true) ∧
    (∀ e ∈ routes, ∀ i : Fin nClauses, i.val ≠ e.clause →
      routeContactCheck [] e.route [clausePos i] = true) := by
  have hall e (he : e ∈ routes) := h e he
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at hall
  refine ⟨fun e he => (hall e he).1,
    routeContactCheck_of_ordered (key := clause) (route := route)
      (commonEndpoints_comm clausePos varPos) (fun e he => (hall e he).2.1),
    fun e he v hv => by
      simpa only [Bool.or_eq_true, beq_iff_eq, hv, false_or] using
        List.all_eq_true.mp (hall e he).2.2.1 v (hvars v),
    fun e he i hi => by
      simpa only [Bool.or_eq_true, beq_iff_eq, hi, false_or] using
        List.all_eq_true.mp (hall e he).2.2.2 i (List.mem_finRange i)⟩

end IncidenceRoute

end Cslib.Complexity.SAT
