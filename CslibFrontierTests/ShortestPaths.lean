/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.MinPlus
import CslibFrontier.Algorithms.ShortestPaths.Power
import CslibFrontier.Algorithms.ShortestPaths.Potential
import Mathlib.Data.Fin.VecNotation

/-!
# All-pairs shortest paths and certifying Bellman–Ford potential tests

Kernel-checked runs of:
* Floyd–Warshall, repeated squaring, and the `(min, +)` tripartite reduction over
  `MinTropical (WithTop ℤ)` with a negative edge and exact query counts;
* Certifying Bellman–Ford (`ArcGraph.findNegCycleOrPotential`) on boundary multigraphs: a feasible
  graph with a negative edge, a negative 2-cycle, parallel arcs between the same endpoints, and a
  negative self-loop.
-/

namespace CslibFrontierTests.ShortestPaths

open MinTropical Cslib.Query Cslib.Algorithms.ShortestPaths

/-- Weights in `ℤ ∪ {∞}`, with `0 = ∞` (no edge) and `1 = 0`. -/
abbrev T := MinTropical (WithTop ℤ)

/-- The honest oracle: an addition query is a minimum, a multiplication query adds weights. -/
def oracle : {ι : Type} → ArithQuery T ι → ι
  | _, .add a b => a + b
  | _, .sub a _ => a
  | _, .mul a b => a * b

theorem oracle_add (a b : T) : oracle (.add a b) = a + b := rfl
theorem oracle_mul (a b : T) : oracle (.mul a b) = a * b := rfl

/-- The finite weight `x`. -/
def w (x : ℤ) : T := trop (x : WithTop ℤ)

instance : DecidableEq (Matrix (Fin 3) (Fin 3) T) :=
  inferInstanceAs (DecidableEq (Fin 3 → Fin 3 → T))

/-- Edges `0 → 1` (weight `4`), `0 → 2` (`5`), `1 → 2` (`-2`) and `2 → 1` (`3`); the only cycle
`1 → 2 → 1` has weight `1`. -/
def W₃ : Matrix (Fin 3) (Fin 3) T := Matrix.of ![![0, w 4, w 5], ![0, 0, w (-2)], ![0, w 3, 0]]

/-- Its shortest distances: `0 → 2` goes through `1` with weight `2`. -/
def D₃ : Matrix (Fin 3) (Fin 3) T :=
  Matrix.of ![![w 0, w 4, w 2], ![0, w 0, w (-2)], ![0, w 3, w 0]]

/-- Changing `2 → 1` to weight `1` makes `1 → 2 → 1` a negative cycle. -/
def Wneg : Matrix (Fin 3) (Fin 3) T := Matrix.of ![![0, w 4, w 5], ![0, 0, w (-2)], ![0, w 1, 0]]

/-! ### Negative-cycle detection -/

example : NoNegCycle W₃ := by decide +kernel
example : ¬ NoNegCycle Wneg := by decide +kernel

/-! ### Runs and query counts -/

example : (floydWarshall 3 W₃).eval oracle = D₃ := by decide +kernel
example : (floydWarshall 3 W₃).countQueries oracle = 54 := by decide +kernel

example : (apspBySquaring (schoolbookMatMul 3 3 3) W₃).eval oracle = D₃ := by decide +kernel
/-- One squaring (`⌈log₂ 2⌉ = 1`) of `27` multiplications and `18` additions. -/
example : (apspBySquaring (schoolbookMatMul 3 3 3) W₃).countQueries oracle = 45 := by decide +kernel

example : (schoolbookMatMul 3 3 3 W₃ W₃).eval oracle = W₃ * W₃ := by decide +kernel
/-- The (min,+) product through Floyd–Warshall on the `9`-vertex tripartite graph. -/
example : (minPlusViaAPSP (floydWarshall (3 * 3)) W₃ Wneg).eval oracle = W₃ * Wneg := by
  decide +kernel

/-! ### The general theorems, instantiated -/

example : IsShortestDistances W₃ D₃ := by
  have h := isShortestDistances_floydWarshall oracle oracle_add oracle_mul
    (show NoNegCycle W₃ by decide +kernel)
  rwa [show (floydWarshall 3 W₃).eval oracle = D₃ by decide +kernel] at h

example : IsShortestDistances W₃ ((1 + W₃) ^ 2) :=
  isShortestDistances_one_add_pow (by decide +kernel) (by simp)

example (n : ℕ) (W : Matrix (Fin n) (Fin n) T) (hW : NoNegCycle W) :
    IsShortestDistances W ((apspBySquaring (schoolbookMatMul n n n) W).eval oracle) :=
  isShortestDistances_apspBySquaring_schoolbook oracle oracle_add oracle_mul hW

example (n : ℕ) (A B : Matrix (Fin n) (Fin n) T) :
    (minPlusViaAPSP (floydWarshall (3 * n)) A B).eval oracle = A * B :=
  eval_minPlusViaAPSP_floydWarshall oracle oracle_add oracle_mul A B

example (n : ℕ) (A B : Matrix (Fin n) (Fin n) T) :
    (minPlusViaAPSP (floydWarshall (3 * n)) A B).cost oracle (ArithQuery.weight 1 1) =
      54 * n ^ 3 := by
  rw [cost_minPlusViaAPSP_floydWarshall]
  ring

example (W : Matrix (Fin 9) (Fin 9) T) :
    (apspBySquaring (schoolbookMatMul 9 9 9) W).cost oracle (ArithQuery.weight 1 1) = 3 * 1377 := by
  rw [cost_apspBySquaring_schoolbook]
  decide

/-! ### Certifying Bellman–Ford on multigraph boundaries (`ArcGraph`) -/

private structure TestArc (V : Type) where
  src : V
  dst : V
  weight : ℤ
  deriving DecidableEq

private def testGraph (V : Type) : ArcGraph V (TestArc V) ℤ where
  src := TestArc.src
  dst := TestArc.dst
  weight := TestArc.weight

/-- Weighted arc list with negative edge `1 → 2` (`-2`) and no negative cycles (`1 → 2 → 1` has
weight `1`). -/
private def potArcs : List (TestArc (Fin 3)) :=
  [⟨0, 1, 4⟩, ⟨0, 2, 5⟩, ⟨1, 2, -2⟩, ⟨2, 1, 3⟩]

/-- Changing `2 → 1` to weight `1` creates the negative 2-cycle `1 → 2 → 1` of weight `-1`. -/
private def negArcs : List (TestArc (Fin 3)) :=
  [⟨0, 1, 4⟩, ⟨0, 2, 5⟩, ⟨1, 2, -2⟩, ⟨2, 1, 1⟩]

/-- Parallel arcs `0 → 1` of weights `5` and `-3` together with `1 → 0` of weight `2` create a
negative 2-cycle of weight `-1` using the lighter parallel arc. -/
private def parallelArcs : List (TestArc (Fin 2)) :=
  [⟨0, 1, 5⟩, ⟨0, 1, -3⟩, ⟨1, 0, 2⟩]

/-- On `potArcs`, certifying Bellman–Ford returns a feasible potential `π`. -/
example :
    ((testGraph (Fin 3)).findNegCycleOrPotential (List.finRange 3) potArcs).elim
      (fun _ => false)
      (fun π => potArcs.all fun e => decide (π e.dst ≤ π e.src + e.weight)) = true := by
  decide +kernel

/-- On `negArcs`, certifying Bellman–Ford extracts a simple negative-weight cycle of weight `-1`. -/
example :
    ((testGraph (Fin 3)).findNegCycleOrPotential (List.finRange 3) negArcs).elim
      (fun cyc => decide ((testGraph (Fin 3)).IsSimpleCycle (· ∈ negArcs) cyc) &&
        decide ((testGraph (Fin 3)).walkWeight cyc = -1))
      (fun _ => false) = true := by
  decide +kernel

/-- On `parallelArcs`, certifying Bellman–Ford extracts the negative cycle through the lighter
parallel arc. -/
example :
    ((testGraph (Fin 2)).findNegCycleOrPotential (List.finRange 2) parallelArcs).elim
      (fun cyc => decide ((testGraph (Fin 2)).IsSimpleCycle (· ∈ parallelArcs) cyc) &&
        decide ((testGraph (Fin 2)).walkWeight cyc = -1))
      (fun _ => false) = true := by
  decide +kernel

/-- On a negative self-loop, certifying Bellman–Ford extracts `[⟨0, 0, -1⟩]`. -/
example :
    (testGraph (Fin 1)).findNegCycleOrPotential (List.finRange 1) [⟨0, 0, -1⟩] =
      Sum.inl [⟨0, 0, -1⟩] := by
  decide +kernel

end CslibFrontierTests.ShortestPaths
