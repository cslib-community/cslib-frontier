/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Graph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Undirected st-connectivity

The *st-connectivity* function of two vertices `s` and `t` of `Fin N` reads its input as an
undirected simple graph on `Fin N`, with one bit for each unordered pair of distinct vertices
(`Cslib.BitString.Graph.graph`), and says whether `t` is reachable from `s`
[Karchmer and Wigderson][KarchmerWigderson1990]. The `N` vertices include `s` and `t`. Adding
edges keeps `t` reachable, so the function is monotone. When `s = t` it is constantly `true`.

`Cslib.Complexity.USTCON` asks the same question as a set of instances, each carrying its graph as
an adjacency matrix together with `s` and `t`. Here `N`, `s` and `t` are fixed and the input is one
bit per unordered pair of vertices, the form in which circuit lower bounds are stated.

## Main definitions

* `Cslib.BitString.Graph.stConnectivity`: the undirected st-connectivity function.

## Main results

* `Cslib.BitString.Graph.monotone_stConnectivity`: it is monotone.

## References

* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
-/

public section

namespace Cslib.BitString.Graph

variable {N : ℕ}

/-- The undirected st-connectivity function: whether `t` is reachable from `s` in the graph on
`Fin N` encoded by the input, one bit for each unordered pair of distinct vertices (`graph`). -/
noncomputable def stConnectivity (s t : Fin N) : BooleanFunction (edgeCount N) :=
  fun x => @decide ((graph x).Reachable s t) (Classical.propDecidable _)

/-- `stConnectivity s t` is `true` exactly on the graphs in which `t` is reachable from `s`. -/
@[simp] theorem stConnectivity_eq_true {s t : Fin N} {x : BitString (edgeCount N)} :
    stConnectivity s t x = true ↔ (graph x).Reachable s t := by
  simp [stConnectivity]

/-- Adding edges keeps `t` reachable from `s`, so st-connectivity is monotone. -/
theorem monotone_stConnectivity (s t : Fin N) : Monotone (stConnectivity s t) := fun x y h => by
  refine Bool.le_iff_imp.2 fun hx => ?_
  rw [stConnectivity_eq_true] at hx ⊢
  exact hx.mono (graph_mono fun i => Bool.le_iff_imp.1 (h i))

end Cslib.BitString.Graph
