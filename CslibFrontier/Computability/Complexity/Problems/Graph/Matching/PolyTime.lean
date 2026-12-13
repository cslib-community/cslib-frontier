/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Algorithm
import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.PolyTime.CSP.Vars
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Native bit complexity of unweighted matching

The certificates use the complete framed `encGraph` input and `encMatching` output. Retained
vertex/name bits, explicit one-hot table rows, scope positions, every intermediate solver
state and the output edge list enter ordinary native multitape polynomial composition.
No graph validity, degree bound, finite relation language or runtime provider is an input.

For framed input length `L`, there are at most `L` distinct vertices and normalized edges.
Writing these counts as `n` and `m`, each choice table has at most `m + 1` rows of width
`m + 1`, and each pin has one unary row. Thus choice-row storage is bounded by
`n * (m + 1) ^ 2` Boolean entries, before the explicitly charged framing and binary scope
names. Tagging a retained vertex name by `2 * v + 1` adds at most one binary digit;
original edge names are tagged list positions. Solver storage growth is charged by the
all-raw explicit-table optimizer certificate used in the composition.
-/

public section

namespace Cslib.Complexity.Graph

open Cslib.Logic.PL Turing.MultiTapeTM
open scoped Cslib.Complexity.CSP

attribute [local fun_prop] computableInPolyTime_edgeList
attribute [local fun_prop] CSP.EdgeAugmenting.poly_records CSP.EdgeAugmenting.poly_readWith
attribute [local fun_prop] CSP.computableInPolyTime_tableExactlyOne
attribute [local fun_prop] CSP.EdgeSolver.computableInPolyTime_optimize

/-- The nonempty choice scope is built in polynomial time, retaining binary names. -/
theorem computableInPolyTime_matchingScope :
    ComputableInPolyTime (fun p : Graph × ℕ => p.1.matchingScope p.2)
      (encProd encGraph encNat) (encList encNat) := by
  unfold matchingScope incident
  fun_prop

attribute [local fun_prop] computableInPolyTime_matchingScope

/-- The complete generated explicit-table instance is native polynomial-time on every graph. -/
theorem computableInPolyTime_matchingInstance :
    ComputableInPolyTime matchingInstance encGraph (encCSP CSP.encTable encNat) := by
  have hvertices : ComputableInPolyTime (fun G : Graph => G.distinctVertices)
      encGraph (encList encNat) := by
    have := computableInPolyTime_selectDistinct encNat
    polytime [Graph.distinctVertices]
  polytime [matchingInstance]

attribute [local fun_prop] computableInPolyTime_matchingInstance

/-- Reading mutual selection scans only actual occurrence records and their bit buffer. -/
theorem computableInPolyTime_selectedBit :
    ComputableInPolyTime (fun p : (CSP CSP.Table ℕ × List Bool) × ℕ =>
      selectedBit p.1.1 p.1.2 p.2)
      (encProd CSP.EdgeAugmenting.encBuffer encNat) encBool := by
  polytime [selectedBit]

attribute [local fun_prop] computableInPolyTime_selectedBit

/-- The selected original position list is native polynomial-time. -/
theorem computableInPolyTime_matchingPositions :
    ComputableInPolyTime (fun p : Graph × List Bool => p.1.matchingPositions p.2)
      encMatchingBuffer (encList encNat) := by
  have hr : ComputableInPolyTime (fun p : Graph × List Bool => List.range p.1.edgeList.length)
      encMatchingBuffer (encList encUnary) := by polytime
  have hb := hr.reencodeList ComputableInPolyTime.unary_to_binary
  unfold matchingPositions
  apply ComputableInPolyTime.filterWithInput hb
  exact computableInPolyTime_selectedBit.comp
    (g := fun p : (Graph × List Bool) × ℕ => ((p.1.1.matchingInstance, p.1.2), 2 * p.2))
    (by polytime)

attribute [local fun_prop] computableInPolyTime_matchingPositions

/-- Converting positions to actual original endpoint pairs is native polynomial-time. -/
theorem computableInPolyTime_edgesAtPositions :
    ComputableInPolyTime (fun p : Graph × List ℕ => p.1.edgesAtPositions p.2)
      (encProd encGraph (encList encNat)) encMatching := by
  unfold edgesAtPositions encMatching
  apply ComputableInPolyTime.mapWithInput (by polytime)
  exact ComputableInPolyTime.listGetD_binary (encL := encMatching) (0, 0)
    (by polytime) (by polytime)

attribute [local fun_prop] computableInPolyTime_edgesAtPositions

/-- The graph-only maximum matching endpoint has an ordinary native polynomial certificate. -/
theorem computableInPolyTime_maximumMatching :
    ComputableInPolyTime maximumMatching encGraph encMatching := by
  polytime [maximumMatching, maximumMatchingPositions]

attribute [local fun_prop] computableInPolyTime_maximumMatching

/-- Checking full vertex coverage scans the actual lists of vertices and selected edges. -/
theorem computableInPolyTime_coversVertices :
    ComputableInPolyTime (fun p : Graph × List (ℕ × ℕ) => p.1.coversVertices p.2)
      (encProd encGraph encMatching) encBool := by
  polytime [coversVertices, incident, encMatching]

attribute [local fun_prop] computableInPolyTime_coversVertices

/-- Constructive perfect-matching search is native polynomial-time on complete raw graphs. -/
theorem computableInPolyTime_perfectMatching :
    ComputableInPolyTime perfectMatching encGraph (encSilentOption encMatching) := by
  polytime [perfectMatching]

/-- Full perfect-matching decision is native polynomial-time on complete raw graphs. -/
theorem computableInPolyTime_decidePerfectMatching :
    ComputableInPolyTime decidePerfectMatching encGraph encBool :=
  computableInPolyTime_perfectMatching.optionIsSome

end Cslib.Complexity.Graph
