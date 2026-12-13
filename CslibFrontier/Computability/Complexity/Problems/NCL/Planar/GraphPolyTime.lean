/-
Copyright (c) 2026 Samuel Schlesinger, Xuyang Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Xuyang Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.NCL.Planar.Graph
public import CslibFrontier.Computability.Complexity.Problems.NCL.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time extraction of NCL incidence multigraphs

Scan the explicit vertex ports and enumerate at most their total count of edges. Binary edge
counts are capped by this unary list-length bound before constructing a range.

## Main results

* `AndOrGraph.computableInPolyTime_incidenceGraph` certifies incidence extraction in polynomial
  time under the binary graph encodings, on every raw input.
-/

public section

namespace Cslib.Complexity.NCL.AndOrGraph

open _root_.Turing.MultiTapeTM

@[local fun_prop]
private theorem computableInPolyTime_portVertex {α : Type} {input : α ↪ List Bool}
    {g : α → AndOrGraph} {e : α → ℕ} {d : α → Bool}
    (hg : ComputableInPolyTime g input encAndOrGraph)
    (he : ComputableInPolyTime e input encNat)
    (hd : ComputableInPolyTime d input encBool) :
    ComputableInPolyTime (fun a => (g a).portVertex (e a) (d a)) input encNat := by
  polytime [portVertex]

/-- Extract the numbered incidence multigraph in polynomial time in the binary graph encoding. -/
@[fun_prop]
theorem computableInPolyTime_incidenceGraph :
    ComputableInPolyTime incidenceGraph encAndOrGraph encGraph := by
  have hn : ComputableInPolyTime (fun g : AndOrGraph =>
      (g.vertices.flatMap Vertex.ports).length) encAndOrGraph encUnary := by polytime
  have hm : ComputableInPolyTime (fun g : AndOrGraph =>
      if g.edgeCount ≤ (g.vertices.flatMap Vertex.ports).length then
        min (g.vertices.flatMap Vertex.ports).length g.edgeCount else 0)
      encAndOrGraph encUnary := by polytime
  have hm' : ComputableInPolyTime (fun g : AndOrGraph =>
      if g.edgeCount ≤ (g.vertices.flatMap Vertex.ports).length then g.edgeCount else 0)
      encAndOrGraph encUnary :=
    hm.of_enc_eq fun g => congrArg encUnary (by split_ifs <;> omega)
  have hv : ComputableInPolyTime (fun g : AndOrGraph => List.range g.vertices.length)
      encAndOrGraph (encList encNat) := by
    simpa only [Function.comp_def, List.map_id'] using
      (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
        (by polytime : ComputableInPolyTime (fun g : AndOrGraph => List.range g.vertices.length)
          encAndOrGraph (encList encUnary))
  polytime [incidenceGraph]

end Cslib.Complexity.NCL.AndOrGraph
