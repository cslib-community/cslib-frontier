/-
Copyright (c) 2026 Xuyang Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuyang Peng
-/

import CslibFrontier.Computability.Complexity.Problems.NCL.PSPACE.EdgeToEdge
import CslibFrontier.Computability.Complexity.Problems.NCL.Hardness
import CslibFrontier.Computability.Complexity.Problems.NCL.Planar.Hardness
import CslibFrontier.Computability.Complexity.Problems.NCL.Planar.PlaneWord.Hardness
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import CslibFrontier.Computability.Complexity.Problems.NCL.Diagram.Word.PlanarDrawing
import CslibFrontier.Computability.Complexity.Problems.NCL.Planar.Embedding.PolyTime.OfFinite
import CslibFrontier.Computability.Complexity.Problems.NCL.Instance.Incidence
import CslibFrontier.Computability.Complexity.Problems.NCL.Planar.Embedding.PolyTime.Serialization
import CslibFrontier.Computability.Complexity.Problems.NCL.Planar.Embedding.PolyTime.Routing
import CslibFrontier.Computability.Complexity.Problems.NCL.Planar.Embedding.PolyTime.Emit

/-! # NCL PSPACE-completeness, planar hardness, compiler, and emission tests -/

namespace CslibFrontierTests.NCL

open Cslib.Complexity Cslib.Complexity.NCL Turing.MultiTapeTM

example {E : Type} (encE : E ↪ List Bool) (p : Port E) :
    encPort encE p = encProd encE encBool (p.edge, p.dir) := rfl

example {E : Type} (encE : E ↪ List Bool) (p : WeightedPort E) :
    encWeightedPort encE p = encProd (encPort encE) encNat (p.port, p.weight) := rfl

example {E : Type} (encE : E ↪ List Bool) (v : Vertex E) :
    encVertex encE v = encProd (encList (encProd (encPort encE) encNat)) encNat
      (v.ports.map (fun p => (p.port, p.weight)), v.minInflow) := by
  change delimit (v.ports.flatMap _) ++ encNat v.minInflow =
    delimit ((v.ports.map _).flatMap _) ++ encNat v.minInflow
  simp only [List.flatMap_map, Function.comp_def, encWeightedPort_apply]

private def graphData : AndOrGraph :=
  ⟨[.or ⟨0, true⟩ ⟨1, true⟩ ⟨2, true⟩,
    .or ⟨0, false⟩ ⟨1, false⟩ ⟨2, false⟩], 3⟩

private theorem valid : graphData.Valid :=
  (AndOrGraph.checkValid_eq_true_iff _).1 (by decide +kernel)

example : graphData.checkStep [true, false, false] [true, true, false] = true := by decide +kernel

example : graphData.checkStep [true, false, false] [true, false, false] = false := by decide +kernel

example : graphData.checkStep [true, false, false] [false, true, false] = false := by decide +kernel

-- Declaring an extra edge introduces an index with no endpoints.
example : AndOrGraph.checkValid {graphData with edgeCount := 4} = false := by decide +kernel

private theorem one_move : graphData.graph.Step
    (graphData.config [true, false, false]) (graphData.config [true, true, false]) :=
  ((AndOrGraph.checkStep_eq_true_iff _ valid.1 _ _).1 (by decide +kernel)).2.2

example : ⟨graphData, [true, false, false], 1⟩ ∈ AndOrNCLEdge :=
  ⟨by decide, valid, rfl, one_move.legal_left,
    graphData.config [true, true, false], .single one_move, by decide +kernel⟩

-- The directional question also includes a start that already meets the target direction.
example : ⟨graphData, ⟨0, true⟩, ⟨0, true⟩⟩ ∈ AndOrNCLEdgeToEdge :=
  ⟨by decide, by decide, valid, graphData.config [true, false, false],
    graphData.config [true, false, false], one_move.legal_left, rfl, rfl, .refl⟩

-- Use a checked move to establish search correctness without evaluating the search procedure.
example : Cslib.Reachability.reach graphData.checkStep 3 3
    [true, false, false] [true, true, false] = true :=
  (AndOrGraph.reach_eq_true_iff _ valid.1 _ _ rfl rfl).2 (.single one_move)

-- Reflexive reachability still requires a legal initial configuration in the language.
example : ⟨graphData, [false, false, false], [false, false, false]⟩ ∉ AndOrNCL := by
  rintro ⟨_, _, _, hl, _⟩
  have hh := (AndOrGraph.checkLegal_eq_true_iff _ valid.1 _).2 hl
  change false = true at hh
  cases hh

-- Configuration lengths and edge bounds are part of the languages.
example : ⟨⟨[], 0⟩, [false], []⟩ ∉ AndOrNCL := by
  rintro ⟨_, h, _⟩
  cases h

example : ⟨⟨[], 0⟩, [], 0⟩ ∉ AndOrNCLEdge := by
  rintro ⟨h, _⟩
  exact Nat.not_lt_zero _ h

example : ⟨⟨[], 0⟩, ⟨0, false⟩, ⟨0, false⟩⟩ ∉ AndOrNCLEdgeToEdge := by
  rintro ⟨h, _⟩
  exact Nat.not_lt_zero _ h

private def loopGraph : AndOrGraph :=
  ⟨[.and ⟨0, false⟩ ⟨0, true⟩ ⟨2, true⟩, .or ⟨1, false⟩ ⟨1, true⟩ ⟨2, false⟩], 3⟩

private theorem loopValid : loopGraph.Valid :=
  (AndOrGraph.checkValid_eq_true_iff _).1 (by decide +kernel)

-- The red loop supplies one unit of inflow at the AND vertex in either orientation.
example : loopGraph.checkStep [false, false, true] [false, false, false] = false := by
  decide +kernel

private theorem loopMove : loopGraph.graph.Step
    (loopGraph.config [false, false, true]) (loopGraph.config [true, false, true]) :=
  ((AndOrGraph.checkStep_eq_true_iff _ loopValid.1 _ _).1 (by decide +kernel)).2.2

example : ⟨loopGraph, [false, false, true], [true, false, true]⟩ ∈ AndOrNCL :=
  ⟨loopValid, rfl, rfl, loopMove.legal_left, .single loopMove⟩

example : ⟨loopGraph, [false, false, true], 0⟩ ∈ AndOrNCLEdge :=
  ⟨by decide, loopValid, rfl, loopMove.legal_left, loopGraph.config [true, false, true],
    .single loopMove, by decide +kernel⟩

example : ⟨loopGraph, ⟨0, false⟩, ⟨0, true⟩⟩ ∈ AndOrNCLEdgeToEdge :=
  ⟨by decide, by decide, loopValid, loopGraph.config [false, false, true],
    loopGraph.config [true, false, true], loopMove.legal_left, rfl, rfl, .single loopMove⟩

end CslibFrontierTests.NCL

namespace CslibFrontierTests.NCLHardness

open Cslib.Complexity Cslib.Complexity.NCL QBF Turing.MultiTapeTM

example (x : PrenexCNF) :
    encPrenexCNF x = encProd (encList (encProd encNat encNat)) encCNF
      (x.rounds, x.matrix) := rfl

example (x : PrenexCNF) : (Reduction.graphData x).checkValid = true :=
  (AndOrGraph.checkValid_eq_true_iff _).2 (Reduction.graphData_valid x)

example : Reduction.toConfig ⟨[], []⟩ ∈ AndOrNCL := by
  rw [Reduction.mem_toConfig_iff, mem_TQBFCNF, mem_TQBF]
  exact ⟨rfl, rfl⟩

example : Reduction.toEdge ⟨[], [[]]⟩ ∉ AndOrNCLEdge := by
  rw [Reduction.mem_toEdge_iff, mem_TQBFCNF, mem_TQBF]
  decide +kernel

example : Reduction.toEdgeToEdge ⟨[], []⟩ ∈ AndOrNCLEdgeToEdge := by
  rw [Reduction.mem_toEdgeToEdge_iff, mem_TQBFCNF, mem_TQBF]
  exact ⟨rfl, rfl⟩

end CslibFrontierTests.NCLHardness

namespace CslibFrontierTests.NCLPlanar

open Cslib.Complexity.NCL

-- Semantic correctness and the drawing refer to the same serialized reduction output.
example (x : Cslib.Complexity.PrenexCNF) :
    (PlaneWordAndOrNCL.reduce x ∈ PlaneWordAndOrNCL ↔ x ∈ Cslib.Complexity.TQBFCNF) ∧
    ∃ D : GridDrawing.Closed (Word.compile (PlaneWordAndOrNCL.reduce x).word).graph,
      Cslib.Complexity.Graph.IsPlanarOrthogonalDrawing D.incidenceGraph D.orthogonalDrawing := by
  have h := (PlaneWordAndOrNCL.reduce_spec x).1
  exact ⟨PlaneWordAndOrNCL.reduce_mem_iff x, Word.planarOrthogonalDrawing_compile h.1 h.2.1⟩

-- The general graph problems admit the self-loop example from the general NCL tests.
private def loopGraph : AndOrGraph :=
  ⟨[.and ⟨0, false⟩ ⟨0, true⟩ ⟨2, true⟩, .or ⟨1, false⟩ ⟨1, true⟩ ⟨2, false⟩], 3⟩

private theorem loopValid : loopGraph.Valid :=
  (AndOrGraph.checkValid_eq_true_iff _).mp (by decide +kernel)

private theorem loopPlanar : loopGraph.IsPlanar := by
  have h := (Cslib.Complexity.Graph.RotationCertificate.verifyGenusZero_eq_true_iff
    loopGraph.incidenceGraph ⟨[1, 5, 3, 4, 2, 0]⟩).mp (by decide +kernel)
  exact (Cslib.Complexity.Graph.RotationSystem.exists_numericalGenusZero_iff_exists_polygonalDrawing
    (AndOrGraph.incidenceGraph_endpoints loopGraph)).mp ⟨_, h.2⟩

example : ⟨loopGraph, [false, false, true], [true, false, true]⟩ ∈ PlanarAndOrNCL := by
  have hmove := ((AndOrGraph.checkStep_eq_true_iff _ loopValid.1 _ _).mp
    (show loopGraph.checkStep [false, false, true] [true, false, true] = true by
      decide +kernel)).2.2
  exact ⟨⟨loopValid, rfl, rfl, hmove.legal_left, .single hmove⟩, loopPlanar⟩

end CslibFrontierTests.NCLPlanar

namespace CslibFrontierTests.NCLPlanarCompiler

open Cslib.Complexity.NCL Planar.Embedding.PolyTime

private def emptyGraph : AndOrGraph := ⟨[], 0⟩

private theorem empty_valid : emptyGraph.Valid :=
  (AndOrGraph.checkValid_eq_true_iff _).1 (by decide +kernel)

private def emptyInput : Input := ⟨⟨emptyGraph, [], []⟩, empty_valid,
  (by intro i; exact i.elim0), rfl, rfl⟩

example : (compile emptyInput).word = [] := by
  rw [compile_word]
  rfl

example : compile emptyInput ∈ PlaneWordAndOrNCL := by
  rw [mem_compile_iff]
  refine ⟨empty_valid, rfl, rfl, ?_, .refl⟩
  intro i
  exact i.elim0

private def loopGraph : AndOrGraph :=
  ⟨[.or ⟨0, false⟩ ⟨0, true⟩ ⟨1, false⟩,
    .or ⟨1, true⟩ ⟨2, false⟩ ⟨2, true⟩], 3⟩

example : loopGraph.Valid := (AndOrGraph.checkValid_eq_true_iff _).1 (by decide +kernel)

-- Valid native graph data may contain self-loops; the compiler's input excludes them explicitly.
example : ¬∃ x : Input, x.val.graph = loopGraph := by
  rintro ⟨x, hx⟩
  have hl := Input.loopFree x
  rw [hx] at hl
  let i : Fin loopGraph.vertices.length := ⟨0, by decide +kernel⟩
  have hn : ¬((loopGraph.graph i).ports.map (·.port.edge)).Nodup := by decide +kernel
  exact hn (hl i)

end CslibFrontierTests.NCLPlanarCompiler

namespace CslibFrontierTests.NCLPlanarEmission

open Cslib.Complexity.NCL Cslib.Complexity.NCL.Planar.Embedding PolyTime Diagram

private def a : Wire := ⟨⟨0, false⟩, .red, false⟩
private def b : Wire := ⟨⟨1, true⟩, .blue, true⟩
private def c : Wire := ⟨⟨2, false⟩, .red, true⟩

example : (RoutingData.mk [c, a, b] [a, b, c] 2).program =
    [(3, .cross .blue .red true true), (2, .cross .red .red false true)] := by
  decide +kernel

example : extendedBits (gen (.source [.red, .blue, .red] 2))
    (Sum.elim Fin.elim0 (fun i : Fin 3 => ![false, true, false] i)) =
      [false, true, false] := rfl

private def vertex : Vertex ℕ :=
  ⟨[⟨⟨8, false⟩, 1⟩, ⟨⟨3, true⟩, 2⟩, ⟨⟨5, false⟩, 1⟩], 2⟩

-- An explicit source vertex emits its original port order, colors, and stub directions.
example : Emit.program ⟨⟨[vertex], 9⟩, [], []⟩ [] =
    [(0, .source .red .blue .red false true false)] := by
  decide +kernel

-- The routing and cap loops use the input bit list rather than the binary edge-count field.
example : Emit.program ⟨⟨[], 1000000⟩, [], []⟩ [] = [] := rfl

-- Cross-module definitional unfolding checks for exposed planarization helpers.
example (g : AndOrGraph) (h : g.Valid) (hl : g.graph.LoopFree) (e : Fin g.edgeCount)
    (v : (Planar.planarizeDiagram g h).Vtx Prim.interp) :
    Planar.planarizeDiagramEdge g h e =
      planeEdge (List.ofFn g.graph) (Planar.ofFn_wellFormed g.graph h.2.2) e ∧
    Planar.planarizeEdge g h e =
      compileEdgeEquiv Prim.interp (Planar.planarizeDiagram g h)
        (Planar.planarizeDiagramEdge g h e) ∧
    Planar.planarizeSimulation g h hl =
      (Planar.planarizeDiagramSimulation g h hl).trans
        (compileSimulation Prim.interp (Planar.planarizeDiagram g h)) ∧
    Planar.planarizeVertexOrigin g h v =
      VertexOrigin.mapVertices (Planar.vertexEquiv g.graph)
        (planeVertexOrigin (List.ofFn g.graph) (Planar.ofFn_wellFormed g.graph h.2.2) v) :=
  ⟨rfl, rfl, rfl, rfl⟩

end CslibFrontierTests.NCLPlanarEmission
