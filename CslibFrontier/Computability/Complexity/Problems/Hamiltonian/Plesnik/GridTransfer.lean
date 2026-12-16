/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.PowerTransfer
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridPlanarity
public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Polygonal
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Degree
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.SplitDrawing

/-!
# Grid embeddings and planar SH bounds for the Plesník reduction

The directed CNF reduction for [Plesnik1979] and its undirected vertex split have planar
orthogonal drawings with both dimensions linear in the clause count. The bounds are
for the same numbered graphs used by the Hamiltonian reduction. The quadratic number
of vertices yields the power-exponential lower bounds under SH.
-/

public section

namespace Cslib.Complexity.Plesnik

open Cslib.Logic.PL Turing.MultiTapeTM

/-- The directed Plesník reduction and its undirected split admit planar orthogonal
drawings in the stated linear-size grid rectangles. The split scales both sides by five. -/
theorem exists_reduce_grid (φ : CNF ℕ) (undirected : Bool) :
    let G := if undirected then (reduce φ).split else reduce φ
    let scale : ℕ := if undirected then 5 else 1
    ∃ d, G.IsPlanarOrthogonalDrawing d ∧
      Graph.drawingFits d (scale * (288 * max φ.length 2 + 106))
        (scale * (60 * max φ.length 2 + 40 * max (3 * φ.length) 1 + 39)) := by
  obtain ⟨n, F, eq, clauses, varsBound⟩ := reduce_eq_directedGraph φ
  have planar := (Layout.gridDrawing_planar F).translate (6, 2)
  have fits := Graph.drawingFits_mono (Layout.gridDrawing_fits F)
    (show 288 * F.length + 106 ≤ 288 * max φ.length 2 + 106 by omega)
    (show 60 * F.length + 40 * n + 39 ≤
      60 * max φ.length 2 + 40 * max (3 * φ.length) 1 + 39 by omega)
  cases undirected
  · simpa only [Bool.false_eq_true, ite_false, Nat.one_mul, eq] using
      (show ∃ d, (Layout.directedGraph F).IsPlanarOrthogonalDrawing d ∧
        Graph.drawingFits d (288 * max φ.length 2 + 106)
          (60 * max φ.length 2 + 40 * max (3 * φ.length) 1 + 39) from ⟨_, planar, fits⟩)
  · dsimp only [ite_true]
    rw [eq]
    exact planar.exists_split fits fun v hv =>
      (Degree.directedGraph_degree_pair F v hv).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)

/-- Under SH, planar directed and undirected Hamiltonian cycle on the standard graph
encoding admit no power-exponential solver at a fixed vertex exponent below one half. -/
theorem not_decidableInPowerExpTime_planar
    (hSH : SH) (undirected : Bool) {p : ℝ} (hp : 0 < p) (hp₂ : p < 1 / 2) :
    ¬DecidableInPowerExpTime
      {G | G ∈ (if undirected then HamCycle else DirHamCycle) ∧
        ∃ d : Graph.PolygonalDrawing G, d.IsEmbedding}
      encGraph (fun G => G.vertices.length) p := by
  refine not_decidableInPowerExpTime_of_contains_outputs hSH
    (fun G => ∃ d : Graph.PolygonalDrawing G, d.IsEmbedding) undirected hp hp₂ fun φ => ?_
  obtain ⟨_, planar, _⟩ := exists_reduce_grid φ undirected
  exact ⟨planar.polygonalDrawing, planar.isEmbedding_polygonalDrawing⟩

end Cslib.Complexity.Plesnik
