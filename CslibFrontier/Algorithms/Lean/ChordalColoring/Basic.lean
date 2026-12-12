/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.GreedyColoring
public import CslibFrontier.Algorithms.Lean.LexBFS.Chordal

/-!
# Optimal coloring of chordal graphs

`chordalColoring adj vs` greedily colors vertices in LexBFS visiting order. For distinct inputs
inducing a chordal graph, the reversed order is a perfect elimination order, so the coloring
is optimal. The ambient graph may be infinite; Boolean adjacency need agree with it only on
input pairs. Colors start at zero, and empty inputs are allowed.

For finite chordal graphs, we prove `χ = ω`
([Penev2022, Lemma 13.3.9, p. 218]). No running-time bound is proved.

## Main definitions

* `Cslib.Algorithms.Lean.ChordalColoring.chordalColoring`: greedy coloring in LexBFS order.
* `Cslib.Algorithms.Lean.ChordalColoring.coloring`: the proper coloring on the input vertices.

## Main results

* `Cslib.Algorithms.Lean.ChordalColoring.lt_of_coloring`: optimality on a chordal induced subgraph.
* `SimpleGraph.IsChordal.chromaticNumber_eq_cliqueNum`: finite chordal graphs satisfy `χ = ω`.
-/

public section

namespace Cslib.Algorithms.Lean.ChordalColoring

open LexBFS

variable {V : Type*} [DecidableEq V]

/-- Greedy coloring in LexBFS visiting order, with color zero outside `vs`. -/
@[expose] def chordalColoring (adj : V → V → Bool) (vs : List V) : V → ℕ :=
  GreedyColoring.greedy adj (lexBFS adj vs).reverse

variable {G : SimpleGraph V} {adj : V → V → Bool}

/-- A proper coloring of the listed vertices, without a chordality assumption. -/
@[expose] def coloring (vs : List V)
    (hadj : ∀ u ∈ vs, ∀ v ∈ vs, adj u v = true ↔ G.Adj u v) (hvs : vs.Nodup) :
    (G.induce {v | v ∈ vs}).Coloring ℕ :=
  (GreedyColoring.coloring (lexBFS adj vs).reverse
    (fun u hu v hv => hadj u (mem_lexBFS.mp (List.mem_reverse.mp hu))
      v (mem_lexBFS.mp (List.mem_reverse.mp hv)))
    (List.nodup_reverse.mpr (nodup_lexBFS hvs))).comap
      { toFun := fun v => ⟨v, by
          simpa only [Set.mem_ofPred_eq, List.mem_reverse, mem_lexBFS] using v.property⟩
        map_rel' := fun h => h }

/-- On a chordal induced subgraph, every assigned color is below the number of colors
in any proper coloring. -/
theorem lt_of_coloring {vs : List V}
    (hadj : ∀ u ∈ vs, ∀ v ∈ vs, adj u v = true ↔ G.Adj u v) (hvs : vs.Nodup)
    (hG : (G.induce {v | v ∈ vs}).IsChordal) {k : ℕ}
    (c : (G.induce {v | v ∈ vs}).Coloring (Fin k)) {v : V} (hv : v ∈ vs) :
    chordalColoring adj vs v < k := by
  let c' : (G.induce {v | v ∈ (lexBFS adj vs).reverse}).Coloring (Fin k) :=
    c.comap { toFun := fun v => ⟨v, by
          simpa only [Set.mem_ofPred_eq, List.mem_reverse, mem_lexBFS] using v.property⟩
              map_rel' := fun h => h }
  exact GreedyColoring.lt_of_coloring
    (fun u hu v hv => hadj u (mem_lexBFS.mp (List.mem_reverse.mp hu))
      v (mem_lexBFS.mp (List.mem_reverse.mp hv)))
    (isPerfectEliminationOrder_reverse_lexBFS hadj hvs hG) c'
    (by simpa only [List.mem_reverse, mem_lexBFS] using hv)

end Cslib.Algorithms.Lean.ChordalColoring

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Finite chordal graphs satisfy `χ = ω` ([Penev2022, Lemma 13.3.9, p. 218]). -/
theorem IsChordal.chromaticNumber_eq_cliqueNum [Finite V] (hG : G.IsChordal) :
    G.chromaticNumber = G.cliqueNum := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨order, horder, hmem⟩ :=
    Cslib.Algorithms.Lean.LexBFS.isChordal_iff_exists_isPerfectEliminationOrder.mp hG
  let adj : V → V → Bool := fun u v => decide (G.Adj u v)
  have hadj : ∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v :=
    fun _ _ _ _ => decide_eq_true_iff
  let c : G.Coloring (Fin G.cliqueNum) :=
    Coloring.mk (fun v => ⟨Cslib.Algorithms.Lean.GreedyColoring.greedy adj order v,
      Cslib.Algorithms.Lean.GreedyColoring.lt_cliqueNum hadj horder (hmem v)⟩)
      (fun {u v} huv heq =>
        (Cslib.Algorithms.Lean.GreedyColoring.coloring order hadj horder.nodup).valid
          (v := ⟨u, hmem u⟩) (w := ⟨v, hmem v⟩) huv (congrArg Fin.val heq))
  exact le_antisymm (chromaticNumber_le_iff_colorable.mpr ⟨c⟩) cliqueNum_le_chromaticNumber

end SimpleGraph
