/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.DescribedContraction
import CslibFrontier.Tactic.RealizePPT

/-!
# Rows-first bipartiteness in polynomial time

Rows-first bipartiteness of a described network at a number of rows
(`DescribedNetwork.IsRowsFirstBipartite`) is decidable in polynomial time, from the number of rows
in binary and the network as encoded by `DescribedNetwork.encDescribed`. The test checks that every
port names an edge and counts, for each edge, its ports among the first `r` vertices and among the
others. It is the rows-first part of the guards of the contraction machines, for explicit networks
and for entry procedures.

## Main results

* `Cslib.Circuits.Frontier.DescribedNetwork.rowsFirst_polyTime`: rows-first bipartiteness is
  decidable in polynomial time.
-/

public section

namespace Cslib.Circuits.Frontier.DescribedNetwork

open Turing.MultiTapeTM

variable {T : Type} {encT : T ↪ List Bool}

/-- Rows-first bipartiteness as a conjunction of list tests. -/
private def rowsTest (r : ℕ) (d : DescribedNetwork T) : Bool :=
  d.vertices.all (fun v => v.1.all fun i => decide (i < d.numEdges)) &&
    (List.range d.numEdges).all (fun i =>
      decide (((d.vertices.take r).flatMap Prod.fst).count i = 1) &&
        decide (((d.vertices.drop r).flatMap Prod.fst).count i = 1))

private theorem decide_eq_rowsTest (r : ℕ) (d : DescribedNetwork T) :
    decide (d.IsRowsFirstBipartite r) = rowsTest r d := by
  refine Bool.eq_iff_iff.mpr ?_
  simp only [rowsTest, IsRowsFirstBipartite, decide_eq_true_eq, Bool.and_eq_true,
    List.all_eq_true, List.mem_range, List.count_flatMap, Function.comp_def]

/-- **Rows-first bipartiteness is decidable in polynomial time**, from the number of rows and the
network. -/
theorem rowsFirst_polyTime :
    ComputableInPolyTime
      (fun ((r, d) : ℕ × DescribedNetwork T) => decide (d.IsRowsFirstBipartite r))
      (encProd encNat (encDescribed encT)) encBool := by
  have := numEdges_polyTime (encT := encT)
  have := vertices_polyTime (encT := encT)
  have htest : ComputableInPolyTime
      (fun p : ℕ × DescribedNetwork T =>
        p.2.vertices.all (fun v => v.1.all fun i => decide (i < p.2.numEdges)) &&
          (List.range p.2.numEdges).all (fun i =>
            decide (((p.2.vertices.take (min p.2.vertices.length p.1)).flatMap Prod.fst).count i =
              1) &&
              decide (((p.2.vertices.drop (min p.2.vertices.length p.1)).flatMap Prod.fst).count i =
                1)))
      (encProd encNat (encDescribed encT)) encBool := by
    realize_ppt
  refine htest.of_enc_eq fun ⟨r, d⟩ => ?_
  dsimp only
  rw [decide_eq_rowsTest, rowsTest]
  simp only [Nat.min_comm d.vertices.length r, ← List.take_eq_take_min, ← List.drop_eq_drop_min]

end Cslib.Circuits.Frontier.DescribedNetwork
