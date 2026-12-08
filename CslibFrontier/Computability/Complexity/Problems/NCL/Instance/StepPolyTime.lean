/-
Copyright (c) 2026 Xuyang Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuyang Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.NCL.Instance.Step
public import CslibFrontier.Computability.Complexity.Problems.NCL.Instance.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time local configuration checks

Compute inflow using binary lookup at port indices and binary summation of the inward weights.
The reversal test scans only the supplied bit lists.

## Main results

* `Cslib.Complexity.NCL.Vertex.computableInPolyTime_checkSat`: local Boolean legality testing.
* `Cslib.Complexity.NCL.AndOrGraph.computableInPolyTime_checkStep`: polynomial-time edge test
  for the finite configuration graph.
-/

public section

namespace Cslib.Complexity.NCL

open _root_.Turing.MultiTapeTM

/-- Inflow testing uses polynomial-time binary lookup, summation and comparison. -/
@[fun_prop]
theorem Vertex.computableInPolyTime_checkSat {α : Type} {input : α ↪ List Bool}
    {v : α → Vertex ℕ} {s : α → List Bool}
    (hv : ComputableInPolyTime v input (encVertex encNat))
    (hs : ComputableInPolyTime s input encBits) :
    ComputableInPolyTime (fun x => (v x).checkSat (s x)) input encBool := by
  have h : (fun x => (v x).checkSat (s x)) = fun x =>
      decide ((v x).minInflow ≤ ((v x).ports.map fun p =>
        if (s x).getD p.port.edge false == p.port.dir then p.weight else 0).sum) := by
    funext x
    simp [Vertex.checkSat, Vertex.Sat, Vertex.inflow, Port.In]
  rw [h]
  refine ComputableInPolyTime.binary_le' (by fun_prop)
    (ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput (by fun_prop) ?_))
  have := ComputableInPolyTime.listGetD_binary (encIn := encProd input (encWeightedPort encNat))
    (encA := encBool) false
    (l := fun p : α × WeightedPort ℕ => s p.1)
    (i := fun p : α × WeightedPort ℕ => p.2.port.edge) (by fun_prop) (by fun_prop)
  fun_prop

private theorem modify_not_eq_zip (s : List Bool) (i : ℕ) :
    s.modify i Bool.not =
      (s.zip (List.range s.length)).map (fun p => if p.2 = i then !p.1 else p.1) := by
  apply List.ext_getElem (by simp)
  intro j hj _
  simp [List.getElem_modify, eq_comm]

@[local fun_prop]
private theorem computableInPolyTime_modify_not {α : Type} {input : α ↪ List Bool}
    {s : α → List Bool} {i : α → ℕ}
    (hs : ComputableInPolyTime s input encBits) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun x => (s x).modify (i x) Bool.not) input encBits := by
  have : ComputableInPolyTime s input (encList encBool) := ComputableInPolyTime.bitsToList.comp hs
  refine ComputableInPolyTime.listToBits.comp (g := fun x => (s x).modify (i x) Bool.not) ?_
  simp only [modify_not_eq_zip]
  fun_prop

/-- Checking every local vertex condition is polynomial-time on raw configuration bits. -/
@[fun_prop]
theorem AndOrGraph.computableInPolyTime_checkLegal {α : Type} {input : α ↪ List Bool}
    {g : α → AndOrGraph} {s : α → List Bool}
    (hg : ComputableInPolyTime g input encAndOrGraph)
    (hs : ComputableInPolyTime s input encBits) :
    ComputableInPolyTime (fun x => (g x).checkLegal (s x)) input encBool := by
  polytime [AndOrGraph.checkLegal]

/-- The explicit single-move checker is polynomial-time in graph data and raw endpoint bits. -/
@[fun_prop]
theorem AndOrGraph.computableInPolyTime_checkStep {α : Type} {input : α ↪ List Bool}
    {g : α → AndOrGraph} {s t : α → List Bool}
    (hg : ComputableInPolyTime g input encAndOrGraph)
    (hs : ComputableInPolyTime s input encBits) (ht : ComputableInPolyTime t input encBits) :
    ComputableInPolyTime (fun x => (g x).checkStep (s x) (t x)) input encBool := by
  polytime [AndOrGraph.checkStep]

end Cslib.Complexity.NCL
