/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.GateLayout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Two-copy gate and monitor tier

The two copies emit their gate and monitor edges over the same predecessor rows.
A flip at a vertex in one copy's private block has no gain from the other copy's edges.
-/

public section

namespace Cslib.Complexity.MaxCut

/-- The input width and forward predecessor rows of the fixed-port circuit. -/
structure CircuitCore where
  /-- Number of candidate input bits, not counting the two pinned ports. -/
  inputWidth : ℕ
  /-- Forward-order predecessor rows for the main circuit. -/
  rows : List (ℕ × ℕ)

/-- The gate and monitor edges of both copies at their shared weight scale. -/
def CircuitCore.gateEdges (c : CircuitCore) : List WeightedEdge :=
  cutGateMonitorEdges false (c.inputWidth + 2) c.rows ++
    cutGateMonitorEdges true (c.inputWidth + 2) c.rows

/-- At a valid slot, the gate-tier gain comes entirely from its own copy. -/
theorem CircuitCore.gateGain_own_copy (c : CircuitCore) (side : ℕ → Bool)
    (copy : Bool) (i slot : ℕ) (hs : slot < 64) :
    let v := gateSlot copy i slot
    vertexGain c.gateEdges side v =
      vertexGain (cutGateMonitorEdges copy (c.inputWidth + 2) c.rows) side v := by
  dsimp only
  rw [gateEdges, vertexGain_append]
  cases copy
  · rw [vertexGain_eq_zero_of_not_mem_endpoints
      (slot_not_mem_cutGateMonitorEdges_other false true _ _ i slot hs (by decide)) side,
      add_zero]
  · rw [vertexGain_eq_zero_of_not_mem_endpoints
      (slot_not_mem_cutGateMonitorEdges_other true false _ _ i slot hs (by decide)) side,
      zero_add]

/-- The two-copy gate tier gives each detector exactly its own block gain. -/
theorem CircuitCore.gateGain_at_detector (c : CircuitCore) (side : ℕ → Bool)
    (g : GateLayout) (hg : g ∈ gateLayouts g.copy (c.inputWidth + 2) c.rows) {i slot : ℕ}
    (hi : (slot = 2 ∧ i = 2 * g.level + 3) ∨
      ((slot = 1 ∨ slot = 2) ∧ i = 2 * g.level + 2)) :
    let v := gateSlot g.copy i slot
    vertexGain c.gateEdges side v = vertexGain (g.armEdges ++ g.chainEdges) side v := by
  dsimp only
  have hs : slot < 64 := by omega
  rw [c.gateGain_own_copy side g.copy i slot hs,
    cutGateMonitorEdges_gain_at_detector g g.copy _ _ side hg hi, ite_eq_left rfl]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Emit both gate and monitor copies from the binary input width and explicit rows. -/
theorem CircuitCore.gateEdges_polyTime {α : Type} {enc : α ↪ List Bool} {c : α → CircuitCore}
    (hn : ComputableInPolyTime (fun x => (c x).inputWidth) enc encNat)
    (hr : ComputableInPolyTime (fun x => (c x).rows) enc (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun x => (c x).gateEdges) enc (encList encWeightedEdge) := by
  have hfirst := binary_add' hn (const 2)
  exact (listAppend encWeightedEdge).comp
    ((cutGateMonitorEdges_polyTime false hfirst hr).prod
      (cutGateMonitorEdges_polyTime true hfirst hr))

end Cslib.Complexity.MaxCut
