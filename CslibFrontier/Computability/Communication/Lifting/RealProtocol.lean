/-
Copyright (c) 2026 Samuel Schlesinger, Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.StabbingPlanes.LowerBounds
import CslibFrontier.Foundations.Data.Nat.Power

/-!
# Relabelling real comparison protocols

A local input reduction (`RealProtocol.comap`) can be followed by decoding the output with
`RealProtocol.map`. The combined protocol uses the same number of comparisons as the original.

## Main results

* `RealProtocol.run_map` and `RealProtocol.depth_map` give the effect of decoding.
* `RealProtocol.run_mem_leafSet` and `RealProtocol.card_leafSet_le_two_pow_depth` bound the
  number of possible answers independently of the input sets.
-/

public section

namespace Cslib.Logic.PL.StabbingPlanes.RealProtocol

variable {X Y Z Z' : Type*}

/-- Postprocess the result of a real protocol by relabelling its leaves. -/
def map (f : Z → Z') : RealProtocol X Y Z → RealProtocol X Y Z'
  | .output z => .output (f z)
  | .query a b l r => .query a b (l.map f) (r.map f)

@[simp] theorem run_map (f : Z → Z') (p : RealProtocol X Y Z) (x : X) (y : Y) :
    (p.map f).run x y = f (p.run x y) := by
  induction p with
  | output => rfl
  | query a b l r ihl ihr =>
    simp only [map, run, ihl, ihr]
    split <;> rfl

@[simp] theorem depth_map (f : Z → Z') (p : RealProtocol X Y Z) :
    (p.map f).depth = p.depth := by
  induction p with
  | output => rfl
  | query _ _ _ _ ihl ihr => simp only [map, depth, ihl, ihr]

variable [DecidableEq Z]

/-- Distinct labels of the leaves, including any unreachable leaves. -/
def leafSet : RealProtocol X Y Z → Finset Z
  | .output z => {z}
  | .query _ _ l r => l.leafSet ∪ r.leafSet

/-- Every answer the players give occurs among the labels. -/
theorem run_mem_leafSet (p : RealProtocol X Y Z) (x : X) (y : Y) :
    p.run x y ∈ p.leafSet := by
  induction p with
  | output z => exact Finset.mem_singleton_self z
  | query a b l r ihl ihr =>
    dsimp only [run, leafSet]
    split
    · exact Finset.mem_union_left _ ihl
    · exact Finset.mem_union_right _ ihr

/-- A depth-`d` real protocol offers at most `2 ^ d` distinct answers. -/
theorem card_leafSet_le_two_pow_depth (p : RealProtocol X Y Z) :
    p.leafSet.card ≤ 2 ^ p.depth := by
  induction p with
  | output z => simp [leafSet, depth]
  | query a b l r ihl ihr =>
    rw [leafSet, depth, Nat.add_comm]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_two_pow_max_succ ihl ihr)

end Cslib.Logic.PL.StabbingPlanes.RealProtocol
