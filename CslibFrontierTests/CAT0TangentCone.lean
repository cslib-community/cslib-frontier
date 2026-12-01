/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Foundations.Geometry.CAT0.HadamardClass
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Tests for tangent cones of complete CAT(0) spaces: the convexity of the distance in the plane,
the first variation in the plane, and the tangent cone of a member of a Hadamard class. -/

public section

namespace CslibFrontierTests.CAT0TangentCone

open Cslib Cslib.CAT0 Filter Topology

-- Halfway to `y` and to `y'` from a common point, the distance is at most half of `|y y'|`.
example (o y y' : EuclideanSpace ℝ (Fin 2)) :
    dist (geod o y (1 / 2)) (geod o y' (1 / 2)) ≤ 1 / 2 * dist y y' :=
  dist_geod_geod_le o y y' (by norm_num) (by norm_num)

-- In the plane, the comparison cosines with a fixed point tend to the cosine of the angle.
example (o y z : EuclideanSpace ℝ (Fin 2)) (hy : y ≠ o) (hz : z ≠ o) :
    Tendsto (fun t => cosRay o y z t (dist o z)) (𝓝[>] 0) (𝓝 (cos₀ o y z)) :=
  tendsto_cosRay_dist hy hz

-- A point with barycenter `o` of three points: its tangent cone in the class has centered logs.
example (M : HadamardClass) {Y : Type} [MetricSpace Y] (hY : M.Mem Y) (o : Y) (v : Fin 3 → Y)
    (hb : IsBarycenter (fun _ => (1 : ℝ)) v o) :
    ∃ (C : Type) (_ : MetricSpace C) (K : EuclideanCone C) (log : Y → C), M.Mem C ∧
      K.Centered (log ∘ v) := by
  obtain ⟨C, _, K, log, hC, -, -, hcen⟩ := M.exists_tangentCone hY o
  exact ⟨C, inferInstance, K, log, hC, hcen v hb⟩

end CslibFrontierTests.CAT0TangentCone
