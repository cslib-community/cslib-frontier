/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Foundations.Geometry.CAT0.Convexity

/-! Tests for convexity in complete CAT(0) spaces, in the real line. -/

namespace CslibFrontierTests.CAT0Convexity

open Cslib Cslib.CAT0 Metric

-- The midpoint does not depend on the order of the ends.
example : mid (2 : ℝ) 0 = mid 0 2 := mid_comm 2 0

-- Midpoints of two sides.
example (a b c : ℝ) : dist (mid a b) (mid a c) ≤ dist b c / 2 := dist_mid_mid_le a b c

-- Closed balls are convex.
example : MidConvex (closedBall (0 : ℝ) 1) := midConvex_closedBall 0 1

-- The points that an isometry displaces by at most `1`.
example : MidConvex {x : ℝ | dist x (id x) ≤ 1} :=
  midConvex_setOf_dist_apply_le isometry_id 1

-- A constant attains its infimum on a closed ball.
example : ∃ o ∈ closedBall (0 : ℝ) 1, ∀ y ∈ closedBall (0 : ℝ) 1, (fun _ : ℝ => (3 : ℝ)) o ≤
    (fun _ : ℝ => (3 : ℝ)) y :=
  exists_isMinOn_of_midConvex isClosed_closedBall ⟨0, mem_closedBall_self zero_le_one⟩
    (midConvex_closedBall 0 1) isBounded_closedBall continuous_const (fun _ _ _ _ => by norm_num)
    ⟨3, by rintro _ ⟨_, -, rfl⟩; exact le_rfl⟩

end CslibFrontierTests.CAT0Convexity
