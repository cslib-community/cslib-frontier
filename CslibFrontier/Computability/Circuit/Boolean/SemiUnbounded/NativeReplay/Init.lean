/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Domain simplification attribute for native proof-tree replay

Declares the `replay_simps` simp attribute used across the `SemiUnbounded.NativeReplay`
modules to normalize layout projections, work-tape index values, and sequential entry
configurations.
-/

public meta section

/-- Domain simp set normalizing native replay layout projections, work-tape indices,
and sequential configuration adapters. -/
register_simp_attr replay_simps

end
