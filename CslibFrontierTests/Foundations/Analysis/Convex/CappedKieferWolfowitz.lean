/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Foundations.Analysis.Convex.CappedKieferWolfowitz

/-!
# Tests for Capped Kiefer-Wolfowitz Minimax Duality and Leverage Bounds

Exercises basic type checking and instances for capped Kiefer-Wolfowitz minimax duality.
-/

public section

namespace Cslib.Convex.CappedKieferWolfowitzTests

open Cslib.Convex.CappedKieferWolfowitz

#check classical_kieferWolfowitz
#check cappedKW_minimax_eq
#check exists_cappedKW_saddlePoint

end Cslib.Convex.CappedKieferWolfowitzTests
