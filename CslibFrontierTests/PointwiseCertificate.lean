/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Foundations.Geometry.PointwiseCertificate

/-! Tests for the pointwise certificate: the translates of a set of sites and the lamp of a
digit. -/

namespace CslibFrontierTests.PointwiseCertificate

open Cslib Cslib.CAT0 Cslib.Placement

-- Translates of a set of sites.
example : (2 : Fin 3) ∈ translate {(1 : Fin 3)} 1 := by decide

-- The lamp of a digit.
example : lampOf (B := 2) (r := 3) 4 = 1 := by decide

end CslibFrontierTests.PointwiseCertificate
