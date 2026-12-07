/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.OnePartitionBound
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Communication.OnePartitionBound`

Concrete instances and tests exercising `blockDiagId`, `zeroPad`, and partition cover number bounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.OnePartitionBound

open Cslib Cslib.Communication Cslib.Communication.Nondeterministic

/-- Block-diagonal identity additivity on a trivial constant false function. -/
example :
    partitionCoverNumberFun true (blockDiagId (fun _ _ : Unit => false) 2) Set.univ Set.univ =
      partitionCoverNumberFun true (fun _ _ : Unit => false) Set.univ Set.univ + (2 : ℕ∞) :=
  partitionCoverNumberFun_blockDiagId (fun _ _ : Unit => false) 2

/-- Zero-padding invariance on a trivial constant false function. -/
example :
    partitionCoverNumberFun true (zeroPad (fun _ _ : Unit => false) Unit Unit) Set.univ Set.univ =
      partitionCoverNumberFun true (fun _ _ : Unit => false) Set.univ Set.univ :=
  partitionCoverNumberFun_zeroPad (fun _ _ : Unit => false) Unit Unit

end CslibFrontierTests.Computability.Communication.OnePartitionBound
