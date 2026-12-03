/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (tests for the bounded-degree F2-polynomial MCSP barrier)

import CslibFrontier.Computability.MCSP.PolynomialBarrier

/-!
# Tests for fixed-degree Reed–Muller test and linear-size circuits

Computable witnesses for the degree test and Reed–Muller dimension.
-/

set_option linter.privateModule false

namespace Cslib.MCSP.Tests.PolynomialBarrier

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.PolynomialBarrier

/-! ### Computable degree tests and Reed–Muller dimensions -/

example : isDegFn 1 3 (fun z => z 0 ^^ z 1 ^^ z 2) = true := by
  decide

example : isDegFn 2 3 (fun z => (z 0 && z 1) ^^ z 2) = true := by
  decide

example : isDegFn 2 3 (monomial3 3 (by decide)) = false := by
  decide

example : rmDim 2 32 = 529 := by
  decide

end Cslib.MCSP.Tests.PolynomialBarrier
