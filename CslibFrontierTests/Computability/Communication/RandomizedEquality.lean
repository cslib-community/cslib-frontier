/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.RandomizedEquality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Communication.RandomizedEquality`

Concrete witnesses exercising public-coin exact equality complexity, private-coin upper bounds,
and the three-way separation theorems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.RandomizedEquality

open Cslib Cslib.Communication

/-- Public-coin exact equality complexity on `Fin 2` at error `1 / 3` is `2`. -/
example : PublicCoin.ecomplexityFun (1 / 3)
    (equality : Fin 2 → Fin 2 → Bool) = 2 :=
  PublicCoin.ecomplexityFun_equality_one_third (by decide)

/-- Newman private-coin upper bound for 10-bit equality:
`R^{priv}_{1/3}(EQ_{10}) ≤ 13`. -/
example : PrivateCoin.ecomplexityFun (1 / 3)
    (equality : BitString 10 → BitString 10 → Bool) ≤ 13 := by
  have h := PrivateCoin.ecomplexityFun_equality_le_clog_add 10
  norm_num at h
  exact h

/-- Strict three-way separation holds for `n = 33`. -/
example : PublicCoin.ecomplexityFun (1 / 3)
      (equality : BitString 33 → BitString 33 → Bool) <
    PrivateCoin.ecomplexityFun (1 / 3)
      (equality : BitString 33 → BitString 33 → Bool) ∧
    PrivateCoin.ecomplexityFun (1 / 3)
      (equality : BitString 33 → BitString 33 → Bool) <
    Protocol.ecomplexityFun
      (equality : BitString 33 → BitString 33 → Bool) :=
  strict_threeWay_equality_separation (by decide)

end CslibFrontierTests.Computability.Communication.RandomizedEquality
