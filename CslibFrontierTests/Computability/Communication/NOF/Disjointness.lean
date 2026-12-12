/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.NOF.Disjointness

/-!
# Tests for Multiparty NOF Disjointness Lower Bounds

Concrete non-vacuous and boundary checks for `NOF.intersect`, `NOF.disjointness`,
`NOF.PublicCoin.disjointness_lower_bound_quarter` (`r = 2, d = 16` strictly positive lower bound
and `d = 0` boundary), and `NOF.PublicCoin.ecomplexityFun_disjointness_mono` (`k = 0` boundary).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Communication.NOF.Disjointness

open Cslib.Communication.NOF

/-- Concrete evaluation of 3-party `intersect` and `disjointness` on 2-element sets. -/
example :
    intersect 3 2 (fun _ j => decide (j = 0)) = true ∧
      disjointness 3 2 (fun _ j => decide (j = 0)) = false ∧
      disjointness 3 2 (fun i j => decide (i.val = j.val)) = true := by
  decide

/-- Concrete non-vacuous instantiation of `PublicCoin.disjointness_lower_bound_quarter` for `3`
players (`r = 2`, `d = 16`): `d / 2^2 - 3 = 1`, giving a strictly positive communication lower
bound. -/
example :
    ((1 : ℕ) : ℕ∞) ≤
      PublicCoin.ecomplexityFun (1 / 4)
        (disjointness 3 ((6 * 16 ^ 2 + 1) * (12 * 2 * 2 ^ (2 ^ 3) * (6 * 16 + 1)) ^ 2)) := by
  simpa using PublicCoin.disjointness_lower_bound_quarter 2 16 (by decide)

/-- Boundary checks: `k = 0` monotonicity and `d = 0` lower bound hold without side guards. -/
example :
    PublicCoin.ecomplexityFun (1 / 4) (disjointness 0 0) ≤
      PublicCoin.ecomplexityFun (1 / 4) (disjointness 0 2) ∧
    ((0 : ℕ) : ℕ∞) ≤
      PublicCoin.ecomplexityFun (1 / 4)
        (disjointness 2 ((6 * 0 ^ 2 + 1) * (12 * 1 * 2 ^ (2 ^ 2) * (6 * 0 + 1)) ^ 1)) :=
  ⟨PublicCoin.ecomplexityFun_disjointness_mono (1 / 4) (Nat.zero_le 2),
   PublicCoin.disjointness_lower_bound_quarter 1 0 le_rfl⟩

end CslibFrontierTests.Computability.Communication.NOF.Disjointness
