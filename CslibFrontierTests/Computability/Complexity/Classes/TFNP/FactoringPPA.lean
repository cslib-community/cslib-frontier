/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.TFNP.FactoringPPA

/-!
# Tests for Modular Square Roots of `-1` and Factoring in `PPA`
-/

open Cslib.Complexity Turing.MultiTapeTM

namespace CslibFrontierTests.Computability.Complexity.Classes.TFNP.FactoringPPA

/-- End-to-end check exercising `SqrtNegOneOrFactor ∈ PPA`, its totality on the Blum modulus
`21 = 3 * 7` (guaranteeing a witness encoding `3` or `7`) and on the prime `17 ≡ 1 [MOD 4]`
(guaranteeing `x < 17` with `(x ^ 2 + 1) % 17 = 0`), and the Levin reduction from
`NontrivialFactorRel` to `SqCongruenceRel`. -/
example :
    SqrtNegOneOrFactor ∈ PPA encNat ∧
      (∃ w, SqrtNegOneOrFactor 21 w ∧ (w = encNat 3 ∨ w = encNat 7)) ∧
      (∃ x : ℕ, x < 17 ∧ (x ^ 2 + 1) % 17 = 0) ∧
      SearchReducible encNat encNat NontrivialFactorRel SqCongruenceRel := by
  refine ⟨SqrtNegOneOrFactor_mem_PPA, ?_,
    exists_sq_add_one_mod_eq_zero_of_prime_mod_four_eq_one (by decide) rfl,
    NontrivialFactorRel_searchReducible_SqCongruenceRel⟩
  obtain ⟨w, hw⟩ := (PPA_subset_TFNP SqrtNegOneOrFactor_mem_PPA).2 (3 * 7)
  exact ⟨w, hw, SqrtNegOneOrFactor_factor_of_blum (by decide) (by decide) rfl rfl hw⟩

end CslibFrontierTests.Computability.Complexity.Classes.TFNP.FactoringPPA
