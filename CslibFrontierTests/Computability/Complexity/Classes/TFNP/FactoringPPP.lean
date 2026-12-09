/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.TFNP.FactoringPPP

/-!
# Tests for Multiplicative Order Witnesses and Special-Form Factoring in `PPP`
-/

open Cslib.Complexity Turing.MultiTapeTM

namespace CslibFrontierTests.Computability.Complexity.Classes.TFNP.FactoringPPP

/-- End-to-end check exercising `FactorOrOrderWitness ∈ PPP` on both residue classes modulo `4`:
* Blum modulus `21 = 3 * 7 ≡ 1 [MOD 4]` with base `g = 2` (`jacobiSym 2 21 = -1`), guaranteeing a
  `PPP` solution encoding `⟨true, 3⟩` or `⟨true, 7⟩`;
* good composite `15 = 3 * 5 ≡ 3 [MOD 4]` with base `g = 2` (`jacobiSym 2 15 = 1 ≠ -1 =
  jacobiSym (-1) 15`, `¬ IsSquare (2 : ZMod 15)`), guaranteeing a `PPP` solution encoding a proper
  divisor of `15`. -/
example :
    OrderMultipleOrFactor ∈ PPP encFactoringInstance ∧
      FactorOrOrderWitness ∈ PPP encFactoringInstance ∧
      (∃ w, FactorOrOrderWitness ⟨21, 2⟩ w ∧
        (w = encFactorOrderWitness ⟨true, 3⟩ ∨ w = encFactorOrderWitness ⟨true, 7⟩)) ∧
      (∃ w d, FactorOrOrderWitness ⟨15, 2⟩ w ∧
        w = encFactorOrderWitness ⟨true, d⟩ ∧ 1 < d ∧ d < 15 ∧ d ∣ 15) := by
  refine ⟨OrderMultipleOrFactor_mem_PPP, FactorOrOrderWitness_mem_PPP, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := (PPP_subset_TFNP FactorOrOrderWitness_mem_PPP).2 ⟨3 * 7, 2⟩
    have hJ : jacobiSym (2 : ℤ) (3 * 7) = -1 := by
      rw [jacobiSym.mul_right, jacobiSym.at_two (by decide), jacobiSym.at_two (by decide)]; rfl
    exact ⟨w, hw, FactorOrOrderWitness_factor_of_blum_jacobi (by decide) (by decide) rfl rfl
      (by decide) (by decide) hJ hw⟩
  · obtain ⟨w, hw⟩ := (PPP_subset_TFNP FactorOrOrderWitness_mem_PPP).2 ⟨15, 2⟩
    have hJ : jacobiSym (2 : ℤ) 15 ≠ jacobiSym (-1 : ℤ) 15 := by
      rw [jacobiSym.at_two (by decide), jacobiSym.at_neg_one (by decide)]; decide
    obtain ⟨d, hd⟩ := FactorOrOrderWitness_factor_of_not_isSquare_neg_one
      (by decide) (by decide) (by decide) (by decide) hJ hw
    exact ⟨w, d, hw, hd⟩

end CslibFrontierTests.Computability.Complexity.Classes.TFNP.FactoringPPP
