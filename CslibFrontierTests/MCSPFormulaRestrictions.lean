module

import CslibFrontier.Computability.MCSP.FormulaLowerBound

namespace Cslib.MCSP.Tests

open Circuits Circuits.Boolean BitString Filter
open scoped Finset

-- The empty sequence preserves all four addresses, and its zero completion is accepted
-- at a one-gate cutoff.
example :
    4 ≤ formulaSize ((GapMCSP.yesSet fun _ => 1).slice 4) + computableFunctionsLogBound 2 1 := by
  have h := card_free_polynomialRestrictions_le_formulaSize_add_description
    (fun _ => 1) (m := 2) (d := 0) (by decide) 0 [] (by decide)
  simpa [Function.comp_def] using h

-- At sufficiently large arities the explicit formula bound beats the truth-table length.
example : ∀ᶠ m in atTop, 2 ^ m <
    formulaSize ((GapMCSP.yesSet (polynomialRestrictionCutoff 16)).slice (2 ^ m)) := by
  filter_upwards [eventually_truthTableLength_pow_four_le_formulaSize_cube,
    eventually_ge_atTop (132 : ℕ)] with m h hm
  by_contra! hle
  have hpow := h.trans (show
      2 ^ 131 * formulaSize ((GapMCSP.yesSet (polynomialRestrictionCutoff 16)).slice (2 ^ m)) ^ 3
        ≤ 2 ^ 131 * (2 ^ m) ^ 3 by gcongr)
  rw [← pow_mul, ← pow_mul, ← pow_add] at hpow
  have hle' := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
  omega

end Cslib.MCSP.Tests
