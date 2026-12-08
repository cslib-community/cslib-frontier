/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.EntropicConeNonClosure

/-! # Client Tests for Entropic Non-Closure, Conditional Ingleton, and Chan–Yeung Group Density -/

namespace CslibFrontierTests.EntropicConeNonClosure

open Cslib.Probability.PMF

-- Non-closure of the entropic region at n = 3 and n = 4.
example : EntropicRegion 3 ⊂ AlmostEntropicCone 3 :=
  entropicRegion_ssubset_almostEntropic (le_refl 3)

example : EntropicRegion 4 ⊂ AlmostEntropicCone 4 :=
  entropicRegion_ssubset_almostEntropic (by omega)

-- Any 3-variable entropic XOR-profile has common marginal entropy equal to log₂ m for some m ≥ 1.
example {h : Finset (Fin 3) → ℝ} (hh : h ∈ EntropicRegion 3) (c : ℝ)
    (h0 : h {0} = c) (h1 : h {1} = c) (h2 : h {2} = c)
    (h01 : h ({0} ∪ {1}) = 2 * c) (h02 : h ({0} ∪ {2}) = 2 * c)
    (h12 : h ({1} ∪ {2}) = 2 * c) (h012 : h ({0} ∪ {1} ∪ {2}) = 2 * c) :
    ∃ m : ℕ, 1 ≤ m ∧ c = Real.logb 2 (m : ℝ) :=
  entropic_xor3_eq_logb_nat hh c h0 h1 h2 h01 h02 h12 h012

-- Kaced–Romashchenko conditional Ingleton `(I5')` on `AlmostEntropicCone 4`.
example {h : Finset (Fin 4) → ℝ} (hh : h ∈ AlmostEntropicCone 4)
    (h1 : vecCondMutualInfo h {2} {3} {0} = 0)
    (h2 : vecCondMutualInfo h {0} {2} {3} = 0) :
    0 ≤ ingletonExpr h {2} {3} {0} {1} :=
  ingleton_of_condMutualInfo_eq_zero hh {0} {1} {2} {3} h1 h2

-- Non-relaxability of `(I5')` for both positive and negative linear multipliers.
example :
    ∃ h ∈ EntropicRegion 4,
      ingletonExpr h {2} {3} {0} {1} +
        10 * vecCondMutualInfo h {2} {3} {0} +
        (-3) * vecCondMutualInfo h {0} {2} {3} < 0 :=
  ingleton_condMutualInfo_not_relaxable (le_refl 4) 10 (-3)

-- Chan–Yeung closure equality and linear-inequality equivalence at n = 4.
example :
    closure {v : Finset (Fin 4) → ℝ |
      ∃ c : ℝ, 0 ≤ c ∧ ∃ g ∈ GroupCharacterizableRegion 4, v = c • g} =
      AlmostEntropicCone 4 :=
  closure_cone_groupCharacterizable_eq_almostEntropic 4

example (w : Finset (Fin 4) → ℝ) :
    (∀ g ∈ GroupCharacterizableRegion 4, 0 ≤ ∑ S : Finset (Fin 4), w S * g S) ↔
      (∀ h ∈ EntropicRegion 4, 0 ≤ ∑ S : Finset (Fin 4), w S * h S) :=
  linear_ineq_groupCharacterizable_iff_entropic w

example (w : Finset (Fin 4) → ℝ) :
    (∀ g ∈ GroupCharacterizableRegion 4, 0 ≤ ∑ S : Finset (Fin 4), w S * g S) ↔
      (∀ h ∈ AlmostEntropicCone 4, 0 ≤ ∑ S : Finset (Fin 4), w S * h S) :=
  linear_ineq_groupCharacterizable_iff_almostEntropic w

end CslibFrontierTests.EntropicConeNonClosure
