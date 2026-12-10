/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.DualRail

/-!
# Witness tests for `PTFIntegerWeight.DualRail`

Exercises concrete instantiations of `Cslib.BitString.exists_ptf_dualRail_intWeight_ge` at
`(d = 1, t = 0)` (`n = 6`, `M = 1`), `(d = 1, t = 1)` (`n = 10`, `M^M = 4`), and
`(d = 2, t = 1)` (`n = 19`, `M^M = 256`, `{0, 1}ⁿ` weight `≥ 512`).
-/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.PTFIntegerWeight.DualRail

open Cslib.BitString

/-- Boundary instantiation at `d = 1, t = 0` (`n = 6`, `M = 1`): confirms `hd : 1 ≤ d` and `t = 0`
yield a valid degree-1 PTF with sign- and bit-basis weight at least `1`. -/
example :
    ∃ f : (Fin 6 → Bool) → Bool,
      IsPTF 1 f ∧
      (∀ W : ℕ, HasIntPTFWeight 1 W f → 1 ≤ W) ∧
      (∀ W : ℕ, HasBitPTFWeight 1 W f → 1 ≤ W) := by
  obtain ⟨f, hptf, _, hint, _, hbit⟩ := exists_ptf_dualRail_intWeight_ge (d := 1) (t := 0) le_rfl
  exact ⟨f, hptf, hint, hbit⟩

/-- Linear case `d = 1, t = 1` (`n = 10`, `k = 2`, `M = 2`, `M ^ M = 4`). -/
example :
    ∃ f : (Fin 10 → Bool) → Bool,
      IsPTF 1 f ∧
      (∀ W : ℕ, HasIntPTFWeight 1 W f → 4 ≤ W) ∧
      (∀ W : ℕ, HasBitPTFWeight 1 W f → 4 ≤ W) := by
  obtain ⟨f, hptf, _, hint, _, hbit⟩ := exists_ptf_dualRail_intWeight_ge (d := 1) (t := 1) le_rfl
  exact ⟨f, hptf, hint, hbit⟩

/-- Quadratic case `d = 2, t = 1` (`n = 19`, `k = 2`, `M = 4`, `M ^ M = 256`,
`2 ^ (d - 1) * M ^ M = 512`). -/
example :
    ∃ f : (Fin 19 → Bool) → Bool,
      IsPTF 2 f ∧
      (∀ q : (Fin 19 → Bool) → ℝ,
        IsUnitMarginPTF 2 f q →
        ∃ S : Finset (Fin 19), S.card = 2 ∧ (256 : ℝ) ≤ |fourierCoeff q S|) ∧
      (∀ W : ℕ, HasIntPTFWeight 2 W f → 256 ≤ W) ∧
      (∀ W : ℕ, HasBitPTFWeight 2 W f → 512 ≤ W) := by
  obtain ⟨f, hptf, hum, hint, _, hbit⟩ :=
    exists_ptf_dualRail_intWeight_ge (d := 2) (t := 1) (by decide)
  exact ⟨f, hptf, hum, hint, hbit⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.PTFIntegerWeight.DualRail
