/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Boolean.CycleMinorDichotomy

/-! Callers of the size bound and of the cut bound. -/

public section

namespace CslibFrontierTests.CycleMinorDichotomy

open Cslib Cslib.Circuits

/-- From the cut bound alone, a syntactically multilinear circuit over a field of characteristic two
with fewer than `2 ^ (N ^ δ)` gates cannot compute the function for large even `d`. -/
example (K : Type) [Field K] [CharP K 2] (hcut : NoPortsCutBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d : ℕ in Filter.atTop, Even d →
      ∀ A : Circuit (arithSignature K) (CycleMinor.inputs d) 1, A.IsSyntacticallyMultilinear →
        (A.size : ℝ) < 2 ^ ((CycleMinor.inputs d : ℝ) ^ δ) →
          ¬A.ComputesMultilinear (cycleMinorFn d) := by
  obtain ⟨δ, hδ, h⟩ := exists_rpow_le_size_of_measureBound K (Or.inr hcut)
  exact ⟨δ, hδ, h.mono fun d hd heven A hA hlt hf => (hd heven A hA hf).not_gt hlt⟩

/-- The cut bound applies to every list of cuts writing all minor tables, through the Vandermonde
ones. -/
example (K : Type) [Field K] (hcut : NoPortsCutBound K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in Filter.atTop, Even d → ∀ L : ℕ,
      CutRepresentable K d (d ⌈/⌉ 3) (d - d ⌈/⌉ 3) L →
        c * √(d : ℝ) ≤ Real.log (2 * d) ^ (5 / 4 : ℝ) * Real.log (2 * L) := by
  obtain ⟨c, hc, h⟩ := hcut
  exact ⟨c, hc, h.mono fun d hd heven L hL => hd heven L hL.vandermonde⟩

end CslibFrontierTests.CycleMinorDichotomy
