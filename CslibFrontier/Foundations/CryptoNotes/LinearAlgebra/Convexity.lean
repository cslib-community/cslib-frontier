/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-! # Convex functions of a real variable

Jensen's inequality for real numbers, chords, supporting lines, and a few more convex and concave
functions.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Finset _root_.Real

variable {ι : Type*} {s : Set ℝ} {f : ℝ → ℝ} {x y z : ℝ}

/-! ## Jensen's inequality for real numbers -/

section Jensen

variable {t : Finset ι} {w p : ι → ℝ}

open _root_.ConcaveOn in
theorem ConcaveOn.le_map_sum_mul (hf : ConcaveOn ℝ s f) (h₀ : ∀ i ∈ t, 0 ≤ w i) (h₁ : ∑ i ∈ t,
    w i = 1)
    (hp : ∀ i ∈ t, p i ∈ s) : ∑ i ∈ t, w i * f (p i) ≤ f (∑ i ∈ t, w i * p i) :=
  hf.le_map_sum h₀ h₁ hp

end Jensen

/-! ## Chords -/

/-! ## Criteria -/

/-! ## Examples -/

theorem concaveOn_log_Ioi : ConcaveOn ℝ (Set.Ioi 0) log := strictConcaveOn_log_Ioi.concaveOn

section Lattice

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} {f g : E → ℝ}

end Lattice

end Cslib.CryptoNotes
