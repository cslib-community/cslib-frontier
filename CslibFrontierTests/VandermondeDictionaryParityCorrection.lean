/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ParityCorrection

/-! Tests for priced spaces, through an ordinary import: the axioms of a priced space are
consistent, as the support point satisfies them on every pseudometric space. -/

namespace CslibFrontierTests.VandermondeDictionaryParityCorrection

open Cslib Cslib.PartyTensor

/-- The support point with scale `1` at every placement, where every nonzero tensor has price zero,
is a priced space: grouping does not change whether a tensor is zero, and its wires have exponent
`0`. -/
noncomputable def supportPricedSpace (K : Type) [Field K] (X : Type) [PseudoMetricSpace X] :
    PricedSpace K X where
  point {I} _ _ _ := SpectralPoint.support K I
  scale _ := 1
  scale_nonneg _ := zero_le_one
  price_push' {I J} _ _ _ _ z π t := by
    have : (∃ x, (push π t).entry x ≠ 0) ↔ ∃ y, t.entry y ≠ 0 :=
      ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨y, hy⟩ => ⟨fun _ j => y j.val, hy⟩⟩
    simp only [SpectralPoint.support_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (this.1 h1) h2
    · exact absurd (this.2 h2) h1
    · rfl
  wire_le {I} _ _ z a b := by
    rw [SpectralPoint.wireExponent_support, mul_zero]
    exact dist_nonneg

end CslibFrontierTests.VandermondeDictionaryParityCorrection
