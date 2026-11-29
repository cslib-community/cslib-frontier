/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.AllCharacteristics

/-! Tests for the bound in every characteristic, through an ordinary import: a caller of the main
theorem from the dictionary sources of the pricing layer. -/

namespace CslibFrontierTests.IncidenceCNFAllCharacteristics

open Cslib Cslib.Circuits Cslib.Circuits.IncidenceCNF

-- The dictionary sources over an infinite field give the bound for circuits over a subfield.
example {F K : Type} [Field F] [Field K] [Algebra F K] [Infinite K] (S : DictionarySources K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ A : Circuit (arithSignature F) (n + n.choose 2) 1, A.IsSyntacticallyMultilinear →
        A.ComputesMultilinear (fn n) →
          (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size :=
  exists_rpow_le_size_of_bounds F K (Or.inr (noPortsDictionaryBound_of_dictionarySources S))

end CslibFrontierTests.IncidenceCNFAllCharacteristics
