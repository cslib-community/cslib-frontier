/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests for the divergence of mixtures with a common mixing law)

import CslibFrontier.Probability.Divergence.Mixture

/-!
# The divergence of mixtures with a common mixing law: instances

If every pair of components is at most `K` apart, so are the two mixtures with a common
probability law over a countable index, and with a point mass as the mixing law the conditional
divergence is the divergence of the selected components.
-/

namespace Cslib.Probability.DivergenceMixtureTests

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable α]
  [MeasurableSingletonClass α]

/-- Mixtures with a common law are at most as far apart as the farthest pair of components. -/
example (π : Measure α) [IsProbabilityMeasure π] (κ η : Kernel α β) [IsMarkovKernel κ]
    [IsMarkovKernel η] {K : ℝ≥0∞} (h : ∀ a, klDiv (κ a) (η a) ≤ K) :
    klDiv (κ ∘ₘ π) (η ∘ₘ π) ≤ K :=
  (klDiv_comp_le_lintegral π κ η).trans ((lintegral_mono h).trans_eq (by simp))

/-- With a point mass at `a` as the common first marginal, the conditional divergence is the
divergence of the components at `a`. -/
example (a : α) (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (Measure.dirac a ⊗ₘ κ) (Measure.dirac a ⊗ₘ η) = klDiv (κ a) (η a) := by
  rw [klDiv_compProd_right_eq_lintegral, lintegral_dirac]

end Cslib.Probability.DivergenceMixtureTests
