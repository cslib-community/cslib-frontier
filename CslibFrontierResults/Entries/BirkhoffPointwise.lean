/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Dynamics.BirkhoffSum.Pointwise

/-!
# Collected results: Birkhoff's pointwise ergodic theorem
-/

register_result "birkhoff-pointwise-ergodic-theorem" where
  title := "Birkhoff averages of an integrable function converge almost everywhere and in L¹"
  topic := "probability"
  sources := [
    { paper := EinsiedlerWard2011, theorem := "Theorem 2.30",
      locator := "§2.6.4, p. 44; first proof, §2.6.5, pp. 45–46; Theorem 2.24 on p. 38" }
  ]
  theorems := [
    Cslib.ForMathlib.MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage,
    Cslib.ForMathlib.MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_integral
  ]
  review := .recorded
  scope := "A measure-preserving map T, defined everywhere, of a finite measure space; the source \
    works with probability spaces (Definition 2.1). The ergodic clause is stated for probability \
    spaces, as in the source. f is real-valued, as in the source's L¹_μ convention (p. 15); the \
    complex-valued case is not stated. The limit is stated as an integrable f' with \
    f' ∘ T = f' almost everywhere, almost-everywhere and L¹ convergence, and ∫ f' = ∫ f. The \
    proof is the source's first proof, with two changes of presentation: in place of the lim sup \
    and lim inf f^* and f_* (which may be infinite), it uses the sets of points whose averages are \
    frequently above, or frequently below, a rational, which are exactly T-invariant by (2.21); \
    and Theorem 2.24's clause for invariant sets is obtained from Mathlib's maximal ergodic \
    theorem (setIntegral_birkhoffSumSup_nonneg) applied to the measure restricted to the \
    invariant set. The L¹ limit comes from Corollary 2.22 (mean-ergodic-theorem-l1), and \
    Corollary A.12 is Mathlib's TendstoInMeasure.exists_seq_tendsto_ae."
