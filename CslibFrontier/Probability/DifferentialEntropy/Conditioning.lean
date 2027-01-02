/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.DifferentialEntropy
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Foundations.MeasureTheory.Measure.ProdDensity
import CslibFrontier.Probability.DifferentialEntropy.Extended

/-!
# Conditioning and differential entropy

For a joint law with a conditional density, the log-likelihood ratio against
the product of the marginals is the difference of two log densities.
Only the first coordinate requires a reference measure.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 2.7(c), p. 27.
-/

public section

namespace Cslib.Probability

open Cslib.ForMathlib.MeasureTheory.Measure
open MeasureTheory InformationTheory Real Cslib.ForMathlib.Analysis

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} [SigmaFinite μ] {P : Measure (α × β)} [IsProbabilityMeasure P]

/-- Conditioning cannot increase finite differential entropy, in nats. The gap
is the divergence of the joint law from the product of its marginals.
The second coordinate may have any law. -/
theorem diffEntropy_sub_conditional_eq_klDiv (h : P ≪ μ.prod P.snd)
    (hi : Integrable (llr P (μ.prod P.snd)) P)
    (hj : Integrable (llr P.fst μ) P.fst) :
    klDiv P (P.fst.prod P.snd) ≠ ⊤ ∧
    diffEntropy μ (fun x => (P.fst.rnDeriv μ x).toReal) -
      diffEntropy (μ.prod P.snd) (fun z => (P.rnDeriv (μ.prod P.snd) z).toReal) =
        (klDiv P (P.fst.prod P.snd)).toReal := by
  obtain ⟨hx, hac, hl⟩ := llr_prod_fst h
  refine ⟨klDiv_ne_top hac ((hi.sub (hj.comp_measurable measurable_fst)).congr hl.symm), ?_⟩
  rw [diffEntropy_eq_neg_log hx, diffEntropy_eq_neg_log h, integral_neg, integral_neg,
    toReal_klDiv_of_measure_eq hac (by simp),
    integral_congr_ae hl, integral_sub (g := fun z : α × β => llr P.fst μ z.1) hi
      (hj.comp_measurable measurable_fst),
    neg_sub_neg]
  exact congrArg (fun t => (∫ z, llr P (μ.prod P.snd) z ∂P) - t)
    (integral_map (μ := P) measurable_fst.aemeasurable hj.aestronglyMeasurable)

end Cslib.Probability
