/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/InformationTheory/KullbackLeibler/Product.lean`)

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Tensorization of the Kullback–Leibler divergence

The Kullback–Leibler divergence of product probability measures is the sum of the divergences of
the factors. This is the measure-theoretic form; the finite-distribution form for `PMF`s is
`Cslib.Probability.PMF.toReal_klDiv_pi` in `Probability/Divergence/Pi`.

The binary case follows from Mathlib's chain rule `InformationTheory.klDiv_compProd_eq_add`
applied to constant kernels, with a swap of the factors (`klDiv` is invariant under measurable
equivalences, by the data processing inequality in both directions). The finite case follows by
induction on `Fin n`, splitting off the first coordinate with `MeasurableEquiv.piFinSuccAbove`.

## Main results

* `Cslib.Probability.klDiv_map_measurableEquiv`: `klDiv` is invariant under a measurable
  equivalence.
* `Cslib.Probability.klDiv_prod`: `klDiv (μ.prod ν) (μ'.prod ν') = klDiv μ μ' + klDiv ν ν'`.
* `Cslib.Probability.klDiv_pi`: the divergence of finite products is the sum of the coordinate
  divergences.
* `Cslib.Probability.klDiv_pi_const`: for `n` independent identically distributed observations,
  the divergence is `n` times the divergence of one observation.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- The Kullback–Leibler divergence is invariant under a measurable equivalence. -/
theorem klDiv_map_measurableEquiv (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  calc klDiv μ ν = klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by
        rw [e.map_symm_map, e.map_symm_map]
    _ ≤ klDiv (μ.map e) (ν.map e) := klDiv_map_le _ _ e.symm.measurable

/-- **Tensorization** of the Kullback–Leibler divergence for binary products of probability
measures: `klDiv (μ.prod ν) (μ'.prod ν') = klDiv μ μ' + klDiv ν ν'`. -/
theorem klDiv_prod (μ μ' : Measure α) (ν ν' : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    klDiv (μ.prod ν) (μ'.prod ν') = klDiv μ μ' + klDiv ν ν' := by
  have hchain := klDiv_compProd_eq_add μ μ' (Kernel.const α ν) (Kernel.const α ν')
  simp only [Measure.compProd_const] at hchain
  rw [hchain]
  congr 1
  rw [← klDiv_map_measurableEquiv MeasurableEquiv.prodComm]
  change klDiv ((μ.prod ν).map Prod.swap) ((μ.prod ν').map Prod.swap) = _
  rw [Measure.prod_swap, Measure.prod_swap, ← Measure.compProd_const, ← Measure.compProd_const,
    klDiv_compProd_left]

/-- **Tensorization** of the Kullback–Leibler divergence over finitely many independent
coordinates: the divergence of the product measures is the sum of the coordinate divergences. -/
theorem klDiv_pi : ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)],
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i, klDiv (μ i) (ν i)
  | 0, _, _, μ, ν, _, _ => by
    rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν, klDiv_self]
    simp
  | n + 1, α, _, μ, ν, _, _ => by
    rw [← klDiv_map_measurableEquiv (MeasurableEquiv.piFinSuccAbove α 0),
      (measurePreserving_piFinSuccAbove μ 0).map_eq,
      (measurePreserving_piFinSuccAbove ν 0).map_eq, klDiv_prod, klDiv_pi, Fin.sum_univ_succ]
    rfl

/-- **Tensorization** for `n` independent identically distributed observations:
`klDiv (μ^⊗n) (ν^⊗n) = n · klDiv μ ν`. -/
theorem klDiv_pi_const (n : ℕ) (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    klDiv (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => ν) = n * klDiv μ ν := by
  rw [klDiv_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Cslib.Probability
