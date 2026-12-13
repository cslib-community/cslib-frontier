/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import CslibFrontier.Probability.Divergence.Mixture
import CslibFrontier.Probability.Pinsker

/-!
# Mutual information of a secret and its observation, bounded by pairwise divergences

A secret `S` has a prior `π`, a probability measure on `α`, and the observation `Y` has law
`κ s` given `S = s`, for a Markov kernel `κ : Kernel α β`. The joint law of `(S, Y)` is `π ⊗ₘ κ`
and the law of `Y` is the mixture `κ ∘ₘ π`. The mutual information `I(S; Y)`, in nats, is the
Kullback–Leibler divergence of the joint law from the product of its marginals,
`klDiv (π ⊗ₘ κ) (π.prod (κ ∘ₘ π))` [Cover and Thomas, Section 2.3][CoverThomas2006]. This is
Mathlib's measure divergence, so `Y` may be continuous (for instance a record of real-valued
traces). For laws on finite types it is the library's `Cslib.Probability.PMF.mutualInfo` times
`log 2` (`Cslib.Probability.PMF.entropy_map_fst_add_entropy_map_snd_sub_entropy`), which counts
bits.

The mutual information is the average divergence of each conditional law from the mixture
(`Cslib.Probability.klDiv_compProd_prod_comp_eq_lintegral`). Each conditional law `κ s` is the
mixture of the constant kernel `κ s` under `π`, so joint convexity for mixtures with a common
mixing law (`Cslib.Probability.klDiv_comp_le_lintegral`) bounds its divergence from `κ ∘ₘ π` by
the average of `klDiv (κ s) (κ s')` over `s'`. Hence `I(S; Y)` is at most the average divergence
between the observation laws of two independent draws of the secret
(`Cslib.Probability.klDiv_compProd_prod_comp_le_lintegral_lintegral`), and so at most the largest
pairwise divergence (`Cslib.Probability.klDiv_compProd_prod_comp_le`). This is the pairwise
divergence bound on mutual information used in Fano's method [Tsybakov, Section 2.6][Tsybakov2009];
the finite form is `Cslib.Probability.PMF.mutualInfo_bind_mul_log_two_le_sum_sum_klDiv`.

A bound on mutual information also bounds guessing. Under the product law, `Y` carries no
information about `S`, so a guess `g Y` equals `S` with probability at most the largest prior
mass `c` (`2^{-H∞(S)}` for the min-entropy `H∞(S)`). Pinsker's inequality on the event
`{g Y = S}` then gives success probability at most `c + √(I(S; Y) / 2)`
(`Cslib.Probability.measureReal_compProd_setOf_eq_le`).

The index hypothesis `[MeasurableSpace.CountableOrCountablyGenerated α β]` holds when the secret
type is countable, or when the observation space is countably generated, such as `ℝ` or
`Fin N → Fin d → ℝ`.

## Main results

* `Cslib.Probability.klDiv_compProd_prod_comp_eq_lintegral`: mutual information is the average
  divergence of the conditional laws from the mixture.
* `Cslib.Probability.klDiv_compProd_prod_comp_le_lintegral_lintegral`: mutual information is at
  most the average pairwise divergence.
* `Cslib.Probability.klDiv_compProd_prod_comp_le`: mutual information is at most a bound on every
  pairwise divergence.
* `Cslib.Probability.measureReal_compProd_setOf_eq_le`: the guessing bound.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], Section 2.3.
* [A. B. Tsybakov, *Introduction to Nonparametric Estimation*][Tsybakov2009], Section 2.6.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  [MeasurableSpace.CountableOrCountablyGenerated α β]
  (π : Measure α) [IsProbabilityMeasure π] (κ : Kernel α β) [IsMarkovKernel κ]

/-- **Mutual information as an average divergence.** For a prior `π` on the secret and the
observation kernel `κ`, the mutual information `I(S; Y) = klDiv (π ⊗ₘ κ) (π.prod (κ ∘ₘ π))` is
`∫⁻ s, klDiv (κ s) (κ ∘ₘ π) ∂π`. -/
theorem klDiv_compProd_prod_comp_eq_lintegral :
    klDiv (π ⊗ₘ κ) (π.prod (κ ∘ₘ π)) = ∫⁻ s, klDiv (κ s) (κ ∘ₘ π) ∂π := by
  rw [← Measure.compProd_const, klDiv_compProd_right_eq_lintegral]
  simp only [Kernel.const_apply]

/-- **Mutual information is at most the average pairwise divergence.** For a prior `π` on the
secret and the observation kernel `κ`,
`I(S; Y) ≤ ∫⁻ s, ∫⁻ s', klDiv (κ s) (κ s') ∂π ∂π`. -/
theorem klDiv_compProd_prod_comp_le_lintegral_lintegral :
    klDiv (π ⊗ₘ κ) (π.prod (κ ∘ₘ π)) ≤ ∫⁻ s, ∫⁻ s', klDiv (κ s) (κ s') ∂π ∂π := by
  rw [klDiv_compProd_prod_comp_eq_lintegral]
  refine lintegral_mono fun s => ?_
  simpa only [Measure.const_comp, measure_univ, one_smul, Kernel.const_apply] using
    klDiv_comp_le_lintegral π (Kernel.const α (κ s)) κ

/-- **Mutual information is at most the largest pairwise divergence.** If every two secrets
`s`, `s'` have observation laws at divergence at most `K`, then `I(S; Y) ≤ K`, whatever the
prior. -/
theorem klDiv_compProd_prod_comp_le {K : ℝ≥0∞} (hK : ∀ s s', klDiv (κ s) (κ s') ≤ K) :
    klDiv (π ⊗ₘ κ) (π.prod (κ ∘ₘ π)) ≤ K :=
  calc klDiv (π ⊗ₘ κ) (π.prod (κ ∘ₘ π)) ≤ ∫⁻ s, ∫⁻ s', klDiv (κ s) (κ s') ∂π ∂π :=
        klDiv_compProd_prod_comp_le_lintegral_lintegral π κ
    _ ≤ ∫⁻ _s, ∫⁻ _s', K ∂π ∂π := lintegral_mono fun s => lintegral_mono fun s' => hK s s'
    _ = K := by simp

omit [MeasurableSpace.CountableOrCountablyGenerated α β] in
/-- **Guessing the secret.** If every secret has prior mass at most `c` and the mutual information
`I(S; Y)` is at most `K` nats, then every measurable guess `g` of the secret from the observation
succeeds with probability at most `c + √(K / 2)`. -/
theorem measureReal_compProd_setOf_eq_le [MeasurableEq α] {g : β → α} (hg : Measurable g)
    {c K : ℝ} (hc : ∀ s, π.real {s} ≤ c)
    (hK : klDiv (π ⊗ₘ κ) (π.prod (κ ∘ₘ π)) ≤ ENNReal.ofReal K) :
    (π ⊗ₘ κ).real {p | g p.2 = p.1} ≤ c + √(K / 2) := by
  have hA : MeasurableSet {p : α × β | g p.2 = p.1} :=
    measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst
  have hc0 : 0 ≤ c := by
    obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure π
    exact measureReal_nonneg.trans (hc s)
  have hprod : (π.prod (κ ∘ₘ π)).real {p | g p.2 = p.1} ≤ c := by
    refine ENNReal.toReal_le_of_le_ofReal hc0 ?_
    rw [Measure.prod_apply_symm hA]
    calc ∫⁻ y, π ((fun x => (x, y)) ⁻¹' {p | g p.2 = p.1}) ∂(κ ∘ₘ π)
        ≤ ∫⁻ _y, ENNReal.ofReal c ∂(κ ∘ₘ π) := by
          refine lintegral_mono fun y => ?_
          have hs : (fun x => (x, y)) ⁻¹' {p : α × β | g p.2 = p.1} = {g y} := by
            ext x
            simp [eq_comm]
          rw [hs, ← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (hc (g y))
      _ = ENNReal.ofReal c := by simp
  have h := abs_measureReal_sub_le_sqrt_of_klDiv_le hA hK
  linarith [(abs_le.mp h).2]

end Cslib.Probability
