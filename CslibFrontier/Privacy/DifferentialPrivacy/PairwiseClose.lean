/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Pairwise closeness and guessing a secret

A family of laws `P : S → Measure Ω`, the law of an observation given each value of a secret, is
`(ε, δ)`-*pairwise close* when `P s A ≤ exp ε · P s' A + δ` for all secrets `s`, `s'` and every
measurable event `A` (`Cslib.Privacy.PairwiseClose`). This is `(ε, δ)`-differential privacy
[DworkRoth2014, Definition 2.4] with every pair of secrets adjacent, stated for measures, so that
it covers continuous observations such as sampled traces. For laws given by probability mass
functions on a discrete space it is `Cslib.Privacy.DifferentiallyPrivate` with the total adjacency
relation (`Cslib.Privacy.pairwiseClose_toMeasure_iff`).

Pairwise closeness bounds every guessing strategy. Let the secret have prior `π` with no value of
mass above `m`, and let a strategy turn each observation into a set of at most `q` candidate
secrets, measurably in the sense that each event "`s` is a candidate" is measurable. Then the
strategy's candidates contain the secret with probability at most `m · q · exp ε + δ`
(`Cslib.Privacy.PairwiseClose.sum_mul_measure_mem_le`); for a uniform secret on `S` this is
`q · exp ε / |S| + δ` (`Cslib.Privacy.PairwiseClose.sum_inv_card_mul_measure_mem_le`). The proof
compares every law with the law `P s₀` of one fixed secret: under `P s₀`, the events "`s` is a
candidate" have total probability at most `q`, since every observation has at most `q`
candidates.

A bound on mutual information alone gives no such guarantee: it allows leakage that reveals the
whole secret with small probability, so the resulting guessing bound is only linear in the
information. Pairwise closeness is the stronger, per-pair currency that a guessing bound for a
large secret needs, and Gaussian noise provides it.

## Main definitions

* `Cslib.Privacy.PairwiseClose`: `(ε, δ)`-pairwise closeness of a family of measures.

## Main results

* `Cslib.Privacy.pairwiseClose_toMeasure_iff`: on a discrete space, pairwise closeness of
  probability mass functions is differential privacy with every pair adjacent.
* `Cslib.Privacy.PairwiseClose.sum_mul_measure_mem_le`: the guessing bound for a prior with
  maximal mass `m`.
* `Cslib.Privacy.PairwiseClose.sum_inv_card_mul_measure_mem_le`: the guessing bound for a uniform
  secret.

## References

* [DworkRoth2014]
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Cslib.Privacy

variable {S Ω : Type*} [MeasurableSpace Ω]

/-- A family of laws `P : S → Measure Ω` is `(ε, δ)`-pairwise close when, for all `s`, `s'` and
every measurable event `A`, `P s A ≤ exp ε · P s' A + δ`: differential privacy
[DworkRoth2014, Definition 2.4] with every pair of secrets adjacent, stated for measures. -/
@[expose] def PairwiseClose (P : S → Measure Ω) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∀ s s' (A : Set Ω), MeasurableSet A → P s A ≤ ENNReal.ofReal (Real.exp ε) * P s' A + δ

/-- On a discrete measurable space, laws given by probability mass functions are pairwise close
exactly when the mechanism is differentially private with every pair of inputs adjacent. -/
theorem pairwiseClose_toMeasure_iff {R : Type*} [MeasurableSpace R] [DiscreteMeasurableSpace R]
    {M : S → PMF R} {ε : ℝ} {δ : ℝ≥0∞} :
    PairwiseClose (fun s => (M s).toMeasure) ε δ ↔
      DifferentiallyPrivate (fun _ _ => True) M ε δ := by
  simp only [PairwiseClose, DifferentiallyPrivate, forall_const,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    MeasurableSet.of_discrete]

namespace PairwiseClose

variable {P : S → Measure Ω} {ε : ℝ} {δ : ℝ≥0∞}

/-- Under one probability law, the events "`s` is a candidate" of a strategy with at most `q`
candidates per observation have total probability at most `q`. -/
private theorem sum_measure_mem_le [Fintype S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : Ω → Finset S} (hg : ∀ s, MeasurableSet {o | s ∈ g o}) {q : ℕ}
    (hq : ∀ o, (g o).card ≤ q) :
    ∑ s, μ {o | s ∈ g o} ≤ q := by
  classical
  calc ∑ s, μ {o | s ∈ g o}
      = ∑ s, ∫⁻ o, {o | s ∈ g o}.indicator 1 o ∂μ :=
        Finset.sum_congr rfl fun s _ => (lintegral_indicator_one (hg s)).symm
    _ = ∫⁻ o, ∑ s, {o | s ∈ g o}.indicator 1 o ∂μ :=
        (lintegral_finsetSum _ fun s _ => measurable_one.indicator (hg s)).symm
    _ ≤ ∫⁻ _, (q : ℝ≥0∞) ∂μ := by
        refine lintegral_mono fun o => ?_
        calc ∑ s, {o | s ∈ g o}.indicator (1 : Ω → ℝ≥0∞) o
            = ∑ s, if s ∈ g o then (1 : ℝ≥0∞) else 0 := by
              simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
          _ = (g o).card := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_one]
          _ ≤ q := by exact_mod_cast hq o
    _ = q := by simp

/-- **Guessing a secret after pairwise-close leakage.** Let the secret have prior masses `π s`, of
total at most `1` and each at most `m`, and let the observation given `s` have law `P s`, the
family being `(ε, δ)`-pairwise close. A strategy that turns each observation `o` into at most `q`
candidates `g o` (each event "`s` is a candidate" measurable) contains the secret with probability
at most `m · q · exp ε + δ`. -/
theorem sum_mul_measure_mem_le [Fintype S] [∀ s, IsProbabilityMeasure (P s)]
    (h : PairwiseClose P ε δ) {π : S → ℝ≥0∞} (hπ1 : ∑ s, π s ≤ 1) {m : ℝ≥0∞}
    (hπ : ∀ s, π s ≤ m) {g : Ω → Finset S}
    (hg : ∀ s, MeasurableSet {o | s ∈ g o}) {q : ℕ} (hq : ∀ o, (g o).card ≤ q) :
    ∑ s, π s * P s {o | s ∈ g o} ≤ m * q * ENNReal.ofReal (Real.exp ε) + δ := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · simp
  set c := ENNReal.ofReal (Real.exp ε)
  calc ∑ s, π s * P s {o | s ∈ g o}
      ≤ ∑ s, (m * (c * P s₀ {o | s ∈ g o}) + π s * δ) := by
        refine Finset.sum_le_sum fun s _ => ?_
        calc π s * P s {o | s ∈ g o} ≤ π s * (c * P s₀ {o | s ∈ g o} + δ) :=
              mul_le_mul_right (h s s₀ _ (hg s)) _
          _ = π s * (c * P s₀ {o | s ∈ g o}) + π s * δ := mul_add _ _ _
          _ ≤ m * (c * P s₀ {o | s ∈ g o}) + π s * δ := by gcongr; exact hπ s
    _ = m * c * ∑ s, P s₀ {o | s ∈ g o} + (∑ s, π s) * δ := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ m * c * ∑ s, P s₀ {o | s ∈ g o} + δ := by
        gcongr
        exact (mul_le_mul_left hπ1 δ).trans_eq (one_mul δ)
    _ ≤ m * c * q + δ := by gcongr; exact sum_measure_mem_le (P s₀) hg hq
    _ = m * q * c + δ := by rw [mul_right_comm]

/-- **Guessing a uniform secret after pairwise-close leakage.** If the laws of the observation are
`(ε, δ)`-pairwise close and the secret is uniform on a finite type `S`, a strategy with at most
`q` measurable candidates per observation contains the secret with probability at most
`q · exp ε / |S| + δ`. -/
theorem sum_inv_card_mul_measure_mem_le [Fintype S] [Nonempty S]
    [∀ s, IsProbabilityMeasure (P s)] (h : PairwiseClose P ε δ) {g : Ω → Finset S}
    (hg : ∀ s, MeasurableSet {o | s ∈ g o}) {q : ℕ} (hq : ∀ o, (g o).card ≤ q) :
    ∑ s, (Fintype.card S : ℝ≥0∞)⁻¹ * P s {o | s ∈ g o} ≤
      q * ENNReal.ofReal (Real.exp ε) / Fintype.card S + δ := by
  have h1 : ∑ _s : S, (Fintype.card S : ℝ≥0∞)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)).le
  have := h.sum_mul_measure_mem_le h1 (fun _ => le_rfl) hg hq
  rwa [ENNReal.div_eq_inv_mul, ← mul_assoc]

end PairwiseClose

end Cslib.Privacy
