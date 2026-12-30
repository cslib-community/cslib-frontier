/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredSingleRound
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.FiniteMarkov
import CslibFrontier.Probability.PMF.Union

/-!
# Single-coordinate decay and 1/8-root recursion for anchored parallel repetition

This module bridges the single-round strategy extraction of `AnchoredSingleRound` to the
exponential parallel-repetition bound:

1. **Fourth Markov filter and explicit coordinate step (`exists_quantumWinProbOn_insert_le`):**
   Intersecting the prepared-state good coordinates of `AnchoredPreparedState` with a Markov
   filter on `|p - anchorWinProbability| + restKernelWinL1` yields an unchecked coordinate
   `j ∉ C` whose insertion satisfies
   `quantumWinProbOn G α (insert j C) S ≤ p * (v + 4096 * (Δ / α¹⁶) ^ (1 / 8))`,
   where `Δ = (C.card * max (log (|A| |B|)) 1 + log (1 / p)) / (n - C.card)`.
2. **Analytic 1/8-root recursion (`le_pow_of_rpow_step`, `le_exp_of_rpow_step`):**
   A Holenstein-style coordinate induction turns any sequence satisfying the 1/8-root step
   recurrence into the prefactor-free exponential bound
   `p n ≤ exp (-((1 - v)⁹ * n / (8192 * C⁸ * L)))`.
3. **Greedy coordinate chain (`quantumWinProb_anchored_pow_le_of_le`):**
   Iterating the coordinate step from `∅` to `Finset.univ` bounds `((G.anchored α).pow n)` for
   any repeated strategy on `(ι, κ)` by the best single-round winning probability on the same
   local Hilbert spaces.

## Main definitions

* `Cslib.PCP.AnchoredDependency.anchorWinLossFailureBound`: Markov failure bound for the
  two-anchor win-mass deviation plus kernel `L¹` error.
* `Cslib.PCP.AnchoredDependency.anchoredStepConst`: the explicit step constant `4096`.

## Main results

* `Cslib.PCP.AnchoredDependency.exists_good_singleRound_coordinate`: combines the prepared-state
  good coordinates with the win-loss Markov filter.
* `Cslib.PCP.AnchoredDependency.exists_quantumWinProbOn_insert_le`: chooses one unchecked
  coordinate achieving the explicit 1/8-root single-step bound.
* `Cslib.PCP.AnchoredDependency.le_exp_of_rpow_step`: abstract Holenstein-style 1/8-root decay
  recursion with no multiplicative prefactor.
* `Cslib.PCP.AnchoredDependency.quantumWinProb_anchored_pow_le_of_le`: exponential decay for a
  repeated strategy on fixed local Hilbert spaces `(ι, κ)`.

## References

* [Bavarian, Vidick and Yuen, §6.1-6.2][BavarianVidickYuen2022]
  (arXiv:1509.07466v2, printed pp. 34-38).
* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*,
  Lemma 7.1][Holenstein2009].
* Built on the anchored repetition and `PMF` infrastructure by Christian Reitwiessner
  (`@chris-ai1`), Josha Dekker, Devon Tuma, Kexing Ying, and Renfei Zhou in
  `https://github.com/cslib-community/cslib-frontier`
  (commit `693aa445216e4802933f3b067350418b02cda47b`, Apache-2.0).
* Broader `MIP* = RE` project architecture reference: Thomas Vidick et al.,
  `https://github.com/vidick/MIPRE-formalization`
  (commit `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0); no code was copied from it.
-/

public section

namespace Cslib.PCP.AnchoredDependency

open Matrix Quantum Finset Cslib.Probability.PMF
open ParallelRepetition (Shared)
open scoped unitInterval

section GoodCoordinate

variable {X Y A B ι κ : Type*} {n m : ℕ}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (G : TwoProverGame X Y A B) (α : I) (C : Finset (Fin n))

local notation "Free" => {i : Fin n // i ∉ C}
local notation "Rest" => Shared (Option X) (Option Y) A B C
local notation "RepeatedStrategy" => QuantumStrategy (Fin n → Option X) (Fin n → Option Y)
  (Fin n → A) (Fin n → B) ι κ

/-- Markov failure probability for the two-anchor win-mass deviation plus kernel `L¹` error. -/
@[expose] noncomputable def anchorWinLossFailureBound (α : I) (m answers : ℕ) (p ζ : ℝ) : ℝ :=
  let w := (α : ℝ) ^ 2 / 2
  let ε₁ := Real.sqrt (m * Real.log (1 / p) / 2)
  let ε₂ := Real.sqrt (m * Real.log (answers / p) / 2)
  ((2 * w + 1) * ε₁ + 2 * ((1 + w) * (2 * ε₁ + ε₂))) / ((m : ℝ) * (w * ζ))

private theorem exists_good_winLoss_coordinates [NeZero m]
    (S : RepeatedStrategy) (e : Fin m ≃ Free)
    (hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support)
    (hα : 0 < (α : ℝ)) {ζ : ℝ} (hζ : 0 < ζ) :
    let p := ((transcriptLaw G α C S).toOuterMeasure (winsOnChecked G α C)).toReal
    let answers := Fintype.card (C → A × B)
    ∃ good : Finset (Fin m),
      ((uniformOfFintype (Fin m)).toOuterMeasure {i | i ∉ good}).toReal ≤
        anchorWinLossFailureBound α m answers p ζ ∧
      ∀ i ∈ good,
        |p - anchorWinProbability G α C S (e i)| + restKernelWinL1 G α C S (e i) ≤ ζ * p := by
  classical
  intro p answers
  let w := (α : ℝ) ^ 2 / 2
  let f (i : Fin m) :=
    w * (|p - anchorWinProbability G α C S (e i)| + restKernelWinL1 G α C S (e i))
  let good := univ.filter fun i =>
    |p - anchorWinProbability G α C S (e i)| + restKernelWinL1 G α C S (e i) ≤ ζ * p
  have hp : 0 < p := (toOuterMeasure_toReal_pos_iff _ _).mpr hs
  have hw : 0 < w := by
    dsimp only [w]
    positivity
  have hcard : Fintype.card Free = m := (Fintype.card_congr e.symm).trans (Fintype.card_fin m)
  have hdev := sum_abs_anchorWinProbability_sub_le G α C S hs
  have hL1 := sum_restKernelWinL1_le G α C S hs
  dsimp only at hdev hL1
  rw [hcard, ← e.sum_comp (fun j => |p - anchorWinProbability G α C S j|)] at hdev
  rw [hcard, ← e.sum_comp (restKernelWinL1 G α C S)] at hL1
  have hL1_nn (i : Fin m) : 0 ≤ restKernelWinL1 G α C S (e i) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hsum : ∑ i, f i ≤
      p * ((2 * w + 1) * Real.sqrt (m * Real.log (1 / p) / 2) +
        2 * ((1 + w) * (2 * Real.sqrt (m * Real.log (1 / p) / 2) +
          Real.sqrt (m * Real.log (answers / p) / 2)))) := by
    simp only [f, ← mul_sum, sum_add_distrib, mul_add]
    change w * ∑ x, restKernelWinL1 G α C S (e x) ≤ _ at hL1
    have hdev' : w * ∑ x, |p - anchorWinProbability G α C S (e x)| ≤
        p * Real.sqrt (m * Real.log (1 / p) / 2) / 2 := by
      dsimp only [w]
      linarith
    dsimp only [w] at hdev' hL1 ⊢
    linarith
  have hmarkov := uniform_compl_finset_le_of_sum good f (mul_pos hw (mul_pos hζ hp))
    (fun i => mul_nonneg hw.le (add_nonneg (abs_nonneg _) (hL1_nn i)))
    (fun i hi => by
      have hgt : ζ * p < |p - anchorWinProbability G α C S (e i)| +
          restKernelWinL1 G α C S (e i) := by
        simpa only [good, mem_filter, mem_univ, true_and, not_le] using hi
      exact mul_le_mul_of_nonneg_left hgt.le hw.le)
    hsum
  refine ⟨good, hmarkov.trans_eq ?_, fun i hi => (mem_filter.mp hi).2⟩
  rw [Fintype.card_fin, anchorWinLossFailureBound]
  dsimp only [w]
  field_simp [hp.ne']

/-- Intersect the prepared-state good coordinates with the win-loss Markov filter. Whenever the
four failure bounds sum to strictly less than `1`, there exists an unchecked coordinate `j ∉ C`
satisfying both the prepared-state error bound and the win-loss error bound. -/
theorem exists_good_singleRound_coordinate [NeZero m]
    (S : RepeatedStrategy) (e : Fin m ≃ Free)
    (hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support)
    (hα : 0 < (α : ℝ)) {τ η ξ ζ : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hξ : 0 < ξ) (hζ : 0 < ζ)
    (hlt :
      let p := ((transcriptLaw G α C S).toOuterMeasure (winsOnChecked G α C)).toReal
      let answers := Fintype.card (C → A × B)
      ((anchorAlignmentFailureBound α m answers p τ +
        anchorNormalizationFailureBound α m answers p η) +
        anchorRestFailureBound α m answers p ξ) +
        anchorWinLossFailureBound α m answers p ζ < 1) :
    let p := ((transcriptLaw G α C S).toOuterMeasure (winsOnChecked G α C)).toReal
    ∃ (j : Free) (U : Rest j → Option X → Matrix ι ι ℂ) (V : Rest j → Option Y → Matrix κ κ ℂ)
      (hwin : ∃ r ∈ winsOnRest G α C j, r ∈ (restKernel G α C S j (none, none)).support),
      (∀ r x, U r x ∈ unitaryGroup ι ℂ) ∧
      (∀ r y, V r y ∈ unitaryGroup κ ℂ) ∧
      anchoredPairRestScore C G α j
        ((restKernel G α C S j (none, none)).filter (winsOnRest G α C j) hwin) (fun q r =>
          ‖preparedCheckedVector G α C S j r (U r q.1) (V r q.2) -
            NormedSpace.normalize (checkedVectorGivenRest G α C S j (restQuestions C j r)
              q (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers))‖) ≤
        anchorPreparationErrorBound α (τ + 2 * ξ) η ∧
      |p - anchorWinProbability G α C S j| + restKernelWinL1 G α C S j ≤ ζ * p := by
  classical
  intro p
  obtain ⟨U, V, g₁, hU, hV, hg₁, hgood₁⟩ :=
    exists_good_prepared_state_coordinates G α C S e hs hα hτ hη hξ
  obtain ⟨g₂, hg₂, hgood₂⟩ := exists_good_winLoss_coordinates G α C S e hs hα hζ
  have hinter : ((uniformOfFintype (Fin m)).toOuterMeasure {i | i ∉ g₁ ∩ g₂}).toReal < 1 := by
    have hadd := toOuterMeasure_toReal_le_add (uniformOfFintype (Fin m))
      (E := {i | i ∉ g₁ ∩ g₂}) (s := {i | i ∉ g₁}) (t := {i | i ∉ g₂})
      fun _ hi => not_and_or.mp fun h => hi (mem_inter.mpr h)
    linarith
  have hne : (g₁ ∩ g₂).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have huniv : {i : Fin m | i ∉ g₁ ∩ g₂} = Set.univ := by
      ext i
      simp [hempty]
    rw [huniv, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _),
      ENNReal.toReal_one] at hinter
    exact lt_irrefl 1 hinter
  obtain ⟨i, hi⟩ := hne
  obtain ⟨hwin, hprep⟩ := hgood₁ i (mem_inter.mp hi).1
  exact ⟨e i, U i, V i, hwin, hU i, hV i, hprep, hgood₂ i (mem_inter.mp hi).2⟩

end GoodCoordinate

section ParameterBounds

/-- Explicit step constant in the 1/8-root single-coordinate recurrence for anchored repetition. -/
@[expose] def anchoredStepConst : ℝ := 4096

private theorem sqrt_half_mul_le_mul_sqrt {m : ℕ} {a Δ : ℝ}
    (hm : 0 < (m : ℝ)) (hΔ : 0 < Δ) (ha : a ≤ (m : ℝ) * Δ) :
    Real.sqrt ((m : ℝ) * a / 2) ≤ (m : ℝ) * Real.sqrt Δ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hΔ.le]
  nlinarith

private theorem half_sq_le_half (α : I) : (α : ℝ) ^ 2 / 2 ≤ 1 / 2 := by
  have hα0 : 0 ≤ (α : ℝ) := α.property.1
  have hα1 : (α : ℝ) ≤ 1 := α.property.2
  nlinarith

private theorem sqrt_delta_eq_pow_mul {α : I} {Δ t : ℝ}
    (hα0 : 0 < (α : ℝ)) (ht0 : 0 < t) (ht8 : t ^ 8 = Δ / (α : ℝ) ^ 16) :
    Real.sqrt Δ = (α : ℝ) ^ 8 * t ^ 4 := by
  have hΔeq : Δ = ((α : ℝ) ^ 8 * t ^ 4) ^ 2 := by
    have h1 : Δ = (α : ℝ) ^ 16 * t ^ 8 := by
      rw [ht8, mul_div_cancel₀ _ (by positivity)]
    rw [h1]
    ring
  rw [hΔeq, Real.sqrt_sq (by positivity)]

private theorem anchorNoiseTerms_le {α : I} {m answers : ℕ} {p Δ : ℝ}
    (hm : 0 < (m : ℝ)) (hΔ : 0 < Δ)
    (hlog1 : Real.log (1 / p) ≤ (m : ℝ) * Δ)
    (hlog2 : Real.log ((answers : ℝ) / p) ≤ (m : ℝ) * Δ) :
    let w := (α : ℝ) ^ 2 / 2
    let ε₁ := Real.sqrt ((m : ℝ) * Real.log (1 / p) / 2)
    let ε₂ := Real.sqrt ((m : ℝ) * Real.log ((answers : ℝ) / p) / 2)
    let mr := (m : ℝ) * Real.sqrt Δ
    ε₁ ≤ mr ∧
    2 * (w * ε₁ + (1 + w) * (2 * ε₁ + ε₂)) ≤ 10 * mr ∧
    (2 * w + 1 / 2) * ε₁ + 2 * ((1 + w) * (2 * ε₁ + ε₂)) ≤ 11 * mr ∧
    (2 * w + 1) * ε₁ + 2 * ((1 + w) * (2 * ε₁ + ε₂)) ≤ 11 * mr := by
  have hw0 : 0 ≤ (α : ℝ) ^ 2 / 2 := by positivity
  have hw1 : (α : ℝ) ^ 2 / 2 ≤ 1 / 2 := half_sq_le_half α
  have hε₁ := sqrt_half_mul_le_mul_sqrt hm hΔ hlog1
  have hε₂ := sqrt_half_mul_le_mul_sqrt hm hΔ hlog2
  have hε₁_nn : 0 ≤ Real.sqrt ((m : ℝ) * Real.log (1 / p) / 2) := Real.sqrt_nonneg _
  have hε₂_nn : 0 ≤ Real.sqrt ((m : ℝ) * Real.log ((answers : ℝ) / p) / 2) := Real.sqrt_nonneg _
  exact ⟨hε₁, by nlinarith, by nlinarith, by nlinarith⟩

private theorem div_half_sq_le_two_ninths {α : I} {m : ℕ} {Δ num c : ℝ}
    (hα0 : 0 < (α : ℝ)) (hm : 0 < (m : ℝ)) (hΔ : 0 < Δ) (hc : 0 < c)
    (hnum : num ≤ c / 9 * ((m : ℝ) * Real.sqrt Δ)) :
    num / ((m : ℝ) * ((α : ℝ) ^ 2 / 2 * (c * Real.sqrt Δ / (α : ℝ) ^ 2))) ≤ 2 / 9 := by
  have hr : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have hden : (m : ℝ) * ((α : ℝ) ^ 2 / 2 * (c * Real.sqrt Δ / (α : ℝ) ^ 2)) =
      c / 2 * ((m : ℝ) * Real.sqrt Δ) := by field_simp [hα0.ne']
  rw [hden, div_le_iff₀ (by positivity)]
  linarith

private theorem restFailure_le_two_ninths {α : I} {m answers : ℕ} {p Δ : ℝ}
    (hα0 : 0 < (α : ℝ)) (hm : 0 < (m : ℝ)) (hΔ : 0 < Δ)
    (hlog1 : Real.log (1 / p) ≤ (m : ℝ) * Δ)
    (hlog2 : Real.log ((answers : ℝ) / p) ≤ (m : ℝ) * Δ) :
    anchorRestFailureBound α m answers p (45 * Real.sqrt Δ / (α : ℝ) ^ 2) ≤ 2 / 9 := by
  have ⟨_, hD, _, _⟩ := anchorNoiseTerms_le (α := α) hm hΔ hlog1 hlog2
  exact div_half_sq_le_two_ninths hα0 hm hΔ (by norm_num) (by linarith)

private theorem winLossFailure_le_two_ninths {α : I} {m answers : ℕ} {p Δ : ℝ}
    (hα0 : 0 < (α : ℝ)) (hm : 0 < (m : ℝ)) (hΔ : 0 < Δ)
    (hlog1 : Real.log (1 / p) ≤ (m : ℝ) * Δ)
    (hlog2 : Real.log ((answers : ℝ) / p) ≤ (m : ℝ) * Δ) :
    anchorWinLossFailureBound α m answers p (99 * Real.sqrt Δ / (α : ℝ) ^ 2) ≤ 2 / 9 := by
  have ⟨_, _, _, hWL⟩ := anchorNoiseTerms_le (α := α) hm hΔ hlog1 hlog2
  exact div_half_sq_le_two_ninths hα0 hm hΔ (by norm_num) (by linarith)

private theorem sqrt_delta_div_sq_le {α : I} {Δ t : ℝ}
    (hα0 : 0 < (α : ℝ)) (ht0 : 0 < t) (ht1 : 4096 * t < 1)
    (ht8 : t ^ 8 = Δ / (α : ℝ) ^ 16) :
    Real.sqrt Δ / (α : ℝ) ^ 2 ≤ 1 / 18 := by
  have hα1 : (α : ℝ) ≤ 1 := α.property.2
  have ht_le1 : t ≤ 1 := by linarith
  have hreq : Real.sqrt Δ = (α : ℝ) ^ 8 * t ^ 4 := sqrt_delta_eq_pow_mul hα0 ht0 ht8
  have ha6 : (α : ℝ) ^ 6 ≤ 1 := pow_le_one₀ hα0.le hα1
  have ht4 : t ^ 4 ≤ 1 / 18 := by
    calc t ^ 4 = t * t ^ 3 := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht0.le ht_le1) ht0.le
      _ ≤ 1 / 18 := by linarith
  rw [hreq, div_le_iff₀ (sq_pos_of_pos hα0)]
  calc (α : ℝ) ^ 8 * t ^ 4 = (α : ℝ) ^ 2 * ((α : ℝ) ^ 6 * t ^ 4) := by ring
    _ ≤ (α : ℝ) ^ 2 * (1 * (1 / 18)) := by gcongr
    _ = 1 / 18 * (α : ℝ) ^ 2 := by ring

private theorem normFailure_le_two_ninths {α : I} {m answers : ℕ} {p Δ t : ℝ}
    (hα0 : 0 < (α : ℝ)) (hm : 0 < (m : ℝ)) (hp0 : 0 < p) (hΔ : 0 < Δ)
    (ht0 : 0 < t) (ht1 : 4096 * t < 1) (ht8 : t ^ 8 = Δ / (α : ℝ) ^ 16)
    (hlog1 : Real.log (1 / p) ≤ (m : ℝ) * Δ)
    (hlog2 : Real.log ((answers : ℝ) / p) ≤ (m : ℝ) * Δ) :
    anchorNormalizationFailureBound α m answers p (1188 * Real.sqrt Δ / (α : ℝ) ^ 3) ≤ 2 / 9 := by
  have ⟨hε₁, _, hB1, _⟩ := anchorNoiseTerms_le (α := α) hm hΔ hlog1 hlog2
  set r := Real.sqrt Δ
  set η := 1188 * r / (α : ℝ) ^ 3
  have hr : 0 < r := Real.sqrt_pos.mpr hΔ
  have hB_nn : 0 ≤ p * ((2 * ((α : ℝ) ^ 2 / 2) + 1 / 2) * Real.sqrt (m * Real.log (1 / p) / 2) +
      2 * ((1 + (α : ℝ) ^ 2 / 2) * (2 * Real.sqrt (m * Real.log (1 / p) / 2) +
        Real.sqrt (m * Real.log ((answers : ℝ) / p) / 2)))) := by positivity
  have hB := mul_le_mul_of_nonneg_left hB1 hp0.le
  have hterm2 := mul_le_mul (show 2 * (α : ℝ) + 1 ≤ 3 by linarith [α.property.2]) hB hB_nn
    (by norm_num)
  have hden : (m : ℝ) * ((α : ℝ) ^ 2 / 2 * (α : ℝ) * η * (p / 2)) = 297 * p * (m * r) := by
    dsimp only [η]
    field_simp [hα0.ne']
    ring
  have hterm1 : (α : ℝ) * η * (p * Real.sqrt (m * Real.log (1 / p) / 2) / 2) ≤
      33 * p * (m * r) := by
    have hη0 : 0 ≤ (α : ℝ) * η := by
      dsimp only [η]
      positivity
    have h1 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε₁ hp0.le) zero_le_two) hη0
    have h2 : (α : ℝ) * η * (p * (m * r) / 2) = 594 * p * (m * r) * (r / (α : ℝ) ^ 2) := by
      dsimp only [η]
      field_simp [hα0.ne']
      ring
    have h3 := mul_le_mul_of_nonneg_left (sqrt_delta_div_sq_le hα0 ht0 ht1 ht8)
      (show 0 ≤ 594 * p * (m * r) by positivity)
    linarith
  rw [anchorNormalizationFailureBound]
  dsimp only
  rw [hden, div_le_iff₀ (by positivity)]
  linarith

private theorem anchoredAlignmentBound_le {α : I} {m answers : ℕ} {p Δ t : ℝ}
    (hα0 : 0 < (α : ℝ)) (hm : 0 < (m : ℝ)) (hΔ : 0 < Δ)
    (ht0 : 0 < t) (ht1 : 4096 * t < 1) (ht8 : t ^ 8 = Δ / (α : ℝ) ^ 16)
    (hlog1 : Real.log (1 / p) ≤ (m : ℝ) * Δ)
    (hlog2 : Real.log ((answers : ℝ) / p) ≤ (m : ℝ) * Δ)
    (hlogDiff : Real.log (answers : ℝ) - Real.log p ≤ (m : ℝ) * Δ) :
    anchoredAlignmentBound α m answers p ≤ 85 * (m * (α : ℝ) ^ 6 * t ^ 2) := by
  have hα1 : (α : ℝ) ≤ 1 := α.property.2
  have ht_le1 : t ≤ 1 := by linarith
  have ⟨_, hD, _, _⟩ := anchorNoiseTerms_le (α := α) hm hΔ hlog1 hlog2
  let w := (α : ℝ) ^ 2 / 2
  set r := Real.sqrt Δ
  have hr : 0 < r := Real.sqrt_pos.mpr hΔ
  have hreq : r = (α : ℝ) ^ 8 * t ^ 4 := sqrt_delta_eq_pow_mul hα0 ht0 ht8
  have hr1 : r ≤ 1 := by
    rw [hreq]
    exact (mul_le_mul (pow_le_one₀ hα0.le hα1) (pow_le_one₀ ht0.le ht_le1) (by positivity)
      zero_le_one).trans_eq (mul_one 1)
  let D := 2 * (w * Real.sqrt (m * Real.log (1 / p) / 2) +
    (1 + w) * (2 * Real.sqrt (m * Real.log (1 / p) / 2) +
      Real.sqrt (m * Real.log ((answers : ℝ) / p) / 2)))
  change D ≤ 10 * (m * r) at hD
  have hD_nn : 0 ≤ D := by positivity
  have hΔle : Δ ≤ r := by
    rw [← Real.sq_sqrt hΔ.le]
    nlinarith
  have hB : (2 * (α : ℝ) + 2) * (w * (2 * (Real.log (answers : ℝ) - Real.log p)) + 4 * D) ≤
      164 * (m * r) := by
    have hlogr := hlogDiff.trans (mul_le_mul_of_nonneg_left hΔle hm.le)
    have h1 : w * (2 * (Real.log (answers : ℝ) - Real.log p)) ≤ m * r := by
      have hw1 : w ≤ 1 / 2 := half_sq_le_half α
      nlinarith [mul_le_mul_of_nonneg_left hlogr (show 0 ≤ 2 * w by positivity)]
    nlinarith
  have hsqrt : Real.sqrt (m * anchoredAlignmentScale α *
      ((2 * (α : ℝ) + 2) * (w * (2 * (Real.log (answers : ℝ) - Real.log p)) + 4 * D))) ≤
      5 * (m * (α : ℝ) ^ 6 * t ^ 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hscale : anchoredAlignmentScale α = (α : ℝ) ^ 4 / 8 := by
      rw [anchoredAlignmentScale]
      ring
    rw [hscale]
    refine (mul_le_mul_of_nonneg_left hB (by positivity)).trans ?_
    rw [hreq]
    nlinarith [show 0 ≤ m ^ 2 * (α : ℝ) ^ 12 * t ^ 4 by positivity]
  have hr_le : r ≤ (α : ℝ) ^ 6 * t ^ 2 := by
    rw [hreq]
    have hprod : (α : ℝ) ^ 2 * t ^ 2 ≤ 1 :=
      (mul_le_mul (pow_le_one₀ hα0.le hα1) (pow_le_one₀ ht0.le ht_le1) (by positivity)
        zero_le_one).trans_eq (mul_one 1)
    nlinarith [show 0 ≤ (α : ℝ) ^ 6 * t ^ 2 by positivity,
      show (α : ℝ) ^ 8 * t ^ 4 = ((α : ℝ) ^ 6 * t ^ 2) * ((α : ℝ) ^ 2 * t ^ 2) by ring]
  have hmr_le : m * r ≤ m * ((α : ℝ) ^ 6 * t ^ 2) := mul_le_mul_of_nonneg_left hr_le hm.le
  rw [anchoredAlignmentBound]
  dsimp only
  change Real.sqrt (m * anchoredAlignmentScale α *
      ((2 * (α : ℝ) + 2) * (w * (2 * (Real.log (answers : ℝ) - Real.log p)) + 4 * D))) +
    4 * (((α : ℝ) + 1) * D) ≤ _
  nlinarith

private theorem alignFailure_lt_two_ninths {α : I} {m answers : ℕ} {p Δ t : ℝ}
    (hα0 : 0 < (α : ℝ)) (hm : 0 < (m : ℝ)) (hΔ : 0 < Δ)
    (ht0 : 0 < t) (ht1 : 4096 * t < 1) (ht8 : t ^ 8 = Δ / (α : ℝ) ^ 16)
    (hlog1 : Real.log (1 / p) ≤ (m : ℝ) * Δ)
    (hlog2 : Real.log ((answers : ℝ) / p) ≤ (m : ℝ) * Δ)
    (hlogDiff : Real.log (answers : ℝ) - Real.log p ≤ (m : ℝ) * Δ) :
    anchorAlignmentFailureBound α m answers p (96 * Real.sqrt (α : ℝ) * t) < 2 / 9 := by
  have hab := anchoredAlignmentBound_le hα0 hm hΔ ht0 ht1 ht8 hlog1 hlog2 hlogDiff
  have hden : (m : ℝ) * ((α : ℝ) * anchoredAlignmentScale α *
      (96 * Real.sqrt (α : ℝ) * t) ^ 2) = 1152 * (m * (α : ℝ) ^ 6 * t ^ 2) := by
    rw [anchoredAlignmentScale, mul_pow, mul_pow, Real.sq_sqrt hα0.le]
    ring
  have hpos : 0 < m * (α : ℝ) ^ 6 * t ^ 2 := by positivity
  rw [anchorAlignmentFailureBound, hden, div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hab (show 0 ≤ 2 + (α : ℝ) by linarith), α.property.2]

private theorem sqrt_noise_inv_sum_le {α : I} (hα0 : 0 < (α : ℝ)) :
    Real.sqrt (noise α : ℝ)⁻¹ + Real.sqrt (1 - (noise α : ℝ))⁻¹ ≤ 4 / Real.sqrt (α : ℝ) := by
  have hα1 : (α : ℝ) ≤ 1 := α.property.2
  rw [coe_noise]
  have h1 : Real.sqrt ((α : ℝ) / 2)⁻¹ ≤ 2 / Real.sqrt (α : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hα0.le, inv_div]
    field_simp [hα0.ne']
    norm_num
  have h2 : Real.sqrt (1 - (α : ℝ) / 2)⁻¹ ≤ 2 / Real.sqrt (α : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hα0.le, inv_le_comm₀ (by linarith) (by positivity), inv_div]
    norm_num
    linarith
  exact (add_le_add h1 h2).trans_eq (by ring)

private theorem sqrt_eta_div_alpha_le {α : I} {Δ t : ℝ}
    (hα0 : 0 < (α : ℝ)) (ht0 : 0 < t) (ht1 : 4096 * t < 1)
    (ht8 : t ^ 8 = Δ / (α : ℝ) ^ 16) :
    Real.sqrt ((1188 * Real.sqrt Δ / (α : ℝ) ^ 3) / (α : ℝ)) ≤ 35 * (Real.sqrt (α : ℝ) * t) := by
  have ht_le1 : t ≤ 1 := by linarith
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have heq : (1188 * Real.sqrt Δ / (α : ℝ) ^ 3) / (α : ℝ) =
      1188 * ((α : ℝ) * t ^ 2) * ((α : ℝ) ^ 3 * t ^ 2) := by
    rw [sqrt_delta_eq_pow_mul hα0 ht0 ht8]
    field_simp [hα0.ne']
  rw [heq, mul_pow, mul_pow, Real.sq_sqrt hα0.le]
  have hprod : (α : ℝ) ^ 3 * t ^ 2 ≤ 1 :=
    (mul_le_mul (pow_le_one₀ hα0.le α.property.2) (pow_le_one₀ ht0.le ht_le1) (by positivity)
      zero_le_one).trans_eq (mul_one 1)
  nlinarith [show 0 ≤ (α : ℝ) * t ^ 2 by positivity]

private theorem totalPrepError_le_stepConst {α : I} {Δ t : ℝ}
    (hα0 : 0 < (α : ℝ)) (ht0 : 0 < t) (ht1 : 4096 * t < 1)
    (ht8 : t ^ 8 = Δ / (α : ℝ) ^ 16) :
    let r := Real.sqrt Δ
    2 * anchorPreparationErrorBound α
        (96 * Real.sqrt (α : ℝ) * t + 2 * (45 * r / (α : ℝ) ^ 2))
        (1188 * r / (α : ℝ) ^ 3) +
      99 * r / (α : ℝ) ^ 2 ≤ anchoredStepConst * t := by
  intro r
  have hsqα : 0 < Real.sqrt (α : ℝ) := Real.sqrt_pos.mpr hα0
  have hsqαt : Real.sqrt (α : ℝ) * t ≤ t :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr α.property.2) ht0.le).trans_eq (one_mul t)
  have hr_div : r / (α : ℝ) ^ 2 ≤ Real.sqrt (α : ℝ) * t := by
    rw [show r / (α : ℝ) ^ 2 = (α : ℝ) ^ 6 * t ^ 4 by
      dsimp only [r]
      rw [sqrt_delta_eq_pow_mul hα0 ht0 ht8]
      field_simp [hα0.ne']]
    exact mul_le_mul (Real.le_sqrt_of_sq_le <| by
      nlinarith [(pow_le_one₀ hα0.le α.property.2 : (α : ℝ) ^ 11 ≤ 1),
        show ((α : ℝ) ^ 6) ^ 2 = (α : ℝ) * (α : ℝ) ^ 11 by ring])
      (by nlinarith [(pow_le_one₀ ht0.le (by linarith : t ≤ 1) : t ^ 3 ≤ 1),
        show t ^ 4 = t * t ^ 3 by ring]) (by positivity) hsqα.le
  let τ' := 96 * Real.sqrt (α : ℝ) * t + 2 * (45 * r / (α : ℝ) ^ 2)
  let η := 1188 * r / (α : ℝ) ^ 3
  have hτ' : τ' ≤ 186 * (Real.sqrt (α : ℝ) * t) := by
    linarith [mul_div_assoc (45 : ℝ) r ((α : ℝ) ^ 2)]
  have hηa : Real.sqrt (η / (α : ℝ)) ≤ 35 * (Real.sqrt (α : ℝ) * t) :=
    sqrt_eta_div_alpha_le hα0 ht0 ht1 ht8
  have hη : Real.sqrt η ≤ 35 * (Real.sqrt (α : ℝ) * t) :=
    (Real.sqrt_le_sqrt <| (le_div_iff₀ hα0).mpr <| by
      nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1188) (Real.sqrt_nonneg Δ))
        (pow_nonneg hα0.le 3), α.property.2]).trans hηa
  have hprod : (Real.sqrt (noise α : ℝ)⁻¹ + Real.sqrt (1 - (noise α : ℝ))⁻¹) *
      (τ' + Real.sqrt η + Real.sqrt (η / (α : ℝ))) ≤ 1024 * t := by
    refine (mul_le_mul (sqrt_noise_inv_sum_le hα0) (show _ ≤ 256 * (Real.sqrt (α : ℝ) * t) by
      linarith) (by positivity) (by positivity)).trans_eq ?_
    field_simp [hsqα.ne']
    ring
  have hζ_t : 99 * r / (α : ℝ) ^ 2 ≤ 99 * t := by nlinarith [mul_div_assoc (99 : ℝ) r ((α : ℝ) ^ 2)]
  unfold anchorPreparationErrorBound anchoredStepConst
  linarith

private theorem failureSum_lt_one {α : I} {m answers : ℕ} {p Δ t : ℝ}
    (hα0 : 0 < (α : ℝ)) (hm : 0 < (m : ℝ)) (hp0 : 0 < p) (hΔ : 0 < Δ)
    (ht0 : 0 < t) (ht1 : 4096 * t < 1) (ht8 : t ^ 8 = Δ / (α : ℝ) ^ 16)
    (hlog1 : Real.log (1 / p) ≤ (m : ℝ) * Δ)
    (hlog2 : Real.log ((answers : ℝ) / p) ≤ (m : ℝ) * Δ)
    (hlogDiff : Real.log (answers : ℝ) - Real.log p ≤ (m : ℝ) * Δ) :
    ((anchorAlignmentFailureBound α m answers p (96 * Real.sqrt (α : ℝ) * t) +
      anchorNormalizationFailureBound α m answers p (1188 * Real.sqrt Δ / (α : ℝ) ^ 3)) +
      anchorRestFailureBound α m answers p (45 * Real.sqrt Δ / (α : ℝ) ^ 2)) +
      anchorWinLossFailureBound α m answers p (99 * Real.sqrt Δ / (α : ℝ) ^ 2) < 1 := by
  have h1 := alignFailure_lt_two_ninths hα0 hm hΔ ht0 ht1 ht8 hlog1 hlog2 hlogDiff
  have h2 := normFailure_le_two_ninths hα0 hm hp0 hΔ ht0 ht1 ht8 hlog1 hlog2
  have h3 := restFailure_le_two_ninths hα0 hm hΔ hlog1 hlog2
  have h4 := winLossFailure_le_two_ninths hα0 hm hΔ hlog1 hlog2
  linarith

end ParameterBounds

section CoordinateStep

variable {X Y A B ι κ : Type*} {n : ℕ}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (G : TwoProverGame X Y A B) (α : I)

local notation "RepeatedStrategy" => QuantumStrategy (Fin n → Option X) (Fin n → Option Y)
  (Fin n → A) (Fin n → B) ι κ

private theorem log_card_checkedAnswers_le (C : Finset (Fin n)) :
    Real.log (Fintype.card (C → A × B) : ℝ) ≤
      (C.card : ℝ) * max (Real.log ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))) 1 := by
  have hcard : (Fintype.card (C → A × B) : ℝ) =
      ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) ^ C.card := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_coe]
    push_cast
    rfl
  rw [hcard, Real.log_pow]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)

private theorem exists_quantumWinProbOn_insert_le_nontrivial
    (C : Finset (Fin n)) (S : RepeatedStrategy)
    (e : Fin (n - C.card) ≃ {i : Fin n // i ∉ C})
    (hα : 0 < (α : ℝ)) (hC : C.card < n) (hCne : C.Nonempty)
    {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ T : QuantumStrategy (Option X) (Option Y) A B ι κ,
      (G.anchored α).quantumWinProb T ≤ v)
    (hp_pos : 0 < quantumWinProbOn G α C S) :
    let L := max (Real.log ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))) 1
    let p := quantumWinProbOn G α C S
    let Δ := ((C.card : ℝ) * L + Real.log (1 / p)) / ((n - C.card : ℕ) : ℝ)
    let t := (Δ / (α : ℝ) ^ 16) ^ ((1 : ℝ) / 8)
    anchoredStepConst * t < 1 →
    ∃ j : Fin n, j ∉ C ∧
      quantumWinProbOn G α (insert j C) S ≤ p * (v + anchoredStepConst * t) := by
  classical
  intro L p Δ t htriv
  have : NeZero (n - C.card) := ⟨(Nat.sub_pos_of_lt hC).ne'⟩
  have hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support :=
    (toOuterMeasure_toReal_pos_iff _ _).mp (by
      simpa only [checkedWinProb_eq_quantumWinProbOn] using hp_pos)
  set m := n - C.card
  have hL1 : 1 ≤ L := le_max_right _ _
  have hlogp_nn : 0 ≤ Real.log (1 / p) :=
    Real.log_nonneg ((one_le_div hp_pos).mpr (quantumWinProbOn_le_one G α C S))
  have hCcard_pos : (1 : ℝ) ≤ C.card := Nat.one_le_cast.mpr hCne.card_pos
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hC)
  have hΔ_pos : 0 < Δ := div_pos (by nlinarith) hm_real
  have hx_pos : 0 < Δ / (α : ℝ) ^ 16 := div_pos hΔ_pos (by positivity)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hx_pos _
  have ht8 : t ^ 8 = Δ / (α : ℝ) ^ 16 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hmd : (m : ℝ) * Δ = (C.card : ℝ) * L + Real.log (1 / p) := mul_div_cancel₀ _ hm_real.ne'
  have hlog1 : Real.log (1 / p) ≤ (m : ℝ) * Δ := by nlinarith
  have hlogDiff : Real.log (Fintype.card (C → A × B) : ℝ) - Real.log p ≤ (m : ℝ) * Δ := by
    rw [hmd, one_div, Real.log_inv]
    linarith [log_card_checkedAnswers_le (A := A) (B := B) C]
  have hlog2 : Real.log ((Fintype.card (C → A × B) : ℝ) / p) ≤ (m : ℝ) * Δ := by
    obtain ⟨⟨⟨_, ans⟩, _⟩, _, _⟩ := hs
    rw [Real.log_div (Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨ans⟩)).ne' hp_pos.ne']
    exact hlogDiff
  have hlt := failureSum_lt_one hα hm_real hp_pos hΔ_pos ht_pos htriv ht8 hlog1 hlog2 hlogDiff
  rw [← checkedWinProb_eq_quantumWinProbOn G α C S] at hlt
  obtain ⟨j, U, V, hwin, hU, hV, hprep, hloss⟩ :=
    exists_good_singleRound_coordinate G α C S e hs hα (by positivity) (by positivity)
      (by positivity) (by positivity) hlt
  rw [checkedWinProb_eq_quantumWinProbOn] at hloss
  refine ⟨j.val, j.property, ?_⟩
  nlinarith [quantumWinProbOn_insert_le_of_prepared G α C S j U V hU hV hwin hv0 hv hprep,
    mul_le_mul_of_nonneg_left (totalPrepError_le_stepConst hα ht_pos htriv ht8) hp_pos.le]

/-- **Single-coordinate decay step** for anchored parallel repetition: for any strict subset
`C ⊊ Finset.univ` and any single-round upper bound `v` on the same local Hilbert spaces `(ι, κ)`,
there exists an unchecked coordinate `j ∉ C` achieving the 1/8-root recurrence with explicit
constant `anchoredStepConst = 4096`. -/
theorem exists_quantumWinProbOn_insert_le (C : Finset (Fin n)) (S : RepeatedStrategy)
    (hα : 0 < (α : ℝ)) (hC : C.card < n) {v : ℝ}
    (hv : ∀ T : QuantumStrategy (Option X) (Option Y) A B ι κ,
      (G.anchored α).quantumWinProb T ≤ v) :
    let L := max (Real.log ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))) 1
    let p := quantumWinProbOn G α C S
    ∃ j : Fin n, j ∉ C ∧
      quantumWinProbOn G α (insert j C) S ≤
        p * (v + anchoredStepConst *
          (((C.card : ℝ) * L + Real.log (1 / p)) /
            (((n - C.card : ℕ) : ℝ) * (α : ℝ) ^ 16)) ^ ((1 : ℝ) / 8)) := by
  classical
  intro L p
  let e : Fin (n - C.card) ≃ {i : Fin n // i ∉ C} := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])).symm
  let j₀ := e ⟨0, Nat.sub_pos_of_lt hC⟩
  by_cases hCempty : C = ∅
  · subst hCempty
    refine ⟨j₀.val, j₀.property, ?_⟩
    simpa [p, quantumWinProbOn_empty, Real.zero_rpow (by norm_num : (1 : ℝ) / 8 ≠ 0)] using
      quantumWinProbOn_singleton_le G α S j₀.val hv
  by_cases hp0 : p = 0
  · refine ⟨j₀.val, j₀.property, ?_⟩
    rw [hp0, zero_mul]
    linarith [quantumWinProbOn_anti G α S (Finset.subset_insert j₀.val C),
      quantumWinProbOn_nonneg G α (insert j₀.val C) S]
  have hp_pos : 0 < p := lt_of_le_of_ne (quantumWinProbOn_nonneg G α C S) (Ne.symm hp0)
  have hv0 : 0 ≤ v :=
    (quantumWinProbOn_nonneg G α {j₀.val} S).trans (quantumWinProbOn_singleton_le G α S j₀.val hv)
  set Δ := ((C.card : ℝ) * L + Real.log (1 / p)) / ((n - C.card : ℕ) : ℝ)
  set t := (Δ / (α : ℝ) ^ 16) ^ ((1 : ℝ) / 8)
  have hdiv : ((C.card : ℝ) * L + Real.log (1 / p)) /
      (((n - C.card : ℕ) : ℝ) * (α : ℝ) ^ 16) = Δ / (α : ℝ) ^ 16 := (div_div _ _ _).symm
  by_cases htriv : 1 ≤ anchoredStepConst * t
  · refine ⟨j₀.val, j₀.property, ?_⟩
    rw [hdiv]
    nlinarith [quantumWinProbOn_anti G α S (Finset.subset_insert j₀.val C)]
  obtain ⟨j, hj, hbound⟩ := exists_quantumWinProbOn_insert_le_nontrivial G α C S e hα hC
    (Finset.ne_empty_iff_nonempty.mp hCempty) hv0 hv hp_pos (not_le.mp htriv)
  exact ⟨j, hj, by simpa only [hdiv] using hbound⟩

end CoordinateStep

section Recursion

variable {v C L : ℝ} {n : ℕ} {p : ℕ → ℝ}

private theorem le_one_of_step_antitone (hp0 : p 0 = 1) (hmono : ∀ m, p (m + 1) ≤ p m) :
    ∀ m, p m ≤ 1
  | 0 => hp0.le
  | m + 1 => (hmono m).trans (le_one_of_step_antitone hp0 hmono m)

/-- **Holenstein-style 1/8-root induction**: if `p 0 = 1`, `p` is nonnegative and nonincreasing,
and every step satisfies `p (m + 1) ≤ p m * (v + C * ((m * L + log (1 / p m)) / (n - m))^(1/8))`,
then `p M ≤ b ^ M` whenever `C⁸ * (m * L + (m + 1) * log (1 / b)) ≤ (b - v)⁸ * (n - m)` holds
at every `0 < m < M` with `b ^ (m + 1) ≤ p m`. -/
theorem le_pow_of_rpow_step {b : ℝ} (hb : 0 < b) (hvb : v ≤ b) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + C * (((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m)) ^ ((1 : ℝ) / 8)))
    {M : ℕ} (hMn : M ≤ n)
    (hcond : ∀ m : ℕ, 0 < m → m < M → b ^ (m + 1) ≤ p m →
      C ^ 8 * ((m : ℝ) * L + (m + 1 : ℝ) * Real.log (1 / b)) ≤
        (b - v) ^ 8 * ((n : ℝ) - m)) :
    p M ≤ b ^ M := by
  induction M with
  | zero => simp [hp0]
  | succ m ih =>
    have hmn : m < n := by omega
    have IH := ih (by omega) fun k hk hkm => hcond k hk (by omega)
    by_cases hsmall : p m < b ^ (m + 1)
    · exact (hmono m).trans hsmall.le
    push Not at hsmall
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 := hstep 0 hmn
      simp only [hp0, Nat.cast_zero, zero_mul, div_one, Real.log_one, add_zero, zero_div,
        Real.zero_rpow (by norm_num : (1 : ℝ) / 8 ≠ 0), mul_zero, add_zero, one_mul] at h0
      simpa using h0.trans hvb
    have hnm : (0 : ℝ) < n - m := sub_pos.mpr (Nat.cast_lt.mpr hmn)
    have hpm_pos : 0 < p m := lt_of_lt_of_le (pow_pos hb _) hsmall
    have hlog_nn : 0 ≤ Real.log (1 / p m) :=
      Real.log_nonneg ((one_le_div hpm_pos).mpr (le_one_of_step_antitone hp0 hmono m))
    have hlog : Real.log (1 / p m) ≤ (m + 1 : ℝ) * Real.log (1 / b) := by
      have h1 : 1 / p m ≤ (1 / b) ^ (m + 1) := by
        rw [_root_.one_div_pow]
        exact one_div_le_one_div_of_le (pow_pos hb _) hsmall
      calc Real.log (1 / p m) ≤ Real.log ((1 / b) ^ (m + 1)) :=
            Real.log_le_log (one_div_pos.mpr hpm_pos) h1
        _ = (m + 1 : ℝ) * Real.log (1 / b) := by
          rw [Real.log_pow]
          push_cast
          rfl
    set q := ((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m)
    have hq_nn : 0 ≤ q := div_nonneg (add_nonneg (by positivity) hlog_nn) hnm.le
    have herr : C * q ^ ((1 : ℝ) / 8) ≤ b - v := by
      have hpow : (C * q ^ ((1 : ℝ) / 8)) ^ 8 ≤ (b - v) ^ 8 := by
        rw [mul_pow, ← Real.rpow_natCast (q ^ ((1 : ℝ) / 8)), ← Real.rpow_mul hq_nn]
        norm_num
        calc C ^ 8 * q ≤ C ^ 8 * (((m : ℝ) * L + (m + 1 : ℝ) * Real.log (1 / b)) /
              ((n : ℝ) - m)) := by
                dsimp only [q]
                gcongr
          _ = C ^ 8 * ((m : ℝ) * L + (m + 1 : ℝ) * Real.log (1 / b)) / ((n : ℝ) - m) := by
            rw [mul_div_assoc]
          _ ≤ (b - v) ^ 8 := (div_le_iff₀ hnm).mpr (hcond m hm (by omega) hsmall)
      exact (pow_le_pow_iff_left₀ (by positivity) (sub_nonneg.mpr hvb) (by norm_num : 8 ≠ 0)).mp
        hpow
    calc p (m + 1) ≤ p m * (v + C * q ^ ((1 : ℝ) / 8)) := hstep m hmn
      _ ≤ p m * b := mul_le_mul_of_nonneg_left (by linarith) (hnn m)
      _ ≤ b ^ m * b := mul_le_mul_of_nonneg_right IH hb.le
      _ = b ^ (m + 1) := (pow_succ _ _).symm

private theorem log_one_div_one_sub_half_le {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.log (1 / (1 - u / 2)) ≤ u := by
  have hb : 0 < 1 - u / 2 := by linarith
  have h1 : 1 / (1 - u / 2) ≤ 1 + u := by
    rw [div_le_iff₀ hb]
    nlinarith
  exact (Real.log_le_log (one_div_pos.mpr hb)
    (h1.trans (by linarith [Real.add_one_le_exp u]))).trans_eq (Real.log_exp u)

private theorem le_exp_of_rpow_step_large (hv0 : 0 ≤ v) (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + C * (((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m)) ^ ((1 : ℝ) / 8)))
    (hu_pos : 0 < 1 - v) (ht1 : 1 < (1 - v) ^ 8 * (n : ℝ) / (8192 * C ^ 8 * L)) :
    p n ≤ Real.exp (-((1 - v) * ((1 - v) ^ 8 * (n : ℝ) / (8192 * C ^ 8 * L)))) := by
  set u := 1 - v with hu
  set t := u ^ 8 * (n : ℝ) / (8192 * C ^ 8 * L)
  set b := 1 - u / 2 with hb
  set M := ⌊3 * t⌋₊
  have hu1 : u ≤ 1 := by linarith
  have hb_pos : 0 < b := by linarith
  have hvb : v ≤ b := by linarith
  have hlogb : Real.log (1 / b) ≤ L := (log_one_div_one_sub_half_le hu_pos hu1).trans (by linarith)
  have hM_le : (M : ℝ) ≤ 3 * t := Nat.floor_le (by positivity)
  have hM_ge : 2 * t ≤ (M : ℝ) := by linarith [Nat.lt_floor_add_one (3 * t)]
  have hC8 : 1 ≤ C ^ 8 := one_le_pow₀ hC
  have h3t_le : 3 * t ≤ (n : ℝ) / 2 := by
    dsimp only [t]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hu8 : u ^ 8 ≤ 1 := pow_le_one₀ hu_pos.le hu1
    have hKL : 8192 ≤ 8192 * C ^ 8 * L := by nlinarith
    nlinarith [show (0 : ℝ) ≤ n by positivity]
  have hMn : M ≤ n := by exact_mod_cast (hM_le.trans (by linarith : 3 * t ≤ (n : ℝ)))
  have hpM : p M ≤ b ^ M := by
    refine le_pow_of_rpow_step hb_pos hvb (by linarith) (by linarith) hp0 hnn hmono hstep hMn ?_
    intro m hm hmM _
    have hm_le : (m : ℝ) ≤ M := Nat.cast_le.mpr hmM.le
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hnm : (n : ℝ) / 2 ≤ (n : ℝ) - m := by linarith
    have hC8_pos : 0 < C ^ 8 := by positivity
    have hL_pos : 0 < L := by linarith
    have hLHS : C ^ 8 * ((m : ℝ) * L + (m + 1 : ℝ) * Real.log (1 / b)) ≤
        9 / 8192 * (u ^ 8 * (n : ℝ)) := by
      have h1 : (m : ℝ) * L + (m + 1 : ℝ) * Real.log (1 / b) ≤ 9 * t * L := by
        nlinarith [mul_le_mul_of_nonneg_left hlogb (show (0 : ℝ) ≤ m + 1 by positivity)]
      have h2 : C ^ 8 * (9 * t * L) = 9 / 8192 * (u ^ 8 * (n : ℝ)) := by
        dsimp only [t]
        field_simp [hC8_pos.ne', hL_pos.ne']
      calc C ^ 8 * ((m : ℝ) * L + (m + 1 : ℝ) * Real.log (1 / b))
          ≤ C ^ 8 * (9 * t * L) := mul_le_mul_of_nonneg_left h1 hC8_pos.le
        _ = 9 / 8192 * (u ^ 8 * (n : ℝ)) := h2
    have hbv : (b - v) ^ 8 = u ^ 8 / 256 := by
      have hsub : b - v = u / 2 := by
        dsimp only [b, u]
        ring
      rw [hsub, div_pow]
      norm_num
    rw [hbv]
    nlinarith [show 0 ≤ u ^ 8 by positivity, show 0 ≤ u ^ 8 * (n : ℝ) by positivity]
  have hb_exp : b ≤ Real.exp (-(u / 2)) := by linarith [Real.add_one_le_exp (-(u / 2))]
  calc p n ≤ p M := antitone_nat_of_succ_le hmono hMn
    _ ≤ b ^ M := hpM
    _ ≤ (Real.exp (-(u / 2))) ^ M := pow_le_pow_left₀ hb_pos.le hb_exp M
    _ = Real.exp ((M : ℝ) * -(u / 2)) := (Real.exp_natCast_mul M (-(u / 2))).symm
    _ ≤ Real.exp (-(u * t)) := Real.exp_le_exp.mpr (by nlinarith)

/-- **Prefactor-free exponential bound from the 1/8-root recursion**:
if `0 ≤ v ≤ 1`, `1 ≤ C`, `1 ≤ L`, and `p` satisfies the 1/8-root coordinate step recurrence,
then `p n ≤ Real.exp (-((1 - v) ^ 9 * (n : ℝ) / (8192 * C ^ 8 * L)))`. -/
theorem le_exp_of_rpow_step (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + C * (((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m)) ^ ((1 : ℝ) / 8))) :
    p n ≤ Real.exp (-((1 - v) ^ 9 * (n : ℝ) / (8192 * C ^ 8 * L))) := by
  set u := 1 - v
  set t := u ^ 8 * (n : ℝ) / (8192 * C ^ 8 * L)
  have hexp_eq : -(u ^ 9 * (n : ℝ) / (8192 * C ^ 8 * L)) = -(u * t) := by
    dsimp only [u, t]
    ring
  rw [hexp_eq]
  rcases eq_or_lt_of_le (sub_nonneg.mpr hv1 : 0 ≤ u) with hu0 | hu_pos
  · have hu0' : u = 0 := hu0.symm
    rw [hu0', zero_mul, neg_zero, Real.exp_zero]
    exact le_one_of_step_antitone hp0 hmono n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [t, hp0]
  by_cases ht1 : t ≤ 1
  · have hp1 : p 1 ≤ 1 - u := by
      have h0 := hstep 0 hn
      simp only [hp0, Nat.cast_zero, zero_mul, div_one, Real.log_one, add_zero, zero_div,
        Real.zero_rpow (by norm_num : (1 : ℝ) / 8 ≠ 0), mul_zero, add_zero, one_mul] at h0
      linarith
    have hpn1 : p n ≤ p 1 := antitone_nat_of_succ_le hmono hn
    have hexp1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    exact hpn1.trans (hp1.trans (hexp1.trans (Real.exp_le_exp.mpr (by nlinarith))))
  exact le_exp_of_rpow_step_large hv0 hC hL hp0 hnn hmono hstep hu_pos (not_le.mp ht1)

end Recursion

section Chain

variable {X Y A B ι κ : Type*} {n : ℕ}
  [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem exists_quantumWinProbOn_chain [Finite X] [Finite Y]
    (G : TwoProverGame X Y A B) (α : I) (n : ℕ)
    (S : QuantumStrategy (Fin n → Option X) (Fin n → Option Y) (Fin n → A) (Fin n → B) ι κ)
    (hα : 0 < (α : ℝ)) {v : ℝ}
    (hv : ∀ T : QuantumStrategy (Option X) (Option Y) A B ι κ,
      (G.anchored α).quantumWinProb T ≤ v) :
    let L := max (Real.log ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))) 1
    ∃ p : ℕ → ℝ, p 0 = 1 ∧ p n = ((G.anchored α).pow n).quantumWinProb S ∧
      (∀ m, 0 ≤ p m) ∧ (∀ m, p (m + 1) ≤ p m) ∧
      ∀ m < n, p (m + 1) ≤
        p m * (v + (anchoredStepConst / (α : ℝ) ^ 2) *
          (((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m)) ^ ((1 : ℝ) / 8)) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  intro L
  let next (C : Finset (Fin n)) : Finset (Fin n) :=
    if hC : C.card < n then
      insert (exists_quantumWinProbOn_insert_le G α C S hα hC hv).choose C
    else C
  let seq (m : ℕ) : Finset (Fin n) := next^[m] ∅
  have hnext_card (C : Finset (Fin n)) (hC : C.card < n) : (next C).card = C.card + 1 := by
    dsimp only [next]
    rw [dite_eq_left hC]
    exact Finset.card_insert_of_notMem
      (exists_quantumWinProbOn_insert_le G α C S hα hC hv).choose_spec.1
  have hcard : ∀ m ≤ n, (seq m).card = m := by
    intro m hm
    induction m with
    | zero => simp [seq]
    | succ k ih =>
      have hk : (seq k).card < n := by
        rw [ih (by omega)]
        omega
      rw [show seq (k + 1) = next (seq k) from Function.iterate_succ_apply' next k ∅,
        hnext_card (seq k) hk, ih (by omega)]
  have hseq_n : seq n = Finset.univ :=
    Finset.eq_univ_of_card (seq n) ((hcard n le_rfl).trans (Fintype.card_fin n).symm)
  have hpn_eq : quantumWinProbOn G α (seq n) S = ((G.anchored α).pow n).quantumWinProb S := by
    rw [hseq_n, quantumWinProbOn_univ]
  refine ⟨fun m => quantumWinProbOn G α (seq m) S, quantumWinProbOn_empty G α S, hpn_eq,
    fun _ => quantumWinProbOn_nonneg G α _ S, fun m => ?_, fun m hm => ?_⟩
  · dsimp only
    rw [show seq (m + 1) = next (seq m) from Function.iterate_succ_apply' next m ∅]
    refine quantumWinProbOn_anti G α S ?_
    dsimp only [next]
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Subset.rfl
  · dsimp only
    have hcm : (seq m).card = m := hcard m hm.le
    have hlt : (seq m).card < n := hcm.symm ▸ hm
    have hspec := (exists_quantumWinProbOn_insert_le G α (seq m) S hα hlt hv).choose_spec.2
    rw [show seq (m + 1) = next (seq m) from Function.iterate_succ_apply' next m ∅]
    dsimp only [next]
    rw [dite_eq_left hlt]
    refine hspec.trans_eq ?_
    rw [hcm, Nat.cast_sub hm.le]
    have hnum_nn : 0 ≤ ((m : ℝ) * L + Real.log (1 / quantumWinProbOn G α (seq m) S)) /
        ((n : ℝ) - m) := by
      have hlog : 0 ≤ Real.log (1 / quantumWinProbOn G α (seq m) S) := by
        by_cases h0 : quantumWinProbOn G α (seq m) S = 0
        · simp [h0]
        · exact Real.log_nonneg ((one_le_div (lt_of_le_of_ne (quantumWinProbOn_nonneg G α _ S)
            (Ne.symm h0))).mpr (quantumWinProbOn_le_one G α _ S))
      exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (zero_le_one.trans (le_max_right _ _))) hlog) (sub_nonneg.mpr (Nat.cast_le.mpr hm.le))
    have hα_rpow : ((α : ℝ) ^ 16) ^ ((1 : ℝ) / 8) = (α : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le]
      norm_num
    rw [← div_div, Real.div_rpow hnum_nn (by positivity), hα_rpow, div_mul_eq_mul_div,
      mul_div_assoc]

/-- **Dimension-preserving anchored parallel repetition bound** for a repeated strategy `S` on
local Hilbert spaces `(ι, κ)`: if every single-round strategy for `G.anchored α` on `(ι, κ)`
wins with probability at most `v ∈ [0, 1]`, then `S` wins `(G.anchored α).pow n` with probability
at most `exp (-((α¹⁶ * (1 - v)⁹ * n) / (8192 * 4096⁸ * max (log (|A| |B|)) 1)))`. -/
theorem quantumWinProb_anchored_pow_le_of_le [Finite X] [Finite Y]
    (G : TwoProverGame X Y A B) (α : I) (n : ℕ)
    (S : QuantumStrategy (Fin n → Option X) (Fin n → Option Y) (Fin n → A) (Fin n → B) ι κ)
    (hα : 0 < (α : ℝ)) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hv : ∀ T : QuantumStrategy (Option X) (Option Y) A B ι κ,
      (G.anchored α).quantumWinProb T ≤ v) :
    ((G.anchored α).pow n).quantumWinProb S ≤
      Real.exp (-((α : ℝ) ^ 16 * (1 - v) ^ 9 * (n : ℝ) /
        (8192 * anchoredStepConst ^ 8 *
          max (Real.log ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))) 1))) := by
  obtain ⟨p, hp0, hpn, hnn, hmono, hstep⟩ := exists_quantumWinProbOn_chain G α n S hα hv
  have hC1 : 1 ≤ anchoredStepConst / (α : ℝ) ^ 2 := by
    rw [anchoredStepConst, one_le_div (sq_pos_of_pos hα)]
    have hα1 : (α : ℝ) ≤ 1 := α.property.2
    nlinarith
  have hdecay := le_exp_of_rpow_step hv0 hv1 hC1 (le_max_right _ _) hp0 hnn hmono hstep
  rw [← hpn]
  refine hdecay.trans_eq (congrArg Real.exp ?_)
  field_simp [hα.ne']

end Chain

end Cslib.PCP.AnchoredDependency
