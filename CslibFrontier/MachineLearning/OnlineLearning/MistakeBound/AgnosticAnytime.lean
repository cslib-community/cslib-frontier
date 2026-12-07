/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Agnostic
import CslibFrontier.MachineLearning.OnlineLearning.DoublingTrick
import CslibFrontier.Probability.HoeffdingStep
import CslibFrontier.Probability.PMF
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp, anytime, and adaptive-adversary agnostic online learning

`CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Agnostic` proves the fixed-horizon
oblivious Littlestone upper bound `2 √(T d log (T + 1))` using the general `[-1, 1]` Hedge bound
`expectedMistakes_hedgeLearner_le`. This module completes the upper-bound side of
[BenDavidPalShalevShwartz2009, §1.1, eq. (1) and Theorem 1; §3.1, Theorem 11; §3.2, Algorithm 4]
and proves the unknown-horizon and adaptive-adversary extensions noted in
[BenDavidPalShalevShwartz2009, §6]:

1. **Hoeffding–Hedge `√(T log N / 2)` bound** (`expectedMistakes_hedgeLearner_half_sqrt_le`):
   applying Hoeffding's centered MGF bound (`Cslib.Probability.PMF.sum_mul_exp_sub_mean_le`,
   [Hoeffding1963]) to `[0, 1]`-valued expert losses yields
   `log (∑ j, p t j * exp (-η ℓ t j)) ≤ -η ⟨p t, ℓ t⟩ + η ^ 2 / 8` for every `η > 0`. Tuning
   `η = √(8 log N / T)` gives expected regret at most `√(T log N / 2)` for every horizon `T` and
   every nonempty finite expert set, without requiring `log N ≤ T`
   ([BenDavidPalShalevShwartz2009, §3.1, Algorithm 2 and Theorem 11]).
2. **Finite-class and sharp Littlestone bounds** (`agnosticFinite`, `agnosticSOASharp`):
   instantiating Hoeffding–Hedge on a finite concept class `C` gives the `√(T log |C| / 2)` branch
   of [BenDavidPalShalevShwartz2009, §1.1, eq. (1) and Theorem 1]
   (`expectedMistakes_agnosticFinite_le`), and instantiating it on the SOA flip-experts gives
   `√(T d log (T + 1) / 2)` (`expectedMistakes_agnosticSOASharp_le`), matching the `√(½)` constant
   of [BenDavidPalShalevShwartz2009, §1.1, Theorem 1; §3.2, Algorithm 4] while using the
   `(T + 1) ^ d` expert bound of `card_flipSets_le` so that the theorem holds for every `T : ℕ`.
3. **Unknown-horizon doubling trick** (`doublingLearner`, `agnosticFiniteAnytime`,
   `agnosticSOAAnytime`): partitioning rounds `t = 0, 1, 2, …` into epochs `k = Nat.log 2 (t + 1)`
   of length `2 ^ k` starting at `2 ^ k - 1` turns any horizon-tuned learner family with regret
   `A B * √B` (for a monotone rate `A`) into a single horizon-free learner with regret
   `(2 + √2) * A T * √T` for every `T = S.length` (`expectedMistakes_doublingLearner_le`),
   following the geometric doubling reduction of [BenDavidPalShalevShwartz2009, §6] and
   [BlumMansour2007AGT, §4.3.2 note, p. 85, and §4.3.3 footnote 1, p. 87]. This yields anytime
   regret `(√2 + 1) √(T log |C|)` for finite classes (`expectedMistakes_agnosticFiniteAnytime_le`)
   and `(√2 + 1) √(T d log (T + 1))` for classes of Littlestone dimension at most `d`
   (`expectedMistakes_agnosticSOAAnytime_le`).
4. **Adaptive (non-oblivious) adversaries** (`AdaptiveAdversary`, `AdaptiveAdversary.play`): an
   adaptive adversary chooses `(x_t, y_t)` from the full past transcript of `(x_s, ŷ_s, y_s)` —
   including the learner's realized past predictions `ŷ_s` — before the learner draws `ŷ_t`.
   Because a `RandomizedLearner` conditions only on the observed `(x_s, y_s)` history, the expected
   actual mistakes under adaptive play equal the expectation of `expectedMistakes` over the induced
   transcript law (`adaptive_expectedMistakes_eq`). Consequently, any oblivious pointwise regret
   bound transfers without constant loss to expected regret against the best concept in hindsight
   under arbitrary adaptive adversaries (`adaptive_regret_le_of_oblivious`,
   [BenDavidPalShalevShwartz2009, §6]), instantiated for all four learners above.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.agnosticFinite`: Hoeffding-tuned Hedge over a
  finite concept class.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.agnosticSOASharp`: Hoeffding-tuned agnostic
  SOA with the sharp `√(½)` constant.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.doublingLearner`: the doubling-trick
  meta-learner for unknown horizons.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.agnosticFiniteAnytime`,
  `Cslib.MachineLearning.OnlineLearning.MistakeBound.agnosticSOAAnytime`: horizon-free anytime
  agnostic learners.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.AdaptiveAdversary`,
  `Cslib.MachineLearning.OnlineLearning.MistakeBound.AdaptiveAdversary.play`,
  `Cslib.MachineLearning.OnlineLearning.MistakeBound.optMistakes`: adaptive adversaries, their
  joint play law with a randomized learner, and the best-in-hindsight mistake count.

## Main results

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_hedgeLearner_half_sqrt_le`:
  Hoeffding–Hedge regret `√(T log N / 2)` for `[0, 1]`-valued losses.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_agnosticFinite_le`,
  `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_agnosticSOASharp_le`: sharp
  fixed-horizon finite-class and Littlestone agnostic bounds.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_doublingLearner_le`,
  `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_agnosticFiniteAnytime_le`,
  `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_agnosticSOAAnytime_le`:
  unknown-horizon anytime regret bounds via doubling.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.adaptive_expectedMistakes_eq`,
  `Cslib.MachineLearning.OnlineLearning.MistakeBound.adaptive_regret_le_of_oblivious`: zero-loss
  oblivious-to-adaptive regret transfer, with instantiations for all four learners.

## References

* [S. Ben-David, D. Pál, S. Shalev-Shwartz, *Agnostic online
  learning*][BenDavidPalShalevShwartz2009]
* [A. Blum and Y. Mansour, *Learning, Regret Minimization, and Equilibria*][BlumMansour2007AGT]
* [Y. Freund, R. E. Schapire, *A decision-theoretic generalization of on-line learning and an
  application to boosting*][FreundSchapire1997]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.MistakeBound

open PACLearning (ConceptClass)
open Finset
open scoped BigOperators

variable {α : Type*}

/-! ### Hoeffding-sharpened Hedge bound `√(T log N / 2)` -/

section HoeffdingHedge

private theorem hedge_regret_le_hoeffding {ι : Type*} [Fintype ι] [Nonempty ι]
    {ℓ : ℕ → ι → ℝ} {T : ℕ} {η : ℝ} (hη : 0 < η)
    (hℓ : ∀ s < T, ∀ j, ℓ s j ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    ∑ t ∈ range T, ∑ j, Experts.prob (Experts.hedgeFactor η) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + η * (T : ℝ) / 8 + Real.log (Fintype.card ι) / η := by
  have hφ : ∀ s < T, ∀ j, 0 < Experts.hedgeFactor η (ℓ s j) := fun _ _ _ => by
    rw [Experts.hedgeFactor_apply]
    exact Real.exp_pos _
  have hmaster := Experts.sum_log_le_log_card_add hφ i
  simp only [Experts.hedgeFactor_apply, Real.log_exp] at hmaster
  have hstep : ∀ t ∈ range T,
      Real.log (∑ j, Experts.prob (Experts.hedgeFactor η) ℓ t j * Real.exp (-(η * ℓ t j))) ≤
        -(η * ∑ j, Experts.prob (Experts.hedgeFactor η) ℓ t j * ℓ t j) + η ^ 2 / 8 := by
    intro t ht
    have ht' : t < T := mem_range.mp ht
    have hφt : ∀ s < t, ∀ j, 0 < Experts.hedgeFactor η (ℓ s j) := fun s hs => hφ s (by omega)
    let p : ι → ℝ := fun j => Experts.prob (Experts.hedgeFactor η) ℓ t j
    let q : PMF ι := PMF.ofFintype (fun j => ENNReal.ofReal (p j))
      (sum_ofReal_prob_hedgeFactor η ℓ t)
    have hq : ∀ j, (q j).toReal = p j := fun j => by
      simp only [q, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal (Experts.prob_nonneg hφt j)
    have hhoeff := Cslib.Probability.PMF.sum_mul_exp_sub_mean_le q (ℓ t) (a := 0) (b := 1)
      (fun j _ => hℓ t ht' j) (-η)
    simp_rw [hq] at hhoeff
    set μ : ℝ := ∑ j, p j * ℓ t j
    have hmul := mul_le_mul_of_nonneg_left hhoeff (Real.exp_pos (-(η * μ))).le
    have hlhs : Real.exp (-(η * μ)) * ∑ j, p j * Real.exp (-η * (ℓ t j - μ)) =
        ∑ j, p j * Real.exp (-(η * ℓ t j)) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    have hrhs : Real.exp (-(η * μ)) * Real.exp ((-η) ^ 2 * (1 - 0) ^ 2 / 8) =
        Real.exp (-(η * μ) + η ^ 2 / 8) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hlhs, hrhs] at hmul
    have hpos : 0 < ∑ j, p j * Real.exp (-(η * ℓ t j)) := by
      have hsum := Experts.sum_prob_mul_pos (φ := Experts.hedgeFactor η) (t := t)
        (fun s hs => hφ s (by omega))
      simpa only [Experts.hedgeFactor_apply] using hsum
    exact (Real.log_le_log hpos hmul).trans_eq (Real.log_exp _)
  have hsum_step := sum_le_sum hstep
  rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum_step
  rw [sum_neg_distrib, ← mul_sum] at hmaster
  refine le_of_mul_le_mul_left ?_ hη
  rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne']
  nlinarith

private theorem sqrt_eight_div_mul_add_div {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    √(8 * L / T) * T / 8 + L / √(8 * L / T) = √(T * L / 2) := by
  have h8LT : 0 < 8 * L / T := by positivity
  have hs : 0 < √(8 * L / T) := Real.sqrt_pos.mpr h8LT
  have hsq1 : √(8 * L / T) ^ 2 = 8 * L / T := Real.sq_sqrt h8LT.le
  have hsq2 : √(T * L / 2) ^ 2 = T * L / 2 := Real.sq_sqrt (by positivity)
  have hnonneg : 0 ≤ √(8 * L / T) * T / 8 + L / √(8 * L / T) := by positivity
  have hEq : (√(8 * L / T) * T / 8 + L / √(8 * L / T)) ^ 2 = √(T * L / 2) ^ 2 := by
    rw [hsq2]
    field_simp [hs.ne', hT.ne']
    rw [hsq1]
    field_simp [hT.ne']
    ring
  have h := congrArg Real.sqrt hEq
  rwa [Real.sqrt_sq hnonneg, Real.sqrt_sq (Real.sqrt_nonneg _)] at h

/-- **Hoeffding-sharpened regret of Hedge over deterministic experts**
[BenDavidPalShalevShwartz2009, §3.1, Algorithm 2 and Theorem 11][FreundSchapire1997][Hoeffding1963]:
for any nonempty finite family of `N` experts and any horizon `T : ℕ`, Hedge with learning rate
`√(8 * log N / T)` incurs expected mistakes at most `mistakes (E i) S + √(T * log N / 2)` on every
labelled sequence `S` of length at most `T`, with no `log N ≤ T` side condition. -/
theorem expectedMistakes_hedgeLearner_half_sqrt_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (E : ι → OnlineLearner α Bool) {T : ℕ} (S : List (α × Bool)) (hS : S.length ≤ T) (i : ι) :
    expectedMistakes (hedgeLearner (√(8 * Real.log (Fintype.card ι) / T)) E) S ≤
      mistakes (E i) S + √((T : ℝ) * Real.log (Fintype.card ι) / 2) := by
  rw [expectedMistakes_hedgeLearner, mistakes_eq_sum_expertLoss,
    Finset.sum_subset (Finset.range_subset_range.mpr hS)
      (fun t _ ht => by simp [expertLoss_eq_zero_of_le E S (by simpa using ht)]),
    Finset.sum_subset (Finset.range_subset_range.mpr hS)
      (fun t _ ht => expertLoss_eq_zero_of_le E S (by simpa using ht) i)]
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp
  rcases Nat.lt_or_eq_of_le (Fintype.card_pos (α := ι)) with h2 | h1
  · have hL : 0 < Real.log (Fintype.card ι) := Real.log_pos (by exact_mod_cast h2)
    have hT : (0 : ℝ) < T := by exact_mod_cast hTpos
    have hη : 0 < √(8 * Real.log (Fintype.card ι) / T) := Real.sqrt_pos.mpr (by positivity)
    have hreg := hedge_regret_le_hoeffding (T := T) hη (fun s _ j => expertLoss_mem_Icc E S s j) i
    rw [add_assoc, sqrt_eight_div_mul_add_div hL hT] at hreg
    exact hreg
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    have hlog : Real.log (Fintype.card ι) = 0 := by rw [← h1, Nat.cast_one, Real.log_one]
    simp only [hlog, mul_zero, zero_div, Real.sqrt_zero, add_zero]
    refine le_of_eq (sum_congr rfl fun t _ => ?_)
    have hpos : ∀ s < t, ∀ k, 0 < Experts.hedgeFactor 0 (expertLoss E S s k) := fun _ _ _ => by
      rw [Experts.hedgeFactor_apply]
      exact Real.exp_pos _
    have hp := Experts.sum_prob (ι := ι) (φ := Experts.hedgeFactor 0) (ℓ := expertLoss E S) hpos
    rw [Fintype.sum_subsingleton _ i] at hp ⊢
    rw [hp, one_mul]

end HoeffdingHedge

/-! ### Finite-class and sharp Littlestone fixed-horizon learners -/

section FixedHorizon

/-- **Agnostic Hedge for a finite concept class** [BenDavidPalShalevShwartz2009, §1.1, eq. (1) and
Theorem 1; §3.1, Algorithm 2 and Theorem 11]: runs Hedge with Hoeffding-optimal learning rate
`√(8 * log |C| / T)` over the concepts of `C` as constant experts. -/
noncomputable def agnosticFinite (C : ConceptClass α Bool) [Fintype C] [Nonempty C]
    (T : ℕ) : RandomizedLearner α :=
  hedgeLearner (√(8 * Real.log (Fintype.card C) / T)) fun c : C => fun _ x => c.val x

/-- **Finite-class agnostic online learning bound** [BenDavidPalShalevShwartz2009, §1.1, eq. (1)
and Theorem 1; §3.1, Theorem 11]: for any nonempty finite concept class `C` and horizon `T`,
`agnosticFinite C T` incurs at most `√(T * log |C| / 2)` expected regret against every `c ∈ C` on
every labelled sequence `S` of length at most `T`. -/
theorem expectedMistakes_agnosticFinite_le {C : ConceptClass α Bool} [Fintype C] [Nonempty C]
    {T : ℕ} (S : List (α × Bool)) (hS : S.length ≤ T) {c : α → Bool} (hc : c ∈ C) :
    expectedMistakes (agnosticFinite C T) S ≤
      (S.countP fun p => c p.1 ≠ p.2) + √((T : ℝ) * Real.log (Fintype.card C) / 2) := by
  have h := expectedMistakes_hedgeLearner_half_sqrt_le
    (fun f : C => (fun _ x => f.val x : OnlineLearner α Bool)) S hS ⟨c, hc⟩
  simpa only [agnosticFinite, mistakes, mistakesFrom_classifier] using h

/-- **Hoeffding-sharpened agnostic SOA** [BenDavidPalShalevShwartz2009, §3.2, Algorithm 4]:
runs Hedge with learning rate `√(8 * log |flipSets T d| / T)` over the SOA flip-experts. -/
noncomputable def agnosticSOASharp (C : ConceptClass α Bool) (T d : ℕ) :
    RandomizedLearner α :=
  hedgeLearner (√(8 * Real.log (Fintype.card (flipSets T d)) / T))
    fun I : flipSets T d => flipExpert (soa C) I

/-- **Sharp Littlestone-dimension agnostic online learning bound**
[BenDavidPalShalevShwartz2009, §1.1, Theorem 1; §3.2, Algorithm 4]: if `littlestoneDim C ≤ d`,
then on every labelled sequence `S` of at most `T` rounds, `agnosticSOASharp C T d` makes at most
`√(T * d * log (T + 1) / 2)` more expected mistakes than any concept `c ∈ C`. -/
theorem expectedMistakes_agnosticSOASharp_le {C : ConceptClass α Bool} {d : ℕ}
    (hC : littlestoneDim C ≤ d) {T : ℕ} (S : List (α × Bool)) (hS : S.length ≤ T)
    {c : α → Bool} (hc : c ∈ C) :
    expectedMistakes (agnosticSOASharp C T d) S ≤
      (S.countP fun p => c p.1 ≠ p.2) + √((T : ℝ) * d * Real.log (T + 1) / 2) := by
  have hI := mistakeRounds_soa_mem_flipSets hC S hS hc
  have hNpos : (0 : ℝ) < Fintype.card (flipSets T d) := by exact_mod_cast Fintype.card_pos
  have hNd : Real.log (Fintype.card (flipSets T d)) ≤ d * Real.log (T + 1) :=
    (Real.log_le_log hNpos (by
      rw [Fintype.card_coe]
      exact_mod_cast card_flipSets_le T d)).trans_eq (Real.log_pow _ _)
  have h := expectedMistakes_hedgeLearner_half_sqrt_le
    (fun I : flipSets T d => flipExpert (soa C) I) S hS ⟨_, hI⟩
  rw [mistakes_flipExpert_mistakeRounds] at h
  refine h.trans (add_le_add_right ?_ _)
  rw [mul_assoc (T : ℝ)]
  gcongr

end FixedHorizon

/-! ### Doubling trick for unknown horizons -/

section DoublingTrick

/-- **Doubling-trick meta-learner** for unknown horizons [BenDavidPalShalevShwartz2009, §6]
[BlumMansour2007AGT, §4.3.2 note, p. 85, and §4.3.3 footnote 1, p. 87]: partitions rounds
`t = 0, 1, 2, …` into epochs `k = Nat.log 2 (t + 1)` of length `2 ^ k` starting at `2 ^ k - 1`,
running `L (2 ^ k)` fresh on the current epoch's history `h.drop (2 ^ k - 1)`. -/
noncomputable def doublingLearner (L : ℕ → RandomizedLearner α) :
    RandomizedLearner α := fun h x =>
  let k := Nat.log 2 (h.length + 1)
  L (2 ^ k) (h.drop (2 ^ k - 1)) x

/-- On any history `h` whose length lies in epoch `k` (`2 ^ k - 1 ≤ h.length < 2 ^ (k + 1) - 1`),
`doublingLearner L` evaluates `L (2 ^ k)` on the current epoch's history `h.drop (2 ^ k - 1)`. -/
theorem doublingLearner_epoch (L : ℕ → RandomizedLearner α) {k : ℕ}
    {h : List (α × Bool)} (hlo : 2 ^ k - 1 ≤ h.length) (hhi : h.length < 2 ^ (k + 1) - 1)
    (x : α) :
    doublingLearner L h x = L (2 ^ k) (h.drop (2 ^ k - 1)) x := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hr : h.length - (2 ^ k - 1) < 2 ^ k := by
    rw [pow_succ] at hhi
    omega
  have hlog : Nat.log 2 (h.length + 1) = k := by
    simpa only [Nat.add_sub_of_le hlo] using Experts.epoch_log_eq hr
  simp only [doublingLearner, hlog]

private def epochSlice (S : List (α × Bool)) (k : ℕ) : List (α × Bool) :=
  (S.drop (2 ^ k - 1)).take (2 ^ k)

private theorem length_epochSlice_le (S : List (α × Bool)) (k : ℕ) :
    (epochSlice S k).length ≤ 2 ^ k := by
  simp [epochSlice]

private theorem sum_range_eq_sum_epochSlice {M : Type*} [AddCommMonoid M]
    (S : List (α × Bool)) (hS : 0 < S.length) (f : ℕ → M) :
    ∑ t ∈ range S.length, f t =
      ∑ k ∈ range (Nat.log 2 S.length + 1),
        ∑ j ∈ range (epochSlice S k).length, f (2 ^ k - 1 + j) := by
  set K := Nat.log 2 S.length
  have h2K : 2 ^ K ≤ S.length := Nat.pow_log_le_self 2 hS.ne'
  have hlt : S.length < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self one_lt_two S.length
  have hpowK : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have hstart : 2 ^ K - 1 ≤ S.length := by omega
  set r := S.length - (2 ^ K - 1)
  have hr : r ≤ 2 ^ K := by
    rw [pow_succ] at hlt
    omega
  have hlen_lt : ∀ k ∈ range K, (epochSlice S k).length = 2 ^ k := fun k hk => by
    have hk' : k < K := mem_range.mp hk
    have hpow : 2 ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hk'
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ] at hpow
    simp only [epochSlice, List.length_take, List.length_drop]
    omega
  have hlen_K : (epochSlice S K).length = r := by
    simp only [epochSlice, List.length_take, List.length_drop]
    omega
  rw [show S.length = (2 ^ K - 1) + r from (Nat.add_sub_of_le hstart).symm,
    sum_range_add, Experts.sum_range_epoch_decomp, sum_range_succ, hlen_K]
  congr 1
  exact sum_congr rfl fun k hk => by rw [hlen_lt k hk]

private theorem expectedMistakes_doublingLearner (L : ℕ → RandomizedLearner α)
    (S : List (α × Bool)) (hS : 0 < S.length) :
    expectedMistakes (doublingLearner L) S =
      ∑ k ∈ range (Nat.log 2 S.length + 1), expectedMistakes (L (2 ^ k)) (epochSlice S k) := by
  let f : ℕ → ℝ := fun t =>
    if ht : t < S.length then (doublingLearner L (S.take t) S[t].1 (!S[t].2)).toReal else 0
  have hlhs : expectedMistakes (doublingLearner L) S = ∑ t ∈ range S.length, f t := by
    rw [expectedMistakes_eq, sum_range]
    refine sum_congr rfl fun t _ => ?_
    simp only [f, t.isLt, ↓reduceDIte]
    rfl
  rw [hlhs, sum_range_eq_sum_epochSlice S hS f]
  refine sum_congr rfl fun k _ => ?_
  rw [expectedMistakes_eq, sum_range]
  refine sum_congr rfl fun j _ => ?_
  have hj : j.val < (epochSlice S k).length := j.isLt
  have hjlen : j.val < 2 ^ k ∧ 2 ^ k - 1 + j.val < S.length := by
    simp only [epochSlice, List.length_take, List.length_drop, lt_min_iff] at hj
    omega
  have htake : (S.take (2 ^ k - 1 + j.val)).drop (2 ^ k - 1) = (epochSlice S k).take j.val := by
    simp only [epochSlice, List.take_take, min_eq_left hjlen.1.le, List.drop_take,
      Nat.add_sub_cancel_left]
  have hlen : (S.take (2 ^ k - 1 + j.val)).length = 2 ^ k - 1 + j.val :=
    List.length_take_of_le hjlen.2.le
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hhi : (S.take (2 ^ k - 1 + j.val)).length < 2 ^ (k + 1) - 1 := by
    rw [hlen, pow_succ]
    omega
  have hget : (epochSlice S k)[j.val]'hj = S[2 ^ k - 1 + j.val]'hjlen.2 := by
    simp only [epochSlice, List.getElem_take, List.getElem_drop]
  simp only [f, hjlen.2, ↓reduceDIte, doublingLearner_epoch L (by omega) hhi, htake]
  exact congrArg (fun p => (L (2 ^ k) ((epochSlice S k).take j.val) p.1 (!p.2)).toReal) hget.symm

private theorem countP_eq_sum_epochSlice (p : α × Bool → Bool) (S : List (α × Bool))
    (hS : 0 < S.length) :
    S.countP p = ∑ k ∈ range (Nat.log 2 S.length + 1), (epochSlice S k).countP p := by
  have hcount : ∀ L : List (α × Bool),
      L.countP p = ∑ t ∈ range L.length, (L[t]?.map fun x => if p x then 1 else 0).getD 0 := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.countP_cons, ih, List.length_cons, sum_range_succ']
      simp
  rw [hcount S, sum_range_eq_sum_epochSlice S hS]
  refine sum_congr rfl fun k _ => ?_
  rw [hcount (epochSlice S k)]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < (epochSlice S k).length := mem_range.mp hj
  have hj2 : j < 2 ^ k := hj'.trans_le (length_epochSlice_le S k)
  simp [epochSlice, List.getElem?_take_of_lt hj2]

/-- **General doubling-trick regret bound** [BenDavidPalShalevShwartz2009, §6]
[BlumMansour2007AGT, §4.3.2 note, p. 85, and §4.3.3 footnote 1, p. 87]: if each epoch learner
`L B` has regret at most `A B * √B` against `c` on sequences of length at most `B` (for a monotone
rate `A`), then `doublingLearner L` has regret at most `(2 + √2) * A S.length * √S.length` on every
sequence `S` of unknown length. -/
theorem expectedMistakes_doublingLearner_le {L : ℕ → RandomizedLearner α} {A : ℕ → ℝ}
    (hAmono : Monotone A) {c : α → Bool}
    (hL : ∀ B (S' : List (α × Bool)), S'.length ≤ B →
      expectedMistakes (L B) S' ≤ (S'.countP fun p => c p.1 ≠ p.2) + A B * √(B : ℝ))
    (S : List (α × Bool)) :
    expectedMistakes (doublingLearner L) S ≤
      (S.countP fun p => c p.1 ≠ p.2) + (2 + √2) * A S.length * √(S.length : ℝ) := by
  rcases Nat.eq_zero_or_pos S.length with h0 | hpos
  · rcases List.eq_nil_of_length_eq_zero h0 with rfl
    simp
  have hA : 0 ≤ A S.length := by
    have h0 := hL S.length [] (Nat.zero_le _)
    rw [expectedMistakes_nil, List.countP_nil, Nat.cast_zero, zero_add] at h0
    exact nonneg_of_mul_nonneg_left h0 (Real.sqrt_pos.mpr (by exact_mod_cast hpos))
  set K : ℕ := Nat.log 2 S.length
  have h2K : 2 ^ K ≤ S.length := Nat.pow_log_le_self 2 hpos.ne'
  rw [expectedMistakes_doublingLearner L S hpos,
    countP_eq_sum_epochSlice (fun p => decide (c p.1 ≠ p.2)) S hpos, Nat.cast_sum]
  calc ∑ k ∈ range (K + 1), expectedMistakes (L (2 ^ k)) (epochSlice S k)
      ≤ ∑ k ∈ range (K + 1),
          (((epochSlice S k).countP fun p => c p.1 ≠ p.2 : ℕ) +
            A (2 ^ k) * √((2 ^ k : ℕ) : ℝ)) :=
        sum_le_sum fun k _ => hL (2 ^ k) (epochSlice S k) (length_epochSlice_le S k)
    _ = (∑ k ∈ range (K + 1), ((epochSlice S k).countP fun p => c p.1 ≠ p.2 : ℝ)) +
          ∑ k ∈ range (K + 1), A (2 ^ k) * √((2 ^ k : ℕ) : ℝ) := sum_add_distrib
    _ ≤ (∑ k ∈ range (K + 1), ((epochSlice S k).countP fun p => c p.1 ≠ p.2 : ℝ)) +
          ∑ k ∈ range (K + 1), A S.length * √((2 ^ k : ℕ) : ℝ) := by
        refine add_le_add_right (sum_le_sum fun k hk => ?_) _
        have hkK : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have h2k : 2 ^ k ≤ S.length := (Nat.pow_le_pow_right (by norm_num) hkK).trans h2K
        exact mul_le_mul_of_nonneg_right (hAmono h2k) (Real.sqrt_nonneg _)
    _ = (∑ k ∈ range (K + 1), ((epochSlice S k).countP fun p => c p.1 ≠ p.2 : ℝ)) +
          A S.length * ∑ k ∈ range (K + 1), √((2 ^ k : ℕ) : ℝ) := by rw [← mul_sum]
    _ ≤ (∑ k ∈ range (K + 1), ((epochSlice S k).countP fun p => c p.1 ≠ p.2 : ℝ)) +
          (2 + √2) * A S.length * √(S.length : ℝ) := by
        refine add_le_add_right ?_ _
        have hsum := Experts.sum_sqrt_two_pow_le K
        have hsqrt : √((2 ^ K : ℕ) : ℝ) ≤ √(S.length : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast h2K)
        calc A S.length * ∑ k ∈ range (K + 1), √((2 ^ k : ℕ) : ℝ)
            ≤ A S.length * ((2 + √2) * √((2 ^ K : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum hA
          _ = (2 + √2) * A S.length * √((2 ^ K : ℕ) : ℝ) := by ring
          _ ≤ (2 + √2) * A S.length * √(S.length : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt (by positivity)

private theorem two_add_sqrt_two_mul_sqrt_div_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (2 + √2) * √(x / 2) * √y = (√2 + 1) * √(y * x) := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Real.sqrt_div hx, Real.sqrt_mul hy]
  field_simp [h2.ne']
  calc (2 + √2) * √x * √y = (2 + √2) * (√x * √y) := by ring
    _ = (√2 * (√2 + 1)) * (√x * √y) := by
        congr 1
        nlinarith [hsq]
    _ = √2 * √x * √y * (√2 + 1) := by ring

/-- **Unknown-horizon anytime agnostic learner for a finite concept class**
[BenDavidPalShalevShwartz2009, §6]: applies the doubling trick to `agnosticFinite C`. -/
noncomputable def agnosticFiniteAnytime (C : ConceptClass α Bool) [Fintype C]
    [Nonempty C] : RandomizedLearner α :=
  doublingLearner (agnosticFinite C)

/-- **Anytime unknown-horizon regret bound for finite concept classes**
[BenDavidPalShalevShwartz2009, §6]: for every labelled sequence `S` of arbitrary unknown length
`T = S.length`, `agnosticFiniteAnytime C` incurs expected regret at most
`(√2 + 1) * √(T * log |C|)` against every `c ∈ C`. -/
theorem expectedMistakes_agnosticFiniteAnytime_le {C : ConceptClass α Bool} [Fintype C]
    [Nonempty C] (S : List (α × Bool)) {c : α → Bool} (hc : c ∈ C) :
    expectedMistakes (agnosticFiniteAnytime C) S ≤
      (S.countP fun p => c p.1 ≠ p.2) +
        (√2 + 1) * √((S.length : ℝ) * Real.log (Fintype.card C)) := by
  have hL0 : 0 ≤ Real.log (Fintype.card C) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := C))
  have h := expectedMistakes_doublingLearner_le (L := agnosticFinite C)
    (A := fun _ => √(Real.log (Fintype.card C) / 2)) monotone_const
    (fun B S' hS' => by
      refine (expectedMistakes_agnosticFinite_le S' hS' hc).trans_eq ?_
      congr 1
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring)
    S
  exact h.trans_eq (congrArg _ (two_add_sqrt_two_mul_sqrt_div_two hL0 (Nat.cast_nonneg _)))

/-- **Unknown-horizon anytime agnostic SOA learner** [BenDavidPalShalevShwartz2009, §6]: applies the
doubling trick to `agnosticSOASharp C · d`, requiring no prior knowledge of the time horizon `T`. -/
noncomputable def agnosticSOAAnytime (C : ConceptClass α Bool) (d : ℕ) :
    RandomizedLearner α :=
  doublingLearner fun B => agnosticSOASharp C B d

/-- **Anytime unknown-horizon Littlestone agnostic regret bound**
[BenDavidPalShalevShwartz2009, §6]: if `littlestoneDim C ≤ d`, then on every labelled sequence `S`
of arbitrary unknown length `T = S.length`, `agnosticSOAAnytime C d` incurs expected regret at most
`(√2 + 1) * √(T * d * log (T + 1))` against every `c ∈ C`. -/
theorem expectedMistakes_agnosticSOAAnytime_le {C : ConceptClass α Bool} {d : ℕ}
    (hC : littlestoneDim C ≤ d) (S : List (α × Bool)) {c : α → Bool} (hc : c ∈ C) :
    expectedMistakes (agnosticSOAAnytime C d) S ≤
      (S.countP fun p => c p.1 ≠ p.2) +
        (√2 + 1) * √((S.length : ℝ) * d * Real.log (S.length + 1)) := by
  have hlog0 : ∀ B : ℕ, 0 ≤ Real.log ((B : ℝ) + 1) := fun B =>
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
  have hmono : Monotone fun B : ℕ => √((d : ℝ) * Real.log ((B : ℝ) + 1) / 2) := fun a b hab => by
    apply Real.sqrt_le_sqrt
    gcongr
  have h := expectedMistakes_doublingLearner_le (L := fun B => agnosticSOASharp C B d)
    (A := fun B => √((d : ℝ) * Real.log ((B : ℝ) + 1) / 2)) hmono
    (fun B S' hS' => by
      refine (expectedMistakes_agnosticSOASharp_le hC S' hS' hc).trans_eq ?_
      congr 1
      have harg : 0 ≤ (d : ℝ) * Real.log ((B : ℝ) + 1) / 2 :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg d) (hlog0 B)) (by norm_num)
      rw [← Real.sqrt_mul harg]
      congr 1
      ring)
    S
  refine h.trans_eq (congrArg _ ?_)
  have h0 : 0 ≤ (d : ℝ) * Real.log ((S.length : ℝ) + 1) := mul_nonneg (Nat.cast_nonneg d) (hlog0 _)
  rw [two_add_sqrt_two_mul_sqrt_div_two h0 (Nat.cast_nonneg _), mul_assoc (S.length : ℝ)]

end DoublingTrick

/-! ### Adaptive (non-oblivious) adversaries -/

section AdaptiveAdversary

/-- An **adaptive (non-oblivious) adversary** for randomized online classification
[BenDavidPalShalevShwartz2009, §1 and §6]: after observing the full past transcript
`τ : List (α × Bool × Bool)` recording `(x_s, ŷ_s, y_s)` — including the learner's realized past
predictions `ŷ_s` — it chooses the next instance `next τ` and true label `label τ` before the
learner draws its round-`t` prediction `ŷ_t`. -/
structure AdaptiveAdversary (α : Type*) where
  /-- The next instance, as a function of the full past transcript including past predictions. -/
  next : List (α × Bool × Bool) → α
  /-- The next true label, chosen from the past transcript before seeing the round-`t` coin flip. -/
  label : List (α × Bool × Bool) → Bool

/-- Strip the learner's realized predictions from an adaptive transcript, leaving the labelled
sequence of examples `(x_s, y_s)`. -/
@[expose] def transcriptExamples (τ : List (α × Bool × Bool)) : List (α × Bool) :=
  τ.map fun (x, _, y) => (x, y)

/-- The realized number of mistakes in an adaptive transcript `τ`. -/
@[expose] def transcriptMistakes (τ : List (α × Bool × Bool)) : ℕ :=
  τ.countP fun (_, pred, y) => pred ≠ y

/-- The best-in-hindsight mistake count of a concept class `C` on a labelled sequence `S`. -/
@[expose] noncomputable def optMistakes (C : ConceptClass α Bool) (S : List (α × Bool)) : ℕ :=
  sInf {m : ℕ | ∃ c ∈ C, (S.countP fun p => c p.1 ≠ p.2) = m}

/-- Every nonempty concept class attains its best-in-hindsight mistake count `optMistakes C S`. -/
theorem exists_eq_optMistakes {C : ConceptClass α Bool} (hC : C.Nonempty) (S : List (α × Bool)) :
    ∃ c ∈ C, (S.countP fun p => c p.1 ≠ p.2) = optMistakes C S := by
  obtain ⟨c₀, hc₀⟩ := hC
  exact Nat.sInf_mem (s := {m : ℕ | ∃ c ∈ C, (S.countP fun p => c p.1 ≠ p.2) = m})
    ⟨S.countP fun p => c₀ p.1 ≠ p.2, c₀, hc₀, rfl⟩

/-- `optMistakes C S` is at most the mistake count of any concept `c ∈ C` on `S`. -/
theorem optMistakes_le {C : ConceptClass α Bool} {c : α → Bool} (hc : c ∈ C)
    (S : List (α × Bool)) :
    optMistakes C S ≤ S.countP fun p => c p.1 ≠ p.2 :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- The joint distribution over `T`-round transcripts `(x_s, ŷ_s, y_s)` induced by running the
randomized learner `A` against the adaptive adversary `Adv`. -/
@[expose] noncomputable def AdaptiveAdversary.play (Adv : AdaptiveAdversary α)
    (A : RandomizedLearner α) : ℕ → PMF (List (α × Bool × Bool))
  | 0 => PMF.pure []
  | T + 1 => (Adv.play A T).bind fun τ =>
      (A (transcriptExamples τ) (Adv.next τ)).map fun b => τ ++ [(Adv.next τ, b, Adv.label τ)]

private theorem play_support_finite_and_length (Adv : AdaptiveAdversary α)
    (A : RandomizedLearner α) (T : ℕ) :
    (Adv.play A T).support.Finite ∧ ∀ τ ∈ (Adv.play A T).support, τ.length = T := by
  induction T with
  | zero =>
    rw [AdaptiveAdversary.play, PMF.support_pure]
    exact ⟨Set.finite_singleton [], fun τ hτ => by simp [Set.mem_singleton_iff.mp hτ]⟩
  | succ T ih =>
    have hsub : (Adv.play A (T + 1)).support ⊆
        ⋃ τ ∈ (Adv.play A T).support,
          {τ ++ [(Adv.next τ, false, Adv.label τ)], τ ++ [(Adv.next τ, true, Adv.label τ)]} := by
      intro τ' hτ'
      rw [AdaptiveAdversary.play, PMF.mem_support_bind_iff] at hτ'
      rcases hτ' with ⟨τ, hτ, hmap⟩
      rw [PMF.mem_support_map_iff] at hmap
      rcases hmap with ⟨b, _, rfl⟩
      refine Set.mem_biUnion hτ ?_
      cases b <;> simp
    have hfin : (Adv.play A (T + 1)).support.Finite :=
      (ih.1.biUnion fun τ _ => (Set.finite_singleton _).insert _).subset hsub
    refine ⟨hfin, fun τ' hτ' => ?_⟩
    rcases Set.mem_iUnion₂.mp (hsub hτ') with ⟨τ, hτ, hmem⟩
    have hlen := ih.2 τ hτ
    rcases hmem with rfl | rfl <;> simp [hlen]

private theorem play_eq_zero_of_notMem_toFinset (Adv : AdaptiveAdversary α)
    (A : RandomizedLearner α) (T : ℕ) {τ : List (α × Bool × Bool)}
    (hτ : τ ∉ (play_support_finite_and_length Adv A T).1.toFinset) :
    Adv.play A T τ = 0 := by
  by_contra hne
  exact hτ ((Set.Finite.mem_toFinset _).mpr ((PMF.mem_support_iff _ _).mpr hne))

private theorem play_succ_apply_append (Adv : AdaptiveAdversary α) (A : RandomizedLearner α)
    (T : ℕ) (τ : List (α × Bool × Bool)) (b : Bool) :
    Adv.play A (T + 1) (τ ++ [(Adv.next τ, b, Adv.label τ)]) =
      Adv.play A T τ * A (transcriptExamples τ) (Adv.next τ) b := by
  rw [AdaptiveAdversary.play, PMF.bind_apply, tsum_eq_single τ]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'
      have hne : τ ++ [(Adv.next τ, b, Adv.label τ)] ≠ τ ++ [(Adv.next τ, b', Adv.label τ)] := by
        intro heq
        have htail := List.append_inj_right' heq rfl
        simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and] at htail
        exact hb' htail.symm
      simp [hne]
  · intro τ₁ hτ₁
    suffices hzero :
        ((A (transcriptExamples τ₁) (Adv.next τ₁)).map
          fun b' => τ₁ ++ [(Adv.next τ₁, b', Adv.label τ₁)])
            (τ ++ [(Adv.next τ, b, Adv.label τ)]) = 0 by
      rw [hzero, mul_zero]
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro b'
    have hne : τ ++ [(Adv.next τ, b, Adv.label τ)] ≠ τ₁ ++ [(Adv.next τ₁, b', Adv.label τ₁)] :=
      fun heq => hτ₁ (List.append_inj_left' heq rfl).symm
    simp [hne]

private theorem tsum_play_eq_sum_finset (Adv : AdaptiveAdversary α) (A : RandomizedLearner α)
    (T : ℕ) (F : List (α × Bool × Bool) → ℝ) :
    ∑' τ, (Adv.play A T τ).toReal * F τ =
      ∑ τ ∈ (play_support_finite_and_length Adv A T).1.toFinset, (Adv.play A T τ).toReal * F τ :=
  tsum_eq_sum fun _ hτ => by
    rw [play_eq_zero_of_notMem_toFinset Adv A T hτ, ENNReal.toReal_zero, zero_mul]

private theorem sum_play_toReal_eq_one (Adv : AdaptiveAdversary α) (A : RandomizedLearner α)
    (T : ℕ) :
    ∑ τ ∈ (play_support_finite_and_length Adv A T).1.toFinset, (Adv.play A T τ).toReal = 1 := by
  rw [← Probability.PMF.tsum_toReal (Adv.play A T)]
  exact (tsum_eq_sum fun _ hτ => by
    rw [play_eq_zero_of_notMem_toFinset Adv A T hτ, ENNReal.toReal_zero]).symm

private theorem tsum_play_succ (Adv : AdaptiveAdversary α) (A : RandomizedLearner α) (T : ℕ)
    (F : List (α × Bool × Bool) → ℝ) :
    ∑' τ, (Adv.play A (T + 1) τ).toReal * F τ =
      ∑' τ, (Adv.play A T τ).toReal *
        ∑ b : Bool, (A (transcriptExamples τ) (Adv.next τ) b).toReal *
          F (τ ++ [(Adv.next τ, b, Adv.label τ)]) := by
  classical
  set S₀ := (play_support_finite_and_length Adv A T).1.toFinset
  set S₁ := (play_support_finite_and_length Adv A (T + 1)).1.toFinset
  let step : List (α × Bool × Bool) × Bool → List (α × Bool × Bool) :=
    fun p => p.1 ++ [(Adv.next p.1, p.2, Adv.label p.1)]
  have hinj : Function.Injective step := by
    rintro ⟨τ₁, b₁⟩ ⟨τ₂, b₂⟩ heq
    have hτ : τ₁ = τ₂ := List.append_inj_left' heq rfl
    subst hτ
    have htail := List.append_inj_right' heq rfl
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and] at htail
    rw [htail]
  let img := (S₀ ×ˢ (univ : Finset Bool)).image step
  have hsub : S₁ ⊆ img := by
    intro τ' hτ'
    have hsupp : τ' ∈ (Adv.play A (T + 1)).support := (Set.Finite.mem_toFinset _).mp hτ'
    rw [AdaptiveAdversary.play, PMF.mem_support_bind_iff] at hsupp
    rcases hsupp with ⟨τ, hτ, hmap⟩
    rw [PMF.mem_support_map_iff] at hmap
    rcases hmap with ⟨b, _, rfl⟩
    exact mem_image.mpr ⟨(τ, b), mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hτ, mem_univ b⟩,
      rfl⟩
  rw [tsum_play_eq_sum_finset Adv A (T + 1) F, tsum_play_eq_sum_finset Adv A T]
  have hext : ∑ τ' ∈ S₁, (Adv.play A (T + 1) τ').toReal * F τ' =
      ∑ τ' ∈ img, (Adv.play A (T + 1) τ').toReal * F τ' :=
    sum_subset hsub fun _ _ hnot => by
      rw [play_eq_zero_of_notMem_toFinset Adv A (T + 1) hnot, ENNReal.toReal_zero, zero_mul]
  rw [hext, sum_image (fun a _ b _ h => hinj h), sum_product]
  refine sum_congr rfl fun τ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [step, play_succ_apply_append, ENNReal.toReal_mul, mul_assoc]

private theorem expectedMistakes_append_singleton (A : RandomizedLearner α)
    (S : List (α × Bool)) (x : α) (y : Bool) :
    expectedMistakes A (S ++ [(x, y)]) = expectedMistakes A S + (A S x (!y)).toReal := by
  rw [expectedMistakes_append]
  simp [expectedMistakes_eq]

/-- **Adaptive martingale expectation identity**: against any adaptive (non-oblivious) adversary
`Adv`, the expected realized mistakes of a randomized learner `A` over `T` rounds equal the
expectation of its oblivious `expectedMistakes` evaluated on the induced example sequence. -/
theorem adaptive_expectedMistakes_eq (Adv : AdaptiveAdversary α) (A : RandomizedLearner α)
    (T : ℕ) :
    ∑' τ, (Adv.play A T τ).toReal * (transcriptMistakes τ : ℝ) =
      ∑' τ, (Adv.play A T τ).toReal * expectedMistakes A (transcriptExamples τ) := by
  induction T with
  | zero =>
    rw [tsum_eq_single [] (fun τ hτ => by simp [AdaptiveAdversary.play, hτ]),
      tsum_eq_single [] (fun τ hτ => by simp [AdaptiveAdversary.play, hτ])]
    simp [transcriptMistakes, transcriptExamples]
  | succ T ih =>
    rw [tsum_play_succ, tsum_play_succ]
    have hstepL : ∀ τ,
        (∑ b : Bool, (A (transcriptExamples τ) (Adv.next τ) b).toReal *
            (transcriptMistakes (τ ++ [(Adv.next τ, b, Adv.label τ)]) : ℝ)) =
          (transcriptMistakes τ : ℝ) +
            (A (transcriptExamples τ) (Adv.next τ) (!(Adv.label τ))).toReal := fun τ => by
      have hcnt : ∀ b : Bool,
          (transcriptMistakes (τ ++ [(Adv.next τ, b, Adv.label τ)]) : ℝ) =
            (transcriptMistakes τ : ℝ) + if b = !(Adv.label τ) then 1 else 0 := fun b => by
        simp only [transcriptMistakes, List.countP_append, List.countP_singleton, Nat.cast_add]
        cases b <;> cases Adv.label τ <;> simp
      simp_rw [hcnt, mul_add, sum_add_distrib, ← sum_mul, Probability.PMF.sum_toReal, one_mul]
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    have hstepR : ∀ τ,
        (∑ b : Bool, (A (transcriptExamples τ) (Adv.next τ) b).toReal *
            expectedMistakes A (transcriptExamples (τ ++ [(Adv.next τ, b, Adv.label τ)]))) =
          expectedMistakes A (transcriptExamples τ) +
            (A (transcriptExamples τ) (Adv.next τ) (!(Adv.label τ))).toReal := fun τ => by
      have hex : ∀ b : Bool,
          expectedMistakes A (transcriptExamples (τ ++ [(Adv.next τ, b, Adv.label τ)])) =
            expectedMistakes A (transcriptExamples τ) +
              (A (transcriptExamples τ) (Adv.next τ) (!(Adv.label τ))).toReal := fun b => by
        simp only [transcriptExamples, List.map_append, List.map_singleton]
        exact expectedMistakes_append_singleton A (transcriptExamples τ) (Adv.next τ) (Adv.label τ)
      simp_rw [hex, ← sum_mul, Probability.PMF.sum_toReal, one_mul]
    simp_rw [hstepL, hstepR]
    rw [tsum_play_eq_sum_finset Adv A T, tsum_play_eq_sum_finset Adv A T]
    simp_rw [mul_add, sum_add_distrib]
    congr 1
    simpa only [tsum_play_eq_sum_finset Adv A T] using ih

/-- **Zero-loss oblivious-to-adaptive regret transfer** [BenDavidPalShalevShwartz2009, §6]: any
randomized learner `A` satisfying an oblivious pointwise regret bound `R` against every `c ∈ C` on
`T`-round sequences achieves the same expected regret bound `R` against `optMistakes C` under every
adaptive (non-oblivious) adversary `Adv`. -/
theorem adaptive_regret_le_of_oblivious (Adv : AdaptiveAdversary α) (A : RandomizedLearner α)
    {C : ConceptClass α Bool} (hC : C.Nonempty) {T : ℕ} {R : ℝ}
    (hobl : ∀ S : List (α × Bool), S.length = T → ∀ c ∈ C,
      expectedMistakes A S ≤ (S.countP fun p => c p.1 ≠ p.2) + R) :
    ∑' τ, (Adv.play A T τ).toReal * (transcriptMistakes τ : ℝ) ≤
      (∑' τ, (Adv.play A T τ).toReal * (optMistakes C (transcriptExamples τ) : ℝ)) + R := by
  rw [adaptive_expectedMistakes_eq, tsum_play_eq_sum_finset Adv A T,
    tsum_play_eq_sum_finset Adv A T]
  set S_T := (play_support_finite_and_length Adv A T).1.toFinset
  calc ∑ τ ∈ S_T, (Adv.play A T τ).toReal * expectedMistakes A (transcriptExamples τ)
      ≤ ∑ τ ∈ S_T,
          (Adv.play A T τ).toReal * ((optMistakes C (transcriptExamples τ) : ℝ) + R) := by
        refine sum_le_sum fun τ hτ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hlen : (transcriptExamples τ).length = T := by
          rw [transcriptExamples, List.length_map]
          exact (play_support_finite_and_length Adv A T).2 τ ((Set.Finite.mem_toFinset _).mp hτ)
        obtain ⟨c, hc, hopt⟩ := exists_eq_optMistakes hC (transcriptExamples τ)
        simpa only [hopt] using hobl (transcriptExamples τ) hlen c hc
    _ = (∑ τ ∈ S_T, (Adv.play A T τ).toReal * (optMistakes C (transcriptExamples τ) : ℝ)) +
          (∑ τ ∈ S_T, (Adv.play A T τ).toReal) * R := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul]
    _ = (∑ τ ∈ S_T, (Adv.play A T τ).toReal * (optMistakes C (transcriptExamples τ) : ℝ)) + R := by
        rw [sum_play_toReal_eq_one Adv A T, one_mul]

/-- **Adaptive-adversary finite-class bound** [BenDavidPalShalevShwartz2009, §1.1, Theorem 1; §6]:
against any adaptive adversary `Adv`, `agnosticFinite C T` incurs expected regret at most
`√(T * log |C| / 2)` relative to the best concept in hindsight. -/
theorem adaptive_expectedMistakes_agnosticFinite_le (Adv : AdaptiveAdversary α)
    {C : ConceptClass α Bool} [Fintype C] [Nonempty C] (T : ℕ) :
    ∑' τ, (Adv.play (agnosticFinite C T) T τ).toReal * (transcriptMistakes τ : ℝ) ≤
      (∑' τ, (Adv.play (agnosticFinite C T) T τ).toReal *
        (optMistakes C (transcriptExamples τ) : ℝ)) + √((T : ℝ) * Real.log (Fintype.card C) / 2) :=
  adaptive_regret_le_of_oblivious Adv (agnosticFinite C T) (Set.nonempty_coe_sort.mp inferInstance)
    fun S hS _ hc => expectedMistakes_agnosticFinite_le S hS.le hc

/-- **Adaptive-adversary unknown-horizon finite-class bound** [BenDavidPalShalevShwartz2009, §6]:
against any adaptive adversary `Adv` and any unknown horizon `T`, `agnosticFiniteAnytime C` incurs
expected regret at most `(√2 + 1) * √(T * log |C|)`. -/
theorem adaptive_expectedMistakes_agnosticFiniteAnytime_le (Adv : AdaptiveAdversary α)
    {C : ConceptClass α Bool} [Fintype C] [Nonempty C] (T : ℕ) :
    ∑' τ, (Adv.play (agnosticFiniteAnytime C) T τ).toReal * (transcriptMistakes τ : ℝ) ≤
      (∑' τ, (Adv.play (agnosticFiniteAnytime C) T τ).toReal *
        (optMistakes C (transcriptExamples τ) : ℝ)) +
        (√2 + 1) * √((T : ℝ) * Real.log (Fintype.card C)) :=
  adaptive_regret_le_of_oblivious Adv (agnosticFiniteAnytime C)
    (Set.nonempty_coe_sort.mp inferInstance) fun S hS _ hc => by
      simpa only [hS] using expectedMistakes_agnosticFiniteAnytime_le S hc

/-- **Adaptive-adversary sharp Littlestone bound** [BenDavidPalShalevShwartz2009, §1.1, Theorem 1;
§6]: if `C` is nonempty with `littlestoneDim C ≤ d`, then against any adaptive adversary `Adv`,
`agnosticSOASharp C T d` incurs expected regret at most `√(T * d * log (T + 1) / 2)`. -/
theorem adaptive_expectedMistakes_agnosticSOASharp_le (Adv : AdaptiveAdversary α)
    {C : ConceptClass α Bool} (hCne : C.Nonempty) {d : ℕ} (hC : littlestoneDim C ≤ d) (T : ℕ) :
    ∑' τ, (Adv.play (agnosticSOASharp C T d) T τ).toReal * (transcriptMistakes τ : ℝ) ≤
      (∑' τ, (Adv.play (agnosticSOASharp C T d) T τ).toReal *
        (optMistakes C (transcriptExamples τ) : ℝ)) +
        √((T : ℝ) * d * Real.log (T + 1) / 2) :=
  adaptive_regret_le_of_oblivious Adv (agnosticSOASharp C T d) hCne fun S hS _ hc =>
    expectedMistakes_agnosticSOASharp_le hC S hS.le hc

/-- **Adaptive-adversary unknown-horizon Littlestone bound** [BenDavidPalShalevShwartz2009, §6]: if
`C` is nonempty with `littlestoneDim C ≤ d`, then against any adaptive adversary `Adv` and any
unknown horizon `T`, `agnosticSOAAnytime C d` incurs expected regret at most
`(√2 + 1) * √(T * d * log (T + 1))`. -/
theorem adaptive_expectedMistakes_agnosticSOAAnytime_le (Adv : AdaptiveAdversary α)
    {C : ConceptClass α Bool} (hCne : C.Nonempty) {d : ℕ} (hC : littlestoneDim C ≤ d) (T : ℕ) :
    ∑' τ, (Adv.play (agnosticSOAAnytime C d) T τ).toReal * (transcriptMistakes τ : ℝ) ≤
      (∑' τ, (Adv.play (agnosticSOAAnytime C d) T τ).toReal *
        (optMistakes C (transcriptExamples τ) : ℝ)) +
        (√2 + 1) * √((T : ℝ) * d * Real.log (T + 1)) :=
  adaptive_regret_le_of_oblivious Adv (agnosticSOAAnytime C d) hCne fun S hS _ hc => by
    simpa only [hS] using expectedMistakes_agnosticSOAAnytime_le hC S hc

end AdaptiveAdversary

end Cslib.MachineLearning.OnlineLearning.MistakeBound
