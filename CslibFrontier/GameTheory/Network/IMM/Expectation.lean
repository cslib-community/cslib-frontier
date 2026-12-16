/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.IMM.Approximation
public import CslibFrontier.GameTheory.Network.ReverseInfluenceSampling.ReachabilityCost
import CslibFrontier.GameTheory.Network.IMM.Delay
import CslibFrontier.GameTheory.Network.IMM.Concentration
import CslibFrontier.GameTheory.Network.IMM.Work
import CslibFrontier.Foundations.Data.Nat.Choose.Lower
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Applying an IMM delay bound to the expected scan volume

The small-influence case needs no probability estimate. Otherwise a single failed probe
accounts for all paths that exceed a deterministic scan bound. The constant in
`integral_volume` is `256 * (128 + 1)`. The first term uses the mean RR cost up to
the cutoff, and the second uses the worst-case cost with probability at most `1/n`.
-/

public section

namespace Cslib.GameTheory.Network.IMM

open MeasureTheory Real

/-- The fixed probe beyond the analysis threshold rarely fails. This event can
be tested on the common tape even on paths that terminate before reaching it. -/
private theorem measure_late {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    {xs : List V} {k N : ℕ} {ε ℓ q : ℝ} {μ : PMF (Finset V)} {O : Finset V}
    (hxs : O ⊆ xs.toFinset) (hn : 2 ≤ Fintype.card V)
    (hk : 0 < k) (he : 0 < ε) (he' : ε ≤ 1) (hl : 0 ≤ ℓ)
    (hO : O.card = k) (hp : (μ.toOuterMeasure {R | (O ∩ R).Nonempty}).toReal = q)
    (hkq : (k : ℝ) ≤ Fintype.card V * q) :
    let n := Fintype.card V
    let P := schedule n k ε ℓ
    P.probe (rounds n) ≤ N → ∀ j : ℕ, 0 < j → j ≤ rounds n → 16 ≤ (2 : ℝ) ^ j * q →
      (Measure.pi (fun _ : Fin N => μ.toMeasure)).real
        {ω | P.estimate xs k ω j < 1 / (2 : ℝ) ^ j} ≤ 1 / (n : ℝ) := by
  intro n P hN j hj hj' hq
  have hkn := hO.symm.le.trans (Finset.card_le_univ O)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < log n := log_pos (by linarith)
  have hlogb : 1 ≤ logb 2 n := by
    exact (logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm.trans_le
      (logb_le_logb_of_le (by norm_num) (by norm_num) hn')
  let A := log ((n.choose k : ℝ) * logb 2 n) + ℓ * log (2 * n)
  have ha : 0 ≤ ℓ * log (2 * n) := mul_nonneg hl (log_nonneg (by linarith))
  obtain ⟨hd, hd'⟩ := schedule_slack n k ℓ he he'
  let η := P.d / (1 + P.d)
  have hη : 0 < η := div_pos hd (by positivity)
  have ht : P.probe j ≤ N := (P.probe_mono hj').trans hN
  have ht0 := P.probe_pos hj
  have low (ω : Fin N → Finset V) (hω : P.estimate xs k ω j < 1 / (2 : ℝ) ^ j) :
      A ≤ P.probe j * q * (η ^ 2 / 2) ∧
        rrCoverage (Fin.take _ ht ω) O ≤ (1 - η) * (P.probe j * q) := by
    apply delay_threshold P hd hd' rfl hj hq
    have hg := one_sub_exp_neg_one_mul_le_greedy_rrCoverage (Fin.take _ ht ω) hxs hO.le
    rw [Schedule.estimate, dite_eq_left ht] at hω
    exact (div_le_div_of_nonneg_right hg (by positivity)).trans_lt hω
  rw [one_div (n : ℝ), ← exp_log hn0, ← exp_neg]
  rcases hkn.lt_or_eq with hlt | heq
  · have hnA : log n ≤ A := by
      refine le_trans (log_le_log hn0 ?_) (le_add_of_nonneg_right ha)
      have hnL : (n : ℝ) ≤ n.choose k := by
        exact_mod_cast ForMathlib.Nat.le_choose_of_pos_of_lt hk hlt
      exact hnL.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hlogb)
    refine le_trans (measureReal_mono ?_) (measure_low (a := log n) hp hη.le)
    intro ω hω
    exact ⟨_, ht, hnA.trans (low ω hω).1, (low ω hω).2⟩
  -- A full seed budget implies certain hits. Use the exact normalizer at v = 1.
  have hq1 : q = 1 := by
    refine le_antisymm (hp ▸ Cslib.Probability.PMF.toOuterMeasure_toReal_le_one μ _) ?_
    rw [heq] at hkq
    exact (mul_le_mul_iff_right₀ hn0).mp (by rw [mul_one]; exact hkq)
  let s := log n / η
  have hs : 0 < s := div_pos hlog hη
  refine le_trans (measureReal_mono ?_) (measure_rrCoverage_ville μ O (a := log n) (s := -s)
    (v := 1) (by rw [hp, hq1, sub_self, zero_mul]))
  intro ω hω
  refine ⟨_, ht, ?_⟩
  rw [one_mul, ← add_sub_assoc, add_sub_cancel_left, log_exp]
  have hlow := (low ω hω).2
  rw [hq1, mul_one] at hlow
  have hone : (1 : ℝ) ≤ P.probe j := by exact_mod_cast ht0
  have hgap : η ≤ P.probe j - rrCoverage (Fin.take _ ht ω) O := by
    linarith only [hlow, le_mul_of_one_le_right hη.le hone]
  linarith only [mul_le_mul_of_nonneg_left hgap hs.le,
    show s * η = log n from div_mul_cancel₀ _ hη.ne']

/-- If a sufficiently large fixed probe fails with probability at most `1/n`, then
the expected scan volume is bounded by a constant times `w (k + ℓ) log n / ε²`,
where `w` bounds each sample cost and `w * q` bounds its mean. -/
private theorem expected_volume {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    {xs : List V} {k N : ℕ} {ε ℓ q w : ℝ} {cost : Finset V → ℕ} {μ : PMF (Finset V)}
    (hn : 2 ≤ Fintype.card V) (hk : 0 < k) (hkn : k ≤ Fintype.card V)
    (he : 0 < ε) (he' : ε ≤ 1) (hl : 0 ≤ ℓ) (hq1 : q ≤ 1)
    (hw : ∀ R, (cost R : ℝ) ≤ w) (hm : (∫ R, (cost R : ℝ) ∂μ.toMeasure) ≤ w * q) :
    let n := Fintype.card V
    let P := schedule n k ε ℓ
    let ν := Measure.pi (fun _ : Fin N => μ.toMeasure)
    (∀ j : ℕ, 0 < j → j ≤ rounds n → 16 ≤ (2 : ℝ) ^ j * q →
      ν.real {ω | P.estimate xs k ω j < 1 / (2 : ℝ) ^ j} ≤ 1 / (n : ℝ)) →
    (∫ ω, P.volume cost xs k ω ∂ν) ≤ 33024 * w * (((k : ℝ) + ℓ) * Real.log n / ε ^ 2) := by
  intro n P ν hdelay
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmean := (integral_nonneg fun _ => Nat.cast_nonneg _).trans hm
  let K := ((k : ℝ) + ℓ) * Real.log n / ε ^ 2
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw0 : 0 ≤ w := (Nat.cast_nonneg _).trans (hw ∅)
  obtain ⟨hK, _, hB, hF⟩ := schedule_size hn hk hkn he he' hl
  have hK0 : 0 ≤ K := by change 1 ≤ 2 * K at hK; linarith
  have hp : (2 : ℝ) ^ rounds n ≤ n := by
    exact_mod_cast (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (Nat.sub_le (Nat.log 2 n) 1)).trans
      (Nat.pow_log_le_self 2 Fintype.card_ne_zero)
  have hall (ω : Fin N → Finset V) :
      P.length xs k ω ≤ P.horizon n ∧ P.stop xs k ω ≤ rounds n := by
    exact ⟨P.length_le xs k ω, P.stop_le xs k ω⟩
  obtain ⟨j, hj, hjq, hcases⟩ := exists_cutoff (n := n) hq1
  have bounds : ∃ (z : ℝ) (D : Set (Fin N → Finset V)),
      (2 : ℝ) ^ j ≤ z ∧ z * q ≤ 128 ∧ ν.real D ≤ 1 / (n : ℝ) ∧
      ∀ ω, ω ∉ D → P.length xs k ω ≤ P.required j (1 / z) ∧ P.stop xs k ω ≤ j := by
    rcases hcases with ⟨hj', hsmall⟩ | ⟨hi, hlarge⟩
    · subst j
      exact ⟨n, ∅, hp, hsmall, by rw [measureReal_empty]; positivity, fun ω _ => hall ω⟩
    · refine ⟨2 ^ j, _, le_rfl, by linarith, hdelay j hi hj hlarge, fun ω hω => ?_⟩
      have hpass : 1 / (2 : ℝ) ^ j ≤ P.estimate xs k ω j := le_of_not_gt hω
      exact ⟨P.length_le_cap xs k ω hi hj hpass, P.stop_le_of_pass xs k ω hi hj hpass⟩
  obtain ⟨z, D, hz, hzq, hD, hgood⟩ := bounds
  refine (P.integral_volume_le cost xs k μ hw hm hgood (fun ω _ => hall ω)).trans ?_
  calc
    _ ≤ 256 * K * z * (w * q) + (1 / (n : ℝ)) * (256 * K * n * w) :=
      add_le_add (mul_le_mul_of_nonneg_right (P.cap_size hK hB hF hz) hmean)
        (mul_le_mul hD (mul_le_mul_of_nonneg_right (P.cap_size hK hB hF hp) hw0)
          (by positivity) (by positivity))
    _ = 256 * w * K * (z * q + 1) := by field_simp
    _ ≤ 33024 * w * K := by
      linarith only [mul_le_mul_of_nonneg_left hzq (show 0 ≤ w * K by positivity)]

/-- Expected row volume for all greedy selections, including the final pass.
The comparator and singleton hypotheses are deterministic properties of the RR law. -/
theorem integral_volume {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    (incoming : V → List V) {xs : List V} {k N : ℕ} {ε ℓ : ℝ}
    {μ : PMF (Finset V)} {O : Finset V}
    (hxs : O ⊆ xs.toFinset) (hn : 2 ≤ Fintype.card V)
    (hk : 0 < k) (he : 0 < ε) (he' : ε ≤ 1) (hl : 0 ≤ ℓ)
    (hO : O.card = k) (hkq : (k : ℝ) ≤ Fintype.card V * hit μ O)
    (hs : ∀ v, hit μ {v} ≤ hit μ O) :
    let n := Fintype.card V
    let P := schedule n k ε ℓ
    P.probe (rounds n) ≤ N →
    (∫ ω, P.volume (rrCost incoming) xs k ω ∂Measure.pi (fun _ : Fin N => μ.toMeasure)) ≤
      33024 * rrCost incoming Finset.univ * (((k : ℝ) + ℓ) * log n / ε ^ 2) := by
  intro n P hN
  refine expected_volume hn hk (hO.symm.le.trans (Finset.card_le_univ O)) he he' hl
    (Cslib.Probability.PMF.toOuterMeasure_toReal_le_one μ _)
    (fun R => Nat.cast_le.mpr (rrCost_le_univ incoming R)) ?_
    (measure_late hxs hn hk he he' hl hO rfl hkq hN)
  rw [integral_rrCost_eq_sum, rrCost, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hs v) (Nat.cast_nonneg _)

end Cslib.GameTheory.Network.IMM
