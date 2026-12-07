/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Privacy.DifferentialPrivacy.FingerprintingLowerBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for fingerprinting-code lower bounds in approximate differential privacy

Client-side `module` tests verifying concrete Beta-binomial fingerprinting identities and
non-vacuous approximate `(ε, δ)`-DP lower bound instantiations across the public API.
-/

namespace CslibFrontierTests.Privacy.DifferentialPrivacy.FingerprintingLowerBound

open Cslib Cslib.Privacy
open scoped ENNReal

/-! ### Concrete Beta-binomial fingerprinting code checks -/

/-- For a single bit, `fingerprintingColPMF 1` assigns mass `1 / 2` to both outcomes. -/
example (v : BitString 1) : (fingerprintingColPMF 1 v).toReal = 1 / 2 := by
  rw [fingerprintingColPMF_apply_toReal]
  have hw : BitString.weight v ≤ 1 := BitString.weight_le_length v
  interval_cases BitString.weight v <;> norm_num

/-- Direct evaluation of the `n = 1` fingerprinting benchmark from
`fingerprintingColPMF_apply_toReal` yields `1 / 6`. -/
example :
    ∑ x : BitString 1, (fingerprintingColPMF 1 x).toReal *
        (((2 * (BitString.weight x : ℝ) - (1 : ℝ)) / ((1 : ℝ) + 2)) *
          ((BitString.weight x : ℝ) / (1 : ℝ))) = 1 / 6 := by
  rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm _ _ fun _ => rfl,
    Fintype.sum_bool]
  have hwt : ∀ b : Bool, BitString.weight ((Equiv.funUnique (Fin 1) Bool).symm b) = b.toNat :=
    fun b => by cases b <;> decide
  simp only [fingerprintingColPMF_apply_toReal, hwt]
  norm_num

/-! ### Concrete approximate `(ε, δ)`-DP lower bound instantiations -/

/-- A `(0, 0)`-private mechanism (ignoring its input) cannot answer even a single one-way marginal
on a one-row dataset within additive error `1 / 12` with probability at least `11 / 12`. -/
example (p : PMF (Fin 1 → ℝ)) :
    ¬ ∀ (x : Fin 1 → Fin 1 → Bool) (j : Fin 1),
        ENNReal.ofReal (1 - 1 / 12) ≤
          p.toOuterMeasure {a | |a j - oneWayMarginals x j| ≤ (1 / 12 : ℝ) * (1 : ℕ)} := by
  intro hp
  have hdp : DifferentiallyPrivate HammingAdjacent (fun _ : Fin 1 → Fin 1 → Bool => p) 0 0 :=
    DifferentiallyPrivate.of_apply_le fun _ _ _ r => by simp
  have hbound := hdp.sqrt_card_le_of_oneWayMarginals le_rfl (by norm_num) (by simp)
    (α := 1 / 12) (β := 1 / 12) (by norm_num) (by norm_num) (by norm_num) (by simpa using hp)
  simp only [Fintype.card_fin, Nat.cast_one, Real.sqrt_one, mul_zero] at hbound
  linarith

/-- Concrete approximate `(1 / 2, 1 / 48)`-DP witness: on `n = 1` row and `k = 1369 = 37 ^ 2`
one-way marginals, every `(1 / 2, 1 / 48)`-DP mechanism incurs error `> 1 / 12` with probability
`> 1 / 12` on some dataset. -/
example (M : (Fin 1 → Fin 1369 → Bool) → PMF (Fin 1369 → ℝ))
    (hM : DifferentiallyPrivate HammingAdjacent M (1 / 2) (ENNReal.ofReal (1 / 48))) :
    ∃ x : Fin 1 → Fin 1369 → Bool, ENNReal.ofReal (1 / 12) <
      (M x).toOuterMeasure
        {a | ∃ j, (1 / 12 : ℝ) * (Fintype.card (Fin 1) : ℝ) < |a j - oneWayMarginals x j|} := by
  refine hM.exists_error_gt_of_oneWayMarginals (by norm_num) (by norm_num)
    ENNReal.ofReal_ne_top (by norm_num) le_rfl ?_ ?_
  · rw [Fintype.card_fin, Nat.cast_one, one_mul, ENNReal.toReal_ofReal (by norm_num)]
  · rw [Fintype.card_fin, Fintype.card_fin]
    have hsq : Real.sqrt (1369 : ℝ) = 37 := by
      rw [show (1369 : ℝ) = 37 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Nat.cast_one, Nat.cast_ofNat, hsq]
    norm_num

/-- Concrete `Ω(√k / (α ε))` simultaneous `ℓ∞` small-error witness: for `ε = 1 / 2`, `α = 1 / 24`,
`β = 1 / 12`, `k = 1296 = 36 ^ 2`, and `δ = 1 / (48 n)`, any `(ε, δ)`-DP mechanism simultaneously
accurate on all `k` one-way marginals requires at least `4` rows. -/
example {n : ℕ} [NeZero n] (M : (Fin n → Fin 1296 → Bool) → PMF (Fin 1296 → ℝ))
    (hM : DifferentiallyPrivate HammingAdjacent M (1 / 2) (ENNReal.ofReal (1 / (48 * (n : ℝ)))))
    (hp : ∀ x, ENNReal.ofReal (1 - 1 / 12) ≤
      (M x).toOuterMeasure
        {a | ∀ j, |a j - oneWayMarginals x j| ≤ (1 / 24 : ℝ) * (Fintype.card (Fin n) : ℝ)}) :
    4 ≤ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsq : Real.sqrt (1296 : ℝ) = 36 := by
    rw [show (1296 : ℝ) = 36 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbound := hM.sqrt_card_le_of_oneWayMarginals_small_error
    (by norm_num) (by norm_num) ENNReal.ofReal_ne_top
    (by norm_num) (by norm_num) le_rfl
    (by
      rw [Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]
      have : (n : ℝ) * (1 / (48 * (n : ℝ))) = 1 / 48 := by field_simp [hn_pos.ne']
      linarith)
    (fun x j => (hp x).trans ((M x).toOuterMeasure.mono fun _ ha => ha j))
  rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_ofNat, hsq] at hbound
  have hn_real : (3 : ℝ) < (n : ℝ) := by linarith
  have hn_gt : 3 < n := by exact_mod_cast hn_real
  omega

/-- Concrete unnormalized-error witness: for `n = 12` rows, `ε = 1 / 2`, `E = 1`, `β = 1 / 12`,
and `δ = 1 / 576`, every `(ε, δ)`-DP mechanism answering `k` one-way marginals within additive
error `1` satisfies `√k ≤ 234`. -/
example {κ : Type*} [Fintype κ] (M : (Fin 12 → κ → Bool) → PMF (κ → ℝ))
    (hM : DifferentiallyPrivate HammingAdjacent M (1 / 2) (ENNReal.ofReal (1 / 576)))
    (hp : ∀ x j, ENNReal.ofReal (1 - 1 / 12) ≤
      (M x).toOuterMeasure {a | |a j - oneWayMarginals x j| ≤ 1}) :
    Real.sqrt (Fintype.card κ : ℝ) ≤ 234 := by
  have hbound := hM.sqrt_card_le_of_oneWayMarginals_unnormalized
    (by norm_num) (by norm_num) ENNReal.ofReal_ne_top (by norm_num)
    (by simp) le_rfl
    (by rw [Fintype.card_fin, ENNReal.toReal_ofReal (by norm_num)]; norm_num) hp
  linarith

end CslibFrontierTests.Privacy.DifferentialPrivacy.FingerprintingLowerBound
