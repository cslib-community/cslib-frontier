/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazDefs
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Bernoulli
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.TriangleDAG
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transcendental-Free Harnik–Raz Parameter Soundness and Padding Helpers

Verifies the explicit integer parameter schedule from
`CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazDefs` for the `k`-dependent
Harnik–Raz [HarnikRaz2000] polynomial-graph family: the spread-lemma threshold `(P1)`, column-count
injectivity `m_k(ℓ) < q_k(ℓ)`, product Bernoulli NO-soundness `(P2)`, and strict doubling step
bounds `n_k(ℓ) < n_k(ℓ + 1) < 4 n_k(ℓ)` (`prop_hr_parameters_sound`).

Also proves monotonicity of `hrN`, the specification of `hrEll`, coordinate embedding properties
of `padToN`, and wire/prefix evaluation helpers derived from
`CslibFrontier.Computability.Circuit.Monotone.RealWPluck.TriangleDAG`.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.prop_hr_parameters_sound`: full parameter soundness `(P1)`,
  `hrCol k ℓ < hrQ k ℓ`, `(P2)`, and `hrN k ℓ < hrN k (ℓ + 1) < 4 * hrN k ℓ`.
* `Cslib.Circuits.Monotone.RealWPluck.hrEll_spec`, `Cslib.Circuits.Monotone.RealWPluck.hrEll_hrN`:
  characterization of the inverse parameter `hrEll k N`.
* `Cslib.Circuits.Monotone.RealWPluck.mem_padToN_iff_lt`,
  `Cslib.Circuits.Monotone.RealWPluck.not_mem_padToN_of_ge`,
  `Cslib.Circuits.Monotone.RealWPluck.padToN_subset_iff`,
  `Cslib.Circuits.Monotone.RealWPluck.padToN_nonempty`: coordinate embedding lemmas for `padToN`.
* `Cslib.Circuits.Monotone.RealWPluck.evalWire_gate_eq_evalPrefix`,
  `Cslib.Circuits.Monotone.RealWPluck.evalPrefix_succ_last`: circuit prefix evaluation helpers.

## References

* [D. Harnik and R. Raz, *Higher lower bounds on monotone size*][HarnikRaz2000]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open scoped BigOperators

/-! ### Elementary Parameter Verification (`prop_hr_parameters_sound`) -/

private theorem two_mul_lt_two_pow {n : ℕ} (hn : 4 ≤ n) : 2 * n < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ≤ 2 ^ m :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega

private theorem self_le_two_pow_pred {k : ℕ} (hk : 1 ≤ k) : k ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hsub, pow_succ]; omega

private theorem hrR_lt_pow {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ) :
    hrR k ℓ < 2 ^ (hrL ℓ + hrB k ℓ + 7) := by
  have h10 : 10 ≤ ℓ := le_trans (le_max_left 10 k) hℓ
  have hL3 : 3 ≤ hrL ℓ := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hM17 : 17 ≤ hrM k ℓ := by unfold hrM; omega
  have hB4 : 4 ≤ hrB k ℓ := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hℓ_lt : ℓ < 2 ^ (hrL ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have hM_lt : hrM k ℓ < 2 ^ (hrB k ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) (hrM k ℓ)
  have hB_lt : 2 * hrB k ℓ < 2 ^ hrB k ℓ := two_mul_lt_two_pow hB4
  have h24 : 24 * (hrM k ℓ + hrB k ℓ) < 2 ^ (hrB k ℓ + 6) := by
    have h1 : 2 ^ (hrB k ℓ + 1) = 2 * 2 ^ hrB k ℓ := by ring
    have h6 : 2 ^ (hrB k ℓ + 6) = 64 * 2 ^ hrB k ℓ := by ring
    omega
  have hmul := Nat.mul_lt_mul_of_lt_of_lt hℓ_lt h24
  have hpow : 2 ^ (hrL ℓ + 1) * 2 ^ (hrB k ℓ + 6) = 2 ^ (hrL ℓ + hrB k ℓ + 7) := by
    rw [← pow_add]; congr 1; omega
  unfold hrR; linarith

/-- Lower bound `2 ≤ hrR k ℓ` for `ℓ ≥ 1`. -/
theorem hrR_ge_two {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 2 ≤ hrR k ℓ := by
  unfold hrR hrM; nlinarith only [hℓ]

/-- Upper bound on the field extension degree `hrBits k ℓ`. -/
theorem hrBits_le_bound {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ) :
    hrBits k ℓ ≤ k * (k - 1) / 2 + hrL ℓ + hrB k ℓ + 9 := by
  have hclog : Nat.clog 2 (hrR k ℓ) ≤ hrL ℓ + hrB k ℓ + 7 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (le_of_lt (hrR_lt_pow hk hℓ))
  unfold hrBits; omega

/-- Lower bound `4 * 2^{k(k-1)/2} * hrR k ℓ ≤ hrQ k ℓ`. -/
theorem hrQ_ge_four_mul {k ℓ : ℕ} :
    4 * 2 ^ (k * (k - 1) / 2) * hrR k ℓ ≤ hrQ k ℓ := by
  unfold hrQ hrBits
  calc 4 * 2 ^ (k * (k - 1) / 2) * hrR k ℓ
      ≤ 4 * 2 ^ (k * (k - 1) / 2) * 2 ^ Nat.clog 2 (hrR k ℓ) :=
        Nat.mul_le_mul_left _ (Nat.le_pow_clog (by norm_num) (hrR k ℓ))
    _ = 2 ^ (k * (k - 1) / 2 + 2 + Nat.clog 2 (hrR k ℓ)) := by rw [pow_add, pow_add]; ring

/-- Lower bound `8 * hrR k ℓ ≤ hrQ k ℓ` for `k ≥ 2`. -/
theorem hrQ_ge_eight_mul_hrR {k ℓ : ℕ} (hk : 2 ≤ k) :
    8 * hrR k ℓ ≤ hrQ k ℓ := by
  have h1 : 1 ≤ k * (k - 1) / 2 := by
    have h2 : 2 ≤ k * (k - 1) :=
      calc 2 = 2 * 1 := by norm_num
        _ ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega)
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have hpow : 2 ≤ 2 ^ (k * (k - 1) / 2) :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k * (k - 1) / 2) := Nat.pow_le_pow_right (by norm_num) h1
  calc 8 * hrR k ℓ = 4 * 2 * hrR k ℓ := by ring
    _ ≤ 4 * 2 ^ (k * (k - 1) / 2) * hrR k ℓ :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hpow)
    _ ≤ hrQ k ℓ := hrQ_ge_four_mul

/-- Spread-lemma parameter inequality `(P1)` for `k ≥ 2` and `ℓ ≥ max 10 k`. -/
theorem hrP1 {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ) :
    24 * (Nat.log 2 (2 ^ (k + 1) * ℓ ^ 2 * (2 ^ (k + 1) * hrR k ℓ) ^ ℓ) + 1) ≤ hrR k ℓ := by
  have h10 : 10 ≤ ℓ := le_trans (le_max_left 10 k) hℓ
  have hkℓ : k ≤ ℓ := le_trans (le_max_right 10 k) hℓ
  have hℓ_lt : ℓ < 2 ^ (hrL ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have hL_lt_ℓ : hrL ℓ < ℓ :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_log_le_self 2 (by omega))
  have h2R_lt : 2 ^ (k + 1) * hrR k ℓ < 2 ^ (hrL ℓ + hrB k ℓ + k + 8) :=
    calc 2 ^ (k + 1) * hrR k ℓ
        < 2 ^ (k + 1) * 2 ^ (hrL ℓ + hrB k ℓ + 7) :=
          Nat.mul_lt_mul_of_pos_left (hrR_lt_pow hk hℓ) (by positivity)
      _ = 2 ^ (hrL ℓ + hrB k ℓ + k + 8) := by rw [← pow_add]; congr 1; omega
  have hpowR_lt : (2 ^ (k + 1) * hrR k ℓ) ^ ℓ < 2 ^ (ℓ * (hrL ℓ + hrB k ℓ + k + 8)) :=
    calc (2 ^ (k + 1) * hrR k ℓ) ^ ℓ
        < (2 ^ (hrL ℓ + hrB k ℓ + k + 8)) ^ ℓ := Nat.pow_lt_pow_left h2R_lt (by omega)
      _ = 2 ^ (ℓ * (hrL ℓ + hrB k ℓ + k + 8)) := by rw [← pow_mul, mul_comm]
  have hℓ2_lt : ℓ ^ 2 < 2 ^ (2 * hrL ℓ + 2) :=
    calc ℓ ^ 2 < (2 ^ (hrL ℓ + 1)) ^ 2 := Nat.pow_lt_pow_left hℓ_lt (by norm_num)
      _ = 2 ^ (2 * hrL ℓ + 2) := by rw [← pow_mul]; congr 1; omega
  have hprod_lt :
      2 ^ (k + 1) * ℓ ^ 2 * (2 ^ (k + 1) * hrR k ℓ) ^ ℓ <
        2 ^ (ℓ * (hrM k ℓ + hrB k ℓ)) := by
    have h1 : 2 ^ (k + 1) * ℓ ^ 2 < 2 ^ (k + 1 + (2 * hrL ℓ + 2)) := by
      rw [pow_add 2 (k + 1) (2 * hrL ℓ + 2)]
      exact Nat.mul_lt_mul_of_pos_left hℓ2_lt (by positivity)
    have hexp :
        k + 1 + (2 * hrL ℓ + 2) + ℓ * (hrL ℓ + hrB k ℓ + k + 8) ≤
          ℓ * (hrM k ℓ + hrB k ℓ) := by
      unfold hrM
      have hdist : ℓ * (hrL ℓ + k + 12 + hrB k ℓ) =
          ℓ * (hrL ℓ + hrB k ℓ + k + 8) + 4 * ℓ := by ring
      omega
    calc 2 ^ (k + 1) * ℓ ^ 2 * (2 ^ (k + 1) * hrR k ℓ) ^ ℓ
        < 2 ^ (k + 1 + (2 * hrL ℓ + 2)) * 2 ^ (ℓ * (hrL ℓ + hrB k ℓ + k + 8)) :=
          Nat.mul_lt_mul_of_lt_of_lt h1 hpowR_lt
      _ = 2 ^ (k + 1 + (2 * hrL ℓ + 2) + ℓ * (hrL ℓ + hrB k ℓ + k + 8)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (ℓ * (hrM k ℓ + hrB k ℓ)) := Nat.pow_le_pow_right (by norm_num) hexp
  have hlog :
      Nat.log 2 (2 ^ (k + 1) * ℓ ^ 2 * (2 ^ (k + 1) * hrR k ℓ) ^ ℓ) <
        ℓ * (hrM k ℓ + hrB k ℓ) :=
    Nat.log_lt_of_lt_pow (by have := hrR_ge_two (k := k) (by omega : 1 ≤ ℓ); positivity) hprod_lt
  unfold hrR
  calc 24 * (Nat.log 2 (2 ^ (k + 1) * ℓ ^ 2 * (2 ^ (k + 1) * hrR k ℓ) ^ ℓ) + 1)
      ≤ 24 * (ℓ * (hrM k ℓ + hrB k ℓ)) := Nat.mul_le_mul_left 24 hlog
    _ = 24 * ℓ * (hrM k ℓ + hrB k ℓ) := by ring

/-- Column count strictly fits inside the finite field order: `hrCol k ℓ < hrQ k ℓ`. -/
theorem hrCol_lt_hrQ {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ) :
    hrCol k ℓ < hrQ k ℓ := by
  have h10 : 10 ≤ ℓ := le_trans (le_max_left 10 k) hℓ
  set t := k * (k - 1) / 2
  have hk_le_pow : k ≤ 2 ^ t := by
    have ht_ge : k - 1 ≤ t := by
      have hmul : 2 * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right (k - 1) hk
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    exact le_trans (self_le_two_pow_pred (by omega)) (Nat.pow_le_pow_right (by norm_num) ht_ge)
  have hkb : k * hrBits k ℓ < 96 * 2 ^ t * (hrM k ℓ + hrB k ℓ) := by
    have h1 : k * hrBits k ℓ ≤ k * t + k * (hrL ℓ + hrB k ℓ + 9) :=
      calc k * hrBits k ℓ ≤ k * (t + hrL ℓ + hrB k ℓ + 9) :=
            Nat.mul_le_mul_left k (hrBits_le_bound hk hℓ)
        _ = k * t + k * (hrL ℓ + hrB k ℓ + 9) := by ring
    have h2 : k * t < k * 2 ^ t := Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by omega)
    have h3 : k * (hrL ℓ + hrB k ℓ + 9) ≤ 2 ^ t * (hrL ℓ + hrB k ℓ + 9) :=
      Nat.mul_le_mul_right _ hk_le_pow
    have h4 : k * 2 ^ t + 2 ^ t * (hrL ℓ + hrB k ℓ + 9) ≤ 2 ^ t * (hrM k ℓ + hrB k ℓ) := by
      unfold hrM
      rw [show k * 2 ^ t + 2 ^ t * (hrL ℓ + hrB k ℓ + 9) =
          2 ^ t * (hrL ℓ + k + 9 + hrB k ℓ) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    have h5 : 2 ^ t * (hrM k ℓ + hrB k ℓ) ≤ 96 * 2 ^ t * (hrM k ℓ + hrB k ℓ) :=
      calc 2 ^ t * (hrM k ℓ + hrB k ℓ) = 1 * (2 ^ t * (hrM k ℓ + hrB k ℓ)) := by ring
        _ ≤ 96 * (2 ^ t * (hrM k ℓ + hrB k ℓ)) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 96 * 2 ^ t * (hrM k ℓ + hrB k ℓ) := by ring
    omega
  have hq : ℓ * (96 * 2 ^ t * (hrM k ℓ + hrB k ℓ)) ≤ hrQ k ℓ := by
    have h := hrQ_ge_four_mul (k := k) (ℓ := ℓ)
    unfold hrR at h
    linarith only [h]
  rw [show hrCol k ℓ = ℓ * (k * hrBits k ℓ) by unfold hrCol; ring]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hkb (by omega)) hq

/-- Every polynomial graph `hrGraph k ℓ P` has exact cardinality `hrCol k ℓ`. -/
theorem hrGraph_card (k ℓ : ℕ) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ)) :
    (hrGraph k ℓ P).card = hrCol k ℓ := by
  unfold hrGraph
  rw [Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    exact (Prod.mk.inj hij).left

/-- NO-soundness `(P2)`: a `Ber(1/4)` grid contains some polynomial graph with probability
at most `q_k^{-d_k} ≤ 2^{-20}` for `k ≥ 2` and `ℓ ≥ 10`. -/
theorem hrP2_no_sound {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 10 ≤ ℓ) :
    bernoulliProb ((1 : ℝ) / 4)
      (fun Y : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) =>
        ∃ P : Fin (hrD k ℓ) → Fin (hrQ k ℓ), hrGraph k ℓ P ⊆ Y) ≤
      ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))⁻¹ ∧
    ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))⁻¹ ≤ (2 : ℝ) ^ (-(20 : ℤ)) := by
  have h10 : 10 ≤ ℓ := hℓ
  constructor
  · calc bernoulliProb ((1 : ℝ) / 4)
          (fun Y => ∃ P : Fin (hrD k ℓ) → Fin (hrQ k ℓ), hrGraph k ℓ P ⊆ Y)
        ≤ ∑ P : Fin (hrD k ℓ) → Fin (hrQ k ℓ),
            bernoulliProb ((1 : ℝ) / 4) (fun Y => hrGraph k ℓ P ⊆ Y) :=
          bernoulliProb_exists_fintype_le (by norm_num) (by norm_num) _
      _ = ∑ _P : Fin (hrD k ℓ) → Fin (hrQ k ℓ), ((1 : ℝ) / 4) ^ hrCol k ℓ :=
          Finset.sum_congr rfl fun P _ => by rw [bernoulliProb_subset, hrGraph_card]
      _ = ((hrQ k ℓ : ℝ) ^ (hrD k ℓ)) * ((1 : ℝ) / 4) ^ hrCol k ℓ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
            Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
      _ = ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))⁻¹ := by
          have hq_eq : (hrQ k ℓ : ℝ) ^ (hrD k ℓ) = (2 : ℝ) ^ (hrCol k ℓ) := by
            unfold hrQ hrD hrCol
            rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
            congr 1; ring
          have h4_eq : ((1 : ℝ) / 4) ^ hrCol k ℓ = (((2 : ℝ) ^ (hrCol k ℓ)) ^ 2)⁻¹ := by
            rw [one_div, inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
          rw [hq_eq, h4_eq]
          have hpos : (2 : ℝ) ^ hrCol k ℓ ≠ 0 := by positivity
          field_simp [hpos]
  · have hb2 : 2 ≤ hrBits k ℓ := by unfold hrBits; omega
    have hexp : 20 ≤ hrBits k ℓ * hrD k ℓ := by
      unfold hrD
      calc 20 ≤ 2 * (2 * 10) := by norm_num
        _ ≤ hrBits k ℓ * (k * ℓ) := Nat.mul_le_mul hb2 (Nat.mul_le_mul hk h10)
    have hpow : (2 : ℝ) ^ (20 : ℕ) ≤ (hrQ k ℓ : ℝ) ^ (hrD k ℓ) := by
      unfold hrQ
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hexp
    have hinv : ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))⁻¹ ≤ ((2 : ℝ) ^ (20 : ℕ))⁻¹ :=
      inv_anti₀ (by positivity) hpow
    rw [zpow_neg]
    exact_mod_cast hinv

private theorem nat_log2_succ_le {n : ℕ} (hn : 1 ≤ n) : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) := by ring
  have hlog := Nat.log_lt_of_lt_pow (by omega) (by omega : n + 1 < 2 ^ (Nat.log 2 n + 2))
  omega

/-- Strict monotonicity and factor-4 step growth `hrN k ℓ < hrN k (ℓ + 1) < 4 * hrN k ℓ`. -/
theorem hrN_step_bounds {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ) :
    hrN k ℓ < hrN k (ℓ + 1) ∧ hrN k (ℓ + 1) < 4 * hrN k ℓ := by
  have h10 : 10 ≤ ℓ := le_trans (le_max_left 10 k) hℓ
  have hL_mono : hrL ℓ ≤ hrL (ℓ + 1) := Nat.log_mono_right (Nat.le_succ ℓ)
  have hM_mono : hrM k ℓ ≤ hrM k (ℓ + 1) := by unfold hrM; omega
  have hB_mono : hrB k ℓ ≤ hrB k (ℓ + 1) := Nat.log_mono_right hM_mono
  have hR_mono : hrR k ℓ ≤ hrR k (ℓ + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 24 (Nat.le_succ ℓ)) (Nat.add_le_add hM_mono hB_mono)
  have hb_mono : hrBits k ℓ ≤ hrBits k (ℓ + 1) :=
    Nat.add_le_add_left (Nat.clog_mono_right 2 hR_mono) _
  have hq_mono : hrQ k ℓ ≤ hrQ k (ℓ + 1) := Nat.pow_le_pow_right (by norm_num) hb_mono
  have hb_pos : 0 < hrBits k ℓ := by unfold hrBits; omega
  have hcol_lt : hrCol k ℓ < hrCol k (ℓ + 1) := by
    unfold hrCol
    calc k * ℓ * hrBits k ℓ
        < k * (ℓ + 1) * hrBits k ℓ :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self ℓ) (by omega)) hb_pos
      _ ≤ k * (ℓ + 1) * hrBits k (ℓ + 1) := Nat.mul_le_mul_left _ hb_mono
  constructor
  · unfold hrN
    calc hrCol k ℓ * hrQ k ℓ
        < hrCol k (ℓ + 1) * hrQ k ℓ := Nat.mul_lt_mul_of_pos_right hcol_lt (hrQ_pos k ℓ)
      _ ≤ hrCol k (ℓ + 1) * hrQ k (ℓ + 1) := Nat.mul_le_mul_left _ hq_mono
  · have hL_up : hrL (ℓ + 1) ≤ hrL ℓ + 1 := nat_log2_succ_le (by omega)
    have hM_up : hrM k (ℓ + 1) ≤ hrM k ℓ + 1 := by unfold hrM; omega
    have hM_pos : 17 ≤ hrM k ℓ := by
      have hL3 : 3 ≤ hrL ℓ := Nat.le_log_of_pow_le (by norm_num) (by omega)
      unfold hrM; omega
    have hB_up : hrB k (ℓ + 1) ≤ hrB k ℓ + 1 :=
      le_trans (Nat.log_mono_right hM_up) (nat_log2_succ_le (by omega))
    have hB4 : 4 ≤ hrB k ℓ := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hR_up : hrR k (ℓ + 1) ≤ 2 * hrR k ℓ := by
      unfold hrR
      have hMB : 21 ≤ hrM k ℓ + hrB k ℓ := by omega
      have hMB_up : hrM k (ℓ + 1) + hrB k (ℓ + 1) ≤ hrM k ℓ + hrB k ℓ + 2 := by omega
      nlinarith only [h10, hMB, hMB_up]
    have hclog_up : Nat.clog 2 (hrR k (ℓ + 1)) ≤ Nat.clog 2 (hrR k ℓ) + 1 := by
      apply (Nat.clog_le_iff_le_pow (by norm_num)).mpr
      calc hrR k (ℓ + 1) ≤ 2 * hrR k ℓ := hR_up
        _ ≤ 2 * 2 ^ Nat.clog 2 (hrR k ℓ) := Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by norm_num) _)
        _ = 2 ^ (Nat.clog 2 (hrR k ℓ) + 1) := by rw [pow_succ, mul_comm]
    have hb_up : hrBits k (ℓ + 1) ≤ hrBits k ℓ + 1 := by unfold hrBits; omega
    have hq_up : hrQ k (ℓ + 1) ≤ 2 * hrQ k ℓ :=
      calc 2 ^ hrBits k (ℓ + 1) ≤ 2 ^ (hrBits k ℓ + 1) := Nat.pow_le_pow_right (by norm_num) hb_up
        _ = 2 * 2 ^ hrBits k ℓ := by rw [pow_succ, mul_comm]
    have hb3 : 3 ≤ hrBits k ℓ := by
      have h2le : 2 ≤ k * (k - 1) :=
        calc 2 = 2 * 1 := by norm_num
          _ ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega)
      have h1le : 1 ≤ k * (k - 1) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
      unfold hrBits; omega
    have hmul_strict : (ℓ + 1) * (hrBits k ℓ + 1) < 2 * (ℓ * hrBits k ℓ) := by
      nlinarith only [h10, hb3]
    have hkq_pos : 0 < k * hrQ k ℓ := Nat.mul_pos (by omega) (hrQ_pos k ℓ)
    unfold hrN hrCol
    calc k * (ℓ + 1) * hrBits k (ℓ + 1) * hrQ k (ℓ + 1)
        ≤ k * (ℓ + 1) * (hrBits k ℓ + 1) * (2 * hrQ k ℓ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hb_up) hq_up
      _ = 2 * (k * hrQ k ℓ) * ((ℓ + 1) * (hrBits k ℓ + 1)) := by ring
      _ < 2 * (k * hrQ k ℓ) * (2 * (ℓ * hrBits k ℓ)) :=
          Nat.mul_lt_mul_of_pos_left hmul_strict (by omega)
      _ = 4 * (k * ℓ * hrBits k ℓ * hrQ k ℓ) := by ring

/-- **Parameter Verification Proposition (Transcendental-Free Harnik–Raz Parameters).**
For all `k ≥ 2` and `ℓ ≥ max 10 k`: the spread-lemma inequality `(P1)` holds, `m_k(ℓ) < q_k(ℓ)`,
NO-soundness `(P2)` holds with `Pr_Y[∃ P, Γ(P) ⊆ Y] ≤ q_k^{-kℓ} ≤ 2^{-20}`, and
`n_k(ℓ) < n_k(ℓ + 1) < 4 n_k(ℓ)`. -/
theorem prop_hr_parameters_sound {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ) :
    24 * (Nat.log 2 (2 ^ (k + 1) * ℓ ^ 2 * (2 ^ (k + 1) * hrR k ℓ) ^ ℓ) + 1) ≤ hrR k ℓ ∧
    hrCol k ℓ < hrQ k ℓ ∧
    bernoulliProb ((1 : ℝ) / 4)
      (fun Y : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) =>
        ∃ P : Fin (hrD k ℓ) → Fin (hrQ k ℓ), hrGraph k ℓ P ⊆ Y) ≤
      ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))⁻¹ ∧
    ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))⁻¹ ≤ (2 : ℝ) ^ (-(20 : ℤ)) ∧
    hrN k ℓ < hrN k (ℓ + 1) ∧
    hrN k (ℓ + 1) < 4 * hrN k ℓ :=
  ⟨hrP1 hk hℓ, hrCol_lt_hrQ hk hℓ, (hrP2_no_sound hk (le_trans (le_max_left 10 k) hℓ)).left,
   (hrP2_no_sound hk (le_trans (le_max_left 10 k) hℓ)).right, (hrN_step_bounds hk hℓ).left,
   (hrN_step_bounds hk hℓ).right⟩

/-! ### `hrEll`, `padToN`, and Circuit Wire Evaluation Helpers -/

/-- Quadratic lower bound `(ℓ + 1)^2 ≤ hrN k ℓ` for `k ≥ 2` and `ℓ ≥ 1`. -/
theorem hrN_ge_sq_succ {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ) :
    (ℓ + 1) ^ 2 ≤ hrN k ℓ := by
  have hb2 : 2 ≤ hrBits k ℓ := by unfold hrBits; omega
  have hcol : 4 * ℓ ≤ hrCol k ℓ := by
    unfold hrCol
    calc 4 * ℓ = 2 * ℓ * 2 := by ring
      _ ≤ k * ℓ * hrBits k ℓ := Nat.mul_le_mul (Nat.mul_le_mul_right ℓ hk) hb2
  have hR_ge : ℓ ≤ hrR k ℓ := by
    unfold hrR hrM
    calc ℓ = 1 * ℓ * 1 := by ring
      _ ≤ 24 * ℓ * (hrL ℓ + k + 12 + hrB k ℓ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right ℓ (by norm_num)) (by omega)
  have hq_ge : ℓ ≤ hrQ k ℓ := by
    have hpow : 1 ≤ 2 ^ (k * (k - 1) / 2) := Nat.one_le_pow _ _ (by norm_num)
    exact le_trans
      (calc ℓ = 1 * 1 * ℓ := by ring
        _ ≤ 4 * 2 ^ (k * (k - 1) / 2) * hrR k ℓ :=
            Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hpow) hR_ge)
      hrQ_ge_four_mul
  exact le_trans (by nlinarith only [hℓ] : (ℓ + 1) ^ 2 ≤ 4 * ℓ * ℓ)
    (Nat.mul_le_mul hcol hq_ge)

/-- Linear lower bound `ℓ ≤ hrN k ℓ` for `k ≥ 2` and `ℓ ≥ 1`. -/
theorem hrN_ge_self {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ) : ℓ ≤ hrN k ℓ := by
  have h := hrN_ge_sq_succ hk hℓ
  nlinarith only [h, hℓ]

/-- Strict monotonicity of `hrN k` on `[max 10 k, ∞)`. -/
theorem hrN_strictMono_from {k ℓ₁ ℓ₂ : ℕ} (hk : 2 ≤ k) (hℓ₁ : max 10 k ≤ ℓ₁) (hlt : ℓ₁ < ℓ₂) :
    hrN k ℓ₁ < hrN k ℓ₂ := by
  induction ℓ₂ with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · exact lt_trans (ih hlt') (hrN_step_bounds hk (le_trans hℓ₁ (le_of_lt hlt'))).left
    · exact (hrN_step_bounds hk hℓ₁).left

/-- Weak monotonicity of `hrN k` on `[max 10 k, ∞)`. -/
theorem hrN_mono_from {k ℓ₁ ℓ₂ : ℕ} (hk : 2 ≤ k) (hℓ₁ : max 10 k ≤ ℓ₁) (hle : ℓ₁ ≤ ℓ₂) :
    hrN k ℓ₁ ≤ hrN k ℓ₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (hrN_strictMono_from hk hℓ₁ hlt)

private theorem finset_sup_id_mem {s : Finset ℕ} (hs : s.Nonempty) : s.sup id ∈ s := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hne : s.Nonempty
    · rw [Finset.sup_insert]; dsimp only [id_eq]
      rcases max_choice a (s.sup id) with h | h
      · rw [h]; exact Finset.mem_insert_self a s
      · rw [h]; exact Finset.mem_insert_of_mem (ih hne)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.sup_insert, Finset.sup_empty, id_eq, sup_bot_eq, Finset.mem_insert, true_or]

/-- Specification of `hrEll k N`: `max 10 k ≤ hrEll k N` and
`hrN k (hrEll k N) ≤ N < hrN k (hrEll k N + 1)`. -/
theorem hrEll_spec {k N : ℕ} (hk : 2 ≤ k) (hN : hrN k (max 10 k) ≤ N) :
    max 10 k ≤ hrEll k N ∧ hrN k (hrEll k N) ≤ N ∧ N < hrN k (hrEll k N + 1) := by
  set s := (Finset.Icc (max 10 k) N).filter (fun ℓ => hrN k ℓ ≤ N)
  have hmem0 : max 10 k ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_trans (hrN_ge_self hk (by omega)) hN⟩, hN⟩
  have hEq : hrEll k N = s.sup id := by
    unfold hrEll; simp only [hk, hN, and_self, ↓reduceIte]; rfl
  have hmem' := Finset.mem_filter.mp (hEq ▸ finset_sup_id_mem ⟨max 10 k, hmem0⟩)
  have hge : max 10 k ≤ hrEll k N := (Finset.mem_Icc.mp hmem'.left).left
  refine ⟨hge, hmem'.right, ?_⟩
  by_contra hnot
  have hleN : hrN k (hrEll k N + 1) ≤ N := Nat.le_of_not_lt hnot
  have hmem_succ : hrEll k N + 1 ∈ s :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_trans (hrN_ge_self hk (by omega)) hleN⟩, hleN⟩
  have hsup_le : hrEll k N + 1 ≤ hrEll k N := by
    rw [hEq] at hmem_succ ⊢; exact Finset.le_sup (f := id) hmem_succ
  omega

/-- Left inverse property `hrEll k (hrN k ℓ) = ℓ` for `ℓ ≥ max 10 k`. -/
theorem hrEll_hrN {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ) :
    hrEll k (hrN k ℓ) = ℓ := by
  obtain ⟨hge, hle, hlt⟩ := hrEll_spec hk (hrN_mono_from hk le_rfl hℓ)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · have h3 := hrN_mono_from hk (by omega) (by omega : hrEll k (hrN k ℓ) + 1 ≤ ℓ); omega
  · have h3 := hrN_strictMono_from hk hℓ h2; omega

private theorem prod_idx_lt {m q : ℕ} (i : Fin m) (j : Fin q) :
    i.val * q + j.val < m * q := by
  calc i.val * q + j.val < i.val * q + q := Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * q := by ring
    _ ≤ m * q := Nat.mul_le_mul_right q i.isLt

private theorem prod_idx_div_mod {m q : ℕ} (hq : 0 < q) (i : Fin m) (j : Fin q) :
    (i.val * q + j.val) / q = i.val ∧ (i.val * q + j.val) % q = j.val :=
  ⟨by rw [mul_comm i.val q, Nat.mul_add_div hq, Nat.div_eq_of_lt j.isLt, add_zero],
   by rw [mul_comm i.val q, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]⟩

/-- Membership characterization for active coordinates `idx < m * q` under `padToN`. -/
theorem mem_padToN_iff_lt {m q N : ℕ} (hq : 0 < q) (z : Finset (Fin m × Fin q))
    (idx : Fin N) (hidx : idx.val < m * q) :
    idx ∈ padToN N z ↔
      (⟨idx.val / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)⟩,
       ⟨idx.val % q, Nat.mod_lt _ hq⟩) ∈ z := by
  unfold padToN; rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, i, j, hij, heq⟩
    have hdm := prod_idx_div_mod hq i j
    rw [heq] at hdm
    rwa [show (⟨idx.val / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)⟩ : Fin m) = i from
      Fin.ext hdm.left, show (⟨idx.val % q, Nat.mod_lt _ hq⟩ : Fin q) = j from Fin.ext hdm.right]
  · intro hmem
    refine ⟨Finset.mem_univ idx, _, _, hmem, ?_⟩
    dsimp only; rw [mul_comm (idx.val / q) q]; exact Nat.div_add_mod idx.val q

/-- Dummy coordinates `idx ≥ m * q` never belong to `padToN N z`. -/
theorem not_mem_padToN_of_ge {m q N : ℕ} (z : Finset (Fin m × Fin q))
    (idx : Fin N) (hidx : m * q ≤ idx.val) :
    idx ∉ padToN N z := by
  unfold padToN; rw [Finset.mem_filter]
  rintro ⟨_, i, j, _, heq⟩
  have hlt := prod_idx_lt i j; omega

/-- `padToN N` reflects and preserves subset inclusion whenever `m * q ≤ N` and `0 < q`. -/
theorem padToN_subset_iff {m q N : ℕ} (hq : 0 < q) (hN : m * q ≤ N)
    (A B : Finset (Fin m × Fin q)) :
    padToN N A ⊆ padToN N B ↔ A ⊆ B := by
  constructor
  · intro hsub p hp
    have hlt := prod_idx_lt p.fst p.snd
    let idx : Fin N := ⟨p.fst.val * q + p.snd.val, lt_of_lt_of_le hlt hN⟩
    have hB : idx ∈ padToN N B :=
      hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.fst, p.snd, hp, rfl⟩)
    rw [mem_padToN_iff_lt hq B idx hlt] at hB
    have hdm := prod_idx_div_mod hq p.fst p.snd
    have hp_eq : (⟨idx.val / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩,
        ⟨idx.val % q, Nat.mod_lt _ hq⟩) = p :=
      Prod.ext (Fin.ext hdm.left) (Fin.ext hdm.right)
    rwa [hp_eq] at hB
  · intro hsub idx hidx
    rcases Finset.mem_filter.mp hidx with ⟨_, i, j, hij, heq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, hsub hij, heq⟩

/-- `padToN N` preserves nonemptiness whenever `m * q ≤ N`. -/
theorem padToN_nonempty {m q N : ℕ} (hN : m * q ≤ N)
    {A : Finset (Fin m × Fin q)} (hA : A.Nonempty) :
    (padToN N A).Nonempty := by
  rcases hA with ⟨p, hp⟩
  exact ⟨⟨p.fst.val * q + p.snd.val, lt_of_lt_of_le (prod_idx_lt p.fst p.snd) hN⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.fst, p.snd, hp, rfl⟩⟩

/-- Evaluating a gate wire `Wire.gate prev` agrees with `evalPrefix` at depth `g`. -/
theorem evalWire_gate_eq_evalPrefix {k N S : ℕ} (C : MonotoneRealCircuit k N S)
    (x : Finset (Fin N)) {g : ℕ} (hg : g ≤ S) (prev : Fin g) :
    C.evalWire x hg (Wire.gate prev) = C.evalPrefix x g hg prev :=
  (evalPrefix_eq C x hg le_rfl prev).symm

/-- One-step unfolding of `evalPrefix` at its last gate `m`. -/
theorem evalPrefix_succ_last {k N S : ℕ} (C : MonotoneRealCircuit k N S)
    (x : Finset (Fin N)) {m : ℕ} (hm : m + 1 ≤ S) :
    C.evalPrefix x (m + 1) hm ⟨m, Nat.lt_succ_self m⟩ =
      C.gateFn ⟨m, hm⟩ (fun j => C.evalWire x (Nat.le_of_succ_le hm) (C.gateIn ⟨m, hm⟩ j)) := by
  rw [evalPrefix_eq C x hm le_rfl ⟨m, Nat.lt_succ_self m⟩]
  exact evalGate_eq C x ⟨m, hm⟩

end Cslib.Circuits.Monotone.RealWPluck
