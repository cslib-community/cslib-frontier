/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.ConcreteScheme
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.WorstToAverage
import CslibFrontier.Computability.Complexity.AverageCase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete non-vacuous regimes on `sudanHadamardNWScheme`

This module instantiates `GapMINKTRegime` and `GapMKtPRegime` on the concrete compressing scheme
`Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardNWScheme`, proving non-vacuity of the resulting gap
parameters and deriving concrete `PromiseCoRP` (`⊆ PromiseBPP`) worst-case to average-case
corollaries for `GapMINKT` and `GapMKtP`.

## Main definitions

* `Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardSigma`,
  `Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardTau`: concrete superlinear size gap and slightly
  superpolynomial time gap paired with `sudanHadamardNWScheme`.
* `Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardS₁`,
  `Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardS₂`: concrete `GapMKtP` thresholds
  `n / ⌈log₂(n + 16)⌉²` and `max (s₁ n) (n / ⌈log₂(⌈log₂(n + 16)⌉ + 2)⌉)`.
* `Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardGapMINKTRegime`,
  `Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardGapMKtPRegime`: concrete non-vacuous regimes
  witnessing `GapMINKTRegime` and `GapMKtPRegime` on `sudanHadamardNWScheme`.

## Main results

* `Cslib.Kolmogorov.KtNonBlackBox.le_sudanHadamardSigma`,
  `Cslib.Kolmogorov.KtNonBlackBox.le_sudanHadamardTau`,
  `Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardS₁_le_sudanHadamardS₂`: monotonicity / ordering
  properties of the concrete gap functions.
* `Cslib.Kolmogorov.KtNonBlackBox.exists_sudanHadamardSigma_lt`,
  `Cslib.Kolmogorov.KtNonBlackBox.exists_sudanHadamardS₁_lt_S₂_lt`: asymptotic non-vacuity of the
  concrete `GapMINKT` and `GapMKtP` gaps.
* `Cslib.Kolmogorov.KtNonBlackBox.gapMINKT_sudanHadamard_mem_PromiseCoRP_of_distNP_subset_avgP`,
  `Cslib.Kolmogorov.KtNonBlackBox.gapMKtP_sudanHadamard_mem_PromiseCoRP_of_paddedMKtP_mem_avgP`:
  concrete `PromiseCoRP` corollaries on `sudanHadamardNWScheme`.
-/

public section

namespace Cslib.Kolmogorov.KtNonBlackBox

open Cslib Cslib.Complexity Cslib.Kolmogorov
open _root_.Turing.MultiTapeTM ComputableInPolyTime

/-- Concrete superlinear `GapMINKT` size gap paired with `sudanHadamardNWScheme`. -/
@[expose] def sudanHadamardSigma (n s : ℕ) : ℕ :=
  64 * (n / Nat.clog 2 (n + 16)) + (s + 1) * Nat.clog 2 (n + 16) + (Nat.clog 2 (n + 16)) ^ 3

/-- Concrete slightly superpolynomial `GapMINKT` time gap paired with
`sudanHadamardNWScheme`. -/
@[expose] def sudanHadamardTau (n t : ℕ) : ℕ :=
  (n + t + 2) ^ (Nat.clog 2 (Nat.clog 2 (n + 16) + 2) + 4)

/-- Concrete `GapMKtP` YES-threshold `n / ⌈log₂(n + 16)⌉²` paired with
`sudanHadamardNWScheme`. -/
@[expose] def sudanHadamardS₁ (n : ℕ) : ℕ :=
  n / (Nat.clog 2 (n + 16) ^ 2)

/-- Concrete `GapMKtP` NO-threshold paired with `sudanHadamardNWScheme`. -/
@[expose] def sudanHadamardS₂ (n : ℕ) : ℕ :=
  max (sudanHadamardS₁ n) (n / Nat.clog 2 (Nat.clog 2 (n + 16) + 2))

theorem le_sudanHadamardSigma (n s : ℕ) : s ≤ sudanHadamardSigma n s := by
  have hL : 1 ≤ Nat.clog 2 (n + 16) := Nat.clog_pos Nat.one_lt_two (by omega)
  have h1 : s ≤ (s + 1) * Nat.clog 2 (n + 16) :=
    le_trans (Nat.le_succ s) (Nat.le_mul_of_pos_right (s + 1) hL)
  dsimp only [sudanHadamardSigma]
  omega

theorem le_sudanHadamardTau (n t : ℕ) : t ≤ sudanHadamardTau n t := by
  have h := Nat.le_self_pow (by omega : Nat.clog 2 (Nat.clog 2 (n + 16) + 2) + 4 ≠ 0) (n + t + 2)
  dsimp only [sudanHadamardTau]
  omega

private theorem succ_le_sudanHadamardTau (n t : ℕ) : n + 1 ≤ sudanHadamardTau n t := by
  have h := Nat.le_self_pow (by omega : Nat.clog 2 (Nat.clog 2 (n + 16) + 2) + 4 ≠ 0) (n + t + 2)
  dsimp only [sudanHadamardTau]
  omega

theorem sudanHadamardS₁_le_sudanHadamardS₂ (n : ℕ) : sudanHadamardS₁ n ≤ sudanHadamardS₂ n :=
  le_max_left _ _

/-! ### Shared asymptotic helpers -/

private theorem lin_le_mul_sq {a b L : ℕ} (hL : 1 ≤ L) : a * L + b ≤ (a + b) * L ^ 2 := by
  have h1 : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
  have h2 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
  have ha := Nat.mul_le_mul_left a h1
  have hb := Nat.le_mul_of_pos_right b h2
  rw [add_mul]
  omega

private theorem pow_five_le_two_pow_pred {k : ℕ} (hk : 25 ≤ k) : k ^ 5 ≤ 2 ^ (k - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => decide
  | succ d ih =>
    have hprev := ih (by omega)
    rw [show 25 + (d + 1) - 1 = (25 + d - 1) + 1 by omega, pow_succ' 2]
    have hm2 : 25 * (25 + d) ≤ (25 + d) ^ 2 := by nlinarith
    have hm3 : 25 * (25 + d) ^ 2 ≤ (25 + d) ^ 3 := by nlinarith
    have hm4 : 25 * (25 + d) ^ 3 ≤ (25 + d) ^ 4 := by nlinarith
    exact (by nlinarith : (25 + (d + 1)) ^ 5 ≤ 2 * (25 + d) ^ 5).trans
      (Nat.mul_le_mul_left 2 hprev)

private theorem clog_two_add_two_le_self {L : ℕ} (hL : 25 ≤ L) : Nat.clog 2 (L + 2) ≤ L := by
  have h2 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow := pow_five_le_two_pow_pred hL
  have hmono : 2 ^ (L - 1) ≤ 2 ^ L := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
  exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by nlinarith)

private theorem mul_clog_two_le_of_ge {C m : ℕ} (hm : 8 * C * C + 4 * C ≤ m) :
    C * Nat.clog 2 m ≤ m := by
  have h1 := Nat.mul_log_le_add_sq Nat.one_lt_two (2 * C) m
  have h2 := nat_clog_two_le_log_two_succ m
  nlinarith

private theorem size_le_clog_two_succ (a : ℕ) : a.size ≤ Nat.clog 2 (a + 1) :=
  Nat.size_le.mpr ((Nat.lt_succ_self a).trans_le (Nat.le_pow_clog Nat.one_lt_two (a + 1)))

private theorem clog_two_add_sixteen_ge {M n : ℕ} (hn : 2 ^ M ≤ n) :
    M ≤ Nat.clog 2 (n + 16) :=
  ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ M < n + 16)).le

private theorem mul_clog_pow_four_le {C n : ℕ} (hn : 2 ^ (max 25 (C + 2)) ≤ n) :
    C * (Nat.clog 2 (n + 16)) ^ 4 ≤ n := by
  set L := Nat.clog 2 (n + 16)
  have hL : max 25 (C + 2) ≤ L := clog_two_add_sixteen_ge hn
  have hpow : L ^ 5 ≤ 2 ^ (L - 1) := pow_five_le_two_pow_pred (le_trans (le_max_left _ _) hL)
  have hlt : 2 ^ (L - 1) < n + 16 := by
    simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n + 16)
  have h16 : 16 ≤ L ^ 4 :=
    le_trans (by decide : 16 ≤ 25 ^ 4) (Nat.pow_le_pow_left (le_trans (le_max_left _ _) hL) 4)
  have hC : C + 2 ≤ L := le_trans (le_max_right _ _) hL
  have hmul : (C + 1) * L ^ 4 + L ^ 4 ≤ L ^ 5 := by
    have : (C + 2) * L ^ 4 ≤ L * L ^ 4 := Nat.mul_le_mul_right _ hC
    linarith [show L * L ^ 4 = L ^ 5 by ring,
      show (C + 2) * L ^ 4 = (C + 1) * L ^ 4 + L ^ 4 by ring]
  nlinarith

private theorem sqrt_div_clog_ge {B n : ℕ} (hn : 2 ^ (max 25 (4 * Nat.clog 2 (B + 2) + 12)) ≤ n) :
    B ≤ Nat.sqrt (n / Nat.clog 2 (n + 16)) := by
  set L := Nat.clog 2 (n + 16)
  have hL : max 25 (4 * Nat.clog 2 (B + 2) + 12) ≤ L := clog_two_add_sixteen_ge hn
  have hL_pow : L < 2 ^ (L / 4 + 2) := by
    have hq : L / 4 + 1 ≤ 2 ^ (L / 4) := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have hB_pow : B ^ 2 + 1 ≤ 2 ^ (2 * Nat.clog 2 (B + 2) + 1) := by
    have hsq : B ^ 2 ≤ 2 ^ (2 * Nat.clog 2 (B + 2)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left ((Nat.le_add_right B 2).trans (Nat.le_pow_clog Nat.one_lt_two _)) 2
    rw [pow_succ' 2]
    have := Nat.one_le_two_pow (n := 2 * Nat.clog 2 (B + 2))
    omega
  have hprod : (B ^ 2 + 1) * L ≤ 2 ^ (L - 1) := by
    calc (B ^ 2 + 1) * L
        ≤ 2 ^ (2 * Nat.clog 2 (B + 2) + 1) * 2 ^ (L / 4 + 2) := Nat.mul_le_mul hB_pow hL_pow.le
      _ = 2 ^ (2 * Nat.clog 2 (B + 2) + 1 + (L / 4 + 2)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right two_pos (by omega)
  have hlt : 2 ^ (L - 1) < n + 16 := by
    simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n + 16)
  rw [add_mul, one_mul] at hprod
  exact Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr
    (by simpa only [sq] using (by omega : B ^ 2 * L ≤ n)))

private theorem sudanHadamard_msgLen_ge_of_sqrt_le {n r : ℕ}
    (hr : Nat.sqrt (n / Nat.clog 2 (n + 16)) ≤ r) : n ≤ sudanHadamardNWScheme.msgLen r := by
  set L := Nat.clog 2 (n + 16)
  have hL_pos : 0 < L := Nat.clog_pos Nat.one_lt_two (by omega)
  have hm_lo : (r + 2000) ^ 2 ≤ sudanHadamardNWScheme.m r := (sudanHadamardNWScheme_m_bounds r).1
  have hdiv_lt : n / L < sudanHadamardNWScheme.m r := by
    have hsq := Nat.lt_succ_sqrt (n / L)
    nlinarith
  have hn_le : n ≤ sudanHadamardNWScheme.m r * L := by
    have hlt := Nat.lt_mul_div_succ n hL_pos
    nlinarith
  have hL_le_m : L ≤ sudanHadamardNWScheme.m r := by
    by_contra hlt
    push Not at hlt
    have hsq16 : ∀ k, 10 ≤ k → k ^ 2 + 16 ≤ 2 ^ (k - 1) := fun k hk => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => decide
      | succ d ih =>
        rw [show 10 + (d + 1) - 1 = (10 + d - 1) + 1 by omega, pow_succ' 2]
        have := ih (by omega)
        nlinarith
    have hpow := hsq16 L (by nlinarith)
    have hclog : 2 ^ (L - 1) < n + 16 := by
      simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n + 16)
    nlinarith
  have h16_le : n + 16 ≤ 12288 * sudanHadamardNWScheme.m r ^ 5 := by
    have hm2 : sudanHadamardNWScheme.m r ^ 2 ≤ sudanHadamardNWScheme.m r ^ 5 :=
      Nat.pow_le_pow_right (by nlinarith) (by decide)
    nlinarith
  have hL_clog := Nat.clog_mono_right 2 h16_le
  have hmsg := sudanHadamardNWScheme_msgLen_ge r
  nlinarith

private theorem four_mul_ell_le_of_ge {r ℓ : ℕ} (hr : 8000000 ≤ r)
    (hℓ : ℓ ≤ (144 + 60 * Nat.clog 2 (r + 2000)) * (2 * (r + 2000))) :
    4 * ℓ ≤ (r + 2000) ^ 2 := by
  have hcl : 960 * Nat.clog 2 (r + 2000) ≤ r + 2000 := mul_clog_two_le_of_ge (by omega)
  have hlin : 8 * (144 + 60 * Nat.clog 2 (r + 2000)) ≤ r + 2000 := by omega
  nlinarith

private theorem poly_eval_le_sum_mul_pow (p : Polynomial ℕ) (x : ℕ) :
    p.eval x ≤ (p.sum fun _ c => c) * (x + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  exact (Nat.pow_le_pow_left (Nat.le_succ x) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos x) (Polynomial.le_natDegree_of_mem_supp i hi))

/-! ### Asymptotic non-vacuity -/

/-- Non-vacuity of `sudanHadamardSigma`: for all sufficiently large `n`,
`sudanHadamardSigma n (n / ⌈log₂(n + 16)⌉²) < n` (in particular `sudanHadamardSigma n 0 < n`). -/
theorem exists_sudanHadamardSigma_lt :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → sudanHadamardSigma n (n / (Nat.clog 2 (n + 16) ^ 2)) < n := by
  refine ⟨2 ^ 132, fun n hn => ?_⟩
  set L := Nat.clog 2 (n + 16)
  have hL : 132 ≤ L := clog_two_add_sixteen_ge hn
  have hdiv1 : L * (n / L) ≤ n := Nat.mul_div_le n L
  have hdiv2 : L * (n / L ^ 2) ≤ n / L := by
    rw [sq, ← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le (n / L) L
  have h65 : 65 * (n / L) * 2 ≤ n := by nlinarith
  have h4 : 8 * L ^ 4 ≤ n :=
    mul_clog_pow_four_le (le_trans (Nat.pow_le_pow_right two_pos (by decide)) hn)
  have h1 : L ≤ L ^ 4 := Nat.le_self_pow (by decide) L
  have h3 : L ^ 3 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn_pos : 0 < n := lt_of_lt_of_le (by decide) hn
  change 64 * (n / L) + (n / L ^ 2 + 1) * L + L ^ 3 < n
  rw [add_mul, one_mul, mul_comm (n / L ^ 2) L]
  omega

/-- Non-vacuity of `sudanHadamardS₁` and `sudanHadamardS₂`: for all sufficiently large `n`,
`0 < sudanHadamardS₁ n < sudanHadamardS₂ n < n`. -/
theorem exists_sudanHadamardS₁_lt_S₂_lt :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      0 < sudanHadamardS₁ n ∧ sudanHadamardS₁ n < sudanHadamardS₂ n ∧ sudanHadamardS₂ n < n := by
  refine ⟨2 ^ 25, fun n hn => ?_⟩
  set L := Nat.clog 2 (n + 16)
  set LL := Nat.clog 2 (L + 2)
  have hL : 25 ≤ L := clog_two_add_sixteen_ge hn
  have hLL_ge : 2 ≤ LL := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ 1 < L + 2)
  have hLL_le : LL ≤ L := clog_two_add_two_le_self hL
  have h4 : 4 * L ^ 4 ≤ n :=
    mul_clog_pow_four_le (le_trans (Nat.pow_le_pow_right two_pos (by decide)) hn)
  have hL2_le : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hs1_pos : 0 < n / L ^ 2 := Nat.div_pos (by omega) (by positivity)
  have hs1_lt_s2 : n / L ^ 2 < n / LL := by
    have hprod : (n / L ^ 2 + 1) * LL ≤ n := by
      have hdiv : L ^ 2 * (n / L ^ 2) ≤ n := Nat.mul_div_le n (L ^ 2)
      have hL2_ge : 2 * LL ≤ L ^ 2 := by nlinarith only [hL, hLL_le]
      have h1 : 2 * ((n / L ^ 2) * LL) ≤ n := by
        calc 2 * ((n / L ^ 2) * LL) = (2 * LL) * (n / L ^ 2) := by ring
          _ ≤ L ^ 2 * (n / L ^ 2) := Nat.mul_le_mul_right _ hL2_ge
          _ ≤ n := hdiv
      have hL1 : L ≤ L ^ 4 := Nat.le_self_pow (by decide) L
      rw [add_mul, one_mul]
      omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < LL)).mpr hprod
  have hs1_lt_n : n / L ^ 2 < n := Nat.div_lt_self (by omega) (by nlinarith)
  have hs2_lt_n : n / LL < n := Nat.div_lt_self (by omega) (by omega)
  exact ⟨hs1_pos, lt_of_lt_of_le hs1_lt_s2 (le_max_right _ _), max_lt hs1_lt_n hs2_lt_n⟩

/-! ### Shared log, step-time, and reconstruction-clock bounds -/

private theorem sudanHadamard_log_bounds {n r m L_sz k : ℕ}
    (hm_lo : (r + 2000) ^ 2 ≤ m) (hm_lin : m ≤ 2 ^ k * n)
    (hL_ub : L_sz ≤ 256 * (4 * (r + 2000) ^ 2) ^ 3) :
    let L := Nat.clog 2 (n + 16)
    m ≤ 2 ^ (L + k) ∧ Nat.clog 2 (m + 1) ≤ L + k + 1 ∧ Nat.clog 2 m ≤ L + k + 1 ∧
      r.size ≤ L + k + 1 ∧ Nat.clog 2 L_sz ≤ 3 * L + 3 * k + 14 := by
  set L := Nat.clog 2 (n + 16)
  have hn16 : n ≤ 2 ^ L := (Nat.le_add_right n 16).trans (Nat.le_pow_clog Nat.one_lt_two _)
  have hm_pow : m ≤ 2 ^ (L + k) :=
    hm_lin.trans ((Nat.mul_le_mul_left _ hn16).trans_eq (by rw [pow_add, mul_comm]))
  have hclog_m1 : Nat.clog 2 (m + 1) ≤ L + k + 1 := by
    refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
    rw [pow_succ']
    have := Nat.one_le_two_pow (n := L + k)
    omega
  have hclog_m : Nat.clog 2 m ≤ L + k + 1 :=
    (Nat.clog_mono_right 2 (Nat.le_succ m)).trans hclog_m1
  have hr_size : r.size ≤ L + k + 1 :=
    (size_le_clog_two_succ r).trans ((Nat.clog_mono_right 2 (Nat.add_le_add_right
      (le_trans (by omega : r ≤ r + 2000)
        ((Nat.le_self_pow (by decide) (r + 2000)).trans hm_lo)) 1)).trans hclog_m1)
  have hclog_L : Nat.clog 2 L_sz ≤ 3 * L + 3 * k + 14 := by
    have h4m : 4 * (r + 2000) ^ 2 ≤ 4 * 2 ^ (L + k) :=
      (Nat.mul_le_mul_left 4 hm_lo).trans (Nat.mul_le_mul_left 4 hm_pow)
    refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
    calc L_sz ≤ 256 * (4 * (r + 2000) ^ 2) ^ 3 := hL_ub
      _ ≤ 256 * (4 * 2 ^ (L + k)) ^ 3 := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left h4m 3)
      _ = 2 ^ 14 * (2 ^ (L + k)) ^ 3 := by ring
      _ = 2 ^ (3 * L + 3 * k + 14) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  exact ⟨hm_pow, hclog_m1, hclog_m, hr_size, hclog_L⟩

private theorem sudanHadamard_step_and_tmin_bounds (p_rec : Polynomial ℕ)
    {C_prog C_time D_time n r m L_sz padExp θ progLen T_step k : ℕ}
    (hk : k ≤ 8) (hL25 : 25 ≤ Nat.clog 2 (n + 16))
    (hL2_le : Nat.clog 2 (n + 16) ^ 2 ≤ n + 16)
    (hm_pow : m ≤ 2 ^ (Nat.clog 2 (n + 16) + k)) (hm_lin : m ≤ 2 ^ k * n)
    (hr_size : r.size ≤ Nat.clog 2 (n + 16) + k + 1)
    (hclog_m : Nat.clog 2 m ≤ Nat.clog 2 (n + 16) + k + 1)
    (hclog_L : Nat.clog 2 L_sz ≤ 3 * Nat.clog 2 (n + 16) + 3 * k + 14)
    (hsum_sz : θ.size + padExp.size + 1 ≤ 5 * Nat.clog 2 (n + 16))
    (hprog : progLen = C_prog * (θ.size + padExp.size + 1) ^ 2)
    (hTstep : T_step = C_time * (2 ^ padExp) ^ D_time * (m + θ.size + padExp.size + 1) ^ D_time) :
    let L := Nat.clog 2 (n + 16)
    let E_T := Nat.clog 2 (C_time + 1) + D_time * (padExp + L + k + 1)
    let K_arg := Nat.clog 2 (50 * C_prog + 1000) + 6
    let C_p := p_rec.sum (fun _ c => c) + 1
    let arg := m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size + 2 * progLen + T_step + 2
    progLen ≤ 25 * C_prog * L ^ 2 ∧ T_step.size ≤ E_T + 1 ∧
      Nat.clog 2 (p_rec.eval arg + 1) ≤
        Nat.clog 2 (C_p + 1) + p_rec.natDegree * (E_T + L + K_arg) := by
  set L := Nat.clog 2 (n + 16)
  set E_T := Nat.clog 2 (C_time + 1) + D_time * (padExp + L + k + 1)
  set K_arg := Nat.clog 2 (50 * C_prog + 1000) + 6
  set C_p := p_rec.sum (fun _ c => c) + 1
  set nonT := m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size + 2 * progLen + 2
  have hprogLen : progLen ≤ 25 * C_prog * L ^ 2 := by
    rw [hprog]
    calc C_prog * (θ.size + padExp.size + 1) ^ 2 ≤ C_prog * (5 * L) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum_sz 2)
      _ = 25 * C_prog * L ^ 2 := by ring
  have hT_pow : T_step + 1 ≤ 2 ^ (E_T + 1) := by
    have h5L : 5 * L ≤ 2 ^ (L + k) :=
      ((by nlinarith : 5 * L ≤ L ^ 2).trans hL2_le).trans
        ((Nat.le_pow_clog Nat.one_lt_two _).trans (Nat.pow_le_pow_right two_pos (by omega)))
    have hsum_le : m + θ.size + padExp.size + 1 ≤ 2 ^ (L + k + 1) := by
      rw [pow_succ']
      omega
    have hT_le : T_step ≤ 2 ^ E_T := by
      rw [hTstep]
      calc C_time * (2 ^ padExp) ^ D_time * (m + θ.size + padExp.size + 1) ^ D_time
          ≤ 2 ^ Nat.clog 2 (C_time + 1) * (2 ^ padExp) ^ D_time * (2 ^ (L + k + 1)) ^ D_time := by
            gcongr
            exact (Nat.le_succ C_time).trans (Nat.le_pow_clog Nat.one_lt_two _)
        _ = 2 ^ E_T := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
            congr 1
            dsimp only [E_T]
            ring
    rw [pow_succ']
    have := Nat.one_le_two_pow (n := E_T)
    omega
  have hT_size : T_step.size ≤ E_T + 1 :=
    (size_le_clog_two_succ T_step).trans ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hT_pow)
  have hnonT : nonT ≤ (50 * C_prog + 1000) * (n + 16) := by
    have hm256 : m ≤ 256 * n :=
      hm_lin.trans (Nat.mul_le_mul_right n (Nat.pow_le_pow_right two_pos hk))
    have h2p : 2 * progLen ≤ 50 * C_prog * (n + 16) :=
      ((Nat.mul_le_mul_left 2 hprogLen).trans_eq (by ring)).trans (Nat.mul_le_mul_left _ hL2_le)
    have hL10 : 10 * L ≤ n + 16 := (by nlinarith : 10 * L ≤ L ^ 2).trans hL2_le
    dsimp only [nonT]
    rw [add_mul]
    omega
  have harg_pow : nonT + T_step + 1 ≤ 2 ^ (E_T + L + K_arg) := by
    have hnonT_pow : nonT ≤ 2 ^ (L + Nat.clog 2 (50 * C_prog + 1000)) := by
      rw [pow_add, mul_comm (2 ^ L)]
      exact hnonT.trans (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
        (Nat.le_pow_clog Nat.one_lt_two _))
    have h1 := hnonT_pow.trans (Nat.pow_le_pow_right two_pos (by omega : _ ≤ E_T + L + K_arg - 1))
    have h2 := hT_pow.trans
      (Nat.pow_le_pow_right two_pos (by omega : E_T + 1 ≤ E_T + L + K_arg - 1))
    have h3 : 2 ^ (E_T + L + K_arg) = 2 * 2 ^ (E_T + L + K_arg - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  have ht_pow : p_rec.eval (nonT + T_step) + 1 ≤
      2 ^ (Nat.clog 2 (C_p + 1) + p_rec.natDegree * (E_T + L + K_arg)) := by
    have hp := poly_eval_le_sum_mul_pow p_rec (nonT + T_step)
    have hpos : 1 ≤ (nonT + T_step + 1) ^ p_rec.natDegree := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have ht_le : p_rec.eval (nonT + T_step) + 1 ≤
        (C_p + 1) * (nonT + T_step + 1) ^ p_rec.natDegree := by
      change p_rec.eval _ + 1 ≤ ((p_rec.sum fun _ c => c) + 1 + 1) * _
      rw [add_mul, one_mul, add_mul, one_mul]
      omega
    calc p_rec.eval (nonT + T_step) + 1
        ≤ 2 ^ Nat.clog 2 (C_p + 1) * (2 ^ (E_T + L + K_arg)) ^ p_rec.natDegree :=
          ht_le.trans (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
            (Nat.pow_le_pow_left harg_pow _))
      _ = 2 ^ (Nat.clog 2 (C_p + 1) + p_rec.natDegree * (E_T + L + K_arg)) := by
          rw [← pow_mul, ← pow_add, mul_comm _ p_rec.natDegree]
  have harg_eq : m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size + 2 * progLen +
      T_step + 2 = nonT + T_step := by
    dsimp only [nonT]
    omega
  exact ⟨hprogLen, hT_size, harg_eq.symm ▸ (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ht_pow⟩

/-! ### Concrete `GapMINKT` regime on `sudanHadamardNWScheme` -/

private theorem sudanHadamard_minkt_tau_le
    {p_rec : Polynomial ℕ} {C_gen D_gen C_prog C_time D_time C_take D_take c_take : ℕ}
    {n t s r m L_sz k_t len padExp θ progLen T_step B_uncond : ℕ}
    (hn : 2 ^ 25 ≤ n) (hs : s < n + copyOverhead)
    (hm_lo : (r + 2000) ^ 2 ≤ m) (hm_lin : m ≤ 256 * n) (hlen : len ≤ m)
    (hsum_sz : θ.size + padExp.size + 1 ≤ 5 * Nat.clog 2 (n + 16))
    (hprogLen : progLen ≤ 25 * C_prog * Nat.clog 2 (n + 16) ^ 2)
    (hclog_m : Nat.clog 2 m ≤ Nat.clog 2 (n + 16) + 9)
    (hclog_L : Nat.clog 2 L_sz ≤ 3 * Nat.clog 2 (n + 16) + 38)
    (hr_size : r.size ≤ Nat.clog 2 (n + 16) + 9)
    (hpadExp_eq : padExp = max (Nat.clog 2 (m + 1))
      (Nat.clog 2 C_gen + D_gen * max r.size k_t + D_gen * Nat.clog 2 (len + 1)))
    (hk_t_eq : k_t = Nat.clog 2 (t + 1))
    (hTstep_eq : T_step = C_time * (2 ^ padExp) ^ D_time * (m + θ.size + padExp.size + 1) ^ D_time)
    (hM_bounds : 2 * (C_gen + 1) ≤ n + t + 2 ∧ 50 * C_prog + 1000 ≤ n + t + 2 ∧
      C_time + (p_rec.sum (fun _ c => c) + 1) + C_take + copyOverhead + 1000 ≤ n + t + 2)
    (hLL_ge : (p_rec.natDegree * ((4 * D_gen + 4) * D_time + 4) + 5) * D_take + 1 ≤
      Nat.clog 2 (Nat.clog 2 (n + 16) + 2))
    (hσ_le : B_uncond + 2 * n.size +
      2 * Nat.clog 2 (p_rec.eval (m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size +
        2 * progLen + T_step + 2) + 1) + c_take ≤ sudanHadamardSigma n s) :
    let t_min := p_rec.eval (m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size +
      2 * progLen + T_step + 2)
    let k_tmin := Nat.clog 2 (t_min + 1)
    C_take * (2 ^ max n.size k_tmin) ^ D_take *
      (2 * n.size + 2 * k_tmin + B_uncond + 4) ^ D_take ≤ sudanHadamardTau n t := by
  set L := Nat.clog 2 (n + 16)
  set M := n + t + 2
  set d_p := p_rec.natDegree
  set E₁ := (4 * D_gen + 4) * D_time + 4
  set arg := m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size + 2 * progLen + T_step + 2
  set t_min := p_rec.eval arg
  set k_tmin := Nat.clog 2 (t_min + 1)
  have hL25 : 25 ≤ L := clog_two_add_sixteen_ge hn
  have h4_1 : 1 * L ^ 4 ≤ n :=
    mul_clog_pow_four_le (le_trans (Nat.pow_le_pow_right two_pos (by decide)) hn)
  have hL_le_n : L ≤ n := (Nat.le_self_pow (by decide : 4 ≠ 0) L).trans (by omega)
  have hmul_M2 (c x : ℕ) (hc : c ≤ M) (hx : x ≤ c * M) : x ≤ M ^ 2 :=
    hx.trans ((Nat.mul_le_mul_right M hc).trans_eq (sq M).symm)
  have hpad_M : 2 ^ padExp ≤ M ^ (4 * D_gen + 2) := by
    have hmax_M : 2 ^ max r.size k_t ≤ M ^ 2 := by
      have hr_le_m : r ≤ m := le_trans (by omega) ((Nat.le_self_pow (by decide) _).trans hm_lo)
      rcases max_cases r.size k_t with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact heq.symm ▸ hmul_M2 514 _ (by omega) ((Nat.two_pow_size_le r).trans (by omega))
      · exact (heq.trans hk_t_eq).symm ▸ hmul_M2 2 _ (by omega)
          ((Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero t)).trans (by omega))
    rw [hpadExp_eq]
    rcases max_cases (Nat.clog 2 (m + 1)) (Nat.clog 2 C_gen + D_gen * max r.size k_t +
        D_gen * Nat.clog 2 (len + 1)) with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.symm ▸ (hmul_M2 514 _ (by omega) ((Nat.pow_clog_le_mul Nat.one_lt_two
        (Nat.succ_ne_zero m)).trans (by omega))).trans (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [h, pow_add, pow_add, mul_comm D_gen, mul_comm D_gen, pow_mul, pow_mul]
      have hlen_M : 2 ^ Nat.clog 2 (len + 1) ≤ M ^ 2 := hmul_M2 514 _ (by omega)
        ((Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero len)).trans (by omega))
      calc 2 ^ Nat.clog 2 C_gen * (2 ^ max r.size k_t) ^ D_gen * (2 ^ Nat.clog 2 (len + 1)) ^ D_gen
          ≤ M * (M ^ 2) ^ D_gen * (M ^ 2) ^ D_gen := by
            gcongr
            exact (Nat.two_pow_clog_two_le C_gen).trans hM_bounds.1
        _ = M ^ (4 * D_gen + 1) := by
            rw [← pow_mul]
            ring
        _ ≤ M ^ (4 * D_gen + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hTstep_M : T_step ≤ M ^ ((4 * D_gen + 4) * D_time + 1) := by
    have hsum_M : m + θ.size + padExp.size + 1 ≤ M ^ 2 := hmul_M2 265 _ (by omega) (by omega)
    rw [hTstep_eq]
    calc C_time * (2 ^ padExp) ^ D_time * (m + θ.size + padExp.size + 1) ^ D_time
        ≤ M * (M ^ (4 * D_gen + 2)) ^ D_time * (M ^ 2) ^ D_time := by
          gcongr
          omega
      _ = M ^ ((4 * D_gen + 4) * D_time + 1) := by
          rw [← pow_mul, ← pow_mul]
          ring
  have harg_M : arg + 1 ≤ M ^ E₁ := by
    have h1 : 2 * progLen ≤ 50 * C_prog * M ^ 2 :=
      ((Nat.mul_le_mul_left 2 hprogLen).trans_eq (by ring)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : L ≤ M) 2))
    have h2 : m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size + 3 ≤ 1000 * M ^ 2 :=
      (by omega : _ ≤ 1000 * M).trans (Nat.mul_le_mul_left 1000 (Nat.le_self_pow (by decide) M))
    have hnonT : m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size + 2 * progLen + 3 ≤
        M ^ 3 := by
      have : m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size + 2 * progLen + 3 ≤
          (50 * C_prog + 1000) * M ^ 2 := by
        rw [add_mul]
        omega
      exact this.trans ((Nat.mul_le_mul_right _ hM_bounds.2.1).trans_eq (by ring))
    have h3 := hnonT.trans (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ E₁ - 1))
    have hT := hTstep_M.trans (Nat.pow_le_pow_right (by omega) (by omega : _ ≤ E₁ - 1))
    have h2m : 2 * M ^ (E₁ - 1) ≤ M ^ E₁ :=
      (Nat.mul_le_mul_right _ (by omega : 2 ≤ M)).trans_eq
        (by rw [← pow_succ', Nat.sub_add_cancel (by omega)])
    dsimp only [arg]
    omega
  have htmin_M : t_min + 1 ≤ M ^ (d_p * E₁ + 1) := by
    have ht : t_min + 1 ≤ ((p_rec.sum fun _ c => c) + 1) * (arg + 1) ^ d_p := by
      rw [add_mul, one_mul]
      exact Nat.add_le_add (poly_eval_le_sum_mul_pow p_rec arg)
        (Nat.one_le_pow _ _ (Nat.succ_pos arg))
    exact (ht.trans (Nat.mul_le_mul (by omega : (p_rec.sum fun _ c => c) + 1 ≤ M)
      (Nat.pow_le_pow_left harg_M _))).trans_eq
      (by rw [← pow_mul, mul_comm E₁ d_p, pow_succ'])
  have hktmin_M : 2 ^ max n.size k_tmin ≤ M ^ (d_p * E₁ + 2) := by
    rcases max_cases n.size k_tmin with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact heq.symm ▸ (hmul_M2 2 _ (by omega) ((Nat.two_pow_size_le n).trans (by omega))).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    · exact heq.symm ▸ ((Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero t_min)).trans
        (Nat.mul_le_mul_left 2 htmin_M)).trans
        ((Nat.mul_le_mul_right _ (by omega : 2 ≤ M)).trans_eq (pow_succ' M _).symm)
  have hB_M : 2 * n.size + 2 * k_tmin + B_uncond + 4 ≤ M ^ 3 := by
    have hdiv := Nat.div_le_self n L
    have hL3 : L ^ 3 ≤ n := (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4)).trans (by omega)
    have hsL : (s + 1) * L ≤ 2 * M ^ 2 :=
      (Nat.mul_le_mul (by omega : s + 1 ≤ 2 * M) (by omega : L ≤ M)).trans_eq (by ring)
    have hlin : 64 * (n / L) + L ^ 3 + 4 ≤ M ^ 2 := hmul_M2 70 _ (by omega) (by omega)
    change _ ≤ 64 * (n / L) + (s + 1) * L + L ^ 3 at hσ_le
    exact (by omega : _ ≤ 3 * M ^ 2).trans
      ((Nat.mul_le_mul_right _ (by omega : 3 ≤ M)).trans_eq (by ring))
  calc C_take * (2 ^ max n.size k_tmin) ^ D_take * (2 * n.size + 2 * k_tmin + B_uncond + 4) ^ D_take
      ≤ M * (M ^ (d_p * E₁ + 2)) ^ D_take * (M ^ 3) ^ D_take := by
        gcongr
        omega
    _ = M ^ ((d_p * E₁ + 5) * D_take + 1) := by
        rw [← pow_mul, ← pow_mul]
        ring
    _ ≤ sudanHadamardTau n t :=
        Nat.pow_le_pow_right (by omega) (hLL_ge.trans (Nat.le_add_right _ 4))

private theorem sudanHadamard_minkt_eventually
    (p_rec : Polynomial ℕ)
    (c_rec C_gen D_gen c_gen C_prog C_time D_time C_take D_take c_take : ℕ) :
    ∃ N₀ : ℕ, ∀ n t s : ℕ, N₀ ≤ n → 0 < t → s < n + copyOverhead → ¬ (s + 1 ≤ Nat.log 2 t) →
      let r := Nat.sqrt (n / Nat.clog 2 (n + 16)) + Nat.sqrt (16 * s)
      let k_t := Nat.clog 2 (t + 1)
      let len := 2 * r.size + 2 * s + 2 * k_t + sudanHadamardNWScheme.ℓ r + 3
      let padExp := max (Nat.clog 2 (sudanHadamardNWScheme.m r + 1))
        (Nat.clog 2 C_gen + D_gen * max r.size k_t + D_gen * Nat.clog 2 (len + 1))
      let θ := 2 * r.size + 2 * s + 2 * k_t + sudanHadamardNWScheme.ℓ r + c_gen
      let progLen := C_prog * (θ.size + padExp.size + 1) ^ 2
      let T_step := C_time * (2 ^ padExp) ^ D_time *
        (sudanHadamardNWScheme.m r + θ.size + padExp.size + 1) ^ D_time
      let B_uncond := sudanHadamardNWScheme.m r * 2 ^ sudanHadamardNWScheme.a r +
        Nat.clog 2 (sudanHadamardNWScheme.m r) + Nat.clog 2 (sudanHadamardNWScheme.L r) +
        2 * r.size + 4 * progLen + 2 * T_step.size + c_rec
      let t_min := p_rec.eval (sudanHadamardNWScheme.m r * 2 ^ sudanHadamardNWScheme.a r +
        Nat.clog 2 (sudanHadamardNWScheme.m r) + Nat.clog 2 (sudanHadamardNWScheme.L r) +
        2 * r.size + 2 * progLen + T_step + 2)
      let k_tmin := Nat.clog 2 (t_min + 1)
      let t_take := C_take * (2 ^ max n.size k_tmin) ^ D_take *
        (2 * n.size + 2 * k_tmin + B_uncond + 4) ^ D_take
      θ + 2 < sudanHadamardNWScheme.m r ∧
      B_uncond + 2 * n.size + 2 * k_tmin + c_take ≤ sudanHadamardSigma n s ∧
      t_take ≤ sudanHadamardTau n t := by
  let C_p := p_rec.sum (fun _ c => c) + 1
  let d_p := p_rec.natDegree
  let A_pad := D_gen + 1
  let B_pad := C_gen + 22 * D_gen + 10
  let K_arg := Nat.clog 2 (50 * C_prog + 1000) + 6
  let K_step := Nat.clog 2 (C_time + 1) + 9 * D_time
  let K_s := 2 * (1 + d_p) * D_time * A_pad + 384
  let K_L := 96000000 + c_rec + c_take + 73 + 100 * C_prog +
    2 * (1 + d_p) * (K_step + D_time * (B_pad + 1)) +
    2 * (Nat.clog 2 (C_p + 1) + d_p * (K_arg + 1) + 1)
  let E_final := (d_p * ((4 * D_gen + 4) * D_time + 4) + 5) * D_take + 1
  let B_r := 8000000 + c_gen
  let L_req := max 25 (max (4 * Nat.clog 2 (B_r + 2) + 12) (max K_s (max K_L
    (max (Nat.clog 2 (3 * (A_pad + B_pad) + 1) + 12) (max (2 ^ E_final)
      (max (192 * copyOverhead + 48000000) (max (2 * (C_gen + 1)) (max (50 * C_prog + 1000)
        (C_time + C_p + C_take + copyOverhead + 1000)))))))))
  refine ⟨2 ^ L_req, fun n t s hn _ hs hnotlog => ?_⟩
  dsimp only
  have hL_ge : L_req ≤ Nat.clog 2 (n + 16) := clog_two_add_sixteen_ge hn
  have hn_ge : L_req ≤ n := le_trans Nat.lt_two_pow_self.le hn
  simp only [L_req, max_le_iff] at hL_ge hn_ge
  obtain ⟨hL25, _, hKs_le, hKL_le, hAB_le, h2E_le, _, _, _, _⟩ := hL_ge
  obtain ⟨_, _, _, _, _, _, hn_const, _, _, _⟩ := hn_ge
  have hn25 : 2 ^ 25 ≤ n := le_trans (Nat.pow_le_pow_right two_pos (le_max_left _ _)) hn
  have hr_ge_raw : B_r ≤ Nat.sqrt (n / Nat.clog 2 (n + 16)) :=
    sqrt_div_clog_ge (le_trans (Nat.pow_le_pow_right two_pos
      (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hn)
  have h4_1 : 1 * Nat.clog 2 (n + 16) ^ 4 ≤ n :=
    mul_clog_pow_four_le (le_trans (Nat.pow_le_pow_right two_pos (by decide)) hn25)
  clear hn
  generalize hr_def : Nat.sqrt (n / Nat.clog 2 (n + 16)) + Nat.sqrt (16 * s) = r
  have hm_bds := sudanHadamardNWScheme_m_bounds r
  have hℓ_ub := sudanHadamardNWScheme_ℓ_le r
  have hL_ub := sudanHadamardNWScheme_L_le r
  rw [sudanHadamardNWScheme_a r]
  generalize sudanHadamardNWScheme.m r = m at hm_bds ⊢
  generalize sudanHadamardNWScheme.ℓ r = ℓ at hℓ_ub ⊢
  generalize sudanHadamardNWScheme.L r = L_sz at hL_ub ⊢
  generalize hk_t_def : Nat.clog 2 (t + 1) = k_t
  generalize hlen_def : 2 * r.size + 2 * s + 2 * k_t + ℓ + 3 = len
  generalize hpad_def : max (Nat.clog 2 (m + 1))
    (Nat.clog 2 C_gen + D_gen * max r.size k_t + D_gen * Nat.clog 2 (len + 1)) = padExp
  generalize hθ_def : 2 * r.size + 2 * s + 2 * k_t + ℓ + c_gen = θ
  generalize hprog_def : C_prog * (θ.size + padExp.size + 1) ^ 2 = progLen
  generalize hTstep_def : C_time * (2 ^ padExp) ^ D_time *
    (m + θ.size + padExp.size + 1) ^ D_time = T_step
  set L := Nat.clog 2 (n + 16)
  have hL2_le : L ^ 2 ≤ n + 16 :=
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)).trans (by omega)
  have hk_t : k_t ≤ s + 1 := hk_t_def ▸ (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
    ((Nat.lt_pow_succ_log_self Nat.one_lt_two t).trans_le
      (Nat.pow_le_pow_right two_pos (by omega : Nat.log 2 t + 1 ≤ s + 1)))
  have hr_ge : B_r ≤ r := hr_def ▸ hr_ge_raw.trans (Nat.le_add_right _ _)
  have hm_ub : m ≤ 12 * (n / L) + 192 * s + 48000000 := by
    have hsq1 : Nat.sqrt (n / L) ^ 2 ≤ n / L := by simpa only [sq] using Nat.sqrt_le (n / L)
    have hsq2 : Nat.sqrt (16 * s) ^ 2 ≤ 16 * s := by simpa only [sq] using Nat.sqrt_le (16 * s)
    have h3 : (Nat.sqrt (n / L) + Nat.sqrt (16 * s) + 2000) ^ 2 ≤
        3 * (Nat.sqrt (n / L) ^ 2 + Nat.sqrt (16 * s) ^ 2 + 2000 ^ 2) := by
      zify
      nlinarith only [sq_nonneg ((Nat.sqrt (n / L) : ℤ) - Nat.sqrt (16 * s)),
        sq_nonneg ((Nat.sqrt (n / L) : ℤ) - 2000), sq_nonneg ((Nat.sqrt (16 * s) : ℤ) - 2000)]
    have h4 := hm_bds.2
    rw [← hr_def] at h4
    omega
  have hm_lin : m ≤ 256 * n := by
    have := Nat.div_le_self n L
    omega
  obtain ⟨hm_pow, hclog_m1, hclog_m, hr_size, hclog_L⟩ :=
    sudanHadamard_log_bounds (k := 8) hm_bds.1 hm_lin hL_ub
  change m ≤ 2 ^ (L + 8) at hm_pow
  change Nat.clog 2 (m + 1) ≤ L + 8 + 1 at hclog_m1
  change Nat.clog 2 m ≤ L + 8 + 1 at hclog_m
  change r.size ≤ L + 8 + 1 at hr_size
  change Nat.clog 2 L_sz ≤ 3 * L + 3 * 8 + 14 at hclog_L
  have hθ_lt : θ + 2 < m := by
    have hsqrt : 16 * s < (Nat.sqrt (16 * s) + 1) ^ 2 := by
      simpa only [sq] using Nat.lt_succ_sqrt (16 * s)
    have h4s : 16 * s < (r + 2000) ^ 2 :=
      hsqrt.trans_le (Nat.pow_le_pow_left (by omega : Nat.sqrt (16 * s) + 1 ≤ r + 2000) 2)
    have h4ell := four_mul_ell_le_of_ge (by omega) hℓ_ub
    have h4rem : 4 * (2 * r.size + c_gen + 4) ≤ (r + 2000) ^ 2 := by
      have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := r))
      exact (by omega : _ ≤ 12 * (r + 2000)).trans
        ((Nat.mul_le_mul_right _ (by omega)).trans_eq (sq _).symm)
    omega
  have hpadExp_lin : padExp ≤ A_pad * s + B_pad * L := by
    have hCcl := Nat.clog_le_self 2 C_gen
    have hD1 := Nat.mul_le_mul_left D_gen
      (max_le (by omega) (by omega) : max r.size k_t ≤ s + L + 10)
    have hD1_eq : D_gen * (s + L + 10) = D_gen * s + D_gen * L + 10 * D_gen := by ring
    have hD2 := Nat.mul_le_mul_left D_gen
      ((Nat.clog_mono_right 2 (by omega : len + 1 ≤ m + 1)).trans hclog_m1)
    have hD2_eq : D_gen * (L + 8 + 1) = D_gen * L + 9 * D_gen := by ring
    have hC1 : C_gen + 19 * D_gen ≤ (C_gen + 19 * D_gen) * L := Nat.le_mul_of_pos_right _ (by omega)
    have h10 : 10 * L ≤ B_pad * L := Nat.mul_le_mul_right L (Nat.le_add_left 10 _)
    have hA : D_gen * s ≤ A_pad * s := Nat.mul_le_mul_right s (Nat.le_succ D_gen)
    have hB : (C_gen + 19 * D_gen) * L + D_gen * L + D_gen * L ≤ B_pad * L :=
      (by ring : _ = (C_gen + 21 * D_gen) * L).le.trans (Nat.mul_le_mul_right L (by
        dsimp only [B_pad]
        omega))
    rw [← hpad_def]
    exact max_le (by omega) (by omega)
  have hsum_sz : θ.size + padExp.size + 1 ≤ 5 * L := by
    have hθ_sz : θ.size ≤ L + 8 :=
      (size_le_clog_two_succ θ).trans ((Nat.clog_mono_right 2 (by omega : θ + 1 ≤ m)).trans
        ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hm_pow))
    have hpad_sz : padExp.size ≤ 2 * L := by
      have hL_le_n : L ≤ n := (Nat.le_self_pow (by decide : 4 ≠ 0) L).trans (by omega)
      have h1 : padExp + 1 ≤ (3 * (A_pad + B_pad) + 1) * (n + 16) := by
        have hAs : A_pad * s ≤ 2 * (A_pad * n) :=
          (Nat.mul_le_mul_left _ (by omega : s ≤ 2 * n)).trans_eq (by ring)
        have hBL : B_pad * L ≤ B_pad * n := Nat.mul_le_mul_left _ hL_le_n
        have heq : (3 * (A_pad + B_pad) + 1) * (n + 16) =
            3 * (A_pad * n) + 3 * (B_pad * n) + n + 48 * (A_pad + B_pad) + 16 := by ring
        omega
      refine (size_le_clog_two_succ padExp).trans ((Nat.clog_mono_right 2 h1).trans
        ((Nat.clog_mul_le 2 _ _).trans (by omega)))
    omega
  obtain ⟨hprogLen, hT_size, hk_tmin⟩ := sudanHadamard_step_and_tmin_bounds p_rec (k := 8) le_rfl
    hL25 hL2_le hm_pow hm_lin hr_size hclog_m hclog_L hsum_sz hprog_def.symm hTstep_def.symm
  have hσ_le :
      m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size + 4 * progLen + 2 * T_step.size +
        c_rec + 2 * n.size + 2 * Nat.clog 2 (p_rec.eval (m * 2 ^ 1 + Nat.clog 2 m +
          Nat.clog 2 L_sz + 2 * r.size + 2 * progLen + T_step + 2) + 1) + c_take ≤
      sudanHadamardSigma n s := by
    set E_T := Nat.clog 2 (C_time + 1) + D_time * (padExp + L + 8 + 1)
    have hn_sz : n.size ≤ L := (size_le_clog_two_succ n).trans (Nat.clog_mono_right 2 (by omega))
    have hE_lin : E_T ≤ K_step + D_time * A_pad * s + D_time * (B_pad + 1) * L := by
      have h1 := Nat.mul_le_mul_left D_time hpadExp_lin
      have h2 : D_time * (A_pad * s + B_pad * L) + D_time * L =
          D_time * A_pad * s + D_time * (B_pad + 1) * L := by ring
      have h3 : D_time * (padExp + L + 8 + 1) = D_time * padExp + D_time * L + 9 * D_time := by ring
      dsimp only [E_T, K_step]
      omega
    have h2E : 2 * (1 + d_p) * E_T ≤ 2 * (1 + d_p) * D_time * A_pad * s +
        2 * (1 + d_p) * (K_step + D_time * (B_pad + 1)) * L ^ 2 := by
      have h1 := Nat.mul_le_mul_left (2 * (1 + d_p)) hE_lin
      have h2 := lin_le_mul_sq (a := 2 * (1 + d_p) * (D_time * (B_pad + 1)))
        (b := 2 * (1 + d_p) * K_step) (by omega : 1 ≤ L)
      linarith only [h1, h2]
    have h2k : 2 * (Nat.clog 2 (C_p + 1) + d_p * (L + K_arg) + 1) ≤
        2 * (Nat.clog 2 (C_p + 1) + d_p * (K_arg + 1) + 1) * L ^ 2 := by
      have h := lin_le_mul_sq (a := 2 * d_p) (b := 2 * (Nat.clog 2 (C_p + 1) + d_p * K_arg + 1))
        (by omega : 1 ≤ L)
      linarith only [h]
    have htail := lin_le_mul_sq (a := 8) (b := 96000000 + c_rec + c_take + 65) (by omega : 1 ≤ L)
    have htail_eq : (8 + (96000000 + c_rec + c_take + 65)) * L ^ 2 =
        (96000000 + c_rec + c_take + 73) * L ^ 2 := by ring
    have hKs_s : K_s * s ≤ (s + 1) * L :=
      ((Nat.mul_le_mul_right s hKs_le).trans_eq (mul_comm L s)).trans
        (Nat.mul_le_mul_right L (Nat.le_succ s))
    have hKL_L2 : K_L * L ^ 2 ≤ L ^ 3 :=
      (Nat.mul_le_mul_right _ hKL_le).trans_eq (by ring)
    have hKL_eq : K_L * L ^ 2 = (96000000 + c_rec + c_take + 73) * L ^ 2 + 100 * C_prog * L ^ 2 +
        2 * (1 + d_p) * (K_step + D_time * (B_pad + 1)) * L ^ 2 +
        2 * (Nat.clog 2 (C_p + 1) + d_p * (K_arg + 1) + 1) * L ^ 2 := by
      dsimp only [K_L]
      ring
    have hKs_eq : K_s * s = 2 * (1 + d_p) * D_time * A_pad * s + 384 * s := by
      dsimp only [K_s]
      ring
    have hE_split : 2 * (1 + d_p) * E_T = 2 * E_T + 2 * (d_p * E_T) := by ring
    have hdp_split : d_p * (E_T + L + K_arg) = d_p * E_T + d_p * (L + K_arg) := by ring
    change progLen ≤ 25 * C_prog * L ^ 2 at hprogLen
    have h4p : 4 * progLen ≤ 100 * C_prog * L ^ 2 :=
      (Nat.mul_le_mul_left 4 hprogLen).trans_eq (by ring)
    change T_step.size ≤ E_T + 1 at hT_size
    change Nat.clog 2 _ ≤ Nat.clog 2 (C_p + 1) + d_p * (E_T + L + K_arg) at hk_tmin
    have hm2 : m * 2 ^ 1 = 2 * m := by ring
    change _ ≤ 64 * (n / L) + (s + 1) * L + L ^ 3
    linarith only [Nat.zero_le (n / L), hm2, hm_ub, hclog_m, hclog_L, hr_size, hn_sz, h4p, hT_size,
      hk_tmin, hE_split, hdp_split, h2E, h2k, htail, htail_eq, hKs_s, hKL_L2, hKL_eq, hKs_eq]
  have hLL_ge : E_final ≤ Nat.clog 2 (L + 2) :=
    ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ E_final < L + 2)).le
  exact ⟨hθ_lt, hσ_le, sudanHadamard_minkt_tau_le hn25 hs hm_bds.1 hm_lin (by omega) hsum_sz
    hprogLen hclog_m hclog_L hr_size hpad_def.symm hk_t_def.symm hTstep_def.symm
    ⟨by omega, by omega, by omega⟩ hLL_ge hσ_le⟩

/-- Concrete non-vacuous `GapMINKTRegime` instantiating `sudanHadamardNWScheme` with
`(sudanHadamardSigma, sudanHadamardTau)`. -/
def sudanHadamardGapMINKTRegime :
    GapMINKTRegime sudanHadamardNWScheme sudanHadamardSigma sudanHadamardTau where
  scale n s := Nat.sqrt (n / Nat.clog 2 (n + 16)) + Nat.sqrt (16 * s)
  polyTime_scale := by
    have _ := ComputableInPolyTime.unary_sqrt
    have _ := ComputableInPolyTime.unary_clog_const 2
    polytime
  listDecodes _ _ := listDecodes_sudanHadamardNWScheme _
  msgLen_ge _ _ := sudanHadamard_msgLen_ge_of_sqrt_le (Nat.le_add_right _ _)
  tau_ge := succ_le_sudanHadamardTau
  regime_eventually := sudanHadamard_minkt_eventually

/-- Concrete `GapMINKT` corollary instantiating
`gapMINKT_mem_PromiseCoRP_of_regime_of_distNP_subset_avgP` on `sudanHadamardGapMINKTRegime`. -/
theorem gapMINKT_sudanHadamard_mem_PromiseCoRP_of_distNP_subset_avgP (hDist : DistNP ⊆ AvgP) :
    GapMINKT sudanHadamardSigma sudanHadamardTau le_sudanHadamardSigma le_sudanHadamardTau ∈
      PromiseCoRP MINKT.enc :=
  gapMINKT_mem_PromiseCoRP_of_regime_of_distNP_subset_avgP hDist sudanHadamardGapMINKTRegime

/-! ### Concrete `GapMKtP` regime on `sudanHadamardNWScheme` -/

private theorem sudanHadamard_mktp_eventually
    (p_rec : Polynomial ℕ)
    (c_rec C_gen D_gen c_gen C_prog C_time D_time D_take c_take : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → sudanHadamardS₁ n < n + copyOverhead + Nat.clog 2 (n + 1) →
      let r := Nat.sqrt (n / Nat.clog 2 (n + 16))
      let len := 2 * r.size + 2 * (sudanHadamardS₁ n + 1) + sudanHadamardNWScheme.ℓ r + 3
      let clogT_ub := Nat.clog 2 C_gen + D_gen * max r.size (sudanHadamardS₁ n + 1) +
        D_gen * Nat.clog 2 (len + 1)
      let θ := 2 * r.size + 2 * (sudanHadamardS₁ n + 1) + sudanHadamardNWScheme.ℓ r +
        clogT_ub + c_gen
      let progLen := C_prog * (θ.size + 1) ^ 2
      let T_step := C_time * (sudanHadamardNWScheme.m r + θ.size + 1) ^ D_time
      let t_min := p_rec.eval (sudanHadamardNWScheme.m r * 2 ^ sudanHadamardNWScheme.a r +
        Nat.clog 2 (sudanHadamardNWScheme.m r) + Nat.clog 2 (sudanHadamardNWScheme.L r) +
        2 * r.size + 2 * progLen + T_step + 2)
      let B_kt := sudanHadamardNWScheme.m r * 2 ^ sudanHadamardNWScheme.a r +
        Nat.clog 2 (sudanHadamardNWScheme.m r) + Nat.clog 2 (sudanHadamardNWScheme.L r) +
        2 * r.size + 4 * progLen + 2 * T_step.size + Nat.clog 2 t_min + c_rec
      θ + 2 < sudanHadamardNWScheme.m r ∧
      (D_take + 3) * B_kt + (D_take + 2) * n.size +
        D_take * Nat.clog 2 (2 * n.size + 2 * B_kt + 3) + c_take ≤ sudanHadamardS₂ n := by
  let C_p := p_rec.sum (fun _ c => c) + 1
  let d_p := p_rec.natDegree
  let K_theta := 4 * (D_gen + 2) + 1
  let K_rem := 4 * (4 * D_gen + C_gen + c_gen + 20) + 1
  let K_arg := Nat.clog 2 (50 * C_prog + 1000) + 6
  let K_t := Nat.clog 2 (C_p + 1) +
    d_p * (Nat.clog 2 (C_time + 1) + 6 * D_time + K_arg + 1)
  let K_b := 64000000 + c_rec + 47 + 100 * C_prog +
    2 * (Nat.clog 2 (C_time + 1) + 6 * D_time + 1) + K_t
  let K_lead := 32 * (D_take + 3) + 1
  let K_tot := (D_take + 3) * K_b + (D_take + 2) + 2 * D_take + c_take + 10
  let L_req := max 25 (max (4 * Nat.clog 2 (8000000 + 2) + 12) (max K_theta (max K_rem
    (max (2 * K_tot + 2) (max (8 * K_lead * K_lead + 4 * K_lead + 10)
      (max (Nat.clog 2 (K_b + 100) + 20) 32000000))))))
  refine ⟨2 ^ L_req, fun n hn _ => ?_⟩
  dsimp only
  have hL_ge : L_req ≤ Nat.clog 2 (n + 16) := clog_two_add_sixteen_ge hn
  have hn_ge : L_req ≤ n := le_trans Nat.lt_two_pow_self.le hn
  simp only [L_req, max_le_iff] at hL_ge hn_ge
  obtain ⟨hL25, _, hKth_le, hKrem_le, _, hKlead_le, hKb_le, _⟩ := hL_ge
  obtain ⟨_, _, _, _, _, _, _, h32⟩ := hn_ge
  have hn25 : 2 ^ 25 ≤ n := le_trans (Nat.pow_le_pow_right two_pos (le_max_left _ _)) hn
  have hr_ge : 8000000 ≤ Nat.sqrt (n / Nat.clog 2 (n + 16)) :=
    sqrt_div_clog_ge (le_trans (Nat.pow_le_pow_right two_pos
      (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hn)
  have h4_2 : 2 * Nat.clog 2 (n + 16) ^ 4 ≤ n :=
    mul_clog_pow_four_le (le_trans (Nat.pow_le_pow_right two_pos (by decide)) hn25)
  have h4_tot : 2 * K_tot * Nat.clog 2 (n + 16) ^ 4 ≤ n :=
    mul_clog_pow_four_le (le_trans (Nat.pow_le_pow_right two_pos
      (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))) hn)
  clear hn
  generalize hr_def : Nat.sqrt (n / Nat.clog 2 (n + 16)) = r
  rw [hr_def] at hr_ge
  have hm_bds := sudanHadamardNWScheme_m_bounds r
  have hℓ_ub := sudanHadamardNWScheme_ℓ_le r
  have hL_ub := sudanHadamardNWScheme_L_le r
  rw [sudanHadamardNWScheme_a r]
  generalize sudanHadamardNWScheme.m r = m at hm_bds ⊢
  generalize sudanHadamardNWScheme.ℓ r = ℓ at hℓ_ub ⊢
  generalize sudanHadamardNWScheme.L r = L_sz at hL_ub ⊢
  generalize hs1_def : sudanHadamardS₁ n = s₁
  generalize hlen_def : 2 * r.size + 2 * (s₁ + 1) + ℓ + 3 = len
  generalize hclogT_def : Nat.clog 2 C_gen + D_gen * max r.size (s₁ + 1) +
    D_gen * Nat.clog 2 (len + 1) = clogT_ub
  generalize hθ_def : 2 * r.size + 2 * (s₁ + 1) + ℓ + clogT_ub + c_gen = θ
  generalize hprog_def : C_prog * (θ.size + 1) ^ 2 = progLen
  generalize hTstep_def : C_time * (m + θ.size + 1) ^ D_time = T_step
  set L := Nat.clog 2 (n + 16)
  set LL := Nat.clog 2 (L + 2)
  change 2 * L ^ 4 ≤ n at h4_2
  change 2 * K_tot * L ^ 4 ≤ n at h4_tot
  have hL1_le : 2 * L ≤ L ^ 4 := by
    have h2 : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith only [hL25, h2]
  have hL2_le : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hL3_le : L ^ 3 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hdiv_lt : n / L < (r + 2000) ^ 2 := by
    have hsqrt : n / L < (Nat.sqrt (n / L) + 1) ^ 2 := by
      simpa only [sq] using Nat.lt_succ_sqrt (n / L)
    rw [← hr_def]
    exact hsqrt.trans_le (Nat.pow_le_pow_left (by omega) 2)
  have hm_ub : m ≤ 8 * (n / L) + 32000000 := by
    have hsq : r ^ 2 ≤ n / L := hr_def ▸ by simpa only [sq] using Nat.sqrt_le (n / L)
    have h2 : (r + 2000) ^ 2 ≤ 2 * (r ^ 2 + 2000 ^ 2) := by
      zify
      nlinarith only [sq_nonneg ((r : ℤ) - 2000)]
    have h4 := hm_bds.2
    omega
  have hm_lin : m ≤ 16 * n := by
    have := Nat.div_le_self n L
    omega
  obtain ⟨hm_pow, _, hclog_m, hr_size, hclog_L⟩ :=
    sudanHadamard_log_bounds (k := 4) hm_bds.1 hm_lin hL_ub
  change m ≤ 2 ^ (L + 4) at hm_pow
  change Nat.clog 2 m ≤ L + 4 + 1 at hclog_m
  change r.size ≤ L + 4 + 1 at hr_size
  change Nat.clog 2 L_sz ≤ 3 * L + 3 * 4 + 14 at hclog_L
  have hn_size : n.size ≤ L := (size_le_clog_two_succ n).trans (Nat.clog_mono_right 2 (by omega))
  have hs1_mul (K : ℕ) (hK : K ≤ L) : K * s₁ ≤ n / L := by
    rw [← hs1_def, sudanHadamardS₁, sq, ← Nat.div_div_eq_div_mul]
    exact (Nat.mul_le_mul_right _ hK).trans (Nat.mul_div_le (n / L) L)
  have hclog_len1 : Nat.clog 2 (len + 1) ≤ L + 6 := by
    have h4ell := four_mul_ell_le_of_ge hr_ge hℓ_ub
    have hs1_le := hs1_mul 4 (by omega)
    have h2L : 2 * L + 20 ≤ 2 ^ (L + 4) := (by omega : _ ≤ n + 16).trans
      ((Nat.le_pow_clog Nat.one_lt_two _).trans (Nat.pow_le_pow_right two_pos (by omega)))
    refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
    have hpow : 2 ^ (L + 6) = 4 * 2 ^ (L + 4) := by
      rw [pow_add, pow_add]
      ring
    omega
  have hθ_lt : θ + 2 < m := by
    have h4ell := four_mul_ell_le_of_ge hr_ge hℓ_ub
    have hq1 : 4 * (D_gen + 2) * s₁ ≤ n / L := hs1_mul _ (by
      dsimp only [K_theta] at hKth_le
      omega)
    have hKL_div : K_rem * L ≤ n / L := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKrem_le)).trans (by
        rw [show L * L * L = L ^ 3 by ring]
        omega))
    have hq3 :
        4 * ((2 + D_gen) * r.size + D_gen * (L + 7) + C_gen + c_gen + 5) ≤ (r + 2000) ^ 2 := by
      have hD1 := Nat.mul_le_mul_left (2 + D_gen) (by omega : r.size ≤ 2 * L)
      have hD2 := Nat.mul_le_mul_left D_gen (by omega : L + 7 ≤ 2 * L)
      have hCc := Nat.le_mul_of_pos_right (C_gen + c_gen + 5) (by omega : 0 < L)
      have hlin : 4 * (4 * D_gen + C_gen + c_gen + 9) * L ≤ K_rem * L :=
        Nat.mul_le_mul_right L (by
          dsimp only [K_rem]
          omega)
      linarith only [hD1, hD2, hCc, hlin, hKL_div, hdiv_lt]
    have hCcl := Nat.clog_le_self 2 C_gen
    have hDmax := Nat.mul_le_mul_left D_gen
      (max_le (by omega) (by omega) : max r.size (s₁ + 1) ≤ r.size + s₁ + 1)
    have hDlen := Nat.mul_le_mul_left D_gen hclog_len1
    linarith only [h4ell, hq1, hq3, hCcl, hDmax, hDlen, hdiv_lt, hm_bds.1, hθ_def, hclogT_def]
  have hsum_sz : θ.size + Nat.size 0 + 1 ≤ 5 * L := by
    have hθ_sz : θ.size ≤ L + 4 := (size_le_clog_two_succ θ).trans
      ((Nat.clog_mono_right 2 (by omega : θ + 1 ≤ m)).trans
        ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hm_pow))
    simp only [Nat.size_zero, Nat.add_zero]
    omega
  have hL2_n : Nat.clog 2 (n + 16) ^ 2 ≤ n + 16 := by
    change L ^ 2 ≤ n + 16
    omega
  obtain ⟨hprogLen, hT_size, ht_clog⟩ := sudanHadamard_step_and_tmin_bounds p_rec (k := 4)
    (padExp := 0) (by decide) hL25 hL2_n hm_pow hm_lin hr_size hclog_m hclog_L hsum_sz
    (by simpa only [Nat.size_zero, Nat.add_zero] using hprog_def.symm)
    (by simpa only [pow_zero, one_pow, mul_one, Nat.size_zero, Nat.add_zero] using hTstep_def.symm)
  set B_kt := m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size + 4 * progLen +
    2 * T_step.size + Nat.clog 2 (p_rec.eval (m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz +
      2 * r.size + 2 * progLen + T_step + 2)) + c_rec
  have hB_le : B_kt ≤ 16 * (n / L) + K_b * L ^ 2 := by
    set E_T := Nat.clog 2 (C_time + 1) + D_time * (0 + L + 4 + 1)
    have hET_L2 : E_T + 1 ≤ (Nat.clog 2 (C_time + 1) + 6 * D_time + 1) * L ^ 2 := by
      have h := lin_le_mul_sq (a := D_time) (b := Nat.clog 2 (C_time + 1) + 5 * D_time + 1)
        (by omega : 1 ≤ L)
      dsimp only [E_T]
      linarith only [h]
    have ht_L2 : Nat.clog 2 (p_rec.eval (m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz +
        2 * r.size + 2 * progLen + T_step + 2)) ≤ K_t * L ^ 2 := by
      have hmono := (Nat.clog_mono_right 2 (Nat.le_succ _)).trans ht_clog
      have h := lin_le_mul_sq (a := d_p * (D_time + 1))
        (b := Nat.clog 2 (C_p + 1) + d_p * (Nat.clog 2 (C_time + 1) + 5 * D_time + K_arg))
        (by omega : 1 ≤ L)
      change Nat.clog 2 _ ≤ Nat.clog 2 (C_p + 1) + d_p * (E_T + L + K_arg) at hmono
      dsimp only [K_t, E_T] at h hmono ⊢
      linarith only [hmono, h]
    have htail := lin_le_mul_sq (a := 6) (b := 64000000 + c_rec + 41) (by omega : 1 ≤ L)
    change progLen ≤ 25 * C_prog * L ^ 2 at hprogLen
    change T_step.size ≤ E_T + 1 at hT_size
    dsimp only [B_kt, K_b]
    linarith only [hm_ub, hclog_m, hclog_L, hr_size, hprogLen, hT_size, hET_L2, ht_L2, htail]
  have hclog_B : Nat.clog 2 (2 * n.size + 2 * B_kt + 3) ≤ 2 * L := by
    have hdiv := Nat.div_le_self n L
    have hsum : 2 * n.size + 2 * B_kt + 3 ≤ 2 * (K_b + 100) * (n + 16) := by
      have hKb_n := Nat.mul_le_mul_left (2 * K_b) (by omega : L ^ 2 ≤ n + 16)
      linarith only [hn_size, hB_le, hKb_n, hdiv, hL1_le, h4_2]
    have hcl := (Nat.clog_mono_right 2 hsum).trans
      ((Nat.clog_mul_le 2 _ _).trans (Nat.add_le_add_right (Nat.clog_mul_le 2 2 (K_b + 100)) L))
    have hc2 : Nat.clog 2 2 = 1 := by decide
    omega
  have hlhs_le : (D_take + 3) * B_kt + (D_take + 2) * n.size +
      D_take * Nat.clog 2 (2 * n.size + 2 * B_kt + 3) + c_take ≤
      16 * (D_take + 3) * (n / L) + K_tot * L ^ 2 := by
    have h := lin_le_mul_sq (a := 3 * D_take + 2) (b := c_take + 10) (by omega : 1 ≤ L)
    have h1 := Nat.mul_le_mul_left (D_take + 3) hB_le
    have h2 := Nat.mul_le_mul_left (D_take + 2) hn_size
    have h3 := Nat.mul_le_mul_left D_take hclog_B
    dsimp only [K_tot]
    linarith only [h, h1, h2, h3]
  have hdiv_le : 16 * (D_take + 3) * (n / L) + K_tot * L ^ 2 ≤ n / LL := by
    have hLL : K_lead * LL ≤ L + 2 :=
      mul_clog_two_le_of_ge ((Nat.le_add_right _ 10).trans (hKlead_le.trans (Nat.le_add_right _ 2)))
    have hLL2 : 2 ≤ LL := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ 1 < L + 2)
    have hlead : 2 * (16 * (D_take + 3) * (n / L) * LL) ≤ n := by
      have hLL_le_L : 2 * (16 * (D_take + 3)) * LL ≤ L := by
        dsimp only [K_lead] at hLL
        linarith only [hLL, hLL2]
      exact (by ring : _ = (2 * (16 * (D_take + 3)) * LL) * (n / L)).le.trans
        ((Nat.mul_le_mul_right _ hLL_le_L).trans (Nat.mul_div_le n L))
    have htail : 2 * (K_tot * L ^ 2 * LL) ≤ n := by
      have hL3 : L ^ 2 * LL ≤ L ^ 4 :=
        ((Nat.mul_le_mul_left _ (clog_two_add_two_le_self hL25)).trans_eq (by ring)).trans hL3_le
      exact (by ring : _ = (2 * K_tot) * (L ^ 2 * LL)).le.trans
        ((Nat.mul_le_mul_left _ hL3).trans h4_tot)
    refine (Nat.le_div_iff_mul_le (by omega : 0 < LL)).mpr ?_
    rw [add_mul]
    omega
  exact ⟨hθ_lt, hlhs_le.trans (hdiv_le.trans (le_max_right _ _))⟩

/-- Concrete non-vacuous `GapMKtPRegime` instantiating `sudanHadamardNWScheme` with
`(sudanHadamardS₁, sudanHadamardS₂)`. -/
def sudanHadamardGapMKtPRegime :
    GapMKtPRegime sudanHadamardNWScheme sudanHadamardS₁ sudanHadamardS₂ where
  scale n := Nat.sqrt (n / Nat.clog 2 (n + 16))
  polyTime_scale := by
    have _ := ComputableInPolyTime.unary_sqrt
    have _ := ComputableInPolyTime.unary_clog_const 2
    polytime
  polyTime_s₁ := by
    have _ := ComputableInPolyTime.unary_clog_const 2
    polytime [sudanHadamardS₁]
  listDecodes _ := listDecodes_sudanHadamardNWScheme _
  msgLen_ge _ := sudanHadamard_msgLen_ge_of_sqrt_le le_rfl
  regime_eventually := sudanHadamard_mktp_eventually

/-- Concrete `GapMKtP` corollary instantiating
`gapMKtP_mem_PromiseCoRP_of_regime_of_paddedMKtP_mem_avgP` on `sudanHadamardGapMKtPRegime`. -/
theorem gapMKtP_sudanHadamard_mem_PromiseCoRP_of_paddedMKtP_mem_avgP
    (hAvg : PaddedKt.paddedMKtPProblem ∈ AvgP) :
    GapMKtP sudanHadamardS₁ sudanHadamardS₂ sudanHadamardS₁_le_sudanHadamardS₂ ∈
      PromiseCoRP encBits :=
  gapMKtP_mem_PromiseCoRP_of_regime_of_paddedMKtP_mem_avgP hAvg sudanHadamardGapMKtPRegime

end Cslib.Kolmogorov.KtNonBlackBox
