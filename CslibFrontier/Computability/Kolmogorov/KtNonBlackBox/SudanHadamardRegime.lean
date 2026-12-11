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
    have hpow := pow_five_le_two_pow_pred (by nlinarith : 25 ≤ L)
    have hL2 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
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

private theorem add_le_pow_succ {B x y e : ℕ} (hB : 2 ≤ B) (hx : x ≤ B ^ e) (hy : y ≤ B ^ e) :
    x + y ≤ B ^ (e + 1) := by
  rw [pow_succ']
  exact (by omega : x + y ≤ 2 * B ^ e).trans (Nat.mul_le_mul_right _ hB)

private theorem poly_eval_add_one_le_pow (p : Polynomial ℕ) {B x c e : ℕ}
    (hc : (p.sum fun _ a => a) + 1 ≤ B ^ c) (hx : x + 1 ≤ B ^ e) :
    p.eval x + 1 ≤ B ^ (c + p.natDegree * e) := by
  have ht : p.eval x + 1 ≤ ((p.sum fun _ a => a) + 1) * (x + 1) ^ p.natDegree := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add (poly_eval_le_sum_mul_pow p x) (Nat.one_le_pow _ _ (Nat.succ_pos x))
  calc p.eval x + 1 ≤ B ^ c * (B ^ e) ^ p.natDegree :=
        ht.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_left hx _))
    _ = B ^ (c + p.natDegree * e) := by rw [← pow_mul, ← pow_add, mul_comm e]

private theorem eventually_le_clog_add_sixteen (M : ℕ) :
    ∀ᶠ n in Filter.atTop, M ≤ Nat.clog 2 (n + 16) :=
  Filter.eventually_atTop.mpr ⟨2 ^ M, fun _ hn => clog_two_add_sixteen_ge hn⟩

private theorem eventually_mul_clog_pow_four_le (C : ℕ) :
    ∀ᶠ n in Filter.atTop, C * Nat.clog 2 (n + 16) ^ 4 ≤ n :=
  Filter.eventually_atTop.mpr ⟨_, fun _ hn => mul_clog_pow_four_le hn⟩

private theorem eventually_le_sqrt_div_clog (B : ℕ) :
    ∀ᶠ n in Filter.atTop, B ≤ Nat.sqrt (n / Nat.clog 2 (n + 16)) :=
  Filter.eventually_atTop.mpr ⟨_, fun _ hn => sqrt_div_clog_ge hn⟩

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

private theorem clog_two_le_two_mul {C x n : ℕ} (hx : x ≤ C * (n + 16))
    (hC : Nat.clog 2 C ≤ Nat.clog 2 (n + 16)) :
    Nat.clog 2 x ≤ 2 * Nat.clog 2 (n + 16) :=
  (Nat.clog_mono_right 2 hx).trans ((Nat.clog_mul_le 2 _ _).trans (by omega))

private theorem size_le_of_lt_two_pow {x m E : ℕ} (hx : x + 1 ≤ m) (hm : m ≤ 2 ^ E) :
    x.size ≤ E :=
  (Nat.clog_two_eq_size_pred (x + 1)).ge.trans
    ((Nat.clog_mono_right 2 hx).trans ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hm))

private theorem exists_atTop_forall₂ {P : ℕ → ℕ → ℕ → Prop}
    (h : ∀ᶠ n in Filter.atTop, ∀ t s, P n t s) :
    ∃ N₀, ∀ n t s, N₀ ≤ n → P n t s := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h
  exact ⟨N₀, fun n t s hn => hN₀ n hn t s⟩

private theorem sudanHadamard_log_bounds {n r k : ℕ}
    (hr_ge : 8000000 ≤ r) (hm_lin : sudanHadamardNWScheme.m r ≤ 2 ^ k * n) :
    (r + 2000) ^ 2 ≤ sudanHadamardNWScheme.m r ∧
      sudanHadamardNWScheme.m r ≤ 2 ^ (Nat.clog 2 (n + 16) + k) ∧
      Nat.clog 2 (sudanHadamardNWScheme.m r + 1) ≤ Nat.clog 2 (n + 16) + k + 1 ∧
      Nat.clog 2 (sudanHadamardNWScheme.m r) ≤ Nat.clog 2 (n + 16) + k + 1 ∧
      r.size ≤ Nat.clog 2 (n + 16) + k + 1 ∧
      Nat.clog 2 (sudanHadamardNWScheme.L r) ≤ 3 * Nat.clog 2 (n + 16) + 3 * k + 14 ∧
      n.size ≤ Nat.clog 2 (n + 16) ∧
      4 * sudanHadamardNWScheme.ℓ r ≤ (r + 2000) ^ 2 := by
  set L := Nat.clog 2 (n + 16)
  have hm_lo := (sudanHadamardNWScheme_m_bounds r).1
  have hn16 : n ≤ 2 ^ L := (Nat.le_add_right n 16).trans (Nat.le_pow_clog Nat.one_lt_two _)
  have hm_pow : sudanHadamardNWScheme.m r ≤ 2 ^ (L + k) :=
    hm_lin.trans ((Nat.mul_le_mul_left _ hn16).trans_eq (by rw [pow_add, mul_comm]))
  have hclog_m1 : Nat.clog 2 (sudanHadamardNWScheme.m r + 1) ≤ L + k + 1 :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (add_le_pow_succ le_rfl hm_pow Nat.one_le_two_pow)
  have hr_size : r.size ≤ L + k + 1 :=
    (Nat.clog_two_eq_size_pred (r + 1)).ge.trans ((Nat.clog_mono_right 2 (Nat.add_le_add_right
      (le_trans (by omega : r ≤ r + 2000)
        ((Nat.le_self_pow (by decide) (r + 2000)).trans hm_lo)) 1)).trans hclog_m1)
  have hclog_L : Nat.clog 2 (sudanHadamardNWScheme.L r) ≤ 3 * L + 3 * k + 14 := by
    have h4m : 4 * (r + 2000) ^ 2 ≤ 4 * 2 ^ (L + k) :=
      Nat.mul_le_mul_left 4 (hm_lo.trans hm_pow)
    refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
    calc sudanHadamardNWScheme.L r ≤ 256 * (4 * (r + 2000) ^ 2) ^ 3 :=
          sudanHadamardNWScheme_L_le r
      _ ≤ 256 * (4 * 2 ^ (L + k)) ^ 3 := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left h4m 3)
      _ = 2 ^ 14 * (2 ^ (L + k)) ^ 3 := by ring
      _ = 2 ^ (3 * L + 3 * k + 14) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hn_size : n.size ≤ L :=
    (Nat.clog_two_eq_size_pred (n + 1)).ge.trans (Nat.clog_mono_right 2 (by omega))
  exact ⟨hm_lo, hm_pow, hclog_m1, (Nat.clog_mono_right 2 (Nat.le_succ _)).trans hclog_m1,
    hr_size, hclog_L, hn_size, four_mul_ell_le_of_ge hr_ge (sudanHadamardNWScheme_ℓ_le r)⟩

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
    progLen ≤ 25 * C_prog * Nat.clog 2 (n + 16) ^ 2 ∧
      T_step.size ≤
        Nat.clog 2 (C_time + 1) + D_time * (padExp + Nat.clog 2 (n + 16) + k + 1) + 1 ∧
      Nat.clog 2 (p_rec.eval (m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size +
        2 * progLen + T_step + 2) + 1) ≤
        Nat.clog 2 ((p_rec.sum fun _ c => c) + 1) +
          p_rec.natDegree * (Nat.clog 2 (C_time + 1) +
            D_time * (padExp + Nat.clog 2 (n + 16) + k + 1) +
            Nat.clog 2 (n + 16) + (Nat.clog 2 (50 * C_prog + 1000) + 6)) := by
  set L := Nat.clog 2 (n + 16)
  set E_T := Nat.clog 2 (C_time + 1) + D_time * (padExp + L + k + 1)
  set K_arg := Nat.clog 2 (50 * C_prog + 1000) + 6
  set nonT := m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size + 2 * progLen + 2
  have hprogLen : progLen ≤ 25 * C_prog * L ^ 2 := by
    rw [hprog]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum_sz 2)).trans_eq (by ring)
  have hT_pow : T_step + 1 ≤ 2 ^ (E_T + 1) := by
    have h5L : 5 * L ≤ 2 ^ (L + k) := ((by nlinarith : 5 * L ≤ L ^ 2).trans hL2_le).trans
      ((Nat.le_pow_clog Nat.one_lt_two _).trans (Nat.pow_le_pow_right two_pos (by omega)))
    have hsum_le : m + θ.size + padExp.size + 1 ≤ 2 ^ (L + k + 1) := by
      rw [add_assoc m, add_assoc m]
      exact add_le_pow_succ le_rfl hm_pow (by omega)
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
    exact add_le_pow_succ le_rfl hT_le Nat.one_le_two_pow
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
    have h := add_le_pow_succ (e := E_T + L + K_arg - 1) le_rfl
      (hnonT_pow.trans (Nat.pow_le_pow_right two_pos (by omega)))
      (hT_pow.trans (Nat.pow_le_pow_right two_pos (by omega)))
    rw [Nat.sub_add_cancel (by omega)] at h
    omega
  have ht_pow := poly_eval_add_one_le_pow p_rec (Nat.le_pow_clog Nat.one_lt_two _) harg_pow
  refine ⟨hprogLen, (Nat.clog_two_eq_size_pred (T_step + 1)).ge.trans
    ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hT_pow), ?_⟩
  have harg_eq : m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size + 2 * progLen +
      T_step + 2 = nonT + T_step := by
    dsimp only [nonT]
    omega
  exact harg_eq.symm ▸ (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ht_pow

/-! ### Concrete `GapMINKT` regime on `sudanHadamardNWScheme` -/

private theorem mul_pow_pow_le {M c x y a b D : ℕ}
    (hc : c ≤ M) (hx : x ≤ M ^ a) (hy : y ≤ M ^ b) :
    c * x ^ D * y ^ D ≤ M ^ ((a + b) * D + 1) := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.pow_le_pow_left hx D))
    (Nat.pow_le_pow_left hy D)).trans_eq ?_
  simp only [← pow_mul, ← pow_add, ← pow_succ']
  exact congrArg (M ^ ·) (by ring)

private theorem sudanHadamard_minkt_tau_le
    {p_rec : Polynomial ℕ} {C_gen D_gen C_prog C_time D_time C_take D_take c_take : ℕ}
    {n t s r m L_sz k_t len padExp θ progLen T_step B_uncond : ℕ}
    (hL25 : 25 ≤ Nat.clog 2 (n + 16)) (h4_1 : 1 * Nat.clog 2 (n + 16) ^ 4 ≤ n)
    (hs : s < n + copyOverhead)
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
  set E₁ := (4 * D_gen + 4) * D_time + 4
  set arg := m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size + 2 * progLen + T_step + 2
  have hL_le_n : L ≤ n := (Nat.le_self_pow (by decide : 4 ≠ 0) L).trans (by omega)
  have hmul_M2 (c x : ℕ) (hc : c ≤ M) (hx : x ≤ c * M) : x ≤ M ^ 2 :=
    hx.trans ((Nat.mul_le_mul_right M hc).trans_eq (sq M).symm)
  have hclog_M2 (x : ℕ) (hx : x ≤ 256 * M) : 2 ^ Nat.clog 2 (x + 1) ≤ M ^ 2 :=
    hmul_M2 514 _ (by omega)
      ((Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero x)).trans (by omega))
  have hpow_max (a b : ℕ) : 2 ^ max a b = max (2 ^ a) (2 ^ b) :=
    Monotone.map_max (f := (2 ^ ·)) fun _ _ h => Nat.pow_le_pow_right two_pos h
  have hpad_M : 2 ^ padExp ≤ M ^ (4 * D_gen + 2) := by
    have hr_le_m : r ≤ m := le_trans (by omega) ((Nat.le_self_pow (by decide) _).trans hm_lo)
    have hmax_M : 2 ^ max r.size k_t ≤ M ^ 2 := by
      rw [hpow_max, hk_t_eq]
      exact max_le
        ((Nat.pow_le_pow_right two_pos (Nat.clog_two_eq_size_pred _).ge).trans
          (hclog_M2 r (by omega)))
        (hclog_M2 t (by omega))
    rw [hpadExp_eq, hpow_max]
    refine max_le ((hclog_M2 m (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))) ?_
    rw [pow_add, pow_add, mul_comm D_gen, mul_comm D_gen, pow_mul, pow_mul]
    exact (mul_pow_pow_le ((Nat.two_pow_clog_two_le C_gen).trans hM_bounds.1) hmax_M
      (hclog_M2 len (by omega))).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hTstep_M : T_step ≤ M ^ ((4 * D_gen + 4) * D_time + 1) := by
    rw [hTstep_eq]
    exact mul_pow_pow_le (a := 4 * D_gen + 2) (b := 2) (by omega) hpad_M
      (hmul_M2 265 _ (by omega) (by omega))
  have harg_M : arg + 1 ≤ M ^ E₁ := by
    have h2p : 2 * progLen ≤ 50 * C_prog * M ^ 2 :=
      ((Nat.mul_le_mul_left 2 hprogLen).trans_eq (by ring)).trans
        (Nat.mul_le_mul_left (50 * C_prog) (Nat.pow_le_pow_left (by omega : L ≤ M) 2))
    have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
    have hn_M : n ≤ M := by omega
    have hnonT : m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz + 2 * r.size + 2 * progLen + 3 ≤
        M ^ 3 :=
      (by nlinarith only [h2p, hM2, hm_lin, hn_M, hM_bounds.2.1, hclog_m, hclog_L, hr_size,
          hL_le_n] : _ ≤ (50 * C_prog + 1000) * M ^ 2).trans
        ((Nat.mul_le_mul_right _ hM_bounds.2.1).trans_eq (by ring))
    have h := add_le_pow_succ (B := M) (e := E₁ - 1) (by omega)
      (hnonT.trans (Nat.pow_le_pow_right (by omega) (by omega)))
      (hTstep_M.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [Nat.sub_add_cancel (by omega)] at h
    dsimp only [arg]
    omega
  have hktmin_M : 2 ^ max n.size (Nat.clog 2 (p_rec.eval arg + 1)) ≤
      M ^ (p_rec.natDegree * E₁ + 2) := by
    rw [hpow_max]
    refine max_le (((Nat.pow_le_pow_right two_pos (Nat.clog_two_eq_size_pred _).ge).trans
        (hclog_M2 n (by omega))).trans (Nat.pow_le_pow_right (by omega) (by omega))) ?_
    have htmin_M := poly_eval_add_one_le_pow p_rec (by rw [pow_one]; omega) harg_M
    exact ((Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _)).trans
      (Nat.mul_le_mul_left 2 htmin_M)).trans
      ((Nat.mul_le_mul_right _ (by omega : 2 ≤ M)).trans_eq (by
        rw [← pow_succ']
        congr 1
        ring))
  have hB_M : 2 * n.size + 2 * Nat.clog 2 (p_rec.eval arg + 1) + B_uncond + 4 ≤ M ^ 3 := by
    have hdiv := Nat.div_le_self n L
    have hL3 : L ^ 3 ≤ n := (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4)).trans (by omega)
    have hsL : (s + 1) * L ≤ 2 * M ^ 2 :=
      (Nat.mul_le_mul (by omega : s + 1 ≤ 2 * M) (by omega : L ≤ M)).trans_eq (by ring)
    have hlin := hmul_M2 70 (64 * (n / L) + L ^ 3 + 4) (by omega) (by omega)
    change _ ≤ 64 * (n / L) + (s + 1) * L + L ^ 3 at hσ_le
    exact (by omega : _ ≤ 3 * M ^ 2).trans
      ((Nat.mul_le_mul_right _ (by omega : 3 ≤ M)).trans_eq (by ring))
  exact (mul_pow_pow_le (by omega) hktmin_M hB_M).trans
    (Nat.pow_le_pow_right (by omega) (hLL_ge.trans (Nat.le_add_right _ 4)))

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
  let K_s := 2 * (1 + d_p) * D_time * A_pad + 384
  let A_L := 8 + 2 * (1 + d_p) * D_time * (B_pad + 1) + 2 * d_p
  let B_0 := 96000000 + c_rec + c_take + 65 +
    2 * (1 + d_p) * (Nat.clog 2 (C_time + 1) + 9 * D_time) +
    2 * (Nat.clog 2 C_p + d_p * (Nat.clog 2 (50 * C_prog + 1000) + 6) + 1)
  let K_L := 100 * C_prog + A_L + B_0
  let E_final := (d_p * ((4 * D_gen + 4) * D_time + 4) + 5) * D_take + 1
  refine exists_atTop_forall₂ ?_
  filter_upwards [Filter.eventually_ge_atTop (192 * copyOverhead + 48000000),
    Filter.eventually_ge_atTop (2 * (C_gen + 1)), Filter.eventually_ge_atTop (50 * C_prog + 1000),
    Filter.eventually_ge_atTop (C_time + C_p + C_take + copyOverhead + 1000),
    eventually_le_clog_add_sixteen 25, eventually_le_clog_add_sixteen K_s,
    eventually_le_clog_add_sixteen K_L,
    eventually_le_clog_add_sixteen (Nat.clog 2 (3 * (A_pad + B_pad) + 1) + 12),
    eventually_le_clog_add_sixteen (2 ^ E_final), eventually_le_sqrt_div_clog (8000000 + c_gen),
    eventually_mul_clog_pow_four_le 1] with
    n hn_const hn_C hn_P hn_M hL25 hKs_le hKL_le hAB_le h2E_le hr_ge_raw h4_1
  intro t s _ hs hnotlog
  set L := Nat.clog 2 (n + 16)
  set r := Nat.sqrt (n / L) + Nat.sqrt (16 * s)
  set m := sudanHadamardNWScheme.m r
  set len := 2 * r.size + 2 * s + 2 * Nat.clog 2 (t + 1) + sudanHadamardNWScheme.ℓ r + 3
  set padExp := max (Nat.clog 2 (m + 1)) (Nat.clog 2 C_gen +
    D_gen * max r.size (Nat.clog 2 (t + 1)) + D_gen * Nat.clog 2 (len + 1))
  set θ := 2 * r.size + 2 * s + 2 * Nat.clog 2 (t + 1) + sudanHadamardNWScheme.ℓ r + c_gen
  have hL2_le : L ^ 2 ≤ n + 16 :=
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)).trans (by omega)
  have hk_t : Nat.clog 2 (t + 1) ≤ s + 1 := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
    ((Nat.lt_pow_succ_log_self Nat.one_lt_two t).trans_le
      (Nat.pow_le_pow_right two_pos (by omega : Nat.log 2 t + 1 ≤ s + 1)))
  have hm_ub : m ≤ 12 * (n / L) + 192 * s + 48000000 := by
    have hsq1 : Nat.sqrt (n / L) ^ 2 ≤ n / L := by simpa only [sq] using Nat.sqrt_le (n / L)
    have hsq2 : Nat.sqrt (16 * s) ^ 2 ≤ 16 * s := by simpa only [sq] using Nat.sqrt_le (16 * s)
    have h3 : (r + 2000) ^ 2 ≤ 3 * (Nat.sqrt (n / L) ^ 2 + Nat.sqrt (16 * s) ^ 2 + 2000 ^ 2) := by
      dsimp only [r]
      zify
      nlinarith only [sq_nonneg ((Nat.sqrt (n / L) : ℤ) - Nat.sqrt (16 * s)),
        sq_nonneg ((Nat.sqrt (n / L) : ℤ) - 2000), sq_nonneg ((Nat.sqrt (16 * s) : ℤ) - 2000)]
    have hm_hi := (sudanHadamardNWScheme_m_bounds r).2
    omega
  have hm_lin : m ≤ 256 * n := (Nat.div_le_self n L |> fun _ => by omega)
  obtain ⟨hm_lo, hm_pow, hclog_m1, hclog_m, hr_size, hclog_L, hn_sz, h4ell⟩ :=
    sudanHadamard_log_bounds (k := 8) (by omega) hm_lin
  have hθ_lt : θ + 2 < m := by
    have h4s : 16 * s < (r + 2000) ^ 2 :=
      (show 16 * s < (Nat.sqrt (16 * s) + 1) ^ 2 by
        simpa only [sq] using Nat.lt_succ_sqrt (16 * s)).trans_le
        (Nat.pow_le_pow_left (by omega : Nat.sqrt (16 * s) + 1 ≤ r + 2000) 2)
    have hr_sz_le : r.size ≤ r := Nat.size_le.mpr Nat.lt_two_pow_self
    have h4rem : 4 * (2 * r.size + c_gen + 4) ≤ (r + 2000) ^ 2 :=
      (by omega : _ ≤ 12 * (r + 2000)).trans
        ((Nat.mul_le_mul_right _ (by omega)).trans_eq (sq _).symm)
    omega
  have hpadExp_lin : padExp ≤ A_pad * s + B_pad * L := by
    have hmax : max r.size (Nat.clog 2 (t + 1)) ≤ s + L + 10 := max_le (by omega) (by omega)
    have hlen_cl : Nat.clog 2 (len + 1) ≤ L + 9 :=
      (Nat.clog_mono_right 2 (by omega : len + 1 ≤ m + 1)).trans hclog_m1
    dsimp only [padExp, A_pad, B_pad]
    exact max_le (by nlinarith only [hL25, hclog_m1])
      (by nlinarith only [Nat.clog_le_self 2 C_gen, hmax, hlen_cl, hL25])
  have hsum_sz : θ.size + padExp.size + 1 ≤ 5 * L := by
    have hθ_sz : θ.size ≤ L + 8 := size_le_of_lt_two_pow (by omega) hm_pow
    have hL_le_n : L ≤ n := (Nat.le_self_pow (by decide : 4 ≠ 0) L).trans (by omega)
    have hpad_sz : padExp.size ≤ 2 * L := (Nat.clog_two_eq_size_pred (padExp + 1)).ge.trans
      (clog_two_le_two_mul (by nlinarith only [hpadExp_lin, hL_le_n, hs, hn_const] :
        _ ≤ (3 * (A_pad + B_pad) + 1) * (n + 16)) (by omega))
    omega
  obtain ⟨hprogLen, hT_size, hk_tmin⟩ := sudanHadamard_step_and_tmin_bounds p_rec
    (C_prog := C_prog) (C_time := C_time) (D_time := D_time) (k := 8) le_rfl hL25 hL2_le
    hm_pow hm_lin hr_size hclog_m hclog_L hsum_sz rfl rfl
  have hσ_le :
      m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 (sudanHadamardNWScheme.L r) + 2 * r.size +
        4 * (C_prog * (θ.size + padExp.size + 1) ^ 2) +
        2 * (C_time * (2 ^ padExp) ^ D_time * (m + θ.size + padExp.size + 1) ^ D_time).size +
        c_rec + 2 * n.size + 2 * Nat.clog 2 (p_rec.eval (m * 2 ^ 1 + Nat.clog 2 m +
          Nat.clog 2 (sudanHadamardNWScheme.L r) + 2 * r.size +
          2 * (C_prog * (θ.size + padExp.size + 1) ^ 2) +
          C_time * (2 ^ padExp) ^ D_time * (m + θ.size + padExp.size + 1) ^ D_time + 2) + 1) +
        c_take ≤ sudanHadamardSigma n s := by
    have h2E : 2 * (1 + d_p) * (Nat.clog 2 (C_time + 1) + D_time * (padExp + L + 8 + 1)) ≤
        2 * (1 + d_p) * ((Nat.clog 2 (C_time + 1) + 9 * D_time) +
          D_time * A_pad * s + D_time * (B_pad + 1) * L) :=
      Nat.mul_le_mul_left _ (by nlinarith only [hpadExp_lin])
    have hlin := lin_le_mul_sq (a := A_L) (b := B_0) (by omega : 1 ≤ L)
    have hKs_s : K_s * s ≤ (s + 1) * L := by nlinarith only [hKs_le]
    have hKL_L2 : K_L * L ^ 2 ≤ L ^ 3 := (Nat.mul_le_mul_right _ hKL_le).trans_eq (by ring)
    change _ ≤ 64 * (n / L) + (s + 1) * L + L ^ 3
    dsimp only [K_L, A_L, B_0, K_s, C_p, d_p, m,
      L] at hlin hKs_s hKL_L2 h2E hm_ub hT_size hk_tmin ⊢
    nlinarith only [Nat.zero_le (n / Nat.clog 2 (n + 16)), hm_ub, hclog_m, hclog_L, hr_size, hn_sz,
      hprogLen, hT_size, hk_tmin, h2E, hlin, hKs_s, hKL_L2]
  dsimp only
  rw [sudanHadamardNWScheme_a r]
  exact ⟨hθ_lt, hσ_le, sudanHadamard_minkt_tau_le hL25 h4_1 hs hm_lo hm_lin (by omega) hsum_sz
    hprogLen hclog_m hclog_L hr_size rfl rfl rfl ⟨by omega, by omega, by omega⟩
    ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ E_final < L + 2)).le hσ_le⟩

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
`gapMINKT_mem_PromiseCoRP_of_regime_of_distNP_subset_avgP` on `sudanHadamardGapMINKTRegime`
(a regime-parametric step toward [Hirahara, Theorem 1.1][Hirahara2018], tracked under `#798`). -/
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
  let d_p := p_rec.natDegree
  let K_rem := 4 * (4 * D_gen + C_gen + c_gen + 20) + 1
  let A_b := 6 + 2 * D_time + d_p * (D_time + 1)
  let B_b := 64000000 + c_rec + 41 + 2 * (Nat.clog 2 (C_time + 1) + 5 * D_time + 1) +
    Nat.clog 2 (p_rec.sum (fun _ c => c) + 1) +
    d_p * (Nat.clog 2 (C_time + 1) + 5 * D_time + Nat.clog 2 (50 * C_prog + 1000) + 6)
  let K_b := 100 * C_prog + A_b + B_b
  let K_lead := 32 * (D_take + 3) + 1
  let K_tot := (D_take + 3) * K_b + (D_take + 2) + 2 * D_take + c_take + 10
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [eventually_le_clog_add_sixteen 25,
    eventually_le_clog_add_sixteen (4 * (D_gen + 2) + 1), eventually_le_clog_add_sixteen K_rem,
    eventually_le_clog_add_sixteen (8 * K_lead * K_lead + 4 * K_lead + 10),
    eventually_le_clog_add_sixteen (Nat.clog 2 (2 * (K_b + 100)) + 20),
    eventually_le_sqrt_div_clog 8000000, eventually_mul_clog_pow_four_le 2,
    eventually_mul_clog_pow_four_le (2 * K_tot)] with
    n hL25 hKth_le hKrem_le hKlead_le hKb_le hr_ge h4_2 h4_tot
  intro _
  set L := Nat.clog 2 (n + 16)
  set r := Nat.sqrt (n / L)
  set m := sudanHadamardNWScheme.m r
  set s₁ := sudanHadamardS₁ n
  set len := 2 * r.size + 2 * (s₁ + 1) + sudanHadamardNWScheme.ℓ r + 3
  set θ := 2 * r.size + 2 * (s₁ + 1) + sudanHadamardNWScheme.ℓ r + (Nat.clog 2 C_gen +
    D_gen * max r.size (s₁ + 1) + D_gen * Nat.clog 2 (len + 1)) + c_gen
  have hL2_le : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hL3_le : L ^ 3 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hdiv_lt : n / L < (r + 2000) ^ 2 :=
    ((sq (r + 1)).symm ▸ Nat.lt_succ_sqrt (n / L)).trans_le (Nat.pow_le_pow_left (by omega) 2)
  have hm_ub : m ≤ 8 * (n / L) + 32000000 := by
    have hsq := Nat.sqrt_le (n / L)
    have hm_hi := (sudanHadamardNWScheme_m_bounds r).2
    zify at hsq hm_hi ⊢
    nlinarith only [sq_nonneg ((r : ℤ) - 2000), hsq, hm_hi]
  have hm_lin : m ≤ 16 * n := hm_ub.trans ((Nat.add_le_add (Nat.mul_le_mul_left 8
    (Nat.div_le_self n L)) ((Nat.mul_le_mul_left 4 hr_ge).trans (Nat.mul_le_mul_left 4
      ((Nat.sqrt_le_self _).trans (Nat.div_le_self n L))))).trans (by omega))
  obtain ⟨hm_lo, hm_pow, _, hclog_m, hr_size, hclog_L, hn_size, h4ell⟩ :=
    sudanHadamard_log_bounds (k := 4) hr_ge hm_lin
  have hs1_mul (K : ℕ) (hK : K ≤ L) : K * s₁ ≤ n / L := (Nat.mul_le_mul_right _ hK).trans
    ((((Nat.div_div_eq_div_mul n L L).trans (congrArg (n / ·) (sq L).symm)) : n / L / L = s₁) ▸
      Nat.mul_div_le (n / L) L)
  have hclog_len1 : Nat.clog 2 (len + 1) ≤ L + 6 := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
    ((by dsimp only [len, m]
         nlinarith only [hr_ge, Nat.size_le.mpr (Nat.lt_two_pow_self (n := r)),
           hs1_mul 4 (by omega), hdiv_lt, hm_lo, h4ell] : len + 1 ≤ 4 * m).trans
      ((Nat.mul_le_mul_left 4 hm_pow).trans_eq ((mul_comm 4 _).trans (pow_add 2 (L + 4) 2).symm)))
  have hθ_lt : θ + 2 < m := by
    have hKL_div : K_rem * L ≤ n / L := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKrem_le)).trans
        ((by ring : L * L * L = L ^ 3).le.trans (by omega)))
    have hq3 : 4 * ((2 + D_gen) * r.size + D_gen * (L + 7) + C_gen + c_gen + 5) ≤
        (r + 2000) ^ 2 := by
      dsimp only [K_rem] at hKL_div
      nlinarith only [hr_size, hL25, hKL_div, hdiv_lt]
    dsimp only [θ, m]
    nlinarith only [h4ell, hs1_mul (4 * (D_gen + 2)) (by omega), hq3, Nat.clog_le_self 2 C_gen,
      (max_le (by omega) (by omega) : max r.size (s₁ + 1) ≤ r.size + s₁ + 1), hclog_len1, hdiv_lt,
      hm_lo]
  have hsum_sz : θ.size + Nat.size 0 + 1 ≤ 5 * L :=
    Nat.size_zero.symm ▸ (Nat.add_le_add_right (Nat.add_le_add_right
      (size_le_of_lt_two_pow (by omega : θ + 1 ≤ m) hm_pow) 0) 1).trans (by omega)
  obtain ⟨hprogLen, hT_size, ht_clog⟩ := sudanHadamard_step_and_tmin_bounds p_rec (C_prog := C_prog)
    (C_time := C_time) (D_time := D_time) (progLen := C_prog * (θ.size + 1) ^ 2)
    (T_step := C_time * (m + θ.size + 1) ^ D_time) (k := 4) (padExp := 0) (by decide) hL25
    (hL2_le.trans (by omega)) hm_pow hm_lin hr_size hclog_m hclog_L hsum_sz
    (by simp only [Nat.size_zero, Nat.add_zero])
    (by simp only [m, pow_zero, one_pow, mul_one, Nat.size_zero, Nat.add_zero])
  set B_kt := m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 (sudanHadamardNWScheme.L r) + 2 * r.size +
    4 * (C_prog * (θ.size + 1) ^ 2) + 2 * (C_time * (m + θ.size + 1) ^ D_time).size +
    Nat.clog 2 (p_rec.eval (m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 (sudanHadamardNWScheme.L r) +
      2 * r.size + 2 * (C_prog * (θ.size + 1) ^ 2) +
      C_time * (m + θ.size + 1) ^ D_time + 2)) + c_rec
  have hB_le : B_kt ≤ 16 * (n / L) + K_b * L ^ 2 := by
    have hlin := lin_le_mul_sq (a := A_b) (b := B_b) (by omega : 1 ≤ L)
    dsimp only [B_kt, K_b, A_b, B_b, d_p, m, L] at hlin hm_ub ⊢
    nlinarith only [hm_ub, hclog_m, hclog_L, hr_size, hprogLen, hT_size,
      (Nat.clog_mono_right 2 (Nat.le_succ _)).trans ht_clog, hlin]
  have hclog_B : Nat.clog 2 (2 * n.size + 2 * B_kt + 3) ≤ 2 * L :=
    clog_two_le_two_mul (C := 2 * (K_b + 100)) (by
      have hKb_n := Nat.mul_le_mul_left (2 * K_b) (hL2_le.trans (by omega) : L ^ 2 ≤ n + 16)
      nlinarith only [hn_size, hB_le, hKb_n, Nat.div_le_self n L, hL25, hL2_le, h4_2]) (by omega)
  have hlhs_le : (D_take + 3) * B_kt + (D_take + 2) * n.size +
      D_take * Nat.clog 2 (2 * n.size + 2 * B_kt + 3) + c_take ≤ n / Nat.clog 2 (L + 2) := by
    have hLL2 : 2 ≤ Nat.clog 2 (L + 2) := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
    have hLL := mul_clog_two_le_of_ge
      ((Nat.le_add_right _ 10).trans (hKlead_le.trans (Nat.le_add_right _ 2)))
    have htail : 2 * K_tot * (L ^ 2 * Nat.clog 2 (L + 2)) ≤ n := (Nat.mul_le_mul_left _
      (((Nat.mul_le_mul_left _ (clog_two_add_two_le_self hL25)).trans_eq (by ring)).trans
        hL3_le)).trans h4_tot
    refine le_trans (b := 16 * (D_take + 3) * (n / L) + K_tot * L ^ 2) ?_
      ((Nat.le_div_iff_mul_le (by omega : 0 < Nat.clog 2 (L + 2))).mpr ?_)
    · dsimp only [K_tot]
      nlinarith only [lin_le_mul_sq (a := 3 * D_take + 2) (b := c_take + 10) (by omega : 1 ≤ L),
        hB_le, hn_size, hclog_B]
    · dsimp only [K_lead] at hLL
      have hlead := (Nat.mul_le_mul_right (n / L) (by linarith only [hLL, hLL2] :
        32 * (D_take + 3) * Nat.clog 2 (L + 2) ≤ L)).trans (Nat.mul_div_le n L)
      linarith only [hlead, htail]
  simpa only [sudanHadamardNWScheme_a] using ⟨hθ_lt, hlhs_le.trans (le_max_right _ _)⟩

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
