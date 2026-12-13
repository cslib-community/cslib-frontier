/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.MCSP.AC0LowerBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

set_option linter.privateModule false

/-!
# Non-vacuity tests for `Cslib.MCSP` `AC⁰` lower bounds

Exercises:
1. Concrete small-arity (`n = 4`, `k = 2`) instantiation of
   `Cslib.MCSP.exists_isKWiseIndependent_lowComplexity`, showing the witness distribution is
   nonempty, `2`-wise independent, and supported on truth tables of circuit size `≤ 484`.
2. Concrete subexponential-threshold instantiation `s n = 2 ^ Nat.sqrt n` of
   `Cslib.MCSP.gapMCSP_yesSet_notMem_AC0`, eventual promise disjointness / unconstrained
   separability, and `Cslib.MCSP.not_exists_quasipoly_constDepth_separates_gapMCSP` (specialized to
   eventually polynomial size `(N + 1) ^ c`).
3. Direct client check of `Cslib.MCSP.mcsp_shannonThreshold_notMem_AC0`.
-/

namespace CslibFrontierTests.Computability.MCSP.AC0LowerBound

open Filter
open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP

/-! ### Section 1: Concrete Low-Complexity `k`-Wise Independent Witness (`n = 4, k = 2`) -/

example :
    ∃ X : PMF (BitString (2 ^ 4)),
      BitString.IsKWiseIndependent 2 X ∧
      ∀ T ∈ X.support,
        complexity Boolean.interpretation (single ((truthTable 4).symm T)) ≤ 484 := by
  simpa only [show 4 + 2 * (13 * 4 ^ 2 + 8 * 4) = 484 by decide] using
    exists_isKWiseIndependent_lowComplexity (n := 4) (by decide) 2

/-! ### Section 2: Concrete Subexponential Threshold `s n = 2 ^ Nat.sqrt n` -/

private theorem superpoly_two_pow_sqrt (a : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, n ^ a ≤ 2 ^ Nat.sqrt n := by
  have hpoly : PolynomiallyBounded (fun k => (k + 1) ^ (2 * a)) := by fun_prop
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hpoly.eventually_lt_two_pow
  refine ⟨k₀ * k₀, fun n hn => ?_⟩
  have hk_ge : k₀ ≤ Nat.sqrt n := Nat.le_sqrt.2 hn
  have hn_lt : n < (Nat.sqrt n + 1) ^ 2 := by
    simpa only [sq] using Nat.lt_succ_sqrt n
  calc n ^ a ≤ ((Nat.sqrt n + 1) ^ 2) ^ a := Nat.pow_le_pow_left hn_lt.le a
    _ = (Nat.sqrt n + 1) ^ (2 * a) := by rw [← pow_mul]
    _ ≤ 2 ^ Nat.sqrt n := (hk₀ (Nat.sqrt n) hk_ge).le

private theorem eventually_two_pow_sqrt_le_shannon :
    ∀ᶠ n in atTop, 2 ^ Nat.sqrt n ≤ 2 ^ n / (5 * n) := by
  have hpoly : PolynomiallyBounded (fun k => 5 * (2 * k + 1)) := by fun_prop
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hpoly.eventually_lt_two_pow
  refine eventually_atTop.2 ⟨max (2 * k₀) 4, fun n hn => ?_⟩
  have hk : k₀ ≤ n / 2 := by omega
  have h5 : 5 * n < 2 ^ (n / 2) :=
    (by omega : 5 * n ≤ 5 * (2 * (n / 2) + 1)).trans_lt (hk₀ (n / 2) hk)
  have hsqrt : Nat.sqrt n ≤ n / 2 := by
    by_contra hlt
    have hge : n / 2 + 1 ≤ Nat.sqrt n := by omega
    have hsq := Nat.sqrt_le n
    have h4 : 4 ≤ n := (le_max_right _ _).trans hn
    have hmul : (n / 2 + 1) * (n / 2 + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hge hge
    nlinarith [Nat.div_add_mod n 2, Nat.mod_lt n (by decide : 0 < 2)]
  refine (Nat.le_div_iff_mul_le (by omega : 0 < 5 * n)).2 ?_
  calc 2 ^ Nat.sqrt n * (5 * n)
      ≤ 2 ^ (n / 2) * 2 ^ (n / 2) := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hsqrt) h5.le
    _ = 2 ^ (n / 2 + n / 2) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (by omega)

example : GapMCSP.yesSet (fun n => 2 ^ Nat.sqrt n) ∉ Circuits.Boolean.AC0 :=
  gapMCSP_yesSet_notMem_AC0 superpoly_two_pow_sqrt eventually_two_pow_sqrt_le_shannon

/-- Non-vacuity witness: for `s n = 2 ^ Nat.sqrt n`, the yes- and no-sets of
`GapMCSP[s, 2 ^ n / (5 * n)]` are eventually disjoint on `BitString (2 ^ n)`, so unconstrained
separating Boolean functions genuinely exist for all large `n`. -/
example :
    ∀ᶠ n in atTop,
      (∀ T : BitString (2 ^ n),
        ¬ (List.ofFn T ∈ GapMCSP.yesSet (fun m => 2 ^ Nat.sqrt m) ∧
          List.ofFn T ∈ GapMCSP.noSet (fun m => 2 ^ m / (5 * m)))) ∧
      ∃ f : BitString (2 ^ n) → Bool,
        (∀ T : BitString (2 ^ n),
          List.ofFn T ∈ GapMCSP.yesSet (fun m => 2 ^ Nat.sqrt m) → f T = true) ∧
        (∀ T : BitString (2 ^ n),
          List.ofFn T ∈ GapMCSP.noSet (fun m => 2 ^ m / (5 * m)) → f T = false) := by
  classical
  filter_upwards [eventually_two_pow_sqrt_le_shannon] with n hn
  have hdisj : ∀ T : BitString (2 ^ n),
      ¬ (List.ofFn T ∈ GapMCSP.yesSet (fun m => 2 ^ Nat.sqrt m) ∧
        List.ofFn T ∈ GapMCSP.noSet (fun m => 2 ^ m / (5 * m))) := by
    rintro T ⟨hyes, hno⟩
    rw [GapMCSP.ofFn_mem_yesSet_iff] at hyes
    rw [GapMCSP.ofFn_mem_noSet_iff] at hno
    omega
  refine ⟨hdisj, fun T => decide (List.ofFn T ∈ GapMCSP.yesSet (fun m => 2 ^ Nat.sqrt m)),
    fun T hyes => by simp [hyes], fun T hno => ?_⟩
  have hnot : List.ofFn T ∉ GapMCSP.yesSet (fun m => 2 ^ Nat.sqrt m) :=
    fun hyes => hdisj T ⟨hyes, hno⟩
  simp [hnot]

example :
    ¬ ∃ (d c : ℕ) (C : ∀ N, Circuit Unbounded.signature N 1),
        (∀ᶠ N in atTop, (C N).depth ≤ d ∧ (C N).size ≤ (N + 1) ^ c) ∧
        (∀ᶠ n in atTop,
          (∀ T : BitString (2 ^ n),
            List.ofFn T ∈ GapMCSP.yesSet (fun m => 2 ^ Nat.sqrt m) →
              (C (2 ^ n)).eval Unbounded.interpretation T 0 = true) ∧
          (∀ T : BitString (2 ^ n),
            List.ofFn T ∈ GapMCSP.noSet (fun m => 2 ^ m / (5 * m)) →
              (C (2 ^ n)).eval Unbounded.interpretation T 0 = false)) := by
  rintro ⟨d, c, C, hbound, hsep⟩
  refine not_exists_quasipoly_constDepth_separates_gapMCSP superpoly_two_pow_sqrt
    eventually_two_pow_sqrt_le_shannon ⟨d, c + 1, C, ?_, hsep⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with N hCN hN1
  refine ⟨hCN.1, ?_⟩
  have hlog1 : 1 ≤ Nat.log2 (N + 1) := (Nat.le_log2 (by omega)).2 (by omega)
  have hlt : N + 1 < 2 ^ (Nat.log2 (N + 1) + 1) := Nat.lt_log2_self
  have h1 : (N + 1) ^ c ≤ 2 ^ (c * (Nat.log2 (N + 1) + 1)) := by
    calc (N + 1) ^ c ≤ (2 ^ (Nat.log2 (N + 1) + 1)) ^ c := Nat.pow_le_pow_left hlt.le c
      _ = 2 ^ (c * (Nat.log2 (N + 1) + 1)) := by rw [← pow_mul, mul_comm]
  have h2 : c * (Nat.log2 (N + 1) + 1) ≤ (Nat.log2 (N + 1) + 1) ^ (c + 1) := by
    have hc : c ≤ (Nat.log2 (N + 1) + 1) ^ c :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Nat.log2 (N + 1) + 1) c)
    calc c * (Nat.log2 (N + 1) + 1)
        ≤ (Nat.log2 (N + 1) + 1) ^ c * (Nat.log2 (N + 1) + 1) := Nat.mul_le_mul_right _ hc
      _ = (Nat.log2 (N + 1) + 1) ^ (c + 1) := (pow_succ _ _).symm
  exact hCN.2.trans (h1.trans (Nat.pow_le_pow_right two_pos h2))

example : GapMCSP.yesSet (fun n => 2 ^ n / (5 * n)) ∉ Circuits.Boolean.AC0 :=
  mcsp_shannonThreshold_notMem_AC0

end CslibFrontierTests.Computability.MCSP.AC0LowerBound
