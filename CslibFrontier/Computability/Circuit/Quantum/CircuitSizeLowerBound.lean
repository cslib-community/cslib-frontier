/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Computability.Circuit.Quantum.CircuitSizeLowerBound.CircuitCovering
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Computability.Circuit.Quantum.CircuitSizeLowerBound.StatePacking
import CslibFrontier.Computability.Circuit.Quantum.CircuitSizeLowerBound.UnitaryPacking
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exponential quantum circuit-size lower bounds for states and unitaries

This module proves unconditional exponential gate-count lower bounds for preparing `n`-qubit pure
states and synthesizing `n`-qubit unitaries using quantum circuits with arbitrary ancilla count
`a : ℕ`, over both continuous arity-`≤ 2` (`U(4)`) gates and arbitrary finite gate sets (including
the complex-universal Clifford+T basis `{H, T, CNOT}`):

* **Continuous arity-`≤ 2` (`U(4)`) circuits** ([Knill1995], [NielsenChuang2010]):
  combining the volumetric projective state packing `(1 / (12 * ε)) ^ (2^(n+1) - 2)`
  (`StatePacking.lean`) and unitary-group operator-norm packing `(1 / (40 * ε)) ^ (4^n - 1)`
  (`UnitaryPacking.lean`) with the continuous `U(4)` circuit `ε`-net upper bound
  `((n + a + 1)^2 * (1 + 4 * s / ε)^32)^s` (`CircuitCovering.lean`) yields:
  - `Cslib.Quantum.exists_hard_state_continuous_u4`:
    `Ω(2^n / (n + log(n + a + 2) + log(1 / ε)))` gates to prepare an `n`-qubit state within trace
    distance `ε ≤ 1 / 96` (and hence also for pure-state preparation `C |0^{n+a}⟩ ≈ z • (ψ ⊗ junk)`
    via `approximatesState_of_norm_tensor_le`). For `a = poly(n)` and constant `ε`, this is
    `Ω(2^n / n)`.
  - `Cslib.Quantum.exists_hard_unitary_continuous_u4`:
    `Ω(4^n / (n + log(n + a + 2) + log(1 / ε)))` gates to synthesize an `n`-qubit unitary within
    operator norm `ε ≤ 1 / 320` modulo global phase and an arbitrary constant unit ancilla state.
    For `a = poly(n)` and constant `ε`, this is `Ω(4^n / n)`.
  (Compare the matching `O(2^n)` state-preparation and `O(4^n)` unitary-synthesis upper bounds of
  [ShendeBullockMarkov2006].)
* **Finite gate sets and Clifford+T (`{H, T, CNOT}`)** ([NielsenChuang2010]):
  direct counting of length-`≤ s` circuits avoids the `log s` overhead of continuous gate nets,
  yielding sharper `ε`-independent lower bounds:
  - `Cslib.Quantum.exists_hard_state_finite_basis` and
    `Cslib.Quantum.exists_hard_unitary_finite_basis`: `Ω(2^n / log(|B| (n + a + 1)^k + 1))` and
    `Ω(4^n / log(|B| (n + a + 1)^k + 1))` for any nonempty finite gate set `B` of maximum arity `k`.
  - `Cslib.Quantum.exists_hard_state_cliffordT` and `Cslib.Quantum.exists_hard_unitary_cliffordT`:
    `2^n / (8 * log(n + a + 2))` and `4^n / (12 * log(n + a + 2))` gates over the complex-universal
    Clifford+T basis `cliffordTBasis = {H, T, CNOT}` (unlike the real-only `GateCode` basis
    `{H, NOT, CNOT, Toffoli}`, Clifford+T generates a dense subgroup of `U(2^n)` up to global
    phase, so the lower bounds are non-vacuous on all complex states and unitaries).

## Main definitions

* `Cslib.Quantum.cliffordTBasis`: the complex-universal finite Clifford+T gate set `{H, T, CNOT}`.

## Main results

* `Cslib.Quantum.exists_hard_state_continuous_u4`: `Ω(2^n / (n + log(n + a + 2) + log(1/ε)))`
  continuous arity-`≤ 2` state-preparation lower bound with `a` ancillas.
* `Cslib.Quantum.exists_hard_unitary_continuous_u4`: `Ω(4^n / (n + log(n + a + 2) + log(1/ε)))`
  continuous arity-`≤ 2` unitary-synthesis lower bound with `a` ancillas.
* `Cslib.Quantum.exists_hard_state_finite_basis`: `ε`-independent finite-basis state-preparation
  lower bound.
* `Cslib.Quantum.exists_hard_unitary_finite_basis`: `ε`-independent finite-basis unitary-synthesis
  lower bound.
* `Cslib.Quantum.exists_hard_state_cliffordT`: `Ω(2^n / log(n + a + 2))` state-preparation lower
  bound over the complex-universal Clifford+T basis `{H, T, CNOT}`.
* `Cslib.Quantum.exists_hard_unitary_cliffordT`: `Ω(4^n / log(n + a + 2))` unitary-synthesis lower
  bound over the complex-universal Clifford+T basis `{H, T, CNOT}`.

## References

* [E. Knill, *Approximation by Quantum Circuits*][Knill1995]
* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010]
* [V. V. Shende, S. S. Bullock, I. L. Markov, *Synthesis of Quantum Logic
  Circuits*][ShendeBullockMarkov2006] (comparison upper bounds)
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped Matrix.Norms.L2Operator

section CountingHelpers

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- Pigeonhole inversion for continuous `U(4)` circuit nets: if
`(1 / (K * ε)) ^ D ≤ (((m + 1) ^ 2) * (1 + 4 * s / ε) ^ 32) ^ s` with `1 ≤ K`, `0 < D`, and
`K * ε ≤ 1 / 2`, then
`D * log(1 / (K * ε)) / (2 * log(m + 1) + 32 * log(1 + 4 * D / ε)) ≤ s`. -/
private theorem continuous_net_size_lower_bound {D m s : ℕ} {K ε : ℝ}
    (hD : 0 < D) (hK : 1 ≤ K) (hε : 0 < ε) (hKε : K * ε ≤ 1 / 2)
    (hcount : (1 / (K * ε)) ^ D ≤ (((m + 1 : ℝ) ^ 2) * (1 + 4 * (s : ℝ) / ε) ^ 32) ^ s) :
    (D : ℝ) * Real.log (1 / (K * ε)) /
        (2 * Real.log ((m : ℝ) + 1) + 32 * Real.log (1 + 4 * (D : ℝ) / ε)) ≤ (s : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlog_m : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg hm1
  have h1Kε_ge2 : (2 : ℝ) ≤ 1 / (K * ε) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h1Kε_pos : 0 < 1 / (K * ε) := by positivity
  have hargD_gt1 : (1 : ℝ) < 1 + 4 * (D : ℝ) / ε := by
    linarith [div_pos (by positivity : (0 : ℝ) < 4 * (D : ℝ)) hε]
  have hlogD_pos : 0 < Real.log (1 + 4 * (D : ℝ) / ε) := Real.log_pos hargD_gt1
  have hden_pos : 0 < 2 * Real.log ((m : ℝ) + 1) + 32 * Real.log (1 + 4 * (D : ℝ) / ε) := by
    linarith
  rcases le_or_gt D s with hDs | hsD
  · have h1Kε_le : 1 / (K * ε) ≤ 1 + 4 * (D : ℝ) / ε := by
      have h1 : 1 / (K * ε) ≤ 1 / ε :=
        one_div_le_one_div_of_le hε (by nlinarith)
      have h2 : 1 / ε ≤ 4 * (D : ℝ) / ε := by
        rw [div_le_div_iff_of_pos_right hε]
        linarith
      linarith
    have hlog_le : Real.log (1 / (K * ε)) ≤ Real.log (1 + 4 * (D : ℝ) / ε) :=
      Real.log_le_log h1Kε_pos h1Kε_le
    have hratio_le :
        (D : ℝ) * Real.log (1 / (K * ε)) /
            (2 * Real.log ((m : ℝ) + 1) + 32 * Real.log (1 + 4 * (D : ℝ) / ε)) ≤ (D : ℝ) := by
      rw [div_le_iff₀ hden_pos]
      nlinarith
    exact hratio_le.trans (by exact_mod_cast hDs)
  · have hsD_real : (s : ℝ) ≤ (D : ℝ) := by exact_mod_cast hsD.le
    have hbase_pos : 0 < ((m + 1 : ℝ) ^ 2) * (1 + 4 * (s : ℝ) / ε) ^ 32 := by positivity
    have hlog_ineq := Real.log_le_log (pow_pos h1Kε_pos D) hcount
    rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at hlog_ineq
    have hlog_s_le : Real.log (1 + 4 * (s : ℝ) / ε) ≤ Real.log (1 + 4 * (D : ℝ) / ε) := by
      apply Real.log_le_log (by positivity)
      have hdiv : 4 * (s : ℝ) / ε ≤ 4 * (D : ℝ) / ε := by
        rw [div_le_div_iff_of_pos_right hε]
        linarith
      linarith
    have hstep :
        (D : ℝ) * Real.log (1 / (K * ε)) ≤
          (s : ℝ) * (2 * Real.log ((m : ℝ) + 1) + 32 * Real.log (1 + 4 * (D : ℝ) / ε)) := by
      calc (D : ℝ) * Real.log (1 / (K * ε))
          ≤ (s : ℝ) * (2 * Real.log ((m : ℝ) + 1) + 32 * Real.log (1 + 4 * (s : ℝ) / ε)) := by
            simpa only [Nat.cast_ofNat] using hlog_ineq
        _ ≤ (s : ℝ) * (2 * Real.log ((m : ℝ) + 1) + 32 * Real.log (1 + 4 * (D : ℝ) / ε)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg s)
    exact (div_le_iff₀ hden_pos).2 hstep

/-- Combined packing-to-net pigeonhole lower bound: if `φ` embeds `P` injectively into `Net`,
`(1 / (K * ε)) ^ D ≤ P.card`, and `Net.card ≤ (((m + 1)^2) * (1 + 4 * s / ε)^32)^s` with `1 ≤ K`,
`0 < D`, `0 < ε`, and `K * ε ≤ 1 / 2`, then
`(D / 2) / (2 * log(m + 1) + 32 * log(1 + 4 * D / ε)) ≤ s`. -/
private theorem continuous_net_half_size_lower_bound {α β : Type*} {P : Finset α} {Net : Finset β}
    {φ : α → β} {D m s : ℕ} {K ε : ℝ} (hD : 0 < D) (hK : 1 ≤ K) (hε : 0 < ε)
    (hKε : K * ε ≤ 1 / 2) (hφ_mem : ∀ x ∈ P, φ x ∈ Net) (hinj : Set.InjOn φ (P : Set α))
    (hPcard : (1 / (K * ε)) ^ D ≤ (P.card : ℝ))
    (hNet_card : (Net.card : ℝ) ≤ (((m + 1 : ℝ) ^ 2) * (1 + 4 * (s : ℝ) / ε) ^ 32) ^ s) :
    (D : ℝ) * (1 / 2) /
        (2 * Real.log ((m : ℝ) + 1) + 32 * Real.log (1 + 4 * (D : ℝ) / ε)) ≤ (s : ℝ) := by
  have hcard_le : (P.card : ℝ) ≤ (Net.card : ℝ) :=
    Nat.cast_le.2 (Finset.card_le_card_of_injOn φ hφ_mem hinj)
  have hmaster := continuous_net_size_lower_bound hD hK hε hKε
    ((hPcard.trans hcard_le).trans hNet_card)
  have hlog_num : (1 / 2 : ℝ) ≤ Real.log (1 / (K * ε)) := by
    have h2le : (2 : ℝ) ≤ 1 / (K * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
    exact half_lt_log_two.le.trans (Real.log_le_log (by norm_num) h2le)
  have hden_pos : 0 < 2 * Real.log ((m : ℝ) + 1) + 32 * Real.log (1 + 4 * (D : ℝ) / ε) := by
    have hm0 : 0 ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have harg_gt1 : (1 : ℝ) < 1 + 4 * (D : ℝ) / ε := by
      linarith [div_pos (by positivity : (0 : ℝ) < 4 * (D : ℝ)) hε]
    linarith [Real.log_pos harg_gt1]
  have hnum_le : (D : ℝ) * (1 / 2) ≤ (D : ℝ) * Real.log (1 / (K * ε)) :=
    mul_le_mul_of_nonneg_left hlog_num (Nat.cast_nonneg D)
  exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans hmaster

/-- Pigeonhole inversion for finite gate-set counting: if `2 ^ D ≤ (M : ℝ) ^ s` with `2 ≤ M`, then
`D * log 2 / log M ≤ s`. -/
private theorem finite_basis_size_lower_bound {D M s : ℕ} (hM : 2 ≤ M)
    (hcount : (2 : ℝ) ^ D ≤ (M : ℝ) ^ s) :
    (D : ℝ) * Real.log 2 / Real.log (M : ℝ) ≤ (s : ℝ) := by
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_gt1
  have hlog := Real.log_le_log (by positivity) hcount
  rw [Real.log_pow, Real.log_pow] at hlog
  exact (div_le_iff₀ hlogM_pos).2 hlog

/-- Extracts a single hard element `x ∈ P` with no witness of size `< L` from a size lower bound
holding whenever every element of `P` admits a witness of size `≤ s`. -/
private theorem exists_hard_of_forall_size_bound {α β : Type*} {P : Finset α}
    (size : β → ℕ) (Good : β → α → Prop) {L : ℝ} (hL : 0 < L)
    (hbound : ∀ s : ℕ, (∀ x ∈ P, ∃ b, size b ≤ s ∧ Good b x) → L ≤ (s : ℝ)) :
    ∃ x ∈ P, ∀ b, Good b x → L ≤ (size b : ℝ) := by
  by_contra hall
  push Not at hall
  set k : ℕ := Nat.ceil L
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hL).ne'
  have hk_lt : ((k - 1 : ℕ) : ℝ) < L := by
    by_contra hge
    push Not at hge
    have hle : k ≤ k - 1 := Nat.ceil_le.2 hge
    omega
  have hcov : ∀ x ∈ P, ∃ b, size b ≤ k - 1 ∧ Good b x := by
    intro x hx
    obtain ⟨b, hb, hlt⟩ := hall x hx
    have hlt_k : (size b : ℝ) < (k : ℝ) := hlt.trans_le (Nat.le_ceil L)
    have hlt_nat : size b < k := by exact_mod_cast hlt_k
    exact ⟨b, by omega, hb⟩
  linarith [hbound (k - 1) hcov]

end CountingHelpers

section ContinuousU4LowerBounds

/-- **Knill exponential state-preparation lower bound over continuous `U(4)` circuits**
([Knill1995], [NielsenChuang2010]): for every `n ≥ 1`, ancilla count `a : ℕ`, and target
trace-distance error `0 < ε ≤ 1 / 96`, there exists a unit `n`-qubit state `ψ` such that every
continuous arity-`≤ 2` quantum circuit `C` on `n + a` qubits preparing `ψ` within trace distance
`ε` (after tracing out the `a` ancillas) has length at least
`2^n / (320 * (n + log(n + a + 2) + log(1 / ε)))`. -/
theorem exists_hard_state_continuous_u4 (n a : ℕ) (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 96) :
    ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧
      ∀ C : Circuit (n + a), C.HasMaxArity 2 → ApproximatesState C ψ ε →
        (2 ^ n : ℝ) / (320 * ((n : ℝ) + Real.log ((n + a : ℝ) + 2) + Real.log (1 / ε))) ≤
          (C.length : ℝ) := by
  classical
  obtain ⟨P, hPcard, hPnorm, hPsep, _⟩ := exists_state_packing n (ε := 4 * ε) (by positivity)
  set D : ℕ := 2 ^ (n + 1) - 2
  set L : ℝ := (2 ^ n : ℝ) / (320 * ((n : ℝ) + Real.log ((n + a : ℝ) + 2) + Real.log (1 / ε)))
  have hD_pos : 0 < D := by
    have h2 : 2 ≤ 2 ^ n := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ']
    omega
  have hD_ge : (2 ^ n : ℝ) ≤ (D : ℝ) := by
    have h2 : 2 ≤ 2 ^ n := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn
    have hnat : 2 ^ n ≤ D := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ']
      omega
    exact_mod_cast hnat
  have hden_pos : 0 < (n : ℝ) + Real.log ((n + a : ℝ) + 2) + Real.log (1 / ε) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hlog1 : 0 < Real.log ((n + a : ℝ) + 2) := Real.log_pos (by linarith)
    have hlog2 : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε]; linarith)
    linarith
  have hL_pos : 0 < L := div_pos (by positivity) (by positivity)
  have hbound : ∀ s : ℕ,
      (∀ ψ ∈ P, ∃ C : Circuit (n + a), C.length ≤ s ∧ C.HasMaxArity 2 ∧ ApproximatesState C ψ ε) →
      L ≤ (s : ℝ) := by
    intro s hcov
    obtain ⟨Net, hNet_card, hNet_cov⟩ := exists_circuit_net_arity_le_two (n + a) s hε
    have hex_net : ∀ ψ ∈ P, ∃ D' ∈ Net,
        traceDistance (reducedOutputState n a D') (pureState ψ) ≤ 2 * ε := by
      intro ψ hψ
      obtain ⟨C, hClen, hCarity, hCapprox⟩ := hcov ψ hψ
      obtain ⟨D', hD'mem, hCD'⟩ := hNet_cov C hClen hCarity
      refine ⟨D', hD'mem, ?_⟩
      have htri := traceDistance_triangle (reducedOutputState n a D')
        (reducedOutputState n a C) (pureState ψ)
      have hlip := traceDistance_reducedOutputState_le n a C D'
      rw [traceDistance_comm (reducedOutputState n a D') (reducedOutputState n a C)] at htri
      unfold ApproximatesState at hCapprox
      linarith
    choose! φ hφ_mem hφ_dist using hex_net
    have hinj : Set.InjOn φ (P : Set (Qubits n)) := by
      intro ψ₁ hψ₁ ψ₂ hψ₂ heq
      by_contra hne
      have hsep := hPsep ψ₁ hψ₁ ψ₂ hψ₂ hne
      have htri := traceDistance_triangle (pureState ψ₁)
        (reducedOutputState n a (φ ψ₁)) (pureState ψ₂)
      rw [traceDistance_comm (pureState ψ₁) (reducedOutputState n a (φ ψ₁))] at htri
      have h2 := hφ_dist ψ₂ hψ₂
      rw [← heq] at h2
      linarith [hφ_dist ψ₁ hψ₁]
    have hmaster := continuous_net_half_size_lower_bound (K := 48) hD_pos (by norm_num) hε
      (by linarith) hφ_mem hinj (by
        have h12 : 12 * (4 * ε) = 48 * ε := by ring
        rwa [h12] at hPcard) hNet_card
    have hnum_ge : (2 ^ n : ℝ) * (1 / 2) ≤ (D : ℝ) * (1 / 2) :=
      mul_le_mul_of_nonneg_right hD_ge (by norm_num)
    have harg_le : 1 + 4 * (D : ℝ) / ε ≤ (2 ^ (n + 4) : ℝ) / ε := by
      have hD_le : (D : ℝ) ≤ 2 * (2 ^ n : ℝ) := by
        have hnat : D ≤ 2 * 2 ^ n := by
          have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ']
          omega
        exact_mod_cast hnat
      have h2pow : (2 ^ (n + 4) : ℝ) = 16 * (2 ^ n : ℝ) := by
        rw [pow_add]; norm_num; ring
      rw [h2pow]
      have h1 : (1 : ℝ) ≤ (2 ^ n : ℝ) / ε := by
        rw [le_div_iff₀ hε, one_mul]
        have : (1 : ℝ) ≤ (2 ^ n : ℝ) := one_le_pow₀ (by norm_num)
        linarith
      have h2 : 4 * (D : ℝ) / ε ≤ 8 * (2 ^ n : ℝ) / ε := by
        rw [div_le_div_iff_of_pos_right hε]
        linarith
      have h3 : (2 ^ n : ℝ) / ε + 8 * (2 ^ n : ℝ) / ε ≤ 16 * (2 ^ n : ℝ) / ε := by
        rw [← add_div, div_le_div_iff_of_pos_right hε]
        have : (0 : ℝ) ≤ (2 ^ n : ℝ) := by positivity
        linarith
      linarith
    have hlog_arg : Real.log (1 + 4 * (D : ℝ) / ε) ≤ 5 * (n : ℝ) + Real.log (1 / ε) := by
      have h1 := Real.log_le_log (by positivity) harg_le
      rw [div_eq_mul_one_div ((2 : ℝ) ^ (n + 4)) ε,
        Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmul : ((n + 4 : ℕ) : ℝ) * Real.log 2 ≤ 5 * (n : ℝ) := by
        have hcast : ((n + 4 : ℕ) : ℝ) = (n : ℝ) + 4 := by push_cast; ring
        rw [hcast]
        nlinarith [Real.log_two_lt_one, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      linarith
    have hlog_m : Real.log (((n + a : ℕ) : ℝ) + 1) ≤ Real.log ((n + a : ℝ) + 2) := by
      apply Real.log_le_log (by positivity)
      push_cast; linarith
    have hden_le :
        2 * Real.log (((n + a : ℕ) : ℝ) + 1) + 32 * Real.log (1 + 4 * (D : ℝ) / ε) ≤
          160 * ((n : ℝ) + Real.log ((n + a : ℝ) + 2) + Real.log (1 / ε)) := by
      have hlog1_nn : 0 ≤ Real.log ((n + a : ℝ) + 2) := Real.log_nonneg (by linarith)
      have hlog2_nn : 0 ≤ Real.log (1 / ε) :=
        Real.log_nonneg (by rw [le_div_iff₀ hε, one_mul]; linarith)
      linarith
    have hL_le : L ≤
        (D : ℝ) * (1 / 2) /
          (2 * Real.log (((n + a : ℕ) : ℝ) + 1) + 32 * Real.log (1 + 4 * (D : ℝ) / ε)) := by
      have hden_small_pos :
          0 < 2 * Real.log (((n + a : ℕ) : ℝ) + 1) + 32 * Real.log (1 + 4 * (D : ℝ) / ε) := by
        have hm0 : 0 ≤ Real.log (((n + a : ℕ) : ℝ) + 1) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n + a)])
        have harg_gt1 : (1 : ℝ) < 1 + 4 * (D : ℝ) / ε := by
          linarith [div_pos (by positivity : (0 : ℝ) < 4 * (D : ℝ)) hε]
        linarith [Real.log_pos harg_gt1]
      have hL_eq : L = (2 ^ n : ℝ) * (1 / 2) /
          (160 * ((n : ℝ) + Real.log ((n + a : ℝ) + 2) + Real.log (1 / ε))) := by
        simp only [L]; field_simp [hden_pos.ne']; ring
      rw [hL_eq]
      exact div_le_div₀ (by positivity) hnum_ge hden_small_pos hden_le
    exact hL_le.trans hmaster
  obtain ⟨ψ, hψP, hψ_hard⟩ := exists_hard_of_forall_size_bound
    (P := P) List.length
    (fun (C : Circuit (n + a)) ψ => C.HasMaxArity 2 ∧ ApproximatesState C ψ ε) hL_pos
    (fun s hcov => hbound s fun ψ hψ => by
      obtain ⟨C, hlen, harity, happrox⟩ := hcov ψ hψ
      exact ⟨C, hlen, harity, happrox⟩)
  exact ⟨ψ, hPnorm ψ hψP, fun C harity happrox => hψ_hard C ⟨harity, happrox⟩⟩

/-- **Knill exponential unitary-synthesis lower bound over continuous `U(4)` circuits**
([Knill1995], [NielsenChuang2010]): for every `n ≥ 1`, ancilla count `a : ℕ`, and target
operator-norm error `0 < ε ≤ 1 / 320`, there exists an `n`-qubit unitary `U : Gate n` such that
every continuous arity-`≤ 2` quantum circuit `C` on `n + a` qubits synthesizing `U` within error
`ε` (modulo global phase and an arbitrary constant unit ancilla state) has length at least
`4^n / (384 * (n + log(n + a + 2) + log(1 / ε)))`. -/
theorem exists_hard_unitary_continuous_u4 (n a : ℕ) (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 320) :
    ∃ U : Gate n,
      ∀ C : Circuit (n + a), C.HasMaxArity 2 → ApproximatesUnitary C U ε →
        (4 ^ n : ℝ) / (384 * ((n : ℝ) + Real.log ((n + a : ℝ) + 2) + Real.log (1 / ε))) ≤
          (C.length : ℝ) := by
  classical
  obtain ⟨P, hPcard, hPsep⟩ := exists_unitary_packing n (ε := 4 * ε) (by positivity)
  set D : ℕ := 4 ^ n - 1
  set L : ℝ := (4 ^ n : ℝ) / (384 * ((n : ℝ) + Real.log ((n + a : ℝ) + 2) + Real.log (1 / ε)))
  have h4ge : 4 ≤ 4 ^ n := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 4) hn
  have hD_pos : 0 < D := by omega
  have hD_ge : (3 / 4 : ℝ) * (4 ^ n : ℝ) ≤ (D : ℝ) := by
    have hnat : 3 * 4 ^ n ≤ 4 * D := by omega
    have hreal : (3 : ℝ) * (4 ^ n : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast hnat
    linarith
  have hden_pos : 0 < (n : ℝ) + Real.log ((n + a : ℝ) + 2) + Real.log (1 / ε) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hlog1 : 0 < Real.log ((n + a : ℝ) + 2) := Real.log_pos (by linarith)
    have hlog2 : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε]; linarith)
    linarith
  have hL_pos : 0 < L := div_pos (by positivity) (by positivity)
  have hbound : ∀ s : ℕ,
      (∀ U ∈ P, ∃ C : Circuit (n + a), C.length ≤ s ∧ C.HasMaxArity 2 ∧ ApproximatesUnitary C U ε) →
      L ≤ (s : ℝ) := by
    intro s hcov
    obtain ⟨Net, hNet_card, hNet_cov⟩ := exists_circuit_net_arity_le_two (n + a) s hε
    have hex_net : ∀ U ∈ P, ∃ D' ∈ Net, ApproximatesUnitary D' U (2 * ε) := by
      intro U hU
      obtain ⟨C, hClen, hCarity, hCapprox⟩ := hcov U hU
      obtain ⟨D', hD'mem, hCD'⟩ := hNet_cov C hClen hCarity
      refine ⟨D', hD'mem, ?_⟩
      simpa only [two_mul] using approximatesUnitary_of_close_matrix hCapprox hCD'
    choose! φ hφ_mem hφ_approx using hex_net
    have hinj : Set.InjOn φ (P : Set (Gate n)) := by
      intro U₁ hU₁ U₂ hU₂ heq
      by_contra hne
      have h2 := hφ_approx U₂ hU₂
      rw [← heq] at h2
      obtain ⟨w, hw⟩ := exists_scalar_norm_sub_le_of_approximatesUnitary (hφ_approx U₁ hU₁) h2
      have hsep := hPsep U₁ hU₁ U₂ hU₂ hne w
      linarith
    have hmaster := continuous_net_half_size_lower_bound (K := 160) hD_pos (by norm_num) hε
      (by linarith) hφ_mem hinj (by
        have h40 : 40 * (4 * ε) = 160 * ε := by ring
        rwa [h40] at hPcard) hNet_card
    have hnum_ge : (3 / 8 : ℝ) * (4 ^ n : ℝ) ≤ (D : ℝ) * (1 / 2) := by
      linarith
    have harg_le : 1 + 4 * (D : ℝ) / ε ≤ (4 ^ (n + 1) : ℝ) / ε := by
      have hD_le : (D : ℝ) + 1 = (4 ^ n : ℝ) := by
        have hnat : D + 1 = 4 ^ n := by omega
        exact_mod_cast hnat
      have h4pow : (4 ^ (n + 1) : ℝ) = 4 * (4 ^ n : ℝ) := by rw [pow_succ']
      rw [h4pow, ← hD_le]
      have h1 : (1 : ℝ) ≤ 4 / ε := by rw [le_div_iff₀ hε, one_mul]; linarith
      have h2 : (4 * ((D : ℝ) + 1)) / ε = 4 * (D : ℝ) / ε + 4 / ε := by ring
      linarith
    have hlog_arg : Real.log (1 + 4 * (D : ℝ) / ε) ≤ 4 * (n : ℝ) + Real.log (1 / ε) := by
      have h1 := Real.log_le_log (by positivity) harg_le
      rw [div_eq_mul_one_div ((4 : ℝ) ^ (n + 1)) ε,
        Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]; norm_num
      rw [hlog4] at h1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmul : ((n + 1 : ℕ) : ℝ) * (2 * Real.log 2) ≤ 4 * (n : ℝ) := by
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        nlinarith [Real.log_two_lt_one, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      linarith
    have hlog_m : Real.log (((n + a : ℕ) : ℝ) + 1) ≤ Real.log ((n + a : ℝ) + 2) := by
      apply Real.log_le_log (by positivity)
      push_cast; linarith
    have hden_le :
        2 * Real.log (((n + a : ℕ) : ℝ) + 1) + 32 * Real.log (1 + 4 * (D : ℝ) / ε) ≤
          144 * ((n : ℝ) + Real.log ((n + a : ℝ) + 2) + Real.log (1 / ε)) := by
      have hlog1_nn : 0 ≤ Real.log ((n + a : ℝ) + 2) := Real.log_nonneg (by linarith)
      have hlog2_nn : 0 ≤ Real.log (1 / ε) :=
        Real.log_nonneg (by rw [le_div_iff₀ hε, one_mul]; linarith)
      linarith
    have hL_le : L ≤
        (D : ℝ) * (1 / 2) /
          (2 * Real.log (((n + a : ℕ) : ℝ) + 1) + 32 * Real.log (1 + 4 * (D : ℝ) / ε)) := by
      have hden_small_pos :
          0 < 2 * Real.log (((n + a : ℕ) : ℝ) + 1) + 32 * Real.log (1 + 4 * (D : ℝ) / ε) := by
        have hm0 : 0 ≤ Real.log (((n + a : ℕ) : ℝ) + 1) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n + a)])
        have harg_gt1 : (1 : ℝ) < 1 + 4 * (D : ℝ) / ε := by
          linarith [div_pos (by positivity : (0 : ℝ) < 4 * (D : ℝ)) hε]
        linarith [Real.log_pos harg_gt1]
      have hL_eq : L = (3 / 8 : ℝ) * (4 ^ n : ℝ) /
          (144 * ((n : ℝ) + Real.log ((n + a : ℝ) + 2) + Real.log (1 / ε))) := by
        simp only [L]; field_simp [hden_pos.ne']; ring
      rw [hL_eq]
      exact div_le_div₀ (by positivity) hnum_ge hden_small_pos hden_le
    exact hL_le.trans hmaster
  obtain ⟨U, _, hU_hard⟩ := exists_hard_of_forall_size_bound
    (P := P) List.length
    (fun (C : Circuit (n + a)) U => C.HasMaxArity 2 ∧ ApproximatesUnitary C U ε) hL_pos
    (fun s hcov => hbound s fun U hU => by
      obtain ⟨C, hlen, harity, happrox⟩ := hcov U hU
      exact ⟨C, hlen, harity, happrox⟩)
  exact ⟨U, fun C harity happrox => hU_hard C ⟨harity, happrox⟩⟩

end ContinuousU4LowerBounds

section FiniteBasisLowerBounds

private theorem exists_hard_finite_basis_of_packing {α : Type*} {n a k_max D : ℕ}
    (B : Finset (Σ k, Gate k)) (hB_ne : B.Nonempty) (hB_arity : ∀ bg ∈ B, bg.fst ≤ k_max)
    (hD_pos : 0 < D) (P : Finset α) (hPcard : (2 : ℝ) ^ D ≤ (P.card : ℝ))
    (Approx : Circuit (n + a) → α → Prop)
    (hdisj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ C : Circuit (n + a), Approx C x → Approx C y → False) :
    ∃ x ∈ P, ∀ C : Circuit (n + a), C.IsOver (B : Set (Σ k, Gate k)) → Approx C x →
      (D : ℝ) * Real.log 2 /
          Real.log ((B.card * (n + a + 1) ^ k_max + 1 : ℕ) : ℝ) ≤ (C.length : ℝ) := by
  classical
  set M : ℕ := B.card * (n + a + 1) ^ k_max + 1
  have hM_ge2 : 2 ≤ M := by
    have hBpos : 1 ≤ B.card := Finset.card_pos.2 hB_ne
    have hpow : 1 ≤ (n + a + 1) ^ k_max := Nat.one_le_pow k_max (n + a + 1) (Nat.succ_pos _)
    have hmul : 1 ≤ B.card * (n + a + 1) ^ k_max := Nat.mul_pos hBpos hpow
    omega
  set L : ℝ := (D : ℝ) * Real.log 2 / Real.log (M : ℝ)
  have hL_pos : 0 < L := by
    have hM_gt1 : (1 : ℝ) < (M : ℝ) := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
      linarith
    exact div_pos (mul_pos (Nat.cast_pos.2 hD_pos) (Real.log_pos (by norm_num)))
      (Real.log_pos hM_gt1)
  have hbound : ∀ s : ℕ,
      (∀ x ∈ P, ∃ C : Circuit (n + a),
        C.length ≤ s ∧ C.IsOver (B : Set (Σ k, Gate k)) ∧ Approx C x) →
      L ≤ (s : ℝ) := by
    intro s hcov
    obtain ⟨Net, hNet_card, hNet_mem⟩ :=
      exists_circuits_finset_of_finite_basis (n + a) s k_max B hB_arity
    choose! φ hφ_len hφ_over hφ_approx using hcov
    have hφ_in : ∀ x ∈ P, φ x ∈ Net := fun x hx => hNet_mem _ (hφ_len x hx) (hφ_over x hx)
    have hinj : Set.InjOn φ (P : Set α) := by
      intro x hx y hy heq
      by_contra hne
      have h2 := hφ_approx y hy
      rw [← heq] at h2
      exact hdisj x hx y hy hne (φ x) (hφ_approx x hx) h2
    have hcard_le : (P.card : ℝ) ≤ (M : ℝ) ^ s := by
      have h1 : P.card ≤ M ^ s :=
        (Finset.card_le_card_of_injOn φ hφ_in hinj).trans hNet_card
      exact_mod_cast h1
    exact finite_basis_size_lower_bound hM_ge2 (hPcard.trans hcard_le)
  obtain ⟨x, hxP, hx_hard⟩ := exists_hard_of_forall_size_bound
    (P := P) List.length
    (fun (C : Circuit (n + a)) x => C.IsOver (B : Set (Σ k, Gate k)) ∧ Approx C x)
    hL_pos
    (fun s hcov => hbound s fun x hx => by
      obtain ⟨C, hlen, hover, happrox⟩ := hcov x hx
      exact ⟨C, hlen, hover, happrox⟩)
  exact ⟨x, hxP, fun C hover happrox => hx_hard C ⟨hover, happrox⟩⟩

/-- **Finite gate-set `ε`-independent state-preparation lower bound** ([NielsenChuang2010]):
for every `n ≥ 1`, ancilla count `a : ℕ`, nonempty finite gate set `B` of maximum arity `k_max`,
and error `0 < ε ≤ 1 / 48`, there exists a unit `n`-qubit state `ψ` such that every circuit `C`
on `n + a` qubits over `B` preparing `ψ` within trace distance `ε` has length at least
`(2^(n+1) - 2) * log 2 / log(B.card * (n + a + 1)^k_max + 1)`. -/
theorem exists_hard_state_finite_basis (n a k_max : ℕ) (hn : 1 ≤ n)
    (B : Finset (Σ k, Gate k)) (hB_ne : B.Nonempty) (hB_arity : ∀ bg ∈ B, bg.fst ≤ k_max)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 48) :
    ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧
      ∀ C : Circuit (n + a), C.IsOver (B : Set (Σ k, Gate k)) → ApproximatesState C ψ ε →
        ((2 ^ (n + 1) - 2 : ℕ) : ℝ) * Real.log 2 /
            Real.log ((B.card * (n + a + 1) ^ k_max + 1 : ℕ) : ℝ) ≤ (C.length : ℝ) := by
  obtain ⟨P, hPcard, hPnorm, hPsep, _⟩ := exists_state_packing n (ε := 2 * ε) (by positivity)
  have hD_pos : 0 < 2 ^ (n + 1) - 2 := by
    have h2 : 2 ≤ 2 ^ n := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ']
    omega
  have h2le : (2 : ℝ) ≤ 1 / (12 * (2 * ε)) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hP2 : (2 : ℝ) ^ (2 ^ (n + 1) - 2) ≤ (P.card : ℝ) :=
    (pow_le_pow_left₀ (by norm_num) h2le _).trans hPcard
  obtain ⟨ψ, hψP, hhard⟩ := exists_hard_finite_basis_of_packing B hB_ne hB_arity hD_pos P hP2
    (fun C ψ => ApproximatesState C ψ ε) fun ψ₁ hψ₁ ψ₂ hψ₂ hne C h1 h2 => by
      have hsep := hPsep ψ₁ hψ₁ ψ₂ hψ₂ hne
      have htri := traceDistance_triangle (pureState ψ₁)
        (reducedOutputState n a C) (pureState ψ₂)
      rw [traceDistance_comm (pureState ψ₁) (reducedOutputState n a C)] at htri
      unfold ApproximatesState at h1 h2
      linarith
  exact ⟨ψ, hPnorm ψ hψP, hhard⟩

/-- **Finite gate-set `ε`-independent unitary-synthesis lower bound** ([NielsenChuang2010]):
for every `n ≥ 1`, ancilla count `a : ℕ`, nonempty finite gate set `B` of maximum arity `k_max`,
and error `0 < ε ≤ 1 / 160`, there exists an `n`-qubit unitary `U : Gate n` such that every
circuit `C` on `n + a` qubits over `B` synthesizing `U` within error `ε` has length at least
`(4^n - 1) * log 2 / log(B.card * (n + a + 1)^k_max + 1)`. -/
theorem exists_hard_unitary_finite_basis (n a k_max : ℕ) (hn : 1 ≤ n)
    (B : Finset (Σ k, Gate k)) (hB_ne : B.Nonempty) (hB_arity : ∀ bg ∈ B, bg.fst ≤ k_max)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 160) :
    ∃ U : Gate n,
      ∀ C : Circuit (n + a), C.IsOver (B : Set (Σ k, Gate k)) → ApproximatesUnitary C U ε →
        ((4 ^ n - 1 : ℕ) : ℝ) * Real.log 2 /
            Real.log ((B.card * (n + a + 1) ^ k_max + 1 : ℕ) : ℝ) ≤ (C.length : ℝ) := by
  obtain ⟨P, hPcard, hPsep⟩ := exists_unitary_packing n (ε := 2 * ε) (by positivity)
  have h4ge : 4 ≤ 4 ^ n := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 4) hn
  have hD_pos : 0 < 4 ^ n - 1 := by omega
  have h2le : (2 : ℝ) ≤ 1 / (40 * (2 * ε)) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hP2 : (2 : ℝ) ^ (4 ^ n - 1) ≤ (P.card : ℝ) :=
    (pow_le_pow_left₀ (by norm_num) h2le _).trans hPcard
  obtain ⟨U, _, hhard⟩ := exists_hard_finite_basis_of_packing B hB_ne hB_arity hD_pos P hP2
    (fun C U => ApproximatesUnitary C U ε) fun U₁ hU₁ U₂ hU₂ hne C h1 h2 => by
      obtain ⟨w, hw⟩ := exists_scalar_norm_sub_le_of_approximatesUnitary h1 h2
      linarith [hPsep U₁ hU₁ U₂ hU₂ hne w]
  exact ⟨U, hhard⟩

open Classical in
/-- The standard complex-universal Clifford+T gate set `{H, T, CNOT}` (maximum arity `2`). Unlike
the real-only `GateCode` basis `{H, NOT, CNOT, Toffoli}` (which generates only real orthogonal
unitaries), Clifford+T generates a dense subgroup of `U(2^n)` up to global phase. -/
@[expose] noncomputable def cliffordTBasis : Finset (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩}

/-- The underlying set of `cliffordTBasis` is `{H, T, CNOT}`. -/
@[simp] theorem coe_cliffordTBasis :
    (cliffordTBasis : Set (Σ k, Gate k)) =
      {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} := by
  classical
  simp [cliffordTBasis]

private theorem cliffordTBasis_card_and_arity :
    cliffordTBasis.card ≤ 3 ∧ ∀ bg ∈ cliffordTBasis, bg.fst ≤ 2 := by
  classical
  refine ⟨?_, ?_⟩
  · unfold cliffordTBasis
    exact (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans <| by simp) 1
  · intro bg hbg
    have hmem : bg ∈ ({⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} :
        Set (Σ k, Gate k)) := by
      rwa [← coe_cliffordTBasis]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl <;> decide

private theorem cliffordTBasis_nonempty : cliffordTBasis.Nonempty := by
  refine ⟨⟨1, Gate.hadamard⟩, ?_⟩
  rw [← Finset.mem_coe, coe_cliffordTBasis]
  simp

private theorem log_cliffordT_count_le (n a : ℕ) (hn : 1 ≤ n) :
    Real.log ((cliffordTBasis.card * (n + a + 1) ^ 2 + 1 : ℕ) : ℝ) ≤
      4 * Real.log ((n + a : ℝ) + 2) := by
  have hcard : cliffordTBasis.card ≤ 3 := cliffordTBasis_card_and_arity.1
  have hm3 : 3 ≤ n + a + 2 := by omega
  have hnat : cliffordTBasis.card * (n + a + 1) ^ 2 + 1 ≤ (n + a + 2) ^ 4 := by
    have h1 : cliffordTBasis.card * (n + a + 1) ^ 2 + 1 ≤ 4 * (n + a + 2) ^ 2 := by
      have hpow : (n + a + 1) ^ 2 ≤ (n + a + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hpos : 1 ≤ (n + a + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      calc cliffordTBasis.card * (n + a + 1) ^ 2 + 1
          ≤ 3 * (n + a + 2) ^ 2 + (n + a + 2) ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul hcard hpow) hpos
        _ = 4 * (n + a + 2) ^ 2 := by ring
    have h4le : 4 ≤ (n + a + 2) ^ 2 := by
      calc 4 ≤ 3 ^ 2 := by norm_num
        _ ≤ (n + a + 2) ^ 2 := Nat.pow_le_pow_left hm3 2
    calc cliffordTBasis.card * (n + a + 1) ^ 2 + 1
        ≤ 4 * (n + a + 2) ^ 2 := h1
      _ ≤ (n + a + 2) ^ 2 * (n + a + 2) ^ 2 := Nat.mul_le_mul_right _ h4le
      _ = (n + a + 2) ^ 4 := by ring
  have hreal : ((cliffordTBasis.card * (n + a + 1) ^ 2 + 1 : ℕ) : ℝ) ≤
      ((n + a : ℝ) + 2) ^ 4 := by
    have h : ((cliffordTBasis.card * (n + a + 1) ^ 2 + 1 : ℕ) : ℝ) ≤
        (((n + a + 2) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using h
  calc Real.log ((cliffordTBasis.card * (n + a + 1) ^ 2 + 1 : ℕ) : ℝ)
      ≤ Real.log (((n + a : ℝ) + 2) ^ 4) := Real.log_le_log (by positivity) hreal
    _ = 4 * Real.log ((n + a : ℝ) + 2) := by rw [Real.log_pow]; norm_num

private theorem cliffordT_div_log_le {n a D : ℕ} {num : ℝ} (hn : 1 ≤ n)
    (hnum_le : num ≤ (D : ℝ) * Real.log 2) :
    num / (4 * Real.log ((n + a : ℝ) + 2)) ≤
      (D : ℝ) * Real.log 2 /
        Real.log ((cliffordTBasis.card * (n + a + 1) ^ 2 + 1 : ℕ) : ℝ) := by
  have hM_gt1 : (1 : ℝ) < ((cliffordTBasis.card * (n + a + 1) ^ 2 + 1 : ℕ) : ℝ) := by
    have hBpos : 1 ≤ cliffordTBasis.card := Finset.card_pos.2 cliffordTBasis_nonempty
    have hpow : 1 ≤ (n + a + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    have hge2 : 2 ≤ cliffordTBasis.card * (n + a + 1) ^ 2 + 1 := by
      have : 1 ≤ cliffordTBasis.card * (n + a + 1) ^ 2 := Nat.mul_pos hBpos hpow
      omega
    have : (2 : ℝ) ≤ ((cliffordTBasis.card * (n + a + 1) ^ 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast hge2
    linarith
  exact div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
    hnum_le (Real.log_pos hM_gt1) (log_cliffordT_count_le n a hn)

/-- **Clifford+T (`{H, T, CNOT}`) state-preparation lower bound**: for every `n ≥ 1`, ancilla
count `a : ℕ`, and trace-distance error `0 < ε ≤ 1 / 48`, there exists a unit `n`-qubit state `ψ`
such that every Clifford+T circuit `C` on `n + a` qubits preparing `ψ` within `ε` has length at
least `2^n / (8 * log(n + a + 2))`. Because `{H, T, CNOT}` is complex-universal (unlike the
real-only `GateCode` basis), every unit state is approximable to arbitrary accuracy, making this
bound non-vacuous. -/
theorem exists_hard_state_cliffordT (n a : ℕ) (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 48) :
    ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧
      ∀ C : Circuit (n + a), C.IsOver (cliffordTBasis : Set (Σ k, Gate k)) →
        ApproximatesState C ψ ε →
        (2 ^ n : ℝ) / (8 * Real.log ((n + a : ℝ) + 2)) ≤ (C.length : ℝ) := by
  obtain ⟨ψ, hψ, hhard⟩ := exists_hard_state_finite_basis n a 2 hn cliffordTBasis
    cliffordTBasis_nonempty cliffordTBasis_card_and_arity.2 hε hε_le
  refine ⟨ψ, hψ, fun C hover happrox => ?_⟩
  have hD_ge : (2 ^ n : ℝ) ≤ ((2 ^ (n + 1) - 2 : ℕ) : ℝ) := by
    have h2pow : 2 ≤ 2 ^ n := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn
    have hnat : 2 ^ n ≤ 2 ^ (n + 1) - 2 := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ']
      omega
    exact_mod_cast hnat
  have hnum : (2 ^ n : ℝ) * (1 / 2) ≤ ((2 ^ (n + 1) - 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_le_mul hD_ge half_lt_log_two.le (by norm_num) (by positivity)
  have hratio := cliffordT_div_log_le (a := a) hn hnum
  have heq : (2 ^ n : ℝ) / (8 * Real.log ((n + a : ℝ) + 2)) =
      (2 ^ n : ℝ) * (1 / 2) / (4 * Real.log ((n + a : ℝ) + 2)) := by ring
  rw [heq]
  exact hratio.trans (hhard C hover happrox)

/-- **Clifford+T (`{H, T, CNOT}`) unitary-synthesis lower bound**: for every `n ≥ 1`, ancilla
count `a : ℕ`, and operator-norm error `0 < ε ≤ 1 / 160`, there exists an `n`-qubit unitary
`U : Gate n` such that every Clifford+T circuit `C` on `n + a` qubits synthesizing `U` within `ε`
has length at least `4^n / (12 * log(n + a + 2))`. Because `{H, T, CNOT}` is complex-universal
(unlike the real-only `GateCode` basis), every unitary is approximable to arbitrary accuracy up to
global phase, making this bound non-vacuous. -/
theorem exists_hard_unitary_cliffordT (n a : ℕ) (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 160) :
    ∃ U : Gate n,
      ∀ C : Circuit (n + a), C.IsOver (cliffordTBasis : Set (Σ k, Gate k)) →
        ApproximatesUnitary C U ε →
        (4 ^ n : ℝ) / (12 * Real.log ((n + a : ℝ) + 2)) ≤ (C.length : ℝ) := by
  obtain ⟨U, hhard⟩ := exists_hard_unitary_finite_basis n a 2 hn cliffordTBasis
    cliffordTBasis_nonempty cliffordTBasis_card_and_arity.2 hε hε_le
  refine ⟨U, fun C hover happrox => ?_⟩
  have hD_ge : (3 / 4 : ℝ) * (4 ^ n : ℝ) ≤ ((4 ^ n - 1 : ℕ) : ℝ) := by
    have h4ge : 4 ≤ 4 ^ n := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 4) hn
    have hnat : 3 * 4 ^ n ≤ 4 * (4 ^ n - 1) := by omega
    have hreal : (3 : ℝ) * (4 ^ n : ℝ) ≤ 4 * ((4 ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hnum : (1 / 3 : ℝ) * (4 ^ n : ℝ) ≤ ((4 ^ n - 1 : ℕ) : ℝ) * Real.log 2 := by
    have h := mul_le_mul hD_ge half_lt_log_two.le (by norm_num) (by positivity)
    have h4nn : (0 : ℝ) ≤ (4 ^ n : ℝ) := by positivity
    linarith
  have hratio := cliffordT_div_log_le (a := a) hn hnum
  have heq : (4 ^ n : ℝ) / (12 * Real.log ((n + a : ℝ) + 2)) =
      (1 / 3 : ℝ) * (4 ^ n : ℝ) / (4 * Real.log ((n + a : ℝ) + 2)) := by ring
  rw [heq]
  exact hratio.trans (hhard C hover happrox)

end FiniteBasisLowerBounds

end Cslib.Quantum
