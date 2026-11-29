/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
import CslibFrontier.Computability.Circuit.Boolean.Hastad.AverageCase
-- upstream: candidate
public import CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-Case Parity Correlation Bounds for Bounded-Depth Circuits

Establishes average-case parity inapproximability for unbounded fan-in bounded-depth Boolean
circuits via random restrictions and shallow decision trees:

- `Cslib.two_pow_mul_parity_bias_le_size`: for any unbounded fan-in Boolean circuit `C` of
  AND/OR depth at most `d` (`d ≥ 1`) on `N` variables and any `s ≥ 2` with
  `s * (16 * s + 1) ^ (d - 1) ≤ N / 17`, the fraction of inputs on which `C` disagrees with the
  `N`-bit parity function is at least `1 / 2 - C.size / (2 * 2 ^ s)`.
- `Cslib.cai_parity_circuit_error_lower_bound`: asymptotic average-case lower bound for
  depth-`k` (`k ≥ 2`) circuits on `2 ^ n` variables of size at most
  `2 ^ ((2 ^ n) ^ (1 / (4 * (k + 1))))`, showing error rate exceeding a sequence `α n → 1 / 2`.
-/

public section

namespace Cslib

open Filter Finset
open Cslib Cslib.BitString Cslib.DecisionTree Cslib.Circuits
open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded
open scoped Topology

/-- For any unbounded fan-in Boolean circuit `C` of AND/OR depth at most `d` (`d ≥ 1`) on `N`
variables and any `s ≥ 2` with `s * (16 * s + 1) ^ (d - 1) ≤ N / 17`, the number of inputs on which
`C` disagrees with `parity N` satisfies
`2^s * 2^N ≤ 2^s * (2 * #{x | C x ≠ parity N x}) + C.size * 2^N`. -/
theorem two_pow_mul_parity_bias_le_size {N s d : ℕ}
    (C : Circuit Unbounded.signature N 1) (hd1 : 1 ≤ d)
    (hd : C.depthWith Unbounded.andOrCost ≤ d) (hs : 2 ≤ s)
    (hN : s * (16 * s + 1) ^ (d - 1) ≤ N / 17) :
    2 ^ s * 2 ^ N ≤
      2 ^ s * (2 * #{x : Cslib.BitString N | C.eval Unbounded.interpretation x 0 ≠ parity N x}) +
        C.size * 2 ^ N := by
  classical
  have h := Cslib.Circuits.Boolean.Hastad.abs_parity_agree_sub_half_le C hs
    (by omega) hN
  have hle :
      (#{x : BitString N | C.eval Unbounded.interpretation x 0 = parity N x} : ℝ) /
          (2 : ℝ) ^ N - 1 / 2 ≤
        (C.size : ℝ) / (2 : ℝ) ^ (s + 1) :=
    (abs_le.mp h).2
  have hpart :
      #{x : BitString N | C.eval Unbounded.interpretation x 0 = parity N x} +
        #{x : BitString N | C.eval Unbounded.interpretation x 0 ≠ parity N x} = 2 ^ N := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString N)))
      (p := fun x => C.eval Unbounded.interpretation x 0 = parity N x)
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hreal :
      ((2 : ℝ) ^ s * (2 : ℝ) ^ N) ≤
        (2 : ℝ) ^ s *
            (2 * (#{x : BitString N | C.eval Unbounded.interpretation x 0 ≠ parity N x} : ℝ)) +
          (C.size : ℝ) * (2 : ℝ) ^ N := by
    have hmul := mul_le_mul_of_nonneg_left hle
      (show (0 : ℝ) ≤ (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ N by positivity)
    have hpartR :
        (#{x : BitString N | C.eval Unbounded.interpretation x 0 = parity N x} : ℝ) +
          (#{x : BitString N | C.eval Unbounded.interpretation x 0 ≠ parity N x} : ℝ) =
        (2 : ℝ) ^ N := by
      exact_mod_cast hpart
    have h1 : (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ N *
        ((#{x : BitString N | C.eval Unbounded.interpretation x 0 = parity N x} : ℝ) /
          (2 : ℝ) ^ N - 1 / 2) =
        (2 : ℝ) ^ s *
          (2 * (#{x : BitString N | C.eval Unbounded.interpretation x 0 = parity N x} : ℝ) -
            (2 : ℝ) ^ N) := by
      rw [pow_succ]
      field_simp [h2N.ne']
    have h2 : (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ N * ((C.size : ℝ) / (2 : ℝ) ^ (s + 1)) =
        (C.size : ℝ) * (2 : ℝ) ^ N := by
      field_simp [show (2 : ℝ) ^ (s + 1) ≠ 0 by positivity]
    rw [h1, h2] at hmul
    nlinarith
  exact_mod_cast hreal

/-- Asymptotic average-case parity lower bound for bounded-depth circuits: for every `k ≥ 2`, there
exists a sequence `α : ℕ → ℝ` converging to `1 / 2` such that every depth-`k` unbounded fan-in
Boolean circuit on `2 ^ n` input bits of size at most `2 ^ ((2 ^ n) ^ (1 / (4 * (k + 1))))`
disagrees with `parity (2 ^ n)` on strictly more than `α n * 2 ^ (2 ^ n)` inputs. -/
theorem cai_parity_circuit_error_lower_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 (1 / 2 : ℝ)) ∧
      ∀ (n : ℕ) (C : Circuit Unbounded.signature (2 ^ n) 1),
        C.depth ≤ k →
        (C.size : ℝ) ≤ (2 : ℝ) ^ (((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (4 * (k + 1 : ℝ)))) →
        α n * (2 : ℝ) ^ (2 ^ n) <
          (#{x : Cslib.BitString (2 ^ n) |
            C.eval Unbounded.interpretation x 0 ≠ parity (2 ^ n) x} : ℝ) := by
  let s : ℕ → ℕ := fun n => ⌊((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / 17⌋₊
  have hs_tendsto : Tendsto s atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) atTop atTop := by
      have hpos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := by positivity
      have h2pow : Tendsto (fun n : ℕ => ((2 ^ n : ℕ) : ℝ)) atTop atTop := by
        simpa using (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      exact (tendsto_rpow_atTop hpos).comp h2pow
    have h2 : Tendsto (fun n : ℕ => ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / 17) atTop atTop :=
      h1.atTop_div_const (by norm_num)
    exact tendsto_nat_floor_atTop.comp h2
  have hratio : Tendsto (fun n : ℕ =>
      (((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / 17 - 1) /
        ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (4 * (k + 1 : ℝ)))) atTop atTop := by
    have hdiff_pos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) - (1 : ℝ) / (4 * (k + 1 : ℝ)) := by
      have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1 : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
      rw [sub_pos, div_lt_div_iff₀ hk1 hk0]
      linarith
    have hpow_top : Tendsto (fun n : ℕ =>
        ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / (4 * (k + 1 : ℝ)))) atTop atTop := by
      have h2pow : Tendsto (fun n : ℕ => ((2 ^ n : ℕ) : ℝ)) atTop atTop := by
        simpa using (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      exact (tendsto_rpow_atTop hdiff_pos).comp h2pow
    have hdiv_top : Tendsto (fun n : ℕ =>
        ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / (4 * (k + 1 : ℝ))) / 17 - 1)
        atTop atTop :=
      (hpow_top.atTop_div_const (by norm_num)).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono (fun n => ?_) hdiv_top
    have hN1 : (1 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow n 2 (by omega)
    have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by linarith
    have hden_ge1 : (1 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (4 * (k + 1 : ℝ))) :=
      Real.one_le_rpow hN1 (by positivity)
    have hsplit : ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) /
        ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (4 * (k + 1 : ℝ))) =
        ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / (4 * (k + 1 : ℝ))) :=
      (Real.rpow_sub hNpos _ _).symm
    rw [sub_div, div_right_comm, hsplit]
    have hinv_le : (1 : ℝ) / ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (4 * (k + 1 : ℝ))) ≤ 1 :=
      div_le_one_of_le₀ hden_ge1 (by linarith)
    linarith
  have hev_s : ∀ᶠ n in atTop, 2 ≤ s n := hs_tendsto.eventually (eventually_ge_atTop 2)
  have hev_half : ∀ᶠ n in atTop,
      2 * ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (4 * (k + 1 : ℝ))) ≤ (s n : ℝ) := by
    filter_upwards [hratio.eventually (eventually_ge_atTop 2)] with n hn
    have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (4 * (k + 1 : ℝ))) := by positivity
    have h1 := (le_div_iff₀ hNpos).mp hn
    have hfl : ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / 17 - 1 < (s n : ℝ) := by
      have := Nat.lt_floor_add_one (((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / 17)
      linarith
    linarith
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hev_s.and hev_half)
  let α : ℕ → ℝ := fun n =>
    if n < n₀ then -1 else 1 / 2 - (2 : ℝ) ^ (-(s n : ℝ) / 2)
  refine ⟨α, ?_, ?_⟩
  · have hpow_zero : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(s n : ℝ) / 2)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun n : ℕ => -(s n : ℝ) / 2) atTop atBot := by
        have hcast : Tendsto (fun n : ℕ => (s n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hs_tendsto
        exact (tendsto_neg_atTop_atBot.comp hcast).atBot_div_const (by norm_num)
      have hexp : Tendsto (fun y : ℝ => (2 : ℝ) ^ y) atBot (𝓝 0) := by
        have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        have hmul : Tendsto (fun y : ℝ => Real.log 2 * y) atBot atBot :=
          Tendsto.const_mul_atBot hlog tendsto_id
        refine (Real.tendsto_exp_atBot.comp hmul).congr fun y => ?_
        simp only [Function.comp_apply, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact hexp.comp hneg
    have hsub : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - (2 : ℝ) ^ (-(s n : ℝ) / 2))
        atTop (𝓝 (1 / 2)) := by
      simpa using tendsto_const_nhds.sub hpow_zero
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp [α, show ¬ n < n₀ by omega]
  · intro n C hdepth hsize
    by_cases hlt : n < n₀
    · simp only [α, hlt, ↓reduceIte]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
      have hnn : (0 : ℝ) ≤ (#{x : Cslib.BitString (2 ^ n) |
          C.eval Unbounded.interpretation x 0 ≠ parity (2 ^ n) x} : ℝ) := Nat.cast_nonneg _
      linarith
    · simp only [α, hlt, ↓reduceIte]
      obtain ⟨hs2, hhalf⟩ := hn₀ n (by omega)
      have hpow_le : (17 * s n) ^ k ≤ 2 ^ n := by
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        have hfl : (s n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / 17 :=
          Nat.floor_le (by positivity)
        have h17 : ((17 * s n : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
        have hpow_r : (((17 * s n : ℕ) : ℝ) ^ k) ≤ ((2 ^ n : ℕ) : ℝ) := by
          calc
            (((17 * s n : ℕ) : ℝ) ^ k)
                ≤ (((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) h17 k
            _ = ((2 ^ n : ℕ) : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
                    one_div_mul_cancel hk0, Real.rpow_one]
        exact_mod_cast hpow_r
      have hcond : s n * (16 * s n + 1) ^ (k - 1) ≤ 2 ^ n / 17 := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have hstep1 : 17 * s n * (16 * s n + 1) ^ (k - 1) ≤ (17 * s n) ^ k := by
          obtain ⟨e, he⟩ : ∃ e, k = e + 1 := ⟨k - 1, by omega⟩
          rw [he, Nat.add_sub_cancel, pow_succ']
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e)
        have hcomm : s n * (16 * s n + 1) ^ (k - 1) * 17 =
            17 * s n * (16 * s n + 1) ^ (k - 1) := by
          ring
        omega
      have hdepthWith : C.depthWith Unbounded.andOrCost ≤ k :=
        (C.depthWith_le_depth Unbounded.andOrCost_le_one).trans hdepth
      have hbias := two_pow_mul_parity_bias_le_size C (by omega) hdepthWith hs2 hcond
      have hbiasR : (2 : ℝ) ^ s n * (2 : ℝ) ^ (2 ^ n) ≤
          (2 : ℝ) ^ s n * (2 * (#{x : Cslib.BitString (2 ^ n) |
            C.eval Unbounded.interpretation x 0 ≠ parity (2 ^ n) x} : ℝ)) +
          (C.size : ℝ) * (2 : ℝ) ^ (2 ^ n) := by
        exact_mod_cast hbias
      have hsize_s : (C.size : ℝ) ≤ (2 : ℝ) ^ ((s n : ℝ) / 2) :=
        hsize.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s n := by positivity
      have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
      have hpow_half : (2 : ℝ) ^ ((s n : ℝ) / 2) / (2 : ℝ) ^ s n =
          (2 : ℝ) ^ (-(s n : ℝ) / 2) := by
        rw [← Real.rpow_natCast (2 : ℝ) (s n), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hsize_div : (C.size : ℝ) / (2 * (2 : ℝ) ^ s n) < (2 : ℝ) ^ (-(s n : ℝ) / 2) := by
        have hpos_r : (0 : ℝ) < (2 : ℝ) ^ (-(s n : ℝ) / 2) := by positivity
        calc
          (C.size : ℝ) / (2 * (2 : ℝ) ^ s n)
              ≤ (2 : ℝ) ^ ((s n : ℝ) / 2) / (2 * (2 : ℝ) ^ s n) :=
                div_le_div_of_nonneg_right hsize_s (by positivity)
          _ = ((2 : ℝ) ^ ((s n : ℝ) / 2) / (2 : ℝ) ^ s n) / 2 := by ring
          _ = (2 : ℝ) ^ (-(s n : ℝ) / 2) / 2 := by rw [hpow_half]
          _ < (2 : ℝ) ^ (-(s n : ℝ) / 2) := half_lt_self hpos_r
      have hdiv := div_le_div_of_nonneg_right hbiasR (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ s n)
      have hlhs : (2 : ℝ) ^ s n * (2 : ℝ) ^ (2 ^ n) / (2 * (2 : ℝ) ^ s n) =
          (1 / 2 : ℝ) * (2 : ℝ) ^ (2 ^ n) := by
        field_simp
      have hrhs :
          ((2 : ℝ) ^ s n * (2 * (#{x : Cslib.BitString (2 ^ n) |
            C.eval Unbounded.interpretation x 0 ≠ parity (2 ^ n) x} : ℝ)) +
            (C.size : ℝ) * (2 : ℝ) ^ (2 ^ n)) / (2 * (2 : ℝ) ^ s n) =
          (#{x : Cslib.BitString (2 ^ n) |
            C.eval Unbounded.interpretation x 0 ≠ parity (2 ^ n) x} : ℝ) +
          ((C.size : ℝ) / (2 * (2 : ℝ) ^ s n)) * (2 : ℝ) ^ (2 ^ n) := by
        field_simp
      rw [hlhs, hrhs] at hdiv
      have hstrict :
          ((C.size : ℝ) / (2 * (2 : ℝ) ^ s n)) * (2 : ℝ) ^ (2 ^ n) <
            (2 : ℝ) ^ (-(s n : ℝ) / 2) * (2 : ℝ) ^ (2 ^ n) :=
        mul_lt_mul_of_pos_right hsize_div h2N_pos
      linarith

end Cslib

end
