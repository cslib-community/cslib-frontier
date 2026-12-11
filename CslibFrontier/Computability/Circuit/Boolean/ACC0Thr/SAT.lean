/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.SharpSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RectMatMul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Foundations.Data.Nat.LogRpow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconditional `ACC⁰[m] ∘ THR`-SAT via Exact `#(ACC⁰[m] ∘ THR)-SAT`

This module derives Williams's unconditional native `MultiTapeTM` (`ComputableInO`)
`2 ^ (n - c₀ * n ^ δ)` `ACC⁰[m] ∘ THR`-SAT decider ([Williams2014Thr]) directly from the exact
`#(ACC⁰[m] ∘ THR)-SAT` counter in `CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.SharpSAT`
by testing `decide (countSAT c ≠ 0)`:

* `splitAccThrSAT` / `splitSAT_eq_true_iff`: split-branch satisfiability decision via
  `splitAccThrSatCount ≠ 0`.
* `exists_accThrSAT_decider`: unconditional native `MultiTapeTM` `O(2 ^ (n - c₀ * n ^ δ))` exact
  `ACC0Thr.AccThrCircuit`-SAT decider for every fixed top depth `d_tot` and modulus `m > 0`.

## Main definitions

* `Cslib.Circuits.Boolean.splitAccThrSAT`: split-branch satisfiability decider derived from
  `splitAccThrSatCount ≠ 0`.

## Main results

* `Cslib.Circuits.Boolean.splitSAT_eq_true_iff`: exact functional correctness of `splitAccThrSAT`.
* `Cslib.Circuits.Boolean.exists_accThrSAT_decider`: unconditional native `MultiTapeTM`
  `O(2 ^ (n - c₀ * n ^ δ))` exact `ACC0Thr.AccThrCircuit`-SAT decider ([Williams2014Thr]).

## References

* [R. R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*]
  [Williams2014Thr]
* [R. Beigel, J. Tarui, *On ACC*][BeigelTarui1994]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Filter

/-- **Split-branch `ACC⁰[m] ∘ THR`-SAT algorithm**: decides satisfiability by checking whether the
exact split-branch satisfying-assignment count `splitAccThrSatCount mul d m p_root c` is nonzero. -/
def splitAccThrSAT (mul : RectMatMulInput → List ℤ) (d m p_root : ℕ)
    (c : Σ n, ACC0Thr.AccThrCircuit n 1) : Bool :=
  decide (splitAccThrSatCount mul d m p_root c ≠ 0)

/-- **Exact functional correctness of `splitAccThrSAT`**: for any exact rectangular integer matrix
multiplier `mul` (`∀ I, mul I = rectMatMul I`), modulus `m > 0`, root parameter `p_root`, and any
`ACC0Thr.AccThrCircuit` `c` with `c.2.top.depth ≤ d`, `splitAccThrSAT mul d m p_root c = true` iff
`c` is satisfiable. -/
theorem splitSAT_eq_true_iff {mul : RectMatMulInput → List ℤ}
    (hmul : ∀ I, mul I = rectMatMul I) (d : ℕ) {m : ℕ} (hm : 0 < m) (p_root : ℕ)
    (c : Σ n, ACC0Thr.AccThrCircuit n 1) (hd : c.2.top.depth ≤ d) :
    splitAccThrSAT mul d m p_root c = true ↔ ∃ z : BitString c.1, c.2.eval m z 0 = true := by
  rw [splitAccThrSAT, decide_eq_true_eq, splitAccThrSatCount_eq hmul d hm p_root c hd,
    ACC0Thr.AccThrCircuit.satCount_ne_zero_iff]

/-- **Main theorem (Unconditional `ACC⁰[m] ∘ THR`-SAT, [Williams2014Thr])**:
for every fixed top depth bound `d_tot` and modulus `m > 0`, there exist `0 < ε < δ < 1`,
`c₀ > 0`, and a native `MultiTapeTM` exact `ACC0Thr.AccThrCircuit`-SAT decider running in time and
space `O(2 ^ (n - c₀ * n ^ δ))` on all inputs of top depth `≤ d_tot` and encoding length
`≤ 2 ^ (n ^ ε)`. Derived directly from `exists_acc0Thr_sharpSatCounter` via
`decide (countSAT c ≠ 0)`. -/
theorem exists_accThrSAT_decider :
    ∀ (d_tot m : ℕ), 0 < m →
      ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∃ (decideSAT : (Σ n, ACC0Thr.AccThrCircuit n 1) → Bool)
          (T : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ),
          ComputableInO decideSAT (ACC0Thr.AccThrCircuit.encAccThr 1) encBool T T ∧
          (∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (decideSAT c = true ↔ ∃ z : BitString c.1, c.2.eval m z 0 = true)) ∧
          ∃ M : ℕ, ∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M := by
  intro d_tot m hm
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ1, hc₀, countSAT, T_s, hcntO, hcorr, M_s, htime⟩ :=
    exists_acc0Thr_sharpSatCounter d_tot m hm
  have hne0P : ComputableInPolyTime (fun k : ℕ => decide (k ≠ 0)) encNat encBool := by
    open ComputableInPolyTime in
    exact (bool_not.comp (decide_eq' id' (const 0))).of_enc_eq fun k =>
      congrArg encBool (by
        simp only [Function.comp_apply]; cases Decidable.em (k = 0) <;> simp_all)
  obtain ⟨d_nz, _, hnzDeg⟩ := hne0P.exists_degree
  let decideSAT (c : Σ n, ACC0Thr.AccThrCircuit n 1) : Bool := decide (countSAT c ≠ 0)
  have hcomp_raw := hnzDeg.inO.comp hcntO
  let T (c : Σ n, ACC0Thr.AccThrCircuit n 1) : ℕ :=
    T_s c + ((encNat (countSAT c)).length + 1) ^ d_nz
  have hcomp : ComputableInO decideSAT (ACC0Thr.AccThrCircuit.encAccThr 1) encBool T T := hcomp_raw
  have hev_n : ∃ M_n : ℝ, 0 < M_n ∧ ∀ n : ℕ,
      ((n : ℝ) + 2) ^ d_nz ≤ M_n * (2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ) + M_n := by
    have hsub1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - δ)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.2 hδ1)).comp tendsto_natCast_atTop_atTop
    have hevA := hsub1.eventually_ge_atTop (2 * (c₀ + 2))
    have hevB := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 1 1
      (K := (2 * (d_nz : ℝ) + 2)) (by positivity) (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hevA.and (hevB.and (eventually_ge_atTop 2)))
    refine ⟨((N₁ : ℝ) + 2) ^ d_nz + 1, by positivity, fun n => ?_⟩
    by_cases hlt : n < N₁
    · have h1 : ((n : ℝ) + 2) ^ d_nz ≤ ((N₁ : ℝ) + 2) ^ d_nz :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hlt.le 2) d_nz
      have hnn : (0 : ℝ) ≤ (((N₁ : ℝ) + 2) ^ d_nz + 1) *
          (2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ) := by positivity
      linarith
    · obtain ⟨hA, hB, hn2⟩ := hN₁ n (Nat.le_of_not_lt hlt)
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h2n_ge : (c₀ + 2) * (n : ℝ) ^ δ ≤ (n : ℝ) / 2 := by
        have hm := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hnpos.le δ)
        rw [← Real.rpow_add hnpos, sub_add_cancel, Real.rpow_one, mul_assoc] at hm; linarith
      rw [pow_one, Real.rpow_one] at hB; push_cast at hB
      have hnat : (n + 2) ^ d_nz ≤ 2 ^ (d_nz * (Nat.log 2 (n + 2) + 1)) := by
        have hlt2 : n + 2 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
          (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le
        calc (n + 2) ^ d_nz ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d_nz := Nat.pow_le_pow_left hlt2 _
          _ = 2 ^ (d_nz * (Nat.log 2 (n + 2) + 1)) := by rw [← pow_mul, mul_comm]
      have h1 : ((n : ℝ) + 2) ^ d_nz ≤ (2 : ℝ) ^ ((d_nz : ℝ) * ((Nat.log 2 (n + 2) : ℝ) + 1)) := by
        have hc : ((n : ℝ) + 2) ^ d_nz ≤
            (2 : ℝ) ^ (((d_nz * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast]; exact_mod_cast hnat
        push_cast at hc; exact hc
      have hexp : (d_nz : ℝ) * ((Nat.log 2 (n + 2) : ℝ) + 1) ≤
          (n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ := by
        have hln : (0 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) + 1 := by positivity
        have hnd : (0 : ℝ) ≤ (n : ℝ) ^ δ := by positivity
        have hdnn : (0 : ℝ) ≤ (d_nz : ℝ) := Nat.cast_nonneg _
        nlinarith only [h2n_ge, hB, hln, hnd, hdnn, hc₀]
      have h2 := h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
      have hM1 : (1 : ℝ) ≤ ((N₁ : ℝ) + 2) ^ d_nz + 1 := by
        linarith [show (0 : ℝ) ≤ ((N₁ : ℝ) + 2) ^ d_nz by positivity]
      have hle := h2.trans (le_mul_of_one_le_left (by positivity) hM1)
      linarith [show (0 : ℝ) ≤ ((N₁ : ℝ) + 2) ^ d_nz + 1 by positivity]
  obtain ⟨M_n, hMn_pos, hMn⟩ := hev_n
  let M_out : ℕ := M_s + Nat.ceil M_n + 2
  refine ⟨ε, δ, c₀ / 2, hε, hεδ, hδ1, by positivity, decideSAT, T, hcomp,
    fun c hd hlen => ?_, M_out, fun c hd hlen => ?_⟩
  · dsimp only [decideSAT]
    rw [hcorr c hd hlen, decide_eq_true_eq, ACC0Thr.AccThrCircuit.satCount_ne_zero_iff]
  · have h2_mono : (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) ≤
        (2 : ℝ) ^ ((c.1 : ℝ) - (c₀ / 2) * (c.1 : ℝ) ^ δ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) c.1) δ])
    have ht1 : (T_s c : ℝ) ≤ (M_s : ℝ) * (2 : ℝ) ^ ((c.1 : ℝ) - (c₀ / 2) * (c.1 : ℝ) ^ δ) +
        (M_s : ℝ) := (htime c hd hlen).trans
      (add_le_add (mul_le_mul_of_nonneg_left h2_mono (Nat.cast_nonneg _)) le_rfl)
    have hsz : (encNat (countSAT c)).length + 1 ≤ c.1 + 2 := by
      rw [hcorr c hd hlen, length_encNat_eq_size]
      have : (c.2.satCount m).size ≤ c.1 + 1 :=
        Nat.size_le.2 ((c.2.satCount_le_two_pow m).trans_lt
          (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
      omega
    have ht2 : (((encNat (countSAT c)).length + 1 : ℕ) : ℝ) ^ d_nz ≤
        M_n * (2 : ℝ) ^ ((c.1 : ℝ) - (c₀ / 2) * (c.1 : ℝ) ^ δ) + M_n :=
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hsz) d_nz).trans (hMn c.1)
    have hM_ge : (M_s : ℝ) + M_n ≤ (M_out : ℝ) := by
      have hc : M_n ≤ (Nat.ceil M_n : ℝ) := Nat.le_ceil M_n
      dsimp only [M_out]; push_cast; linarith
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) - (c₀ / 2) * (c.1 : ℝ) ^ δ) := by positivity
    dsimp only [T]; push_cast at ht2 ⊢; nlinarith only [ht1, ht2, hM_ge, h2pos]

end Cslib.Circuits.Boolean
