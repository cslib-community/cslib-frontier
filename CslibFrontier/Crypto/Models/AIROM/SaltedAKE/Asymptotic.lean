/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Security
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic `AI-ROM` Session-Key Security for Salted NAXOS-Style AKE

This module lifts the concrete `(S, T)`-`AI-ROM` and pure-ROM session-key bounds of
`CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Security` to `Negligible` statements via
`Cslib.Crypto.negligible_iff_eventually_le_inv_pow`, over the polynomial-factor bit-fixing budget
family `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)` with `slack := n + 1`.

The exact positive sufficient hypotheses are: `T` polynomially bounded;
`S n / (|Salt n| * q n ^ 4)` negligible (only needed when `S n ≥ 1`); `A n` eventually `T n`-query
bounded; and, for every `d`, eventually every `P_d(n)`-bit-fixing oracle and advice string give the
salted `CDH` experiment on `akeToCDH` success at most `ε d n` with `ε d` negligible. For zero
advice the salt-size hypothesis is dropped entirely.

## Main results

* `Cslib.Crypto.AIROM.SaltedAKE.negligible_airom_saltedAKE`: asymptotic `AI-ROM` security.
* `Cslib.Crypto.AIROM.SaltedAKE.negligible_rom_saltedAKE`: asymptotic pure-ROM (`S = 0`) security.
-/

namespace Cslib.Crypto.AIROM.SaltedAKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

private theorem ake_budget_terms_le {S T n k : ℕ} (N : ℝ) (hN : 0 ≤ N) (hS : 1 ≤ S)
    (hn3 : 3 ≤ n) :
    (((n + 1) ^ (k + 1) * (S + n + 1) * (T + 1) : ℕ) : ℝ) / N ≤
        (((n + 1) ^ (k + 1) * (n + 2) * (T + 1) : ℕ) : ℝ) * ((S : ℝ) / N) ∧
      2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + 1 : ℕ) : ℝ) /
          (((n + 1) ^ (k + 1) * (S + n + 1) * (T + 1) : ℕ) : ℝ) ≤
        (1 / 2) * (1 / (n : ℝ) ^ k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < n)) k
  refine ⟨?_, ?_⟩
  · rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hN
    push_cast
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have h1 : (S : ℝ) + (n : ℝ) + 1 ≤ ((n : ℝ) + 2) * (S : ℝ) := by nlinarith
    nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (k + 1) * ((T : ℝ) + 1) by positivity]
  · have hden_ge : 4 * (n : ℝ) ^ k ≤ (n + 1 : ℝ) ^ (k + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast (by omega : 4 ≤ n + 1))
        (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k) (by positivity) (by positivity)
    have hcancel : 2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + 1 : ℕ) : ℝ) /
        (((n + 1) ^ (k + 1) * (S + n + 1) * (T + 1) : ℕ) : ℝ) =
        2 * Real.log 2 / ((n + 1 : ℝ) ^ (k + 1)) := by
      push_cast
      field_simp [show ((S : ℝ) + ((n : ℝ) + 1)) ≠ 0 by positivity,
        show ((T : ℝ) + 1) ≠ 0 by positivity]
      ring
    exact hcancel.le.trans <|
      (div_le_div_of_nonneg_right (show 2 * Real.log 2 ≤ 2 by
        linarith [Real.log_le_sub_one_of_pos two_pos]) (by positivity)).trans <|
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge).trans_eq (by ring)

private theorem negligible_of_airom_ake_poly {S T : ℕ → ℕ} {N : ℕ → ℝ≥0}
    {ε : ℕ → ℕ → ℝ≥0} {adv : ℕ → ℝ≥0} (hT : PolynomiallyBounded T)
    (hSN : Negligible fun n => (S n : ℝ≥0) / N n) (hε : ∀ d, Negligible (ε d))
    (hzero : ∀ d, ∀ᶠ n in Filter.atTop, S n = 0 → (adv n : ℝ) ≤ (T n : ℝ) * (ε d n : ℝ))
    (hpos : ∀ d, ∀ᶠ n in Filter.atTop, 1 ≤ S n →
      (adv n : ℝ) ≤ (((n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1) : ℕ) : ℝ) / (N n : ℝ) +
        (T n : ℝ) * (ε d n : ℝ) + 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
          ((T n + 1 : ℕ) : ℝ) / (((n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1) : ℕ) : ℝ) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible adv := by
  refine negligible_iff_eventually_le_inv_pow.mpr fun k => ?_
  let poly : ℕ → ℕ := fun n => (n + 1) ^ (k + 1) * (n + 2) * (T n + 1)
  have hpoly : PolynomiallyBounded poly := by fun_prop
  let rem : ℕ → ℝ≥0 := fun n =>
    (poly n : ℝ≥0) * ((S n : ℝ≥0) / N n) + (T n : ℝ≥0) * ε k n + ((2 : ℝ≥0) ^ (n + 1))⁻¹
  have hrem2 : Negligible fun n => 2 * rem n := by
    simpa only [Nat.cast_ofNat, Pi.add_apply] using
      (((hSN.polynomiallyBounded_mul hpoly).add ((hε k).polynomiallyBounded_mul hT)).add
        (by negligible)).polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  filter_upwards [hzero k, hpos k, negligible_iff_eventually_le_inv_pow.mp hrem2 k,
    Filter.eventually_ge_atTop 3] with n hz hp hrem hn3
  have hrem_r : 2 * (rem n : ℝ) ≤ 1 / (n : ℝ) ^ k := by exact_mod_cast hrem
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < n)) k
  apply NNReal.coe_le_coe.mp
  push_cast
  simp only [rem, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat] at hrem_r
  have hpos1 : (0 : ℝ) ≤ (poly n : ℝ) * ((S n : ℝ) / (N n : ℝ)) := by positivity
  have hpos3 : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
  by_cases hS : S n = 0
  · have hTε : (0 : ℝ) ≤ (T n : ℝ) * (ε k n : ℝ) := by positivity
    linarith [hz hS]
  · obtain ⟨ht1, ht3⟩ := ake_budget_terms_le (T := T n) (k := k) (N n : ℝ) (by positivity)
      (Nat.one_le_iff_ne_zero.mpr hS) hn3
    have hbd := hp (Nat.one_le_iff_ne_zero.mpr hS)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hbd
    linarith

section Asymptotic

variable {Salt Pid G : ℕ → Type} {q kLen S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (Pid n)] [∀ n, DecidableEq (Pid n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, NeZero (q n)] [∀ n, Module (ZMod (q n)) (G n)]

/-- **Asymptotic `AI-ROM` Salted AKE Session-Key Security.** For polynomially bounded `T`, advice
`S` with `S n / (|Salt n| * q n ^ 4)` negligible, eventually `T n`-query bounded adversaries, and a
`CDH` hypothesis bounding the salted `CDH` experiment on `akeToCDH` by `ε d n` (negligible for each
`d`) against every `P_d(n)`-bit-fixing oracle with
`P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)`, the session-key advantage is negligible
for every reveal pattern `rev`. -/
public theorem negligible_airom_saltedAKE
    (g : ∀ n, G n) (hg : ∀ n, Function.Injective (fun k : ZMod (q n) => k • g n))
    (rev : AKEReveal) (idA idB : ∀ n, Pid n) (hT : PolynomiallyBounded T)
    (hSN : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ 4))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedAKEAdversary (Salt n) (Pid n) (G n) (q n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hCDH : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedAKEDomain (Salt n) (Pid n) (G n)) (BitString (kLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability (evalAgainstOracle O.toPMF (saltedAKEExtractCDHExperiment (q n) (g n)
          rev (idA n) (idB n) (T n) ((A n).online σ))) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedAKERealGame (q n) (g n) rev (idA n) (idB n) (A n))
        (saltedAKERandGame (q n) (g n) rev (idA n) (idB n) (A n)) := by
  refine negligible_of_airom_ake_poly hT hSN hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hA, hCDH d] with n hAn hCn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SaltedAKEAdversary (Salt n) (Pid n) (G n) (q n) (kLen n) s)
        (hAn' : An.IsQueryBounded (T n))
        (hH : ∀ (O : BitFixingOracle (SaltedAKEDomain (Salt n) (Pid n) (G n))
            (BitString (kLen n)) ((n + 1) ^ (d + 1) * (s + n + 1) * (T n + 1)))
          (σ : BitString s),
          Game.succProbability (evalAgainstOracle O.toPMF (saltedAKEExtractCDHExperiment (q n)
            (g n) rev (idA n) (idB n) (T n) (An.online σ))) ≤ ε d n) :
        (Game.advantage (saltedAKERealGame (q n) (g n) rev (idA n) (idB n) An)
          (saltedAKERandGame (q n) (g n) rev (idA n) (idB n) An) : ℝ) ≤
          (T n : ℝ) * (ε d n : ℝ) := by
      subst hs
      refine rom_saltedAKE_le (g n) (hg n) rev (idA n) (idB n) An hAn' ?_
      have hh := NNReal.coe_le_coe.mpr (hH ⟨∅, Nat.zero_le _, fun _ _ => false⟩ fun _ => false)
      simpa only [BitFixingOracle.toPMF_empty_eq_uniformOracle] using hh
    exact hstep hS0 (A n) hAn hCn
  · filter_upwards [hA, hCDH d] with n hAn hCn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast] using
      airom_saltedAKE_le (g n) (hg n) rev (idA n) (idB n) (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hCn O σ)

/-- **Asymptotic Pure-ROM (`S = 0`) Salted AKE Session-Key Security.** For polynomially bounded `T`
and zero-advice adversaries that are eventually `T n`-query bounded, if the salted `CDH` experiment
on `akeToCDH` against a uniform random oracle eventually has success at most a negligible `ε n`,
the session-key advantage is negligible; no salt-size hypothesis is required. -/
public theorem negligible_rom_saltedAKE
    (g : ∀ n, G n) (hg : ∀ n, Function.Injective (fun k : ZMod (q n) => k • g n))
    (rev : AKEReveal) (idA idB : ∀ n, Pid n) (hT : PolynomiallyBounded T)
    {ε : ℕ → ℝ≥0} (hε : Negligible ε)
    (A : ∀ n, SaltedAKEAdversary (Salt n) (Pid n) (G n) (q n) (kLen n) 0)
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hCDH : ∀ᶠ n in Filter.atTop,
      Game.succProbability (evalAgainstOracle
        (uniformOracle (SaltedAKEDomain (Salt n) (Pid n) (G n)) (BitString (kLen n)))
        (saltedAKEExtractCDHExperiment (q n) (g n) rev (idA n) (idB n) (T n)
          ((A n).online fun _ => false))) ≤ ε n) :
    Negligible fun n =>
      Game.advantage (saltedAKERealGame (q n) (g n) rev (idA n) (idB n) (A n))
        (saltedAKERandGame (q n) (g n) rev (idA n) (idB n) (A n)) := by
  refine negligible_of_eventually_le (hε.polynomiallyBounded_mul hT) ?_
  filter_upwards [hA, hCDH] with n hAn hCn
  refine NNReal.coe_le_coe.mp ?_
  simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
    rom_saltedAKE_le (g n) (hg n) rev (idA n) (idB n) (A n) hAn (NNReal.coe_le_coe.mpr hCn)

end Asymptotic

end Cslib.Crypto.AIROM.SaltedAKE
