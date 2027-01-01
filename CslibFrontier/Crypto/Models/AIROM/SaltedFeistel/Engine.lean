/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Coupling
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `AI-ROM` PRP bounds for salted 3-round Luby-Rackoff Feistel

This module lifts `bfrom_saltedFeistel_le` from `SaltedFeistel.Coupling` through the bit-fixing
presampling engine `Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le`, balances the presampling
budget `P = Nat.ceil (Real.sqrt ((S + slack) * ((q + 1) * T + 3 * q) * |Salt| * |K|))`, and
derives the asymptotic `Negligible` corollary.

## Main results

* `Cslib.Crypto.AIROM.SaltedFeistel.airom_saltedFeistel_advantage_eq_zero`: zero advantage at
  `q = 0` in `AI-ROM`.
* `Cslib.Crypto.AIROM.SaltedFeistel.airom_saltedFeistel_le`: general `(S, T)`-`AI-ROM` PRP
  advantage bound for `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedFeistel.airom_saltedFeistel_le_balanced`: balanced square-root
  `(S, T)`-`AI-ROM` bound valid for all `S, q, T` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedFeistel.negligible_airom_saltedFeistel`: asymptotic `Negligible`
  corollary under `Filter.Eventually` hypotheses and
  `Negligible (fun n => (S n : NNReal) / (|Salt n| * |K n|))`.
-/

namespace Cslib.Crypto.AIROM.SaltedFeistel

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-- With zero block queries, every `AI-ROM` adversary has zero distinguishing advantage between the
real and ideal salted 3-round Luby-Rackoff Feistel games. -/
public theorem airom_saltedFeistel_advantage_eq_zero {Salt K State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {m S : ℕ}
    (A : AIROMAdversary (FeistelDomain Salt K m) (BitString m) S
      (Salt × Option (State × Block m)) ((Block m × State) ⊕ Bool)) :
    Game.advantage (saltedFeistelRealGame 0 A) (saltedFeistelIdealGame 0 A) = 0 := by
  have heq : saltedFeistelRealGame 0 A = saltedFeistelIdealGame 0 A := by
    unfold saltedFeistelRealGame saltedFeistelIdealGame airomGame
    congr 1
    funext H
    simpa only [evalAgainstOracle, PMF.pure_bind] using
      evalAgainstOracle_saltedFeistelRealExp_zero (PMF.pure H) (A.online (A.preprocess H))
  rw [heq, Game.advantage_self]

/-- **AI-ROM Salted 3-Round Feistel PRP Bound (general presampling form).** For every `P >= 1`
and `slack > 0`, every `(S, T)`-`AI-ROM` adversary making at most `q` block queries distinguishes
`saltedFeistel3` from a uniform permutation on `Block m` with advantage at most
`P / (|Salt| * |K|) + ((q + 1) * T) / |K| + 2 * q.choose 2 / 2^m + q.choose 2 / (2^m)^2 +
  2 * log 2 * (S + slack) * ((q + 1) * T + 3 * q) / P + 2 ^ (-slack)`. -/
public theorem airom_saltedFeistel_le {Salt K State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {m S q T P : ℕ}
    (A : AIROMAdversary (FeistelDomain Salt K m) (BitString m) S
      (Salt × Option (State × Block m)) ((Block m × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedFeistelRealGame q A) (saltedFeistelIdealGame q A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
          (2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ +
            (q.choose 2 : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2)) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 3 * q : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedFeistelRealExp q) (saltedFeistelIdealExp q)
    (fun _ hB => isQueryBounded_saltedFeistelRealExp hB)
    (fun _ hB => (isQueryBounded_saltedFeistelIdealExp hB).mono (by omega))
    A hA hP hslack fun O σ => bfrom_saltedFeistel_le O (A.online σ) (hA.online_bounded σ)

private theorem balance_sqrt_bound {N M : ℝ} (hN : 0 < N) (hM : 0 < M) :
    let P : ℕ := Nat.ceil (Real.sqrt (N * M))
    1 ≤ P ∧ (P : ℝ) / M + 2 * Real.log 2 * N / (P : ℝ) ≤ 3 * Real.sqrt (N / M) + 1 / M := by
  set P : ℕ := Nat.ceil (Real.sqrt (N * M))
  have hP_pos : 1 ≤ P := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (mul_pos hN hM))
  have hsqrt_le : Real.sqrt (N * M) ≤ (P : ℝ) := Nat.le_ceil _
  have hP_lt : (P : ℝ) < Real.sqrt (N * M) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have h1 : Real.sqrt (N * M) / M = Real.sqrt (N / M) := by
    calc Real.sqrt (N * M) / M
        = Real.sqrt (N * M) / Real.sqrt (M ^ 2) := by rw [Real.sqrt_sq hM.le]
      _ = Real.sqrt (N * M / M ^ 2) := (Real.sqrt_div (mul_nonneg hN.le hM.le) _).symm
      _ = Real.sqrt (N / M) := by
          congr 1
          field_simp [hM.ne']
  have h2 : N / Real.sqrt (N * M) = Real.sqrt (N / M) := by
    calc N / Real.sqrt (N * M)
        = Real.sqrt (N ^ 2) / Real.sqrt (N * M) := by rw [Real.sqrt_sq hN.le]
      _ = Real.sqrt (N ^ 2 / (N * M)) := (Real.sqrt_div (sq_nonneg N) _).symm
      _ = Real.sqrt (N / M) := by
          congr 1
          field_simp [hN.ne', hM.ne']
  have hterm1 : (P : ℝ) / M ≤ Real.sqrt (N / M) + 1 / M := by
    calc (P : ℝ) / M ≤ (Real.sqrt (N * M) + 1) / M := by gcongr
      _ = Real.sqrt (N * M) / M + 1 / M := add_div _ _ _
      _ = Real.sqrt (N / M) + 1 / M := by rw [h1]
  have hterm2 : 2 * Real.log 2 * N / (P : ℝ) ≤ 2 * Real.sqrt (N / M) := by
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
    have hsr_pos : 0 < Real.sqrt (N * M) := Real.sqrt_pos.mpr (mul_pos hN hM)
    calc 2 * Real.log 2 * N / (P : ℝ)
        ≤ 2 * 1 * N / Real.sqrt (N * M) := div_le_div₀ (by positivity) (by nlinarith) hsr_pos
          hsqrt_le
      _ = 2 * Real.sqrt (N / M) := by rw [mul_one, mul_div_assoc, h2]
  exact ⟨hP_pos, by linarith⟩

/-- **AI-ROM Salted 3-Round Feistel PRP Bound (balanced square-root form).** Choosing
`P = Nat.ceil (Real.sqrt ((S + slack) * ((q + 1) * T + 3 * q) * |Salt| * |K|))` yields an
unconditional bound valid for all `S, q, T : Nat` (including `T = 0` and `q = 0`) and
`slack > 0`. -/
public theorem airom_saltedFeistel_le_balanced {Salt K State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {m S q T : ℕ}
    (A : AIROMAdversary (FeistelDomain Salt K m) (BitString m) S
      (Salt × Option (State × Block m)) ((Block m × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedFeistelRealGame q A) (saltedFeistelIdealGame q A) : ℝ) ≤
      3 * Real.sqrt
          (((S : ℝ) + slack) * (((q + 1) * T + 3 * q : ℕ) : ℝ) /
            ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        1 / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ +
          (q.choose 2 : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hTexp : (q + 1) * T + 3 * q = 0
  · have hq0 : q = 0 := by omega
    subst hq0
    rw [airom_saltedFeistel_advantage_eq_zero A, NNReal.coe_zero]
    positivity
  · set N : ℝ := ((S : ℝ) + slack) * (((q + 1) * T + 3 * q : ℕ) : ℝ)
    set M : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    have hN : 0 < N := mul_pos (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero hTexp)
    have hM : 0 < M := by positivity
    obtain ⟨hP, hbal⟩ := balance_sqrt_bound hN hM
    have hbase := airom_saltedFeistel_le (q := q) A hA hP hslack
    have harg : 2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 3 * q : ℕ) : ℝ) /
        (Nat.ceil (Real.sqrt (N * M)) : ℝ) =
        2 * Real.log 2 * N / (Nat.ceil (Real.sqrt (N * M)) : ℝ) := by
      dsimp only [N]
      ring
    rw [harg] at hbase
    linarith

private theorem saltedFeistel_asymp_step {n m S q T cSalt cK : ℕ}
    (hcSalt : 1 ≤ cSalt) (hcK : 2 ^ n ≤ cK) (hmn : n ≤ m)
    {adv : ℝ}
    (hb : adv ≤ 3 * Real.sqrt
          (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + 3 * q : ℕ) : ℝ) /
            ((cSalt : ℝ) * (cK : ℝ))) +
        1 / ((cSalt : ℝ) * (cK : ℝ)) + (((q + 1) * T : ℕ) : ℝ) / (cK : ℝ) +
        (2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ + (q.choose 2 : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt ((((q + 1) * T + 3 * q : ℕ) : ℝ) *
            ((S : ℝ) / ((cSalt : ℝ) * (cK : ℝ))) +
          (((n + 1) * ((q + 1) * T + 3 * q) : ℕ) : ℝ) / (2 : ℝ) ^ n) +
        ((1 + (q + 1) * T + 3 * q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hS1 : (1 : ℝ) ≤ (cSalt : ℝ) := by exact_mod_cast hcSalt
  have hK2 : (2 : ℝ) ^ n ≤ (cK : ℝ) := by exact_mod_cast hcK
  have hSK2 : (2 : ℝ) ^ n ≤ (cSalt : ℝ) * (cK : ℝ) := by nlinarith
  have h2m : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.pow_le_pow_right (by omega) hmn
  have h2m_inv : ((2 : ℝ) ^ m)⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ := by gcongr
  have h2m_sq : (((2 : ℝ) ^ m)⁻¹) ^ 2 ≤ ((2 : ℝ) ^ n)⁻¹ :=
    (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
      (by decide)).trans h2m_inv
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
  have hsq : Real.sqrt
        (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + 3 * q : ℕ) : ℝ) /
          ((cSalt : ℝ) * (cK : ℝ))) ≤
      Real.sqrt ((((q + 1) * T + 3 * q : ℕ) : ℝ) * ((S : ℝ) / ((cSalt : ℝ) * (cK : ℝ))) +
        (((n + 1) * ((q + 1) * T + 3 * q) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
    apply Real.sqrt_le_sqrt
    rw [add_mul, add_div, mul_div_assoc', mul_comm (S : ℝ), mul_div_assoc]
    refine add_le_add le_rfl ?_
    have : ((n + 1 : ℕ) : ℝ) * (((q + 1) * T + 3 * q : ℕ) : ℝ) =
        (((n + 1) * ((q + 1) * T + 3 * q) : ℕ) : ℝ) := by
          push_cast
          ring
    rw [this]
    gcongr
  have ha : 1 / ((cSalt : ℝ) * (cK : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by gcongr
  have hb' : (((q + 1) * T : ℕ) : ℝ) / (cK : ℝ) ≤ (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    gcongr
  have hc : 2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ ≤ 2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
    gcongr
  have hd : (q.choose 2 : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2 ≤ (q.choose 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
    gcongr
  have hsum : 1 / (2 : ℝ) ^ n + (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n +
      (2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ + (q.choose 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹) =
      ((1 + (q + 1) * T + 3 * q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    push_cast
    ring
  linarith

/-- **Asymptotic `AI-ROM` Salted 3-Round Feistel PRP Security.** For polynomially bounded block
queries `q` and per-round RO queries `T`, any advice schedule `S` with
`Negligible (fun n => (S n : NNReal) / (|Salt n| * |K n|))`, and eventually `2 ^ n <= |K n|` and
`n <= m n` (covering canonical `Salt n = K n = BitString n`, `m n = n` with any polynomial `S`),
every `(S n, T n)`-`AI-ROM` adversary family has negligible PRP distinguishing advantage. -/
public theorem negligible_airom_saltedFeistel
    {Salt K State : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    {m S q T : ℕ → ℕ} (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (A : ∀ n, AIROMAdversary (FeistelDomain (Salt n) (K n) (m n)) (BitString (m n)) (S n)
      (Salt n × Option (State n × Block (m n))) ((Block (m n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n =>
      Game.advantage (saltedFeistelRealGame (q n) (A n)) (saltedFeistelIdealGame (q n) (A n))) := by
  let tExp : ℕ → ℕ := fun n => (q n + 1) * T n + 3 * q n
  let poly : ℕ → ℕ := fun n => 1 + (q n + 1) * T n + 3 * (q n).choose 2
  have htExp : PolynomiallyBounded tExp :=
    ((hq.add (.const 1)).mul hT).add ((PolynomiallyBounded.const 3).mul hq)
  have hchoose : PolynomiallyBounded (fun n => (q n).choose 2) :=
    (hq.mul hq).mono_of_le fun n => by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hpoly : PolynomiallyBounded poly :=
    ((PolynomiallyBounded.const 1).add ((hq.add (.const 1)).mul hT)).add
      ((PolynomiallyBounded.const 3).mul hchoose)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedFeistelRealGame (q n) (A n))
        (saltedFeistelIdealGame (q n) (A n)) : ℝ) ≤
      3 * Real.sqrt ((tExp n : ℝ) *
            ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ))) +
          (((n + 1) * tExp n : ℕ) : ℝ) / (2 : ℝ) ^ n) +
        (poly n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hm] with n hKn hmn
    exact saltedFeistel_asymp_step (Fintype.card_pos (α := Salt n)) hKn hmn
      (airom_saltedFeistel_le_balanced (A n) (hA n) (slack := ((n + 1 : ℕ) : ℝ)) (by positivity))
  have hrad_neg : Negligible (fun n =>
      (tExp n : ℝ≥0) *
          ((S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))) +
        (((n + 1) * tExp n : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) :=
    (hSK.polynomiallyBounded_mul htExp).add
      (((PolynomiallyBounded.id.add (.const 1)).mul htExp).negligible_div_two_pow)
  have htail_neg : Negligible (fun n =>
      3 * NNReal.sqrt ((tExp n : ℝ≥0) *
            ((S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))) +
          (((n + 1) * tExp n : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) +
        (poly n : ℝ≥0) / (2 : ℝ≥0) ^ n + (1 : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1)) :=
    ((hrad_neg.sqrt.const_mul 3).add hpoly.negligible_div_two_pow).add
      (Cslib.Crypto.negligible_inv_two_pow_of_le fun n => Nat.le_succ n)
  have hcoe_sqrt (x : ℝ≥0) : ((NNReal.sqrt x : ℝ≥0) : ℝ) = Real.sqrt (x : ℝ) := by
    rw [Real.sqrt, Real.toNNReal_coe]
  refine Cslib.Crypto.negligible_of_eventually_le htail_neg ?_
  filter_upwards [hle] with n hn
  rw [← NNReal.coe_le_coe]
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_inv,
    NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_one, one_div, hcoe_sqrt,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hn

/-! ### Non-vacuity and boundary witnesses -/

private example :
    (Game.advantage
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
          BitFixingOracle (FeistelDomain (BitString 2) (BitString 2) 2) (BitString 2) 0)
        (saltedFeistelRealExp (State := Unit) 0) (fun _ => pure (Sum.inr false)))
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
          BitFixingOracle (FeistelDomain (BitString 2) (BitString 2) 2) (BitString 2) 0)
        (saltedFeistelIdealExp (State := Unit) 0) (fun _ => pure (Sum.inr false))) : ℝ) ≤ 0 :=
  (bfrom_saltedFeistel_le (T := 0) _ _ fun _ => .pure _ 0).trans_eq (by simp)

private example :
    Game.advantage
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
          BitFixingOracle (FeistelDomain (BitString 2) (BitString 2) 2) (BitString 2) 0)
        (saltedFeistelRealExp (State := Unit) 1) (fun _ => pure (Sum.inr false)))
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
          BitFixingOracle (FeistelDomain (BitString 2) (BitString 2) 2) (BitString 2) 0)
        (saltedFeistelIdealExp (State := Unit) 1) (fun _ => pure (Sum.inr false))) = 0 :=
  le_antisymm (by
    rw [← NNReal.coe_le_coe]
    exact (bfrom_saltedFeistel_le (T := 0) _ _ fun _ => .pure _ 0).trans_eq (by simp))
    zero_le

private example :
    (Game.advantage
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
          BitFixingOracle (FeistelDomain (BitString 4) (BitString 4) 4) (BitString 4) 1)
        (saltedFeistelRealExp (State := Unit) 2) (fun _ => pure (Sum.inr true)))
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
          BitFixingOracle (FeistelDomain (BitString 4) (BitString 4) 4) (BitString 4) 1)
        (saltedFeistelIdealExp (State := Unit) 2) (fun _ => pure (Sum.inr true))) : ℝ) < 1 / 2 :=
  lt_of_le_of_lt (bfrom_saltedFeistel_le (T := 1) _ _ fun _ => .pure _ 1) (by
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num [Nat.choose])

private example :
    (Game.advantage
      (saltedFeistelRealGame 0
        ({ preprocess := fun _ => 0, online := fun _ _ => pure (Sum.inr false) } :
          AIROMAdversary (FeistelDomain (BitString 2) (BitString 2) 2) (BitString 2) 2
            (BitString 2 × Option (Unit × Block 2)) ((Block 2 × Unit) ⊕ Bool)))
      (saltedFeistelIdealGame 0
        ({ preprocess := fun _ => 0, online := fun _ _ => pure (Sum.inr false) } :
          AIROMAdversary (FeistelDomain (BitString 2) (BitString 2) 2) (BitString 2) 2
            (BitString 2 × Option (Unit × Block 2)) ((Block 2 × Unit) ⊕ Bool))) : ℝ) = 0 := by
  rw [airom_saltedFeistel_advantage_eq_zero, NNReal.coe_zero]

private example :
    (Game.advantage
      (saltedFeistelRealGame 2
        ({ preprocess := fun _ => 0, online := fun _ _ => pure (Sum.inr false) } :
          AIROMAdversary (FeistelDomain (BitString 20) (BitString 20) 10) (BitString 10) 10
            (BitString 20 × Option (Unit × Block 10)) ((Block 10 × Unit) ⊕ Bool)))
      (saltedFeistelIdealGame 2
        ({ preprocess := fun _ => 0, online := fun _ _ => pure (Sum.inr false) } :
          AIROMAdversary (FeistelDomain (BitString 20) (BitString 20) 10) (BitString 10) 10
            (BitString 20 × Option (Unit × Block 10))
            ((Block 10 × Unit) ⊕ Bool))) : ℝ) < 1 / 2 := by
  have h := airom_saltedFeistel_le_balanced (q := 2) (T := 1) (slack := 4)
    ({ preprocess := fun _ => 0, online := fun _ _ => pure (Sum.inr false) } :
      AIROMAdversary (FeistelDomain (BitString 20) (BitString 20) 10) (BitString 10) 10
        (BitString 20 × Option (Unit × Block 10)) ((Block 10 × Unit) ⊕ Bool))
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) (by norm_num)
  have hsqrt : 3 * Real.sqrt (((10 : ℝ) + 4) * (((2 + 1) * 1 + 3 * 2 : ℕ) : ℝ) /
      ((2 : ℝ) ^ 20 * (2 : ℝ) ^ 20)) ≤ 1 / 100 := by
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc 3 * Real.sqrt (((10 : ℝ) + 4) * (((2 + 1) * 1 + 3 * 2 : ℕ) : ℝ) /
          ((2 : ℝ) ^ 20 * (2 : ℝ) ^ 20))
        = Real.sqrt (9 * (((10 : ℝ) + 4) * (((2 + 1) * 1 + 3 * 2 : ℕ) : ℝ) /
          ((2 : ℝ) ^ 20 * (2 : ℝ) ^ 20))) := by
            rw [Real.sqrt_mul (by norm_num), h9]
      _ ≤ 1 / 100 := Real.sqrt_le_iff.mpr (by norm_num)
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hcard20 : Fintype.card (BitString 20) = 2 ^ 20 := by simp [BitString]
  rw [hcard20, h2pow, show Nat.choose 2 2 = 1 from rfl] at h
  have htail : 1 / (((2 ^ 20 : ℕ) : ℝ) * ((2 ^ 20 : ℕ) : ℝ)) +
      (((2 + 1) * 1 : ℕ) : ℝ) / ((2 ^ 20 : ℕ) : ℝ) +
      (2 * (1 : ℝ) * ((2 : ℝ) ^ 10)⁻¹ + (1 : ℝ) * (((2 : ℝ) ^ 10)⁻¹) ^ 2) + 1 / 16 <
      1 / 2 - 1 / 100 := by norm_num
  have heq : ((2 ^ 20 : ℕ) : ℝ) = (2 : ℝ) ^ 20 := by norm_cast
  rw [heq] at h htail
  have h10 : (10 : ℝ) = ((10 : ℕ) : ℝ) := by norm_num
  have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  rw [← h10, ← h1] at h
  linarith

private example :
    Negligible (fun n =>
      Game.advantage
        (saltedFeistelRealGame n
          ({ preprocess := fun _ => 0, online := fun _ _ => pure (Sum.inr false) } :
            AIROMAdversary (FeistelDomain (BitString n) (BitString n) n) (BitString n) n
              (BitString n × Option (Unit × Block n)) ((Block n × Unit) ⊕ Bool)))
        (saltedFeistelIdealGame n
          ({ preprocess := fun _ => 0, online := fun _ _ => pure (Sum.inr false) } :
            AIROMAdversary (FeistelDomain (BitString n) (BitString n) n) (BitString n) n
              (BitString n × Option (Unit × Block n)) ((Block n × Unit) ⊕ Bool)))) := by
  refine negligible_airom_saltedFeistel .id .id ?_
    (Filter.Eventually.of_forall fun n => by simp [BitString])
    (Filter.Eventually.of_forall fun _ => le_rfl) _
    (fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ _)
  have hle : ∀ n : ℕ,
      (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (BitString n) : ℝ≥0)) ≤
      (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
    have hcard : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
    rw [hcard]
    push_cast
    gcongr
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  negligible using hle

end Cslib.Crypto.AIROM.SaltedFeistel
