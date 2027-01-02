/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lifting `BF-ROM` Bounds to Asymptotic `AI-ROM` Security

Construction-independent steps for turning a concrete `(P, T)`-`BF-ROM` bound into an asymptotic
`AI-ROM` statement along the polynomial-factor bit-fixing budget family
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n`, where `T_exp n` bounds the oracle queries
of the whole experiment.

## Main results

* `Cslib.Crypto.AIROM.advantage_airomGame_le_of_advice_eq_zero`: with no advice, a `BF-ROM`
  reduction to a hitting experiment transfers to the `AI-ROM` without any presampling loss.
* `Cslib.Crypto.AIROM.exp_log_two_le_two`: turns the regime `(S + slack) * T_exp <= P` into `1 <= P`
  and bounds the presampling penalty factor `exp (log 2 * (S + slack) * T_exp / P)` by `2`.
* `Cslib.Crypto.AIROM.negligible_of_airom_poly`: concrete `AI-ROM` bounds along `P_d` give a
  negligible advantage whenever `T_exp` is polynomially bounded and `S n / denom n` is negligible.
* `Cslib.Crypto.AIROM.negligible_of_airom_inv_bound`: optimized salt-collision `AI-ROM` bounds with
  an abstract negligible third summand `e` give a negligible game success probability.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-- With zero advice bits, a `BF-ROM` reduction to the hitting experiment `hit` that holds without
fixed coordinates transfers to the `AI-ROM`, given a bound on `hit` for any presampling budget
`P`. -/
public theorem advantage_airomGame_le_of_advice_eq_zero {D M γ α : Type} [Fintype D]
    [DecidableEq D] [Fintype M] [Nonempty M] {S P : ℕ} {c ε : ℝ≥0}
    {real ideal hit :
      (γ → ProbOracleComp (fun _ : D => M) α) → ProbOracleComp (fun _ : D => M) Bool}
    (hbf : ∀ (O : BitFixingOracle D M 0) (B : γ → ProbOracleComp (fun _ : D => M) α),
      (Game.advantage (bfromGame O real B) (bfromGame O ideal B) : ℝ) ≤
        (c : ℝ) * (Game.succProbability (bfromGame O hit B) : ℝ))
    (A : AIROMAdversary D M S γ α)
    (hHit : ∀ (O : BitFixingOracle D M P) (σ : BitString S),
      Game.succProbability (bfromGame O hit (A.online σ)) ≤ ε) (hS : S = 0) :
    (Game.advantage (airomGame real A) (airomGame ideal A) : ℝ) ≤ (c : ℝ) * (ε : ℝ) := by
  subst hS
  let v₀ : D → M := fun _ => Classical.arbitrary M
  have hb := hbf ⟨∅, Nat.zero_le 0, v₀⟩ (A.online fun _ => false)
  have hh := hHit ⟨∅, Nat.zero_le P, v₀⟩ fun _ => false
  rw [← airomGame_zero_advice_eq_bfromGame (P := 0) real A v₀ (fun _ => false),
    ← airomGame_zero_advice_eq_bfromGame (P := 0) ideal A v₀ (fun _ => false),
    ← airomGame_zero_advice_eq_bfromGame (P := 0) hit A v₀ (fun _ => false)] at hb
  rw [← airomGame_zero_advice_eq_bfromGame (P := P) hit A v₀ (fun _ => false)] at hh
  exact hb.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hh) c.coe_nonneg)

/-- For positive `slack` and `T_exp`, the regime `(S + slack) * T_exp <= P` forces `1 <= P` and
bounds the `AI-ROM` presampling penalty factor `exp (log 2 * (S + slack) * T_exp / P)` by `2`. -/
public theorem exp_log_two_le_two {S T_exp P : ℕ} {slack : ℝ} (hslack : 0 < slack)
    (hT : 0 < T_exp) (hregime : ((S : ℝ) + slack) * (T_exp : ℝ) ≤ (P : ℝ)) :
    1 ≤ P ∧ Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) ≤ 2 := by
  have hT_pos : (0 : ℝ) < (T_exp : ℝ) := by exact_mod_cast hT
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
  have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨hP, ?_⟩
  calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ))
      ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
    _ = 2 := Real.exp_log two_pos

/-- **Asymptotic `AI-ROM` lift along the polynomial-factor budget family.** If for every `d` the
advantage satisfies the concrete `AI-ROM` bound with `P_d(n)` presampled points, slack `n + 1`, and
hitting bound `c * ε d n` (and just `c * ε d n` when there is no advice), then it is negligible. -/
public theorem negligible_of_airom_poly
    {S T_exp : ℕ → ℕ} {denom : ℕ → ℝ≥0} {ε : ℕ → ℕ → ℝ≥0} {adv : ℕ → ℝ≥0} {c : ℝ≥0}
    (hT : PolynomiallyBounded T_exp) (hT0 : ∀ n, 0 < T_exp n)
    (hSD : Negligible fun n => (S n : ℝ≥0) / denom n)
    (hε : ∀ d, Negligible (ε d))
    (hzero : ∀ d, ∀ᶠ n in Filter.atTop, S n = 0 → (adv n : ℝ) ≤ (c : ℝ) * (ε d n : ℝ))
    (hpos : ∀ d, ∀ᶠ n in Filter.atTop, 1 ≤ S n →
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n
      (adv n : ℝ) ≤ (P : ℝ) / (denom n : ℝ) + (c : ℝ) * (ε d n : ℝ) +
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (T_exp n : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible adv := by
  refine negligible_iff_eventually_le_inv_pow.mpr fun k => ?_
  let poly : ℕ → ℕ := fun n => (n + 1) ^ (k + 1) * (n + 2) * T_exp n
  have hpoly : PolynomiallyBounded poly := by fun_prop
  let rem : ℕ → ℝ≥0 := fun n =>
    (poly n : ℝ≥0) * ((S n : ℝ≥0) / denom n) + c * ε k n + ((2 : ℝ≥0) ^ (n + 1))⁻¹
  have hrem2 : Negligible fun n => 2 * rem n := by
    have hk := hε k
    simpa only [Nat.cast_ofNat, Pi.add_apply] using
      (((hSD.polynomiallyBounded_mul hpoly).add (by negligible)).add
        (by negligible)).polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  filter_upwards [hzero k, hpos k, negligible_iff_eventually_le_inv_pow.mp hrem2 k,
    Filter.eventually_ge_atTop 3] with n hz hp hrem hn3
  have hrem_r : 2 * (rem n : ℝ) ≤ 1 / (n : ℝ) ^ k := by exact_mod_cast hrem
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < n)) k
  apply NNReal.coe_le_coe.mp
  push_cast
  by_cases hS : S n = 0
  · have hε_le : (c : ℝ) * (ε k n : ℝ) ≤ (rem n : ℝ) :=
      NNReal.coe_le_coe.mpr
        (le_trans (le_add_of_nonneg_left zero_le) (le_add_of_nonneg_right zero_le) :
          c * ε k n ≤ rem n)
    linarith [hz hS, show (0 : ℝ) ≤ 1 / (n : ℝ) ^ k by positivity]
  · have hbd := hp (Nat.one_le_iff_ne_zero.mpr hS)
    dsimp only at hbd
    set P : ℕ := (n + 1) ^ (k + 1) * (S n + n + 1) * T_exp n
    have ht1 : (P : ℝ) / (denom n : ℝ) ≤ (poly n : ℝ) * ((S n : ℝ) / (denom n : ℝ)) := by
      have hP_le : (P : ℝ) ≤ (poly n : ℝ) * (S n : ℝ) := by
        dsimp only [P, poly]
        push_cast
        have hS1 : (1 : ℝ) ≤ (S n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS
        have h1 : (S n : ℝ) + (n : ℝ) + 1 ≤ ((n : ℝ) + 2) * (S n : ℝ) := by nlinarith
        nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (k + 1) * (T_exp n : ℝ) by positivity]
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hP_le (by positivity)
    have hden_ge : 4 * (n : ℝ) ^ k ≤ (n + 1 : ℝ) ^ (k + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast (by omega : 4 ≤ n + 1))
        (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k) (by positivity) (by positivity)
    have hTpos : (0 : ℝ) < (T_exp n : ℝ) := Nat.cast_pos.mpr (hT0 n)
    have hcancel : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (T_exp n : ℝ) / (P : ℝ) =
        2 * Real.log 2 / ((n + 1 : ℝ) ^ (k + 1)) := by
      dsimp only [P]
      push_cast
      field_simp [show ((S n : ℝ) + ((n : ℝ) + 1)) ≠ 0 by positivity, hTpos.ne']
      ring
    have ht3 : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (T_exp n : ℝ) / (P : ℝ) ≤
        (1 / 2) * (1 / (n : ℝ) ^ k) :=
      hcancel.le.trans <|
        (div_le_div_of_nonneg_right (show 2 * Real.log 2 ≤ 2 by
          linarith [Real.log_le_sub_one_of_pos two_pos]) (by positivity)).trans <|
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge).trans_eq (by ring)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hbd
    simp only [rem, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat] at hrem_r
    linarith

/-- **Asymptotic `AI-ROM` lift for optimized salt-collision bounds.** If a game family eventually
satisfies
`Pr[g n] <= 2 * (((S n + (n + 1)) * polyQ n) / |Salt n| + 1 / |X n| + e n) + 2 ^ (-(n + 1))`,
with `polyQ` polynomially bounded, `S n / |Salt n|` and `e` negligible, and
`2 ^ n <= |Salt n|`, `2 ^ n <= |X n|` eventually, then `Pr[g n]` is negligible. -/
public theorem negligible_of_airom_inv_bound {Salt X : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Fintype (X n)]
    {S polyQ : ℕ → ℕ} {e : ℕ → ℝ≥0} {g : ℕ → Game}
    (hpolyQ : PolynomiallyBounded polyQ)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (he : Negligible e)
    (hbound : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) +
          1 / (Fintype.card (X n) : ℝ) + (e n : ℝ)) +
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible fun n => Game.succProbability (g n) := by
  let polyD : ℕ → ℕ := fun n => (n + 1) * polyQ n + 1
  have hpolyD : PolynomiallyBounded polyD :=
    ((PolynomiallyBounded.id.add (.const 1)).mul hpolyQ).add (.const 1)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((polyQ n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (polyD n : ℝ) / (2 : ℝ) ^ n + (e n : ℝ)) +
          ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hSalt, hX, hbound] with n hSaltn hXn hb
    have hS' : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) := by exact_mod_cast hSaltn
    have hX' : (2 : ℝ) ^ n ≤ (Fintype.card (X n) : ℝ) := by exact_mod_cast hXn
    have hPeq : (((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) =
        (polyQ n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (((n + 1) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) := by
      push_cast
      ring
    have hPsplit : (((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) ≤
        (polyQ n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (((n + 1) * polyQ n : ℕ) : ℝ) / (2 : ℝ) ^ n := hPeq ▸ by gcongr
    have ht2 : 1 / (Fintype.card (X n) : ℝ) ≤ 1 / (2 : ℝ) ^ n := by gcongr
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hD : (((n + 1) * polyQ n : ℕ) : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n =
        (polyD n : ℝ) / (2 : ℝ) ^ n := by
      simp only [polyD, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring
    linarith
  negligible eventually hle

end Cslib.Crypto.AIROM
