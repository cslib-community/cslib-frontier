/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Bounds
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sharp Asymptotic `AI-ROM` Bounds for Salted IKNP OT Extension

Lifts the balanced square-root concrete `(S, T)`-`AI-ROM` bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Bounds` to `Negligible` advantages under
`Filter.Eventually` hypotheses, without requiring redundant `2^n <= |Salt n|` or `msgLen`
hypotheses.
-/

namespace Cslib.Crypto.AIROM.SaltedOTExt

open Cslib.Crypto.AIROM
open scoped NNReal

private theorem negligible_of_sqrt_step {Salt : ℕ → Type}
    [∀ n, Fintype (Salt n)]
    {k S poly1 poly2 : ℕ → ℕ} {adv : ℕ → ℝ≥0}
    (hpoly1 : PolynomiallyBounded poly1) (hpoly2 : PolynomiallyBounded poly2)
    (hSK : Negligible (fun n => (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ k n)))
    (hle : ∀ᶠ n in Filter.atTop,
      (adv n : ℝ) ≤
        3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (2 : ℝ) ^ k n) +
            ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
          (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹) :
    Negligible adv := by
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * 2 ^ k n : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hSK
  negligible eventually hle

private theorem sqrt_step_of_bound {Scard k n S Texp num2 : ℕ} {adv : ℝ}
    (hScard : 1 ≤ Scard) (hk : n ≤ k)
    (hsqrt : adv ≤ (1 + 2 * Real.log 2) *
        Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) / ((Scard : ℝ) * (2 : ℝ) ^ k)) +
      1 / ((Scard : ℝ) * (2 : ℝ) ^ k) + (num2 : ℝ) / (2 : ℝ) ^ k +
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (2 : ℝ) ^ k) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (Texp : ℝ)) +
        ((1 + num2 : ℕ) : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have h2k_ge : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have hSK_ge : (2 : ℝ) ^ n ≤ (Scard : ℝ) * (2 : ℝ) ^ k := by
    have hS1 : (1 : ℝ) ≤ (Scard : ℝ) := by exact_mod_cast hScard
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) / ((Scard : ℝ) * (2 : ℝ) ^ k) ≤
      ((S : ℝ) / ((Scard : ℝ) * (2 : ℝ) ^ k) + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (Texp : ℝ) := by
    rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul]
    gcongr
  have ht1 := mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
  have ht2 : 1 / ((Scard : ℝ) * (2 : ℝ) ^ k) ≤ 1 / (2 : ℝ) ^ n := by gcongr
  have ht3 : (num2 : ℝ) / (2 : ℝ) ^ k ≤ (num2 : ℝ) / (2 : ℝ) ^ n := by gcongr
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
  push_cast at hsqrt hrad ht1 ⊢
  linarith [show (1 : ℝ) / (2 : ℝ) ^ n + (num2 : ℝ) / (2 : ℝ) ^ n =
    (1 + (num2 : ℝ)) / (2 : ℝ) ^ n by ring]

variable {Salt State : ℕ → Type} {k m msgLen S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]

/-- Sharp asymptotic `AI-ROM` salted correlation-robustness bound (no separate `2^n <= |Salt n|`
or `msgLen` hypothesis required). -/
public theorem negligible_airom_saltedCR
    (hm : PolynomiallyBounded m) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ k n)))
    (hk : ∀ᶠ n in Filter.atTop, n ≤ k n)
    (A : ∀ n, SaltedCRAdversary (Salt n) (State n) (k n) (m n) (msgLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedCRRealGame (A n)) (saltedCRIdealGame (A n))) :=
  negligible_of_sqrt_step
    (((PolynomiallyBounded.const 2).mul hT).add hm)
    ((PolynomiallyBounded.const 1).add ((PolynomiallyBounded.const 2).mul hT)) hSK <| by
    filter_upwards [hk, hA] with n hkn hAn
    have hsqrt := airom_saltedCR_le_sqrt (A n) hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    dsimp only at hsqrt
    exact sqrt_step_of_bound (Fintype.card_pos (α := Salt n)) hkn
      (by simpa [Nat.cast_mul] using hsqrt)

private theorem sqrt_step_min_one {Scard k n S Texp c m : ℕ} {adv : ℝ}
    (hScard : 1 ≤ Scard) (hk : n ≤ k)
    (hsqrt : adv ≤ (1 + 2 * Real.log 2) *
        Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) / ((Scard : ℝ) * (2 : ℝ) ^ k)) +
      1 / ((Scard : ℝ) * (2 : ℝ) ^ k) + ((c + min 1 m : ℕ) : ℝ) / (2 : ℝ) ^ k +
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (2 : ℝ) ^ k) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (Texp : ℝ)) +
        ((2 + c : ℕ) : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hle_num : ((c + min 1 m : ℕ) : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_left (Nat.min_le_left 1 m) c
  have hstep := sqrt_step_of_bound (num2 := c + 1) hScard hk (hsqrt.trans (by gcongr))
  refine hstep.trans_eq ?_
  push_cast
  ring

/-- Sharp asymptotic `AI-ROM` extended-sender real-vs-random hiding bound (no separate
`2^n <= |Salt n|` or `msgLen` hypothesis required). -/
public theorem negligible_airom_saltedOTExt
    (hm : PolynomiallyBounded m) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ k n)))
    (hk : ∀ᶠ n in Filter.atTop, n ≤ k n)
    (A : ∀ n, SaltedOTExtAdversary (Salt n) (State n) (k n) (m n) (msgLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedOTExtRealGame (A n))
      (saltedOTExtIdealGame (A n))) :=
  negligible_of_sqrt_step
    (((PolynomiallyBounded.const 2).mul hT).add ((PolynomiallyBounded.const 2).mul hm))
    ((PolynomiallyBounded.const 2).add ((PolynomiallyBounded.const 2).mul hT)) hSK <| by
    filter_upwards [hk, hA] with n hkn hAn
    exact sqrt_step_min_one (c := 2 * T n) (Fintype.card_pos (α := Salt n)) hkn
      (airom_saltedOTExt_le_sqrt (A n) hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity))

/-- Sharp asymptotic `AI-ROM` extended-sender left-vs-right message hiding bound (no separate
`2^n <= |Salt n|` or `msgLen` hypothesis required). -/
public theorem negligible_airom_saltedOTExtMsg
    (hm : PolynomiallyBounded m) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ k n)))
    (hk : ∀ᶠ n in Filter.atTop, n ≤ k n)
    (A : ∀ n, SaltedOTExtMsgAdversary (Salt n) (State n) (k n) (m n) (msgLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedOTExtMsgGame false (A n))
      (saltedOTExtMsgGame true (A n))) :=
  negligible_of_sqrt_step
    (((PolynomiallyBounded.const 2).mul hT).add ((PolynomiallyBounded.const 2).mul hm))
    ((PolynomiallyBounded.const 2).add ((PolynomiallyBounded.const 3).mul hT)) hSK <| by
    filter_upwards [hk, hA] with n hkn hAn
    exact sqrt_step_min_one (c := 3 * T n) (Fintype.card_pos (α := Salt n)) hkn
      (airom_saltedOTExtMsg_le_sqrt (A n) hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity))

end Cslib.Crypto.AIROM.SaltedOTExt
