/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.PRF
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefix-Free EUF-CMA Unforgeability Bounds for Secret-IV Salted Merkle-Damgard

This module derives adaptive `q`-signing-query prefix-free EUF-CMA forgery bounds for secret-IV
salted length-padded Merkle-Damgard in `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` via the generic
PRF-to-MAC reduction `Cslib.Crypto.AIROM.AdaptivePRF.bfrom_mac_of_prf_le` applied to
`bfrom_saltedMDPRF_le`, together with a junk-free `S = 0` pure-ROM corollary and a sharp
asymptotic `Negligible` lift (with no redundant `2 ^ n <= |Salt n|` assumption).

## Main results

* `Cslib.Crypto.AIROM.SaltedMD.bfrom_saltedMDMac_le`: unconditional `(P, T)`-`BF-ROM` bound.
* `Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDMac_le`: concrete `(S, T)`-`AI-ROM` bound.
* `Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDMac_le_two`: factor-2 `AI-ROM` bound.
* `Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDMac_le_of_advice_zero`: junk-free `S = 0` bound.
* `Cslib.Crypto.AIROM.SaltedMD.negligible_airom_saltedMDMac`: sharp asymptotic `Negligible` lift.
-/

namespace Cslib.Crypto.AIROM.SaltedMD

open Cslib.ProbOracleComp
open scoped NNReal Probability

section MainBounds

variable {Salt CV B State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype CV] [Nonempty CV] [DecidableEq CV]
  [Fintype B] [DecidableEq B]

/-- **BF-ROM Secret-IV Salted Merkle-Damgard EUF-CMA Bound.** Derived via
`AdaptivePRF.bfrom_mac_of_prf_le` from `bfrom_saltedMDPRF_le`. Holds unconditionally for all
`P, L, q, T : Nat` (including `P = 0`, `L = 0`, `q = 0`, and `T = 0`). -/
public theorem bfrom_saltedMDMac_le {P L q T : ℕ}
    (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ (MDMsg B L × CV)))
    (hB : ∀ c, (B' c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedMDMacExp L q) B') : ℝ) ≤
      (((q + 1) * L + 1 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card CV : ℝ)) +
        ((((q + 1) * L + 1) * ((q + 2) * T) + ((q + 1) * L + 1).choose 2 + 1 : ℕ) : ℝ) /
          (Fintype.card CV : ℝ) := by
  have h := AdaptivePRF.bfrom_mac_of_prf_le O (saltedMDEvalM (Salt := Salt) (CV := CV) (B := B)
      (L := L)) B' hB fun B'' hB'' => bfrom_saltedMDPRF_le (q := q + 1) O B'' hB''
  refine h.trans_eq ?_
  push_cast
  ring

/-- **AI-ROM Secret-IV Salted Merkle-Damgard EUF-CMA Bound.** Valid for `1 <= P` and `0 < slack`. -/
public theorem airom_saltedMDMac_le {S L q T P : ℕ}
    (A : AIROMAdversary (OracleDom Salt CV B L) CV S
      (Salt × Option (State × CV)) ((MDMsg B L × State) ⊕ (MDMsg B L × CV)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedMDMacGame L q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + L + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((((q + 1) * L + 1 : ℕ) : ℝ) * (P : ℝ) /
              ((Fintype.card Salt : ℝ) * (Fintype.card CV : ℝ)) +
            ((((q + 1) * L + 1) * ((q + 2) * T) + ((q + 1) * L + 1).choose 2 + 1 : ℕ) : ℝ) /
              (Fintype.card CV : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedMDMacExp L q) (fun _ hB => isQueryBounded_saltedMDMacExp hB)
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedMDMac_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Secret-IV Salted Merkle-Damgard EUF-CMA Bound in the Standard Regime
`(S + slack) * (q + 1) * (T + L + 1) <= P`.** -/
public theorem airom_saltedMDMac_le_two {S L q T P : ℕ}
    (A : AIROMAdversary (OracleDom Salt CV B L) CV S
      (Salt × Option (State × CV)) ((MDMsg B L × State) ⊕ (MDMsg B L × CV)))
    (hA : A.IsQueryBounded T) {slack : ℝ}
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + L + 1) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedMDMacGame L q A) : ℝ) ≤
      2 * ((((q + 1) * L + 1 : ℕ) : ℝ) * (P : ℝ) /
              ((Fintype.card Salt : ℝ) * (Fintype.card CV : ℝ)) +
            ((((q + 1) * L + 1) * ((q + 2) * T) + ((q + 1) * L + 1).choose 2 + 1 : ℕ) : ℝ) /
              (Fintype.card CV : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  AdaptivePRF.airom_search_le_two_of_le (NNReal.coe_le_one.mpr (Game.succProbability_le_one _))
    (by positivity) (Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos _)) hregime fun hP hslack' =>
      airom_saltedMDMac_le A hA hP hslack'

/-- **Junk-free `S = 0` Pure-ROM Secret-IV Salted Merkle-Damgard EUF-CMA Bound.** With zero advice
bits, no presampling or salt-size loss occurs. -/
public theorem airom_saltedMDMac_le_of_advice_zero {S L q T : ℕ} (hS : S = 0)
    (A : AIROMAdversary (OracleDom Salt CV B L) CV S
      (Salt × Option (State × CV)) ((MDMsg B L × State) ⊕ (MDMsg B L × CV)))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedMDMacGame L q A) : ℝ) ≤
      ((((q + 1) * L + 1) * ((q + 2) * T) + ((q + 1) * L + 1).choose 2 + 1 : ℕ) : ℝ) /
        (Fintype.card CV : ℝ) := by
  subst hS
  let v₀ : OracleDom Salt CV B L → CV := fun _ => Classical.arbitrary CV
  let σ₀ : BitString 0 := fun i => Fin.elim0 i
  rw [saltedMDMacGame, airomGame_zero_advice_eq_bfromGame (P := 0) (saltedMDMacExp L q) A v₀ σ₀]
  simpa using bfrom_saltedMDMac_le ⟨∅, Nat.zero_le 0, v₀⟩ (A.online σ₀) (hA.online_bounded σ₀)

end MainBounds

/-- **Asymptotic `AI-ROM` Secret-IV Salted Merkle-Damgard EUF-CMA Security.** For polynomially
bounded `L`, `q`, `T`, `Negligible (S n / (|Salt n| * |CV n|))`, and eventually `2 ^ n <= |CV n|`,
every `(S n, T n)`-`AI-ROM` adversary family has negligible forgery probability. No redundant
`2 ^ n <= |Salt n|` assumption is required. -/
public theorem negligible_airom_saltedMDMac
    {Salt CV B State : ℕ → Type} {S L q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (CV n)] [∀ n, Nonempty (CV n)] [∀ n, DecidableEq (CV n)]
    [∀ n, Fintype (B n)] [∀ n, DecidableEq (B n)]
    (hL : PolynomiallyBounded L) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSCV : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (CV n) : ℝ≥0))))
    (hCV : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (CV n))
    (A : ∀ n, AIROMAdversary (OracleDom (Salt n) (CV n) (B n) (L n)) (CV n) (S n)
      (Salt n × Option (State n × CV n))
        ((MDMsg (B n) (L n) × State n) ⊕ (MDMsg (B n) (L n) × CV n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedMDMacGame (L n) (q n) (A n))) := by
  let W : ℕ → ℕ := fun n => (q n + 1) * L n + 1
  let Texp : ℕ → ℕ := fun n => (q n + 1) * (T n + L n + 1)
  let pS : ℕ → ℕ := fun n => 2 * W n * (n + 2) * Texp n
  let pCV : ℕ → ℕ := fun n => 2 * (W n * ((q n + 2) * T n) + W n * W n + 1)
  have hW : PolynomiallyBounded W := ((hq.add (.const 1)).mul hL).add (.const 1)
  have hTexp : PolynomiallyBounded Texp := (hq.add (.const 1)).mul ((hT.add hL).add (.const 1))
  have hpS : PolynomiallyBounded pS :=
    (((PolynomiallyBounded.const 2).mul hW).mul (PolynomiallyBounded.id.add (.const 2))).mul hTexp
  have hpCV : PolynomiallyBounded pCV := (PolynomiallyBounded.const 2).mul
    (((hW.mul ((hq.add (.const 2)).mul hT)).add (hW.mul hW)).add (.const 1))
  have hneg : Negligible (fun n => (pS n : ℝ≥0) * ((S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (CV n) : ℝ≥0))) +
      (pCV n : ℝ≥0) / (2 : ℝ≥0) ^ n + ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
    ((hSCV.polynomiallyBounded_mul hpS).add (by negligible)).add (by negligible)
  refine negligible_of_eventually_le hneg ?_
  filter_upwards [hCV] with n hCVn
  have hch : (W n).choose 2 ≤ W n * W n :=
    (Nat.choose_two_right _ ▸ Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have hcvTerm : ((W n * ((q n + 2) * T n) + (W n).choose 2 + 1 : ℕ) : ℝ) /
      (Fintype.card (CV n) : ℝ) ≤
      ((W n * ((q n + 2) * T n) + W n * W n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n :=
    (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left hch _) 1)
      (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hCVn))
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_ofNat]
  by_cases hS0 : S n = 0
  · have hb := airom_saltedMDMac_le_of_advice_zero (q := q n) hS0 (A n) (hA n)
    have h2 : ((W n * ((q n + 2) * T n) + W n * W n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤
        (pCV n : ℝ) / (2 : ℝ) ^ n := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simp only [pCV, Nat.cast_mul, Nat.cast_ofNat]
      linarith [show (0 : ℝ) ≤ ((W n * ((q n + 2) * T n) + W n * W n + 1 : ℕ) : ℝ) by positivity]
    linarith [show (0 : ℝ) ≤ (pS n : ℝ) * ((S n : ℝ) /
        ((Fintype.card (Salt n) : ℝ) * (Fintype.card (CV n) : ℝ))) by positivity,
      show (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ by positivity]
  · have hS1 : (1 : ℝ) ≤ (S n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
    have hb := airom_saltedMDMac_le_two (q := q n) (A n) (hA n) (slack := ((n + 1 : ℕ) : ℝ))
      (P := (S n + (n + 1)) * Texp n) (by simp only [Texp]; push_cast; rfl)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hSTerm : 2 * ((W n : ℝ) * (((S n + (n + 1)) * Texp n : ℕ) : ℝ) /
        ((Fintype.card (Salt n) : ℝ) * (Fintype.card (CV n) : ℝ))) ≤
        (pS n : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (CV n) : ℝ))) := by
      have hSne : (S n : ℝ) + ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) * (S n : ℝ) := by nlinarith
      rw [show (pS n : ℝ) * ((S n : ℝ) /
          ((Fintype.card (Salt n) : ℝ) * (Fintype.card (CV n) : ℝ))) =
          2 * ((W n : ℝ) * ((((n : ℝ) + 2) * (S n : ℝ)) * (Texp n : ℝ)) /
            ((Fintype.card (Salt n) : ℝ) * (Fintype.card (CV n) : ℝ))) by
        simp only [pS, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]; ring]
      push_cast; gcongr
    have h2 : 2 * (((W n * ((q n + 2) * T n) + W n * W n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) =
        (pCV n : ℝ) / (2 : ℝ) ^ n := by
      simp only [pCV, Nat.cast_mul, Nat.cast_ofNat]; ring
    linarith

end Cslib.Crypto.AIROM.SaltedMD
