/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Defs
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Internal.Deferred
import CslibFrontier.Foundations.Analysis.SpecialFunctions.CeilSqrtBalance
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Keyed-PRF Security Bounds for Secret-IV Salted Merkle-Damgard

This module lifts the lazy-table coupling bound from `SaltedMD.Internal.Deferred` to unconditional
`(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` PRF security bounds for secret-IV salted length-padded
Merkle-Damgard, together with a balanced square-root bound, a junk-free `S = 0` pure-ROM
corollary, and a sharp asymptotic `Negligible` lift via `AIROM.PolyLift` (with no redundant
`2 ^ n <= |Salt n|` hypothesis).

## Main results

* `Cslib.Crypto.AIROM.SaltedMD.bfrom_saltedMDPRF_le`: unconditional `(P, T)`-`BF-ROM` bound.
* `Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDPRF_le`: concrete `(S, T)`-`AI-ROM` bound.
* `Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDPRF_le_sqrt`: balanced square-root `AI-ROM` bound.
* `Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDPRF_le_of_advice_zero`: junk-free `S = 0` bound.
* `Cslib.Crypto.AIROM.SaltedMD.negligible_airom_saltedMDPRF`: sharp asymptotic `Negligible` lift.
-/

namespace Cslib.Crypto.AIROM.SaltedMD

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

section Bounds

variable {Salt CV B State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype CV] [Nonempty CV] [DecidableEq CV]
  [Fintype B] [DecidableEq B]

/-- **BF-ROM Secret-IV Salted Merkle-Damgard PRF Bound.** Holds unconditionally for all
`P, L, q, T : Nat` (including `P = 0`, `L = 0`, `q = 0`, and `T = 0`). -/
public theorem bfrom_saltedMDPRF_le {P L q T : ℕ}
    (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (hB : ∀ c, (B' c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedMDRealExp L q) B')
      (bfromGame O (saltedMDIdealExp L q) B') : ℝ) ≤
      ((q * L + 1 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card CV : ℝ)) +
        (((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2 : ℕ) : ℝ) /
          (Fintype.card CV : ℝ) :=
  bfrom_saltedMDPRF_le_aux O B' hB

/-- **AI-ROM Secret-IV Salted Merkle-Damgard PRF Bound.** Valid for all `1 <= P` and `0 < slack`. -/
public theorem airom_saltedMDPRF_le {S L q T P : ℕ}
    (A : AIROMAdversary (OracleDom Salt CV B L) CV S
      (Salt × Option (State × CV)) ((MDMsg B L × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedMDRealGame L q A) (saltedMDIdealGame L q A) : ℝ) ≤
      ((q * L + 1 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card CV : ℝ)) +
        (((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2 : ℕ) : ℝ) /
          (Fintype.card CV : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedMDRealExp L q) (saltedMDIdealExp L q)
    (fun _ hB => isQueryBounded_saltedMDRealExp hB)
    (fun _ hB => (isQueryBounded_saltedMDIdealExp hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ => bfrom_saltedMDPRF_le O (A.online σ) (hA.online_bounded σ)

/-- **Junk-free `S = 0` Pure-ROM Secret-IV Salted Merkle-Damgard PRF Bound.** With zero advice
bits, no presampling or salt-size loss occurs. -/
public theorem airom_saltedMDPRF_le_of_advice_zero {S L q T : ℕ} (hS : S = 0)
    (A : AIROMAdversary (OracleDom Salt CV B L) CV S
      (Salt × Option (State × CV)) ((MDMsg B L × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedMDRealGame L q A) (saltedMDIdealGame L q A) : ℝ) ≤
      (((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2 : ℕ) : ℝ) /
        (Fintype.card CV : ℝ) := by
  subst hS
  let v₀ : OracleDom Salt CV B L → CV := fun _ => Classical.arbitrary CV
  let σ₀ : BitString 0 := fun i => Fin.elim0 i
  rw [saltedMDRealGame, saltedMDIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedMDRealExp L q) A v₀ σ₀,
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedMDIdealExp L q) A v₀ σ₀]
  simpa using bfrom_saltedMDPRF_le ⟨∅, Nat.zero_le 0, v₀⟩ (A.online σ₀) (hA.online_bounded σ₀)

private theorem airom_saltedMD_eq_zero_of_queries_zero {S L : ℕ}
    (A : AIROMAdversary (OracleDom Salt CV B L) CV S
      (Salt × Option (State × CV)) ((MDMsg B L × State) ⊕ Bool)) :
    (Game.advantage (saltedMDRealGame L 0 A) (saltedMDIdealGame L 0 A) : ℝ) = 0 := by
  simp [saltedMD_prf_advantage_eq_zero_of_queries_zero]

/-- **Balanced Square-Root `AI-ROM` Secret-IV Salted Merkle-Damgard PRF Bound.** Valid for all
`S, L, q, T : Nat` and `0 < slack`. -/
public theorem airom_saltedMDPRF_le_sqrt {S L q T : ℕ}
    (A : AIROMAdversary (OracleDom Salt CV B L) CV S
      (Salt × Option (State × CV)) ((MDMsg B L × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedMDRealGame L q A) (saltedMDIdealGame L q A) : ℝ) ≤
      2 * Real.sqrt (2 * Real.log 2 * ((S : ℝ) + slack) *
          (((q + 1) * T + q * (L + 1) : ℕ) : ℝ) * ((q * L + 1 : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card CV : ℝ))) +
        ((q * L + 1 : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card CV : ℝ)) +
        (((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2 : ℕ) : ℝ) /
          (Fintype.card CV : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hq : q = 0
  · subst hq
    rw [airom_saltedMD_eq_zero_of_queries_zero A]
    positivity
  · have hTexp_pos : (0 : ℝ) < (((q + 1) * T + q * (L + 1) : ℕ) : ℝ) := by
      have hpos : 0 < (q + 1) * T + q * (L + 1) :=
        lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hq) (Nat.succ_pos L)) (Nat.le_add_left _ _)
      exact_mod_cast hpos
    have hN_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) * (Fintype.card CV : ℝ) := by
      exact_mod_cast Nat.mul_pos (Fintype.card_pos (α := Salt)) (Fintype.card_pos (α := CV))
    set aC : ℝ := ((q * L + 1 : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card CV : ℝ))
    set bC : ℝ := 2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ)
    have haC_pos : 0 < aC := div_pos (by positivity) hN_pos
    have hbC_pos : 0 < bC := mul_pos (mul_pos (mul_pos two_pos (Real.log_pos (by norm_num)))
      (by positivity)) hTexp_pos
    obtain ⟨hP, hbal⟩ := Cslib.ForMathlib.Real.balance_ceil_sqrt haC_pos hbC_pos
    have hb := airom_saltedMDPRF_le (L := L) (q := q) A hA hP hslack
    have hprod : aC * bC =
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ) *
          ((q * L + 1 : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card CV : ℝ)) := by
      dsimp only [aC, bC]
      ring
    rw [show ((q * L + 1 : ℕ) : ℝ) * (⌈Real.sqrt (bC / aC)⌉₊ : ℝ) /
        ((Fintype.card Salt : ℝ) * (Fintype.card CV : ℝ)) = aC * ⌈Real.sqrt (bC / aC)⌉₊ by
      dsimp only [aC]
      ring] at hb
    rw [← hprod]
    linarith

end Bounds

/-- **Asymptotic `AI-ROM` Secret-IV Salted Merkle-Damgard PRF Security.** For polynomially bounded
`L`, `q`, `T`, `Negligible (S n / (|Salt n| * |CV n|))`, and eventually `2 ^ n <= |CV n|`, every
`(S n, T n)`-`AI-ROM` adversary family has negligible PRF advantage. No redundant
`2 ^ n <= |Salt n|` assumption is required. -/
public theorem negligible_airom_saltedMDPRF
    {Salt CV B State : ℕ → Type} {S L q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (CV n)] [∀ n, Nonempty (CV n)] [∀ n, DecidableEq (CV n)]
    [∀ n, Fintype (B n)] [∀ n, DecidableEq (B n)]
    (hL : PolynomiallyBounded L) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSCV : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (CV n) : ℝ≥0))))
    (hCV : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (CV n))
    (A : ∀ n, AIROMAdversary (OracleDom (Salt n) (CV n) (B n) (L n)) (CV n) (S n)
      (Salt n × Option (State n × CV n)) ((MDMsg (B n) (L n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedMDRealGame (L n) (q n) (A n))
      (saltedMDIdealGame (L n) (q n) (A n))) := by
  let Texp : ℕ → ℕ := fun n => (q n + 1) * T n + q n * (L n + 1) + 1
  let W : ℕ → ℕ := fun n => q n * L n + 1
  let denom : ℕ → ℝ≥0 := fun n =>
    (Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (CV n) : ℝ≥0) / (W n : ℝ≥0)
  let ε : ℕ → ℕ → ℝ≥0 := fun _ n =>
    ((W n * ((q n + 1) * T n) + W n * W n : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hW : PolynomiallyBounded W := (hq.mul hL).add (.const 1)
  have hTexp : PolynomiallyBounded Texp :=
    (((hq.add (.const 1)).mul hT).add (hq.mul (hL.add (.const 1)))).add (.const 1)
  have hSD : Negligible fun n => (S n : ℝ≥0) / denom n := by
    have heq : (fun n => (S n : ℝ≥0) / denom n) = fun n => (W n : ℝ≥0) * ((S n : ℝ≥0) /
        ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (CV n) : ℝ≥0))) := by
      funext n
      dsimp only [denom]
      rw [div_div_eq_mul_div, mul_div_assoc', mul_comm (S n : ℝ≥0)]
    rw [heq]
    exact hSCV.polynomiallyBounded_mul hW
  have hε : ∀ d, Negligible (ε d) := fun _ => by
    have hp : PolynomiallyBounded (fun n => W n * ((q n + 1) * T n) + W n * W n) :=
      (hW.mul ((hq.add (.const 1)).mul hT)).add (hW.mul hW)
    dsimp only [ε]
    negligible
  have hcvTerm : ∀ᶠ n in Filter.atTop,
      (((W n) * ((q n + 1) * T n) + (W n).choose 2 : ℕ) : ℝ) / (Fintype.card (CV n) : ℝ) ≤
        (ε 0 n : ℝ) := by
    filter_upwards [hCV] with n hCVn
    have hch : (W n).choose 2 ≤ W n * W n :=
      (Nat.choose_two_right _ ▸ Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    have hnum := Nat.add_le_add_left hch (W n * ((q n + 1) * T n))
    simp only [ε, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hCVn))
  refine negligible_of_airom_poly (S := S) (T_exp := Texp) (denom := denom) (ε := ε) (c := 1)
    hTexp (fun n => Nat.succ_pos _) hSD hε ?_ ?_
  · intro d
    filter_upwards [hcvTerm] with n hn hS0
    simpa only [NNReal.coe_one, one_mul] using
      (airom_saltedMDPRF_le_of_advice_zero hS0 (A n) (hA n)).trans hn
  · intro d
    filter_upwards [hcvTerm] with n hn _
    set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * Texp n
    have hP1 : 1 ≤ P :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) (Nat.succ_pos _)) (Nat.succ_pos _)
    have hb := airom_saltedMDPRF_le (q := q n) (A n) (hA n) (P := P) (slack := ((n + 1 : ℕ) : ℝ))
      hP1 (by positivity)
    have hPterm : ((W n : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card (Salt n) : ℝ) *
        (Fintype.card (CV n) : ℝ)) = (P : ℝ) / (denom n : ℝ) := by
      simp only [denom, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
      rw [div_div_eq_mul_div, mul_comm (P : ℝ)]
    have hlog : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        (((q n + 1) * T n + q n * (L n + 1) : ℕ) : ℝ) / (P : ℝ) ≤
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp n : ℝ) / (P : ℝ) := by
      have hle : (q n + 1) * T n + q n * (L n + 1) ≤ Texp n := Nat.le_succ _
      have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      gcongr
    simp only [NNReal.coe_one, one_mul]
    rw [hPterm] at hb
    linarith [hn, hb, hlog]

end Cslib.Crypto.AIROM.SaltedMD
