/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.HidingBFROM
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Timed Commitments: `AI-ROM` Hiding-to-Mask-Hitting Steps and Zero-Query Hiding

This module lifts the `BF-ROM` hiding bounds of
`CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.HidingBFROM` to `(S, T)`-`AI-ROM` adversaries
through `airom_to_bfrom_distinguish_of_le` (`1 <= P`, `0 < slack`), a balanced square-root budget
choice `P*`, the zero-advice transfer `advantage_airomGame_le_of_advice_eq_zero`, and the
polynomial-factor asymptotic lift `negligible_of_airom_poly`.

**Scope disclosure (intermediate reduction steps).** Except for the zero-query bound
`airom_saltedTcHide_zero_le`, every theorem assumes a bound `hHit` on the probability that the
adversary's online stage queries the mask point `(a, mask, x, eval x t)` against bit-fixing
oracles. The random-oracle model does not capture the sequentiality of `t` squarings, so this
time-lock premise is assumed, not derived.

## Main results

* `Cslib.Crypto.AIROM.airom_saltedTcHide_le_of_hit_le`: concrete `(S, T)`-`AI-ROM` IND$-CPA step.
* `Cslib.Crypto.AIROM.airom_saltedTcHide_zero_le`: unconditional bound for zero-query adversaries.
* `Cslib.Crypto.AIROM.airom_saltedTcHide_zero_advice_le_of_hit_le`: junk-free pure-ROM (`S = 0`).
* `Cslib.Crypto.AIROM.airom_saltedTcHide_balanced_of_hit_le`: balanced square-root step.
* `Cslib.Crypto.AIROM.airom_saltedTcHideCpa_le_of_hit_le`: two-message IND-CPA step.
* `Cslib.Crypto.AIROM.negligible_airom_saltedTcHide_of_hit_le`: asymptotic step.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability
open scoped NNReal

/-! ### Concrete `AI-ROM` Hiding -/

section Concrete

variable {Salt G R : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [CommGroup G]
  [Fintype G] [DecidableEq G] [AddCommGroup R] [Fintype R]

/-- Intermediate reduction step (not a standalone security theorem): concrete `(S, T)`-`AI-ROM`
IND$-CPA hiding for every `1 <= P` and `0 < slack`, from an assumed mask-point hitting bound
`hHit` against every `P`-bit-fixing oracle and advice string. -/
public theorem airom_saltedTcHide_le_of_hit_le {S T P : ℕ} (t : ℕ) (m : R)
    (A : SaltedTCHideAdversary Salt G R S) (hA : A.IsQueryBounded T) (hP : 1 ≤ P)
    {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedTCDomain Salt G) R P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedTcHideHitExperiment t) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (saltedTcHideRealGame t m A) (saltedTcHideIdealGame A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedTcHideRealExperiment t m) saltedTcHideIdealExperiment
    (fun _ hB => isQueryBounded_saltedTcHideRealExperiment t m hB)
    (fun _ hB => (isQueryBounded_saltedTcHideIdealExperiment hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ =>
      (bfrom_saltedTcHide_le t m O (A.online σ)).trans (add_le_add le_rfl (hHit O σ))

/-- **Unconditional zero-query `AI-ROM` hiding.** For `(S, 0)`-`AI-ROM` adversaries the hitting
term vanishes, for every `1 <= P` and `0 < slack`. -/
public theorem airom_saltedTcHide_zero_le {S P : ℕ} (t : ℕ) (m : R)
    (A : SaltedTCHideAdversary Salt G R S) (hA : A.IsQueryBounded 0) (hP : 1 ≤ P)
    {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedTcHideRealGame t m A) (saltedTcHideIdealGame A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) +
        2 * Real.log 2 * ((S : ℝ) + slack) / (P : ℝ) + (2 : ℝ) ^ (-slack) := by
  have h := airom_saltedTcHide_le_of_hit_le t m A hA hP hslack (ε := 0) fun O σ => by
    rw [bfrom_saltedTcHideHit_eq_zero t O fun c => hA.online_bounded σ c]
    exact le_rfl
  simpa using h

/-- Intermediate reduction step (not a standalone security theorem): junk-free pure-ROM
(`S = 0`) hiding from an assumed mask-point hitting bound, with no presampling or
`2 ^ (-slack)` term. -/
public theorem airom_saltedTcHide_zero_advice_le_of_hit_le {S P : ℕ} (t : ℕ) (m : R)
    (A : SaltedTCHideAdversary Salt G R S) (hS : S = 0) {ε : ℝ≥0}
    (hHit : ∀ (O : BitFixingOracle (SaltedTCDomain Salt G) R P) (σ : BitString S),
      Game.succProbability (bfromGame O (saltedTcHideHitExperiment t) (A.online σ)) ≤ ε) :
    Game.advantage (saltedTcHideRealGame t m A) (saltedTcHideIdealGame A) ≤ ε := by
  unfold saltedTcHideRealGame saltedTcHideIdealGame
  simpa using advantage_airomGame_le_of_advice_eq_zero (c := 1)
    (fun O B => by simpa using bfrom_saltedTcHide_le t m O B) A hHit hS

/-- Intermediate reduction step (not a standalone security theorem): balanced square-root
`(S, T)`-`AI-ROM` hiding obtained at the single balanced presampling budget
`P* := floor (sqrt (((S : R) + slack) * ((T + 1 : Nat) : R) * (|Salt| * |G|))) + 1`, from an
assumed mask-point hitting bound `hHit` at `P*`. -/
public theorem airom_saltedTcHide_balanced_of_hit_le {S T : ℕ} (t : ℕ) (m : R)
    (A : SaltedTCHideAdversary Salt G R S) (hA : A.IsQueryBounded T) {slack ε : ℝ}
    (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedTCDomain Salt G) R
        (⌊Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) *
          ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)))⌋₊ + 1))
      (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedTcHideHitExperiment t) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (saltedTcHideRealGame t m A) (saltedTcHideIdealGame A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) /
        ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ))) +
        1 / ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) + ε + (2 : ℝ) ^ (-slack) := by
  set SG : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)
  set num : ℝ := ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ)
  set P : ℕ := ⌊Real.sqrt (num * SG)⌋₊ + 1
  have hSG : 0 < SG := mul_pos (by exact_mod_cast Fintype.card_pos)
    (by exact_mod_cast Fintype.card_pos)
  have hnum : 0 < num := mul_pos (by positivity) (by positivity)
  have hsqrt_pos : 0 < Real.sqrt (num * SG) := Real.sqrt_pos.mpr (mul_pos hnum hSG)
  have hP_gt : Real.sqrt (num * SG) < (P : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one (Real.sqrt (num * SG))
  have hP_le : (P : ℝ) ≤ Real.sqrt (num * SG) + 1 := by
    have hf : (⌊Real.sqrt (num * SG)⌋₊ : ℝ) ≤ Real.sqrt (num * SG) :=
      Nat.floor_le hsqrt_pos.le
    push_cast [P]
    linarith
  have h1 := airom_saltedTcHide_le_of_hit_le (P := P) t m A hA (Nat.succ_pos _) hslack hHit
  have hterm1 : (P : ℝ) / SG ≤ Real.sqrt (num / SG) + 1 / SG := by
    refine (div_le_div_of_nonneg_right hP_le hSG.le).trans_eq ?_
    rw [add_div, Real.sqrt_mul hnum.le, Real.sqrt_div hnum.le]
    have hsqrt_SG : (Real.sqrt SG) ≠ 0 := (Real.sqrt_pos.mpr hSG).ne'
    have hsq : Real.sqrt SG * Real.sqrt SG = SG := Real.mul_self_sqrt hSG.le
    field_simp [hsqrt_SG, hSG.ne']
    rw [mul_add, mul_left_comm, hsq, mul_one]
  have hterm2 : 2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) ≤
      2 * Real.log 2 * Real.sqrt (num / SG) := by
    have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hdiv : num / (P : ℝ) ≤ Real.sqrt (num / SG) :=
      (div_le_div_of_nonneg_left hnum.le hsqrt_pos hP_gt.le).trans_eq <| by
        rw [Real.sqrt_mul hnum.le, Real.sqrt_div hnum.le]
        field_simp [(Real.sqrt_pos.mpr hnum).ne', (Real.sqrt_pos.mpr hSG).ne']
        rw [Real.sq_sqrt hnum.le]
    calc 2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)
        = 2 * Real.log 2 * (num / (P : ℝ)) := by simp only [num]; ring
      _ ≤ 2 * Real.log 2 * Real.sqrt (num / SG) := by gcongr
  linarith

/-- Intermediate reduction step (not a standalone security theorem): two-message IND-CPA
`(S, T)`-`AI-ROM` hiding for every `1 <= P` and `0 < slack`, from an assumed mask-point hitting
bound `hHit`. -/
public theorem airom_saltedTcHideCpa_le_of_hit_le {S T P : ℕ} (t : ℕ) (m₀ m₁ : R)
    (A : SaltedTCHideAdversary Salt G R S) (hA : A.IsQueryBounded T) (hP : 1 ≤ P)
    {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedTCDomain Salt G) R P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedTcHideHitExperiment t) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (saltedTcHideRealGame t m₀ A) (saltedTcHideRealGame t m₁ A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) + 2 * ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedTcHideRealExperiment t m₀)
    (saltedTcHideRealExperiment t m₁)
    (fun _ hB => isQueryBounded_saltedTcHideRealExperiment t m₀ hB)
    (fun _ hB => isQueryBounded_saltedTcHideRealExperiment t m₁ hB)
    A hA hP hslack fun O σ =>
      (bfrom_saltedTcHideCpa_le t m₀ m₁ O (A.online σ)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hHit O σ) (by norm_num)))

end Concrete

/-! ### Asymptotic `AI-ROM` Hiding -/

section Asymptotic

variable {Salt G R : ℕ → Type} {S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, CommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, AddCommGroup (R n)] [∀ n, Fintype (R n)]

/-- Intermediate reduction step (not a standalone security theorem): asymptotic `AI-ROM` hiding
along the polynomial-factor bit-fixing budget family
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)`, from assumed `Filter.Eventually`
mask-point hitting bounds `hHit` by a family of negligible functions indexed by `d`. Requires only
polynomially bounded `T` and negligible `S n / (|Salt n| * |G n|)`. -/
public theorem negligible_airom_saltedTcHide_of_hit_le (t : ℕ → ℕ) (m : ∀ n, R n)
    (hT : PolynomiallyBounded T)
    (hSG : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (G n) : ℝ≥0)))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedTCHideAdversary (Salt n) (G n) (R n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedTCDomain (Salt n) (G n)) (R n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedTcHideHitExperiment (t n)) ((A n).online σ)) ≤
          ε d n) :
    Negligible fun n =>
      Game.advantage (saltedTcHideRealGame (t n) (m n) (A n)) (saltedTcHideIdealGame (A n)) := by
  refine negligible_of_airom_poly (T_exp := fun n => T n + 1) (c := 1)
    (by fun_prop) (fun _ => by positivity) hSG hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hHit d] with n hHitn hS
    simpa only [NNReal.coe_one, one_mul] using
      NNReal.coe_le_coe.mpr (airom_saltedTcHide_zero_advice_le_of_hit_le (t n) (m n) (A n) hS hHitn)
  · filter_upwards [hA, hHit d] with n hAn hHitn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [NNReal.coe_one, one_mul, NNReal.coe_mul, NNReal.coe_natCast] using
      airom_saltedTcHide_le_of_hit_le (t n) (m n) (A n) hAn hP (slack := ((n + 1 : ℕ) : ℝ))
        (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hHitn O σ)

end Asymptotic

end Cslib.Crypto.AIROM
