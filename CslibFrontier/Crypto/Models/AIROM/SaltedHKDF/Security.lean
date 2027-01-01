/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.Coupling
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Two-Stage HKDF `AI-ROM` and Asymptotic Security Bounds

This module lifts the two-hop concrete `(P, T)`-`BF-ROM` bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.BFROM` to `(S, T)`-`AI-ROM` distinguishing bounds
(averaged over an arbitrary source distribution `ikmDist : PMF IKM`) by reusing the `PMF`-mixed
bit-fixing presampling theorem from `CslibFrontier.Crypto.Models.AIROM.Core`.

It provides a direct `S = 0` bound with no salt or slack overhead, exponential, linear, and
balanced square-root `(S, T)`-`AI-ROM` bounds, uniform-`IKM` specializations, and a sharp
asymptotic `Negligible` corollary requiring no lower bound on `|Salt n|` (splitting `S n = 0`
from `1 <= S n`).

## Main results

* `Cslib.Crypto.AIROM.airom_saltedHkdf_zero_advice_le`: direct `S = 0` `AI-ROM` bound.
* `Cslib.Crypto.AIROM.airom_saltedHkdf_exp_le`: exponential-form `(S, T)`-`AI-ROM` bound.
* `Cslib.Crypto.AIROM.airom_saltedHkdf_le`: linear `(S, T)`-`AI-ROM` bound.
* `Cslib.Crypto.AIROM.airom_saltedHkdf_le_sqrt`: balanced square-root `(S, T)`-`AI-ROM` bound.
* `Cslib.Crypto.AIROM.airom_saltedHkdf_uniform_le`: linear `(S, T)`-`AI-ROM` bound for uniform
  `IKM`.
* `Cslib.Crypto.AIROM.negligible_airom_saltedHkdf`: sharp asymptotic `Negligible` corollary without
  a salt-size lower bound.
* `Cslib.Crypto.AIROM.negligible_airom_saltedHkdf_uniform`: specialization to uniform `IKM`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### `AI-ROM` Bounds (Zero-Advice, Linear, Exponential, and Balanced Square-Root) -/

section AIROMBounds

variable {Salt IKM Info Key : Type} {S L P T : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype IKM] [Nonempty IKM] [DecidableEq IKM]
  [Fintype Info] [DecidableEq Info]
  [Fintype Key] [Nonempty Key] [DecidableEq Key]

omit [Nonempty IKM] in
/-- Direct `S = 0` `AI-ROM` salted HKDF bound with zero salt or presampling overhead. -/
public theorem airom_saltedHkdf_zero_advice_le
    (ikmDist : PMF IKM) {pmax : ℝ} (hmax : ∀ x : IKM, Pr[ikmDist, {x}] ≤ pmax)
    (info : Info)
    (A : AIROMAdversary (SaltedHKDFDomain Salt IKM Info Key L) Key 0
      (Salt × (Fin L → Key)) Bool)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedHkdfRealGame ikmDist info A) (saltedHkdfIdealGame A) : ℝ) ≤
      (T : ℝ) * pmax + (T : ℝ) / (Fintype.card Key : ℝ) := by
  let O0 : BitFixingOracle (SaltedHKDFDomain Salt IKM Info Key L) Key 0 :=
    ⟨∅, le_rfl, fun _ => Classical.choice ‹Nonempty Key›⟩
  let σ0 : BitString 0 := fun i => Fin.elim0 i
  have hO0 := emptyOracle_toPMF_eq_uniform
    (D := SaltedHKDFDomain Salt IKM Info Key L) (fun _ => Classical.choice ‹Nonempty Key›)
  have hσ (H : SaltedHKDFDomain Salt IKM Info Key L → Key) : A.preprocess H = σ0 := by
    funext i
    exact Fin.elim0 i
  have hreal : saltedHkdfRealGame ikmDist info A =
      bfromSaltedHkdfRealGame O0 ikmDist info (A.online σ0) := by
    simp only [saltedHkdfRealGame, bfromSaltedHkdfRealGame, airomGame, hσ, bfromGame,
      evalAgainstOracle]
    rw [hO0]
  have hideal : saltedHkdfIdealGame A = bfromGame O0 saltedHkdfIdealExp (A.online σ0) := by
    simp only [saltedHkdfIdealGame, airomGame, hσ, bfromGame, evalAgainstOracle]
    rw [hO0]
  rw [hreal, hideal]
  simpa using bfrom_saltedHkdf_le O0 ikmDist hmax info (A.online σ0) (hA.online_bounded σ0)

omit [Nonempty IKM] in
/-- Exponential-form `(S, T)`-`AI-ROM` salted HKDF distinguishing bound. -/
public theorem airom_saltedHkdf_exp_le
    (ikmDist : PMF IKM) {pmax : ℝ} (hmax : ∀ x : IKM, Pr[ikmDist, {x}] ≤ pmax)
    (info : Info)
    (A : AIROMAdversary (SaltedHKDFDomain Salt IKM Info Key L) Key S
      (Salt × (Fin L → Key)) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedHkdfRealGame ikmDist info A) (saltedHkdfIdealGame A) : ℝ) ≤
      ((P : ℝ) * pmax / (Fintype.card Salt : ℝ) + (T : ℝ) * pmax +
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)) +
          (T : ℝ) / (Fintype.card Key : ℝ)) +
        2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) *
          ((T + L + 1 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_pmf_distinguish_exp_of_le ikmDist (fun ikm => saltedHkdfRealExp ikm info)
    saltedHkdfIdealExp
    (fun ikm _ hB => isQueryBounded_saltedHkdfRealExp ikm info hB)
    (fun _ hB => (isQueryBounded_saltedHkdfIdealExp hB).mono (by omega))
    A hA hP hslack fun O σ => bfrom_saltedHkdf_le O ikmDist hmax info (A.online σ)
      (hA.online_bounded σ)

omit [Nonempty IKM] in
/-- Linear `(S, T)`-`AI-ROM` salted HKDF distinguishing bound. -/
public theorem airom_saltedHkdf_le
    (ikmDist : PMF IKM) {pmax : ℝ} (hmax : ∀ x : IKM, Pr[ikmDist, {x}] ≤ pmax)
    (info : Info)
    (A : AIROMAdversary (SaltedHKDFDomain Salt IKM Info Key L) Key S
      (Salt × (Fin L → Key)) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedHkdfRealGame ikmDist info A) (saltedHkdfIdealGame A) : ℝ) ≤
      ((P : ℝ) * pmax / (Fintype.card Salt : ℝ) + (T : ℝ) * pmax +
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)) +
          (T : ℝ) / (Fintype.card Key : ℝ)) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + L + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  have h1 := airom_saltedHkdf_exp_le ikmDist hmax info A hA hP hslack
  have h2 := Real.add_one_le_exp
    (-(Real.log 2 * ((S : ℝ) + slack) * ((T + L + 1 : ℕ) : ℝ) / (P : ℝ)))
  have h3 : 2 * (Real.log 2 * ((S : ℝ) + slack) * ((T + L + 1 : ℕ) : ℝ) / (P : ℝ)) =
      2 * Real.log 2 * ((S : ℝ) + slack) * ((T + L + 1 : ℕ) : ℝ) / (P : ℝ) := by ring
  linarith

/-- Balanced square-root `(S, T)`-`AI-ROM` salted HKDF distinguishing bound, optimizing `P` to
balance `P * (pmax + 1 / |Key|) / |Salt|` against `2 * log 2 * (S + slack) * (T + L + 1) / P`. -/
public theorem airom_saltedHkdf_le_sqrt
    (ikmDist : PMF IKM) {pmax : ℝ} (hmax : ∀ x : IKM, Pr[ikmDist, {x}] ≤ pmax)
    (info : Info)
    (A : AIROMAdversary (SaltedHKDFDomain Salt IKM Info Key L) Key S
      (Salt × (Fin L → Key)) Bool)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let q : ℝ := pmax + 1 / (Fintype.card Key : ℝ)
    let T_exp : ℝ := ((T + L + 1 : ℕ) : ℝ)
    (Game.advantage (saltedHkdfRealGame ikmDist info A) (saltedHkdfIdealGame A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp * q / (Fintype.card Salt : ℝ)) +
        q / (Fintype.card Salt : ℝ) + (T : ℝ) * q + (2 : ℝ) ^ (-slack) := by
  intro q T_exp
  have hpmax_nn : 0 ≤ pmax := by
    have h0 := hmax (Classical.choice ‹Nonempty IKM›)
    change (ikmDist.toOuterMeasure {Classical.choice ‹Nonempty IKM›}).toReal ≤ pmax at h0
    rw [PMF.toOuterMeasure_apply_singleton] at h0
    exact ENNReal.toReal_nonneg.trans h0
  have hSalt_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hKey_pos : (0 : ℝ) < Fintype.card Key := by exact_mod_cast Fintype.card_pos (α := Key)
  have hq_pos : 0 < q := by
    dsimp only [q]
    positivity
  set num : ℝ := ((S : ℝ) + slack) * T_exp
  set α : ℝ := q / (Fintype.card Salt : ℝ)
  have hα_pos : 0 < α := by positivity
  have hnum_pos : 0 < num := by positivity
  set P₀ : ℕ := max 1 (Nat.ceil (Real.sqrt (num / α)))
  have h1 := airom_saltedHkdf_le ikmDist hmax info A hA (P := P₀) (le_max_left _ _) hslack
  have hP_ge : Real.sqrt (num / α) ≤ (P₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hP_le : (P₀ : ℝ) ≤ Real.sqrt (num / α) + 1 := by
    have hcast : (P₀ : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (num / α)) : ℝ) := by simp [P₀]
    rw [hcast]
    exact max_le (by linarith [Real.sqrt_nonneg (num / α)])
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have hrad_eq : num * α = ((S : ℝ) + slack) * T_exp * q / (Fintype.card Salt : ℝ) := by
    dsimp only [num, α]
    ring
  have ht1 : (P₀ : ℝ) * α ≤ Real.sqrt (num * α) + α := by
    refine (mul_le_mul_of_nonneg_right hP_le hα_pos.le).trans_eq ?_
    rw [add_mul, one_mul, Real.sqrt_div hnum_pos.le, Real.sqrt_mul hnum_pos.le]
    have hs := Real.sqrt_pos.mpr hα_pos
    field_simp [hs.ne']
    nlinarith [Real.sq_sqrt hα_pos.le, Real.sqrt_nonneg num]
  have ht2 : num / (P₀ : ℝ) ≤ Real.sqrt (num * α) := by
    refine (div_le_div_of_nonneg_left hnum_pos.le
      (Real.sqrt_pos.mpr (div_pos hnum_pos hα_pos)) hP_ge).trans_eq ?_
    rw [Real.sqrt_div hnum_pos.le, Real.sqrt_mul hnum_pos.le]
    have hs1 := Real.sqrt_pos.mpr hnum_pos
    have hs2 := Real.sqrt_pos.mpr hα_pos
    field_simp [hs1.ne', hs2.ne']
    rw [Real.sq_sqrt hnum_pos.le]
  have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hrew : (P₀ : ℝ) * pmax / (Fintype.card Salt : ℝ) + (T : ℝ) * pmax +
      (P₀ : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)) +
      (T : ℝ) / (Fintype.card Key : ℝ) = (P₀ : ℝ) * α + (T : ℝ) * q := by
    dsimp only [α, q]
    ring
  have hrew2 : 2 * Real.log 2 * ((S : ℝ) + slack) * ((T + L + 1 : ℕ) : ℝ) / (P₀ : ℝ) =
      2 * Real.log 2 * (num / (P₀ : ℝ)) := by
    dsimp only [num, T_exp]
    ring
  rw [← hrad_eq]
  linarith [mul_le_mul_of_nonneg_left ht2 (by linarith : 0 ≤ 2 * Real.log 2)]

/-- Linear `(S, T)`-`AI-ROM` bound specialized to uniformly random `IKM`. -/
public theorem airom_saltedHkdf_uniform_le (info : Info)
    (A : AIROMAdversary (SaltedHKDFDomain Salt IKM Info Key L) Key S
      (Salt × (Fin L → Key)) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedHkdfRealGame (PMF.uniformOfFintype IKM) info A)
      (saltedHkdfIdealGame A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ)) +
          (T : ℝ) / (Fintype.card IKM : ℝ) +
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)) +
          (T : ℝ) / (Fintype.card Key : ℝ)) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + L + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  have h := airom_saltedHkdf_le (PMF.uniformOfFintype IKM)
    (pmax := (Fintype.card IKM : ℝ)⁻¹)
    (fun x => by
      rw [PMF.toOuterMeasure_apply_singleton, Probability.PMF.uniformOfFintype_apply_toReal])
    info A hA hP hslack
  refine h.trans_eq ?_
  ring

end AIROMBounds

/-! ### Sharp Asymptotic `AI-ROM` Security -/

private theorem airom_hkdf_asymp_step {Salt IKM Info Key : Type} {S T L n : ℕ} {pmax : ℝ≥0}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype IKM] [Nonempty IKM] [DecidableEq IKM]
    [Fintype Info] [DecidableEq Info]
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    (ikmDist : PMF IKM) (info : Info)
    (hmax : ∀ x : IKM, Pr[ikmDist, {x}] ≤ (pmax : ℝ))
    (hKey : 2 ^ n ≤ Fintype.card Key)
    (A : AIROMAdversary (SaltedHKDFDomain Salt IKM Info Key L) Key S
      (Salt × (Fin L → Key)) Bool)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedHkdfRealGame ikmDist info A) (saltedHkdfIdealGame A) : ℝ) ≤
      3 * Real.sqrt ((((n + 2) * (T + L + 1) : ℕ) : ℝ) *
          ((S : ℝ) * (pmax : ℝ) / (Fintype.card Salt : ℝ) +
            (S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)))) +
        ((T + 1 : ℕ) : ℝ) * ((pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹) +
        ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hK_le : 1 / (Fintype.card Key : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast hKey)
  have hSalt_ge : (1 : ℝ) ≤ (Fintype.card Salt : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Salt)
  by_cases hS0 : S = 0
  · subst hS0
    have hb := airom_saltedHkdf_zero_advice_le ikmDist hmax info A hA
    have h1 : (T : ℝ) / (Fintype.card Key : ℝ) ≤ (T : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hK_le (by positivity)
    have h2 : (T : ℝ) * ((pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹) ≤
        ((T + 1 : ℕ) : ℝ) * ((pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹) := by
      gcongr
      linarith
    have hnn1 : 0 ≤ 3 * Real.sqrt ((((n + 2) * (T + L + 1) : ℕ) : ℝ) *
        ((0 : ℝ) * (pmax : ℝ) / (Fintype.card Salt : ℝ) +
          (0 : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)))) := by positivity
    have hnn2 : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
    simpa only [Nat.cast_zero] using show _ ≤ _ by linarith
  · have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
    have hb := airom_saltedHkdf_le_sqrt ikmDist hmax info A hA
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    dsimp only at hb
    have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hslack_le : (S : ℝ) + ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * (S : ℝ) := by
      push_cast
      nlinarith
    have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + L + 1 : ℕ) : ℝ) *
          ((pmax : ℝ) + 1 / (Fintype.card Key : ℝ)) / (Fintype.card Salt : ℝ) ≤
        (((n + 2) * (T + L + 1) : ℕ) : ℝ) *
          ((S : ℝ) * (pmax : ℝ) / (Fintype.card Salt : ℝ) +
            (S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ))) := by
      calc _ ≤ (((n + 2 : ℕ) : ℝ) * (S : ℝ)) * ((T + L + 1 : ℕ) : ℝ) *
              ((pmax : ℝ) + 1 / (Fintype.card Key : ℝ)) / (Fintype.card Salt : ℝ) := by gcongr
        _ = _ := by
            push_cast
            ring
    have ht_sqrt := mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
    have hq_le : (pmax : ℝ) + 1 / (Fintype.card Key : ℝ) ≤ (pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹ := by
      linarith
    have ht_div : ((pmax : ℝ) + 1 / (Fintype.card Key : ℝ)) / (Fintype.card Salt : ℝ) ≤
        (pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹ := (div_le_self (by positivity) hSalt_ge).trans hq_le
    have ht_T : (T : ℝ) * ((pmax : ℝ) + 1 / (Fintype.card Key : ℝ)) ≤
        (T : ℝ) * ((pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹) := mul_le_mul_of_nonneg_left hq_le (by positivity)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hcomb : (pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹ + (T : ℝ) * ((pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹) =
        ((T + 1 : ℕ) : ℝ) * ((pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹) := by
      push_cast
      ring
    linarith

/-- **Asymptotic `AI-ROM` Salted HKDF Security.** For polynomially bounded adversary queries `T`
and block count `L`, negligible source max-weight `pmax`, `2 ^ n <= |Key n|`, and negligible
`S n * pmax n / |Salt n|` and `S n / (|Salt n| * |Key n|)`, every `(S n, T n)`-`AI-ROM` adversary
has negligible distinguishing advantage between real two-stage HKDF and uniform
`Fin (L n) -> Key n`.
No lower bound on `|Salt n|` is required: the proof splits `S n = 0` (direct `P = 0` bound) from
`1 <= S n` (absorbing `slack = n + 1` into `(n + 2) * S n`). -/
public theorem negligible_airom_saltedHkdf
    {Salt IKM Info Key : ℕ → Type} {S T L : ℕ → ℕ} {pmax : ℕ → ℝ≥0}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (IKM n)] [∀ n, Nonempty (IKM n)] [∀ n, DecidableEq (IKM n)]
    [∀ n, Fintype (Info n)] [∀ n, DecidableEq (Info n)]
    [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)] [∀ n, DecidableEq (Key n)]
    (ikmDist : ∀ n, PMF (IKM n)) (info : ∀ n, Info n)
    (hmax : ∀ᶠ n in Filter.atTop, ∀ x : IKM n, Pr[ikmDist n, {x}] ≤ (pmax n : ℝ))
    (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hpmax : Negligible pmax)
    (hKey : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Key n))
    (hSpmax : Negligible (fun n => (S n : ℝ≥0) * pmax n / (Fintype.card (Salt n) : ℝ≥0)))
    (hSKey : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Key n) : ℝ≥0))))
    (A : ∀ n, AIROMAdversary (SaltedHKDFDomain (Salt n) (IKM n) (Info n) (Key n) (L n))
      (Key n) (S n) (Salt n × (Fin (L n) → Key n)) Bool)
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage
      (saltedHkdfRealGame (ikmDist n) (info n) (A n))
      (saltedHkdfIdealGame (A n))) := by
  let poly : ℕ → ℕ := fun n => (n + 2) * (T n + L n + 1)
  let polyT : ℕ → ℕ := fun n => T n + 1
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.id.add (.const 2)).mul ((hT.add hL).add (.const 1))
  have hpolyT : PolynomiallyBounded polyT := hT.add (.const 1)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedHkdfRealGame (ikmDist n) (info n) (A n))
        (saltedHkdfIdealGame (A n)) : ℝ) ≤
      3 * Real.sqrt ((poly n : ℝ) *
          ((S n : ℝ) * (pmax n : ℝ) / (Fintype.card (Salt n) : ℝ) +
            (S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Key n) : ℝ)))) +
        (polyT n : ℝ) * ((pmax n : ℝ) + ((2 : ℝ) ^ n)⁻¹) +
        ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hmax, hKey] with n hmaxn hKeyn
    exact airom_hkdf_asymp_step (ikmDist n) (info n) hmaxn hKeyn (A n) (hA n)
  have hSKey' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (Key n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSKey
  negligible eventually hle

/-- Asymptotic `AI-ROM` salted HKDF security specialized to uniformly random `IKM`. -/
public theorem negligible_airom_saltedHkdf_uniform
    {Salt IKM Info Key : ℕ → Type} {S T L : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (IKM n)] [∀ n, Nonempty (IKM n)] [∀ n, DecidableEq (IKM n)]
    [∀ n, Fintype (Info n)] [∀ n, DecidableEq (Info n)]
    [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)] [∀ n, DecidableEq (Key n)]
    (info : ∀ n, Info n)
    (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hIKM : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (IKM n))
    (hKey : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Key n))
    (hSIKM : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (IKM n) : ℝ≥0))))
    (hSKey : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Key n) : ℝ≥0))))
    (A : ∀ n, AIROMAdversary (SaltedHKDFDomain (Salt n) (IKM n) (Info n) (Key n) (L n))
      (Key n) (S n) (Salt n × (Fin (L n) → Key n)) Bool)
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage
      (saltedHkdfRealGame (PMF.uniformOfFintype (IKM n)) (info n) (A n))
      (saltedHkdfIdealGame (A n))) := by
  have hpmax : Negligible (fun n => (Fintype.card (IKM n) : ℝ≥0)⁻¹) := by
    have hle : ∀ᶠ n in Filter.atTop,
        ((Fintype.card (IKM n) : ℝ≥0)⁻¹ : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by
      filter_upwards [hIKM] with n hn
      exact_mod_cast inv_anti₀ (by positivity : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n)
        (by exact_mod_cast hn : (2 : ℝ≥0) ^ n ≤ (Fintype.card (IKM n) : ℝ≥0))
    negligible eventually hle
  have hSpmax : Negligible (fun n => (S n : ℝ≥0) * (Fintype.card (IKM n) : ℝ≥0)⁻¹ /
      (Fintype.card (Salt n) : ℝ≥0)) := by
    convert hSIKM using 1
    funext n
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, mul_assoc,
      mul_comm (Fintype.card (IKM n) : ℝ≥0)⁻¹]
  exact negligible_airom_saltedHkdf (fun n => PMF.uniformOfFintype (IKM n)) info
    (.of_forall fun n x => by
      rw [PMF.toOuterMeasure_apply_singleton, Probability.PMF.uniformOfFintype_apply_toReal,
        NNReal.coe_inv, NNReal.coe_natCast])
    hT hL hpmax hKey hSpmax hSKey A hA

end Cslib.Crypto.AIROM
