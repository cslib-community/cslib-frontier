/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Soundness
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# `AI-ROM`, Pure-ROM, and Asymptotic Soundness Bounds + Negative Witnesses

Lifts `bfrom_saltedConfirmerConfirmSound_le` and `bfrom_saltedConfirmerDisavowSound_le` to
unconditional `(S, T)`-`AI-ROM` bounds, junk-free `S = 0` pure-ROM specializations
(`(T + 1) / |F|`), and sharp `Filter.Eventually` `Negligible` lifts requiring only
`PolynomiallyBounded T`, `Negligible (S n / |Salt n|)`, and `Negligible (1 / |F n|)` (with no
`2 ^ n <= |Salt n|` assumption). Also provides tight `1 / |F|` negative witnesses and closed
`T = 1` non-vacuity witnesses for both soundness games.

## Main results

* `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerConfirmSound_le`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerConfirmSound_le_two`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerConfirmSound_zero_le`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.negligible_airom_saltedConfirmerConfirmSound`:
  confirmation soundness in `AI-ROM`, pure-ROM, and asymptotic `Negligible` form.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerDisavowSound_le`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerDisavowSound_le_two`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerDisavowSound_zero_le`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.negligible_airom_saltedConfirmerDisavowSound`:
  disavowal soundness in `AI-ROM`, pure-ROM, and asymptotic `Negligible` form.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.confirmSoundGuessAdversary`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.disavowSoundGuessAdversary`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.succProbability_confirmSoundGuess_eq`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.succProbability_disavowSoundGuess_eq`: tight `1 / |F|`
  negative witnesses for both soundness games.
-/

namespace Cslib.Crypto.AIROM.SaltedConfirmerSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal

/-! ### Concrete `AI-ROM` and Pure-ROM (`S = 0`) Soundness -/

section ConcreteSoundness

variable {F G₀ G₁ Gₜ Salt M : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

omit [DecidableEq Salt] in
private theorem sound_two_of_exp {S T P : ℕ} {p slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ))
    (hexp : 1 ≤ P →
      p ≤ Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) *
            ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
          (2 : ℝ) ^ (-slack)) :
    p ≤ 2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
      (2 : ℝ) ^ (-slack) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (by positivity) hregime
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h2 : Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) ≤ 2 :=
    (Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))).trans_eq (Real.exp_log two_pos)
  exact (hexp (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos)).trans
    (add_le_add (mul_le_mul_of_nonneg_right h2 (by positivity)) le_rfl)

omit [Module F G₀] [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ]
  [Nonempty Salt] in
private theorem sound_zero_of_bfrom {Out : Type} {T : ℕ}
    (exp : (ConfirmerSoundChallenge Salt F →
        ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Out) →
      ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool)
    (A : AIROMAdversary (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) 0
      (ConfirmerSoundChallenge Salt F) Out)
    (hb : (Game.succProbability (bfromGame (⟨∅, le_rfl, fun _ => (0, 0)⟩ :
        BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) 0) exp
        (A.online Fin.elim0)) : ℝ) ≤
      ((0 : ℕ) : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) :
    (Game.succProbability (airomGame exp A) : ℝ) ≤ ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  rw [airomGame_zero_advice_eq_bfromGame (P := 0) exp A (fun _ => (0, 0)) Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using hb

/-- **Unconditional `AI-ROM` Confirmation Soundness (exponential form).** -/
public theorem airom_saltedConfirmerConfirmSound_le {S T P : ℕ} {g₀ : G₀} (hg₀ : g₀ ≠ 0)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : ConfirmSoundAdversary Salt G₀ G₁ Gₜ M F S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedConfirmerConfirmSoundGame g₀ pair g₁ A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedConfirmerConfirmSoundExp g₀ pair g₁)
    (fun _ hB => isQueryBounded_saltedConfirmerConfirmSoundExp g₀ pair g₁ hB) A hA hP hslack
    fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedConfirmerConfirmSound_le hg₀ pair g₁ O (A.online σ) (hA.online_bounded σ)

/-- **Unconditional `AI-ROM` Confirmation Soundness (factor-2 regime).** -/
public theorem airom_saltedConfirmerConfirmSound_le_two {S T P : ℕ} {g₀ : G₀} (hg₀ : g₀ ≠ 0)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : ConfirmSoundAdversary Salt G₀ G₁ Gₜ M F S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedConfirmerConfirmSoundGame g₀ pair g₁ A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  sound_two_of_exp (Salt := Salt) (F := F) hslack hregime fun hP =>
    airom_saltedConfirmerConfirmSound_le hg₀ pair g₁ A hA hP hslack

/-- **Junk-free pure-ROM (`S = 0`) Confirmation Soundness.** -/
public theorem airom_saltedConfirmerConfirmSound_zero_le {T : ℕ} {g₀ : G₀} (hg₀ : g₀ ≠ 0)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : ConfirmSoundAdversary Salt G₀ G₁ Gₜ M F 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedConfirmerConfirmSoundGame g₀ pair g₁ A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
  sound_zero_of_bfrom _ A (bfrom_saltedConfirmerConfirmSound_le (P := 0) hg₀ pair g₁
    ⟨∅, le_rfl, fun _ => (0, 0)⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0))

/-- **Unconditional `AI-ROM` Disavowal Soundness (exponential form).** -/
public theorem airom_saltedConfirmerDisavowSound_le {S T P : ℕ} {g₀ : G₀} (hg₀ : g₀ ≠ 0)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : DisavowSoundAdversary Salt G₀ G₁ Gₜ M F S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedConfirmerDisavowSoundGame g₀ pair g₁ A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedConfirmerDisavowSoundExp g₀ pair g₁)
    (fun _ hB => isQueryBounded_saltedConfirmerDisavowSoundExp g₀ pair g₁ hB) A hA hP hslack
    fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedConfirmerDisavowSound_le hg₀ pair g₁ O (A.online σ) (hA.online_bounded σ)

/-- **Unconditional `AI-ROM` Disavowal Soundness (factor-2 regime).** -/
public theorem airom_saltedConfirmerDisavowSound_le_two {S T P : ℕ} {g₀ : G₀} (hg₀ : g₀ ≠ 0)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : DisavowSoundAdversary Salt G₀ G₁ Gₜ M F S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedConfirmerDisavowSoundGame g₀ pair g₁ A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  sound_two_of_exp (Salt := Salt) (F := F) hslack hregime fun hP =>
    airom_saltedConfirmerDisavowSound_le hg₀ pair g₁ A hA hP hslack

/-- **Junk-free pure-ROM (`S = 0`) Disavowal Soundness.** -/
public theorem airom_saltedConfirmerDisavowSound_zero_le {T : ℕ} {g₀ : G₀} (hg₀ : g₀ ≠ 0)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : DisavowSoundAdversary Salt G₀ G₁ Gₜ M F 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedConfirmerDisavowSoundGame g₀ pair g₁ A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
  sound_zero_of_bfrom _ A (bfrom_saltedConfirmerDisavowSound_le (P := 0) hg₀ pair g₁
    ⟨∅, le_rfl, fun _ => (0, 0)⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0))

end ConcreteSoundness

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Soundness Lifts -/

section AsymptoticSoundness

private theorem negligible_of_airom_sound_cases {Salt F : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Fintype (F n)] {S T : ℕ → ℕ} {g : ℕ → Game}
    (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hF : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0))
    (hzero : ∀ᶠ n in Filter.atTop, S n = 0 →
      (Game.succProbability (g n) : ℝ) ≤ ((T n + 1 : ℕ) : ℝ) / (Fintype.card (F n) : ℝ))
    (hpos : ∀ᶠ n in Filter.atTop,
      ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 2 : ℕ) : ℝ) ≤
        (((S n + (n + 1)) * (T n + 2) : ℕ) : ℝ) →
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((((S n + (n + 1)) * (T n + 2) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) +
          ((T n + 1 : ℕ) : ℝ) / (Fintype.card (F n) : ℝ)) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible fun n => Game.succProbability (g n) := by
  let polyS : ℕ → ℕ := fun n => (n + 2) * (T n + 2)
  let polyF : ℕ → ℕ := fun n => T n + 1
  have hpolyS : PolynomiallyBounded polyS := by fun_prop
  have hpolyF : PolynomiallyBounded polyF := by fun_prop
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (polyF n : ℝ) * ((1 : ℝ) / (Fintype.card (F n) : ℝ))) +
          ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hzero, hpos] with n hz hp
    by_cases hS : S n = 0
    · have hb := hz hS
      have hnn1 : 0 ≤ (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) := by positivity
      have hnn2 : 0 ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
      have hnn3 : 0 ≤ (polyF n : ℝ) * ((1 : ℝ) / (Fintype.card (F n) : ℝ)) := by positivity
      simp only [polyF, mul_one_div] at hnn3 ⊢
      linarith
    · have hb := hp (by exact_mod_cast (le_rfl : (S n + (n + 1)) * (T n + 2) ≤ _))
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
      have hS1 : 1 ≤ S n := Nat.one_le_iff_ne_zero.mpr hS
      have hdiv : (((S n + (n + 1)) * (T n + 2) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) ≤
          (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (Nat.mul_le_mul_right (T n + 2)
            (show S n + (n + 1) ≤ (n + 2) * S n by nlinarith)).trans_eq (by
              dsimp only [polyS]
              ring))
          (Nat.cast_nonneg _)
      simp only [polyF, mul_one_div]
      linarith
  negligible eventually hle

private theorem confirmSound_eq_zero_advice {F G₀ G₁ Gₜ Salt M : Type}
    [Field F] [Fintype F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    {S T : ℕ} (hS : S = 0) {g₀ : G₀} (hg₀ : g₀ ≠ 0) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : ConfirmSoundAdversary Salt G₀ G₁ Gₜ M F S) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedConfirmerConfirmSoundGame g₀ pair g₁ A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  subst hS
  exact airom_saltedConfirmerConfirmSound_zero_le hg₀ pair g₁ A hA

private theorem disavowSound_eq_zero_advice {F G₀ G₁ Gₜ Salt M : Type}
    [Field F] [Fintype F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    {S T : ℕ} (hS : S = 0) {g₀ : G₀} (hg₀ : g₀ ≠ 0) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : DisavowSoundAdversary Salt G₀ G₁ Gₜ M F S) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedConfirmerDisavowSoundGame g₀ pair g₁ A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  subst hS
  exact airom_saltedConfirmerDisavowSound_zero_le hg₀ pair g₁ A hA

variable {F G₀ G₁ Gₜ Salt M : ℕ → Type}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)]
  [∀ n, AddCommGroup (G₀ n)] [∀ n, Module (F n) (G₀ n)] [∀ n, Fintype (G₀ n)]
  [∀ n, DecidableEq (G₀ n)]
  [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (F n) (G₁ n)] [∀ n, Fintype (G₁ n)]
  [∀ n, DecidableEq (G₁ n)]
  [∀ n, AddCommGroup (Gₜ n)] [∀ n, Module (F n) (Gₜ n)] [∀ n, Fintype (Gₜ n)]
  [∀ n, DecidableEq (Gₜ n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]

/-- **Sharp Asymptotic `AI-ROM` Confirmation Soundness** (unconditional; requires only
`PolynomiallyBounded T`, `Negligible (S n / |Salt n|)`, and `Negligible (1 / |F n|)`, with no
`2 ^ n <= |Salt n|` assumption). -/
public theorem negligible_airom_saltedConfirmerConfirmSound {S T : ℕ → ℕ}
    (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hF : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0))
    (g₀ : ∀ n, G₀ n) (hg₀ : ∀ᶠ n in Filter.atTop, g₀ n ≠ 0)
    (pair : ∀ n, G₀ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n)
    (A : ∀ n, ConfirmSoundAdversary (Salt n) (G₀ n) (G₁ n) (Gₜ n) (M n) (F n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible fun n =>
      Game.succProbability (saltedConfirmerConfirmSoundGame (g₀ n) (pair n) (g₁ n) (A n)) :=
  negligible_of_airom_sound_cases (Salt := Salt) (F := F) hT hSalt hF
    (by
      filter_upwards [hg₀, hA] with n hgn hAn hS
      exact confirmSound_eq_zero_advice hS hgn (pair n) (g₁ n) (A n) hAn)
    (by
      filter_upwards [hg₀, hA] with n hgn hAn hreg
      exact airom_saltedConfirmerConfirmSound_le_two hgn (pair n) (g₁ n) (A n) hAn
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hreg)

/-- **Sharp Asymptotic `AI-ROM` Disavowal Soundness** (unconditional; requires only
`PolynomiallyBounded T`, `Negligible (S n / |Salt n|)`, and `Negligible (1 / |F n|)`, with no
`2 ^ n <= |Salt n|` assumption). -/
public theorem negligible_airom_saltedConfirmerDisavowSound {S T : ℕ → ℕ}
    (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hF : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0))
    (g₀ : ∀ n, G₀ n) (hg₀ : ∀ᶠ n in Filter.atTop, g₀ n ≠ 0)
    (pair : ∀ n, G₀ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n)
    (A : ∀ n, DisavowSoundAdversary (Salt n) (G₀ n) (G₁ n) (Gₜ n) (M n) (F n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible fun n =>
      Game.succProbability (saltedConfirmerDisavowSoundGame (g₀ n) (pair n) (g₁ n) (A n)) :=
  negligible_of_airom_sound_cases (Salt := Salt) (F := F) hT hSalt hF
    (by
      filter_upwards [hg₀, hA] with n hgn hAn hS
      exact disavowSound_eq_zero_advice hS hgn (pair n) (g₁ n) (A n) hAn)
    (by
      filter_upwards [hg₀, hA] with n hgn hAn hreg
      exact airom_saltedConfirmerDisavowSound_le_two hgn (pair n) (g₁ n) (A n) hAn
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hreg)

end AsymptoticSoundness

/-! ### Tight `1 / |F|` Negative Witnesses and Closed `T = 1` Non-Vacuity Witnesses -/

section Witnesses

variable {F G₀ G₁ Gₜ Salt M : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- Zero-query guessing adversary for `saltedConfirmerConfirmSoundGame`: outputs an invalid
signature `(a, 0, v0)` (`pair v0 g1 != 0`) and zero proof `(0, 0, 0)`, winning whenever the
confirmation RO challenge equals `0` (exact probability `1 / |F|`). -/
public def confirmSoundGuessAdversary (m0 : M) (v0 : G₀) :
    ConfirmSoundAdversary Salt G₀ G₁ Gₜ M F 0 where
  preprocess _ := Fin.elim0
  online _ c := pure ⟨0, m0, ⟨c.salt, 0, v0⟩, ⟨0, 0, 0⟩⟩

/-- Zero-query guessing adversary for `saltedConfirmerDisavowSoundGame`: outputs the always-valid
signature `(a, 0, 0)` under `pkS = 0` and proof `(d0, 0, 0, 0, 0)` (`d0 != 0`), winning whenever
the disavowal RO challenge equals `0` (exact probability `1 / |F|`). -/
public def disavowSoundGuessAdversary (m0 : M) (d0 : Gₜ) :
    DisavowSoundAdversary Salt G₀ G₁ Gₜ M F 0 where
  preprocess _ := Fin.elim0
  online _ c := pure ⟨0, m0, ⟨c.salt, 0, 0⟩, ⟨d0, 0, 0, 0, 0⟩⟩

omit [DecidableEq G₀] [Module F G₀] in
private theorem prob_uniform_snd_eq_zero {D : Type} [Fintype D] [DecidableEq D] [DecidableEq F]
    (d : D) :
    ((uniformOracle D (ConfirmerRoOut G₀ F)).bind fun H =>
      PMF.pure (decide ((H d).2 = 0))) true = (Fintype.card F : ENNReal)⁻¹ := by
  classical
  have h1 := Probability.PMF.bind_uniformOfFintype_pi_eval (ι := D) (α := ConfirmerRoOut G₀ F) d
    (fun p => PMF.pure (decide (p.2 = 0)))
  rw [uniformOracle, h1, PMF.bind_apply, tsum_fintype]
  have hcard : (Finset.univ.filter fun p : G₀ × F => p.2 = 0).card = Fintype.card G₀ := by
    have heq : (Finset.univ.filter fun p : G₀ × F => p.2 = 0) =
        Finset.univ.image (fun x : G₀ => (x, (0 : F))) := by
      ext ⟨x, c⟩
      simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, Finset.card_univ]
  have hsum : ∑ p : G₀ × F, (PMF.uniformOfFintype (G₀ × F) p) *
      PMF.pure (decide (p.2 = 0)) true =
      ((Finset.univ.filter fun p : G₀ × F => p.2 = 0).card : ENNReal) *
        (Fintype.card (G₀ × F) : ENNReal)⁻¹ := by
    simp only [PMF.pure_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
      PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, eq_comm (a := true),
      decide_eq_true_eq]
  rw [hsum, hcard, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp))
    (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]

omit [DecidableEq G₀] [Module F G₀] [DecidableEq Salt] in
private theorem prob_uniform_bind_salt_skC_snd_eq_zero {D : Type} [Fintype D] [DecidableEq D]
    [DecidableEq F] (d : Salt → F → D) :
    (Game.succProbability ((uniformOracle D (ConfirmerRoOut G₀ F)).bind fun H =>
      (PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype F).bind fun skC =>
      PMF.pure (decide ((H (d a skC)).2 = 0))) : ℝ) = 1 / (Fintype.card F : ℝ) := by
  have hgame : ((uniformOracle D (ConfirmerRoOut G₀ F)).bind fun H =>
      (PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype F).bind fun skC =>
      PMF.pure (decide ((H (d a skC)).2 = 0))) true = (Fintype.card F : ENNReal)⁻¹ := by
    rw [PMF.bind_comm, PMF.bind_apply]
    refine (tsum_congr fun a => congrArg _ ?_).trans (by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
    rw [PMF.bind_comm, PMF.bind_apply]
    refine (tsum_congr fun skC => congrArg _ ?_).trans (by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
    exact prob_uniform_snd_eq_zero (G₀ := G₀) (F := F) (d a skC)
  rw [Game.coe_succProbability, hgame, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- **Tight negative witness for confirmation soundness**: `confirmSoundGuessAdversary` wins
`saltedConfirmerConfirmSoundGame` with exact probability `1 / |F|` (whenever `pair v0 g1 != 0`).
-/
public theorem succProbability_confirmSoundGuess_eq (g₀ : G₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (m0 : M) {v0 : G₀} (hv0 : pair v0 g₁ ≠ 0) :
    (Game.succProbability (saltedConfirmerConfirmSoundGame (Salt := Salt) g₀ pair g₁
      (confirmSoundGuessAdversary m0 v0)) : ℝ) = 1 / (Fintype.card F : ℝ) := by
  classical
  have hiff (skC c : F) : (0 : Gₜ) ≠ pair v0 g₁ ∧ (0 : G₀) = c • (skC • g₀) ∧
      (0 : Gₜ) = c • pair v0 g₁ ↔ c = 0 := by
    refine ⟨fun ⟨_, _, ht⟩ => (smul_eq_zero.mp ht.symm).resolve_right hv0, ?_⟩
    rintro rfl
    exact ⟨hv0.symm, by simp, by simp⟩
  unfold saltedConfirmerConfirmSoundGame airomGame saltedConfirmerConfirmSoundExp
    confirmSoundGuessAdversary
  simp only [run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, confirmerPairU, map_zero, LinearMap.zero_apply,
    smul_zero, sub_zero, zero_smul, zero_add, true_and, hiff]
  convert prob_uniform_bind_salt_skC_snd_eq_zero (D := ConfirmerRoDomain Salt G₀ G₁ Gₜ M)
    (G₀ := G₀) (Salt := Salt) (F := F)
    (fun a skC => (a, ConfirmerRoTag.confirm ⟨0, skC • g₀, m0, 0, v0, 0, 0⟩))

/-- **Tight negative witness for disavowal soundness**: `disavowSoundGuessAdversary` wins
`saltedConfirmerDisavowSoundGame` with exact probability `1 / |F|` (whenever `d0 != 0`). -/
public theorem succProbability_disavowSoundGuess_eq (g₀ : G₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (m0 : M) {d0 : Gₜ} (hd0 : d0 ≠ 0) :
    (Game.succProbability (saltedConfirmerDisavowSoundGame (Salt := Salt) g₀ pair g₁
      (disavowSoundGuessAdversary m0 d0)) : ℝ) = 1 / (Fintype.card F : ℝ) := by
  classical
  have hiff (c : F) : d0 ≠ 0 ∧ (0 : Gₜ) = c • d0 ↔ c = 0 :=
    ⟨fun ⟨_, ht⟩ => (smul_eq_zero.mp ht.symm).resolve_right hd0, fun hc => ⟨hd0, by simp [hc]⟩⟩
  unfold saltedConfirmerDisavowSoundGame airomGame saltedConfirmerDisavowSoundExp
    disavowSoundGuessAdversary
  simp only [run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, confirmerPairU, map_zero, LinearMap.zero_apply,
    smul_zero, sub_zero, zero_smul, zero_add, true_and, hiff]
  convert prob_uniform_bind_salt_skC_snd_eq_zero (D := ConfirmerRoDomain Salt G₀ G₁ Gₜ M)
    (G₀ := G₀) (Salt := Salt) (F := F)
    (fun a skC => (a, ConfirmerRoTag.disavow ⟨0, skC • g₀, m0, 0, 0, d0, 0, 0⟩))

end Witnesses

/-- Concrete positive-probability negative witness (`= 1 / 17`) for
`saltedConfirmerConfirmSoundGame` on `ZMod 17`. -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    (Game.succProbability (saltedConfirmerConfirmSoundGame (Salt := Unit) (1 : ZMod 17)
      (LinearMap.mul (ZMod 17) (ZMod 17)) (1 : ZMod 17)
      (confirmSoundGuessAdversary () (1 : ZMod 17))) : ℝ) = 1 / 17 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  rw [succProbability_confirmSoundGuess_eq (1 : ZMod 17) (LinearMap.mul (ZMod 17) (ZMod 17))
    (1 : ZMod 17) () (by simp [one_ne_zero]), ZMod.card 17]
  norm_num

/-- Concrete positive-probability negative witness (`= 1 / 17`) for
`saltedConfirmerDisavowSoundGame` on `ZMod 17`. -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    (Game.succProbability (saltedConfirmerDisavowSoundGame (Salt := Unit) (1 : ZMod 17)
      (LinearMap.mul (ZMod 17) (ZMod 17)) (1 : ZMod 17)
      (disavowSoundGuessAdversary () (1 : ZMod 17))) : ℝ) = 1 / 17 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  rw [succProbability_disavowSoundGuess_eq (1 : ZMod 17) (LinearMap.mul (ZMod 17) (ZMod 17))
    (1 : ZMod 17) () one_ne_zero, ZMod.card 17]
  norm_num

/-- Closed `T = 1` concrete `AI-ROM` confirmation-soundness non-vacuity witness on `ZMod 257`
(`S = 4`, `T = 1`, `P = 24`, `slack = 4`, `Salt = BitString 16`, proving `< 1 / 8`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : ConfirmSoundAdversary (BitString 16) (ZMod 257) (ZMod 257) (ZMod 257) Unit
        (ZMod 257) 4 :=
      { preprocess := fun _ _ => false
        online := fun _ c => ProbOracleComp.query (c.salt, .msg ()) >>= fun _ =>
          pure ⟨0, (), ⟨c.salt, 0, 1⟩, ⟨0, 0, 0⟩⟩ }
    (Game.succProbability (saltedConfirmerConfirmSoundGame (1 : ZMod 257)
      (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) A) : ℝ) < 1 / 8 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have h := airom_saltedConfirmerConfirmSound_le_two (S := 4) (T := 1) (P := 24) (slack := 4)
    (one_ne_zero : (1 : ZMod 257) ≠ 0) (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0) (by norm_num) (by norm_num)
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, ZMod.card 257, h2pow] at h
  linarith

/-- Closed `T = 1` concrete `AI-ROM` disavowal-soundness non-vacuity witness on `ZMod 257`
(`S = 4`, `T = 1`, `P = 24`, `slack = 4`, `Salt = BitString 16`, proving `< 1 / 8`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : DisavowSoundAdversary (BitString 16) (ZMod 257) (ZMod 257) (ZMod 257) Unit
        (ZMod 257) 4 :=
      { preprocess := fun _ _ => false
        online := fun _ c => ProbOracleComp.query (c.salt, .msg ()) >>= fun _ =>
          pure ⟨0, (), ⟨c.salt, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩⟩ }
    (Game.succProbability (saltedConfirmerDisavowSoundGame (1 : ZMod 257)
      (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) A) : ℝ) < 1 / 8 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have h := airom_saltedConfirmerDisavowSound_le_two (S := 4) (T := 1) (P := 24) (slack := 4)
    (one_ne_zero : (1 : ZMod 257) ≠ 0) (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0) (by norm_num) (by norm_num)
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, ZMod.card 257, h2pow] at h
  linarith

end Cslib.Crypto.AIROM.SaltedConfirmerSig
