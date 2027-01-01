/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Defs
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.KeyRecovery
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Symmetric Forward-Secure Signatures (MACs) in the `AI-ROM`

This module lifts the `BF-ROM` past-epoch unforgeability and epoch-key forward-secrecy bounds for
the symmetric (secret-key / MAC-style, verified under the past epoch secret key `sk_i`)
forward-secure signature scheme to `(S, T)`-`AI-ROM` adversaries with `S` bits of oracle-dependent
advice, via the search presampling theorems `Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le` and
`Cslib.Crypto.AIROM.airom_to_bfrom_search_two_of_le`, and derives asymptotic `Negligible`
statements via `Cslib.Crypto.AIROM.negligible_of_airom_poly`.

## Main results

* `Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsForge_le`,
  `Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsKey_le`: general `(S, T)`-`AI-ROM` bounds for
  every `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsForge_le_two`,
  `Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsKey_le_two`: bounds in the standard presampling
  regime `(S + slack) * T_exp <= P` with multiplicative loss `2`.
* `Cslib.Crypto.AIROM.SaltedForwardSig.negligible_airom_fsForge`,
  `Cslib.Crypto.AIROM.SaltedForwardSig.negligible_airom_fsKey`: asymptotic symmetric security for
  polynomially bounded `(L, T)`, eventually `2 ^ n <= |K n|`, and
  `Negligible (S n / (|Salt n| * |K n|))`.
-/

namespace Cslib.Crypto.AIROM.SaltedForwardSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

section Concrete

variable {Salt K E M : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M]

/-- **AI-ROM Past-Epoch Symmetric Unforgeability (general `P >= 1`).** -/
public theorem airom_fsForge_le {S L T P : ℕ} (ep : Fin L → E) (msg : Fin L → M)
    (A : AIROMAdversary (FSDomain Salt K E M) K S (FSView Salt K L) (Option (Fin L × M × K)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (fsForgeGame ep msg A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((2 * L + T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          (((L * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            ((L * (T + L + 1) : ℕ) : ℝ) / (Fintype.card K : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (fsForgeExp ep msg) (fun _ hB => isQueryBounded_fsForgeExp ep msg hB)
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_fsForge_le O ep msg (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Past-Epoch Symmetric Unforgeability in the Regime
`(S + slack) * (2 * L + T + 1) <= P`.** -/
public theorem airom_fsForge_le_two {S L T P : ℕ} (ep : Fin L → E) (msg : Fin L → M)
    (A : AIROMAdversary (FSDomain Salt K E M) K S (FSView Salt K L) (Option (Fin L × M × K)))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((2 * L + T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (fsForgeGame ep msg A) : ℝ) ≤
      2 * (((L * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          ((L * (T + L + 1) : ℕ) : ℝ) / (Fintype.card K : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (fsForgeExp ep msg)
    (fun _ hB => isQueryBounded_fsForgeExp ep msg hB) A hA hslack hregime fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_fsForge_le O ep msg (A.online σ) (hA.online_bounded σ)

variable [Nontrivial M]

/-- **AI-ROM Epoch-Key Forward Secrecy (general `P >= 1`).** -/
public theorem airom_fsKey_le {S L T P : ℕ} (ep : Fin L → E) (msg : Fin L → M)
    (A : AIROMAdversary (FSDomain Salt K E M) K S (FSView Salt K L) (Option (Fin L × K)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (fsKeyGame ep msg A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((2 * L + T : ℕ) : ℝ) / (P : ℝ)) *
          (((L * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            ((L * (T + L + 2) : ℕ) : ℝ) / (Fintype.card K : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (fsKeyExp ep msg) (fun _ hB => isQueryBounded_fsKeyExp ep msg hB)
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_fsKey_le O ep msg (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Epoch-Key Forward Secrecy in the Regime `(S + slack) * (2 * L + T) <= P`.** -/
public theorem airom_fsKey_le_two {S L T P : ℕ} (ep : Fin L → E) (msg : Fin L → M)
    (A : AIROMAdversary (FSDomain Salt K E M) K S (FSView Salt K L) (Option (Fin L × K)))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((2 * L + T : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (fsKeyGame ep msg A) : ℝ) ≤
      2 * (((L * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          ((L * (T + L + 2) : ℕ) : ℝ) / (Fintype.card K : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (fsKeyExp ep msg)
    (fun _ hB => isQueryBounded_fsKeyExp ep msg hB) A hA hslack hregime fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_fsKey_le O ep msg (A.online σ) (hA.online_bounded σ)

end Concrete

private theorem airomGame_eq_of_advice_eq_zero {D R γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ} (hS : S = 0)
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R S γ α) :
    ∃ A0 : AIROMAdversary D R 0 γ α,
      airomGame exp A = airomGame exp A0 ∧ (∀ T, A.IsQueryBounded T → A0.IsQueryBounded T) := by
  subst hS
  exact ⟨A, rfl, fun _ h => h⟩

private theorem negligible_airom_fs_of_two {Salt K : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    {S L T_exp c : ℕ → ℕ} {adv : ℕ → ℝ≥0}
    (hL : PolynomiallyBounded L) (hT : PolynomiallyBounded T_exp) (hT0 : ∀ n, 0 < T_exp n)
    (hc : PolynomiallyBounded c)
    (hSK : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hzero : ∀ᶠ n in Filter.atTop, S n = 0 →
      (adv n : ℝ) ≤ (c n : ℝ) / (Fintype.card (K n) : ℝ))
    (htwo : ∀ (d : ℕ), ∀ᶠ n in Filter.atTop, 1 ≤ S n →
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n
      (adv n : ℝ) ≤
        2 * (((L n * P : ℕ) : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
            (c n : ℝ) / (Fintype.card (K n) : ℝ)) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible adv := by
  let denom : ℕ → ℝ≥0 := fun n =>
    (Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0) / (2 * (L n + 1) : ℕ)
  let ε : ℕ → ℕ → ℝ≥0 := fun _ n => (c n : ℝ≥0) / (Fintype.card (K n) : ℝ≥0)
  have hpolyL : PolynomiallyBounded (fun n => 2 * (L n + 1)) :=
    (PolynomiallyBounded.const 2).mul (hL.add (.const 1))
  have hSD : Negligible fun n => (S n : ℝ≥0) / denom n := by
    have heq : (fun n => (S n : ℝ≥0) / denom n) =
        fun n => ((2 * (L n + 1) : ℕ) : ℝ≥0) *
          ((S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))) := by
      funext n
      dsimp only [denom]
      rw [div_div_eq_mul_div, mul_div_assoc', mul_comm (S n : ℝ≥0), ← mul_div_assoc']
    rw [heq]
    exact hSK.polynomiallyBounded_mul hpolyL
  have hε : ∀ d, Negligible (ε d) := by
    intro _
    have hle : ∀ᶠ n in Filter.atTop, (ε 0 n : ℝ) ≤ (c n : ℝ) / (2 : ℝ) ^ n := by
      filter_upwards [hK] with n hKn
      have hK' : (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hKn
      dsimp only [ε]
      push_cast
      gcongr
    negligible eventually hle
  refine negligible_of_airom_poly hT hT0 hSD hε (c := 2) (fun _ => ?_) (fun d => ?_)
  · filter_upwards [hzero] with n hz hSn
    dsimp only [ε]
    push_cast
    linarith [hz hSn, show (0 : ℝ) ≤ (c n : ℝ) / (Fintype.card (K n) : ℝ) by positivity]
  · filter_upwards [htwo d] with n hb hSn
    have hbd := hb hSn
    dsimp only at hbd ⊢
    set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n
    have hP_le : 2 * (((L n * P : ℕ) : ℝ) /
        ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ))) ≤
        (P : ℝ) / (denom n : ℝ) := by
      dsimp only [denom]
      push_cast
      rw [div_div_eq_mul_div]
      have hnum : 2 * ((L n : ℝ) * (P : ℝ)) ≤ (P : ℝ) * (2 * ((L n : ℝ) + 1)) := by
        nlinarith [show (0 : ℝ) ≤ (P : ℝ) by positivity]
      simpa [mul_div_assoc'] using div_le_div_of_nonneg_right hnum (by positivity)
    have hlog_nn : 0 ≤ 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        (T_exp n : ℝ) / (P : ℝ) := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    dsimp only [ε]
    push_cast at hbd hP_le hlog_nn ⊢
    linarith

section Asymptotic

variable {Salt K E M : ℕ → Type}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
  [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]

/-- **Asymptotic `AI-ROM` Past-Epoch Symmetric Unforgeability.** For polynomially bounded `(L, T)`,
any advice schedule `S` with `Negligible (S n / (|Salt n| * |K n|))`, eventually `2 ^ n <= |K n|`,
and eventually `(A n).IsQueryBounded (T n)`, every symmetric forger family has negligible success
probability. -/
public theorem negligible_airom_fsForge {S L T : ℕ → ℕ}
    (hL : PolynomiallyBounded L) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (ep : ∀ n, Fin (L n) → E n) (msg : ∀ n, Fin (L n) → M n)
    (A : ∀ n, AIROMAdversary (FSDomain (Salt n) (K n) (E n) (M n)) (K n) (S n)
      (FSView (Salt n) (K n) (L n)) (Option (Fin (L n) × M n × K n)))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (fsForgeGame (ep n) (msg n) (A n))) := by
  refine negligible_airom_fs_of_two (T_exp := fun n => 2 * L n + T n + 1)
    (c := fun n => L n * (T n + L n + 1)) hL
    ((((PolynomiallyBounded.const 2).mul hL).add hT).add (.const 1)) (fun _ => Nat.succ_pos _)
    (hL.mul ((hT.add hL).add (.const 1))) hSK hK ?_ fun d => ?_
  · filter_upwards [hA] with n hAn hSn
    obtain ⟨A0, hgame, hq⟩ := airomGame_eq_of_advice_eq_zero hSn (fsForgeExp (ep n) (msg n)) (A n)
    rw [fsForgeGame, hgame]
    exact airom_fsForge_zero_advice_le (ep n) (msg n) A0 (hq (T n) hAn)
  · filter_upwards [hA] with n hAn _
    have hreg : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * L n + T n + 1 : ℕ) : ℝ) ≤
        (((n + 1) ^ (d + 1) * (S n + n + 1) * (2 * L n + T n + 1) : ℕ) : ℝ) := by
      push_cast
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (d + 1) := one_le_pow₀ (by linarith)
      nlinarith [show (0 : ℝ) ≤ ((S n : ℝ) + ((n : ℝ) + 1)) * (2 * (L n : ℝ) + (T n : ℝ) + 1) by
        positivity]
    exact airom_fsForge_le_two (ep n) (msg n) (A n) hAn (slack := ((n + 1 : ℕ) : ℝ))
      (by positivity) hreg

/-- **Asymptotic `AI-ROM` Epoch-Key Forward Secrecy.** Under the hypotheses of
`negligible_airom_fsForge` (and at least two messages), every key-recovery adversary family has
negligible success probability. -/
public theorem negligible_airom_fsKey [∀ n, Nontrivial (M n)] {S L T : ℕ → ℕ}
    (hL : PolynomiallyBounded L) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (ep : ∀ n, Fin (L n) → E n) (msg : ∀ n, Fin (L n) → M n)
    (A : ∀ n, AIROMAdversary (FSDomain (Salt n) (K n) (E n) (M n)) (K n) (S n)
      (FSView (Salt n) (K n) (L n)) (Option (Fin (L n) × K n)))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (fsKeyGame (ep n) (msg n) (A n))) := by
  refine negligible_airom_fs_of_two (T_exp := fun n => 2 * L n + T n + 1)
    (c := fun n => L n * (T n + L n + 2)) hL
    ((((PolynomiallyBounded.const 2).mul hL).add hT).add (.const 1)) (fun _ => Nat.succ_pos _)
    (hL.mul ((hT.add hL).add (.const 2))) hSK hK ?_ fun d => ?_
  · filter_upwards [hA] with n hAn hSn
    obtain ⟨A0, hgame, hq⟩ := airomGame_eq_of_advice_eq_zero hSn (fsKeyExp (ep n) (msg n)) (A n)
    rw [fsKeyGame, hgame]
    exact airom_fsKey_zero_advice_le (ep n) (msg n) A0 (hq (T n) hAn)
  · filter_upwards [hA] with n hAn _
    have hreg : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * L n + T n : ℕ) : ℝ) ≤
        (((n + 1) ^ (d + 1) * (S n + n + 1) * (2 * L n + T n + 1) : ℕ) : ℝ) := by
      have hnat : (S n + (n + 1)) * (2 * L n + T n) ≤
          (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * L n + T n + 1) := by
        rw [← one_mul (S n + (n + 1)), add_assoc]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (Nat.succ_pos n)))
          (Nat.le_succ _)
      exact_mod_cast hnat
    exact airom_fsKey_le_two (ep n) (msg n) (A n) hAn (slack := ((n + 1 : ℕ) : ℝ))
      (by positivity) hreg

end Asymptotic

end Cslib.Crypto.AIROM.SaltedForwardSig
