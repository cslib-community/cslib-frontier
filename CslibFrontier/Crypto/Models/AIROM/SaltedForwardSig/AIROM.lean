/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.KeyRecovery
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Forward-Secure Signatures in the `AI-ROM`

This module lifts the `BF-ROM` past-epoch unforgeability and epoch-key forward-secrecy bounds to
`(S, T)`-`AI-ROM` adversaries with `S` bits of oracle-dependent advice, via the search
presampling theorems `Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le` and
`Cslib.Crypto.AIROM.airom_to_bfrom_search_two_of_le`, and derives asymptotic `Negligible`
statements.

## Main results

* `Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsForge_le`,
  `Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsKey_le`: general `(S, T)`-`AI-ROM` bounds for
  every `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsForge_le_two`,
  `Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsKey_le_two`: bounds in the standard presampling
  regime `(S + slack) * T_exp <= P` with multiplicative loss `2`.
* `Cslib.Crypto.AIROM.SaltedForwardSig.negligible_airom_fsForge`,
  `Cslib.Crypto.AIROM.SaltedForwardSig.negligible_airom_fsKey`: asymptotic security for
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

/-- **AI-ROM Past-Epoch Unforgeability (general `P >= 1`).** -/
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

/-- **AI-ROM Past-Epoch Unforgeability in the Regime `(S + slack) * (2 * L + T + 1) <= P`.** -/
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

/-- One asymptotic step: a presampled search bound at slack `n + 1` and budget
`P = (S + (n + 1)) * Texp` becomes a `Negligible`-ready bound. -/
public theorem fs_asymp_le {S Texp Lc c SaltCard KCard n : ℕ} {adv : ℝ} (hSalt : 0 < SaltCard)
    (hK : 2 ^ n ≤ KCard)
    (hbd : adv ≤ 2 * (((Lc * ((S + (n + 1)) * Texp) : ℕ) : ℝ) / ((SaltCard : ℝ) * (KCard : ℝ)) +
        (c : ℝ) / (KCard : ℝ)) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 2 * (((Lc * Texp : ℕ) : ℝ) * ((S : ℝ) / ((SaltCard : ℝ) * (KCard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) + ((2 * c : ℕ) : ℝ) / (2 : ℝ) ^ n +
      ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hK' : (2 : ℝ) ^ n ≤ (KCard : ℝ) := by exact_mod_cast hK
  have hSK' : (2 : ℝ) ^ n ≤ (SaltCard : ℝ) * (KCard : ℝ) := by
    exact_mod_cast hK.trans (Nat.le_mul_of_pos_left KCard hSalt)
  have ht1 : ((Lc * ((S + (n + 1)) * Texp) : ℕ) : ℝ) / ((SaltCard : ℝ) * (KCard : ℝ)) ≤
      ((Lc * Texp : ℕ) : ℝ) * ((S : ℝ) / ((SaltCard : ℝ) * (KCard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
    have heq : ((Lc * ((S + (n + 1)) * Texp) : ℕ) : ℝ) / ((SaltCard : ℝ) * (KCard : ℝ)) =
        ((Lc * Texp : ℕ) : ℝ) * ((S : ℝ) / ((SaltCard : ℝ) * (KCard : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / ((SaltCard : ℝ) * (KCard : ℝ))) := by
      push_cast
      ring
    rw [heq]
    gcongr
  have ht2 : (c : ℝ) / (KCard : ℝ) ≤ (c : ℝ) / (2 : ℝ) ^ n := by gcongr
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hbd
  have hc : ((2 * c : ℕ) : ℝ) / (2 : ℝ) ^ n = 2 * ((c : ℝ) / (2 : ℝ) ^ n) := by
    push_cast
    ring
  linarith

section Asymptotic

variable {Salt K E M : ℕ → Type}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
  [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]

/-- **Asymptotic `AI-ROM` Past-Epoch Unforgeability.** For polynomially bounded `(L, T)`, any
advice schedule `S` with `Negligible (S n / (|Salt n| * |K n|))`, eventually `2 ^ n <= |K n|`, and
eventually `(A n).IsQueryBounded (T n)`, every forger family has negligible success probability.
-/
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
  let polyA : ℕ → ℕ := fun n => L n * (2 * L n + T n + 1)
  let polyB : ℕ → ℕ := fun n => 2 * (L n * (T n + L n + 1))
  have hpolyA : PolynomiallyBounded polyA :=
    hL.mul ((((PolynomiallyBounded.const 2).mul hL).add hT).add (.const 1))
  have hpolyB : PolynomiallyBounded polyB :=
    (PolynomiallyBounded.const 2).mul (hL.mul ((hT.add hL).add (.const 1)))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (fsForgeGame (ep n) (msg n) (A n)) : ℝ) ≤
        2 * ((polyA n : ℝ) *
            ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
              ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) +
          (polyB n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hA] with n hKn hAn
    exact fs_asymp_le Fintype.card_pos hKn
      (airom_fsForge_le_two (ep n) (msg n) (A n) hAn (slack := ((n + 1 : ℕ) : ℝ))
        (P := (S n + (n + 1)) * (2 * L n + T n + 1)) (by positivity)
        (by exact_mod_cast le_rfl))
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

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
  let polyA : ℕ → ℕ := fun n => L n * (2 * L n + T n)
  let polyB : ℕ → ℕ := fun n => 2 * (L n * (T n + L n + 2))
  have hpolyA : PolynomiallyBounded polyA := hL.mul (((PolynomiallyBounded.const 2).mul hL).add hT)
  have hpolyB : PolynomiallyBounded polyB :=
    (PolynomiallyBounded.const 2).mul (hL.mul ((hT.add hL).add (.const 2)))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (fsKeyGame (ep n) (msg n) (A n)) : ℝ) ≤
        2 * ((polyA n : ℝ) *
            ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
              ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) +
          (polyB n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hA] with n hKn hAn
    exact fs_asymp_le Fintype.card_pos hKn
      (airom_fsKey_le_two (ep n) (msg n) (A n) hAn (slack := ((n + 1 : ℕ) : ℝ))
        (P := (S n + (n + 1)) * (2 * L n + T n)) (by positivity)
        (by exact_mod_cast le_rfl))
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Asymptotic

end Cslib.Crypto.AIROM.SaltedForwardSig
