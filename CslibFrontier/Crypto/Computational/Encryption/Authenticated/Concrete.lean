/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.LinearHash
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.ConstForgeExtension
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Malleability
public import CslibFrontier.Crypto.Computational.Encryption.RealIdealAE.Concrete
public import CslibFrontier.Crypto.Computational.FlipHeadBit
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Bounds, Regime Criteria, and Sharpness for Authenticated Encryption

Provides finite quantitative bounds, query-bounded (`AEWithinQueries` and `Game.WithinQueries`)
transfers, explicit `< 1` regime criteria, asymptotic recovery, and concrete sharpness/malleability
refutations complementing `CslibFrontier/Crypto/Computational/Encryption/Authenticated/`:

* **Unconditional finite `AE ⇒ CCA` and `1AE ⇒ 1CCA` bounds:** exact `Qd = 0` CPA reductions
  (`eval_ccaGame_of_isDecryptionQueryBounded_zero`,
  `eval_ccaOneTimeGame_of_isDecryptionQueryBounded_zero`), the `2 * Qd n` one-time bit-guessing
  bound (`guessingAdvantage_guessBit_ccaOneTimeGame_le_two_mul`, matching
  `SymmetricCipher.guessingAdvantage_guessBit_ccaGame_le_two_mul`), and two-world `4 * Qd n` and
  sum-form bounds (`advantage_ccaGame_le_four_mul`, `advantage_ccaOneTimeGame_le_four_mul`,
  `advantage_ccaGame_le_sum_cpa_ci`).
* **Query-bounded concrete transfers (`AEWithinQueries` / `Game.WithinQueries`):** reuses
  `AEWithinQueries` (`CslibFrontier.Crypto.Computational.Encryption.RealIdealAE.Concrete`) rather
  than duplicating predicates (`cca_indistinguishableWithin_queries_of_ae`,
  `ccaOneTime_guessingAdvantage_le_of_queries`,
  `ccaOneTime_indistinguishableWithin_queries_of_oneTimeAE`, and `Game.WithinQueries`
  specializations), together with explicit `< 1` regime criteria and asymptotic recovery
  (`indcca_of_ae_withinQueries`, `oneTimeINDCCA_of_oneTimeAE_withinQueries`).
  Because `Authenticated` uses `FunctionOracleComp` adversaries (`CCAAdversary`, `CIAdversary`,
  `OracleDistinguisher`) rather than two-stage `ProbComp` adversaries, `AEWithinQueries` and
  `Game.WithinQueries` are **information-theoretic** query-bounded predicates (not bounded in
  runtime or `#5285` description size); uniform strict-PPT computational `AE ⇒ INDCCA` and
  `1AE ⇒ 1CCA` live in `Authenticated.AEImpliesCCA`.
* **Non-vacuous `1AE ⇒ 1CCA` witness and `Qd`-scaling sharpness (`otpLinearHashCipher`):**
  one-time pad encryption authenticated with a strongly universal linear-hash affine tag
  (`A * c ⊕ B`) has **exact `0`** one-time CPA advantage (`otpLinearHashCipher_oneTimeCPA_zero`)
  and `≤ 2 ^ (-tagLen n)` one-time ciphertext integrity (`otpLinearHashCipher_oneTimeCI_le`)
  against unbounded adversaries, yielding non-vacuous `AEWithinQueries` `1CCA` security whenever
  `4 * qd < 2 ^ tagLen n`, asymptotic `OneTimeAuthenticatedEncryption` and `OneTimeINDCCA` (while
  failing multi-query `INDCPA`), and an explicit `(1, qd)`-query attack (`tagGuessCCAAdv`)
  achieving exact advantage `qd / 2 ^ tagLen n` for `1 ≤ n` and `qd ≤ 2 ^ tagLen n`.
* **Malleability and missing-integrity separations:** `AEWithinQueries n (1, 1)` certification for
  `maulCCAAdversary`, exact `= 1` CCA refutations via `Game.IndistinguishableWithin.not_of_lt`, an
  unconditional pure one-time pad witness (`otpCipher`: `0` one-time CPA error yet `1` CCA
  advantage under bitwise negation, separating `OneTimeINDCPA` from `OneTimeINDCCA`), and
  `AEWithinQueries`-preserving concrete `constForgeExtension` lifts (`INDCCA ⇏ 1CI`).

## Main definitions

* `Cslib.Crypto.otpLinearHashCipher`: one-time pad with affine linear-hash MAC (`1AE ⇒ 1CCA`
  non-vacuity and linear-`Qd` sharpness witness).
* `Cslib.Crypto.tagGuessCCAAdv`: `(1, qd)`-query decryption-tag guessing distinguisher against
  `otpLinearHashCipher`.
* `Cslib.Crypto.otpCipher`: unauthenticated one-time pad cipher (`0` one-time CPA error,
  malleable under bitwise negation).

## Main results

* `Cslib.Crypto.eval_ccaGame_of_isDecryptionQueryBounded_zero`,
  `Cslib.Crypto.eval_ccaOneTimeGame_of_isDecryptionQueryBounded_zero`,
  `Cslib.Crypto.guessingAdvantage_guessBit_ccaOneTimeGame_le_two_mul`,
  `Cslib.Crypto.advantage_ccaGame_le_four_mul`,
  `Cslib.Crypto.advantage_ccaOneTimeGame_le_four_mul`,
  `Cslib.Crypto.advantage_ccaGame_le_sum_cpa_ci`: finite `AE ⇒ CCA` and `1AE ⇒ 1CCA` bounds.
* `Cslib.Crypto.cca_indistinguishableWithin_queries_of_ae`,
  `Cslib.Crypto.cca_withinQueries_of_ae`,
  `Cslib.Crypto.ccaOneTime_guessingAdvantage_le_of_queries`,
  `Cslib.Crypto.ccaOneTime_indistinguishableWithin_queries_of_oneTimeAE`,
  `Cslib.Crypto.ccaOneTime_indistinguishableWithin_four_mul_queries_of_oneTimeAE`,
  `Cslib.Crypto.ae_cca_bound_lt_one_of`,
  `Cslib.Crypto.oneTimeAE_cca_bound_lt_one_of`,
  `Cslib.Crypto.indcca_of_ae_withinQueries`,
  `Cslib.Crypto.oneTimeINDCCA_of_oneTimeAE_withinQueries`: concrete transfers, `< 1` regime
  criteria, and asymptotic recovery.
* `Cslib.Crypto.otpLinearHashCipher_oneTimeCPA_zero`,
  `Cslib.Crypto.otpLinearHashCipher_oneTimeCI_le`,
  `Cslib.Crypto.otpLinearHashCipher_ccaOneTime_indistinguishableWithin_queries`,
  `Cslib.Crypto.oneTimeAuthenticatedEncryption_otpLinearHashCipher`,
  `Cslib.Crypto.oneTimeINDCCA_otpLinearHashCipher`,
  `Cslib.Crypto.not_indcpa_otpLinearHashCipher`,
  `Cslib.Crypto.aeWithinQueries_tagGuessCCAAdv`,
  `Cslib.Crypto.advantage_ccaOneTimeGame_otpLinearHashCipher_tagGuess`: non-vacuous `1AE` witness
  and linear-`Qd` sharpness lower bound.
* `Cslib.Crypto.aeWithinQueries_maulCCAAdversary`,
  `Cslib.Crypto.advantage_ccaOneTimeGame_maulCCAAdversary_eq_one`,
  `Cslib.Crypto.not_ccaOneTime_indistinguishableWithin_of_maul`,
  `Cslib.Crypto.otpCipher_oneTimeCPA_zero`,
  `Cslib.Crypto.advantage_ccaOneTimeGame_otpCipher_bitFlip_eq_one`,
  `Cslib.Crypto.not_oneTimeINDCCA_otpCipher`,
  `Cslib.Crypto.aeWithinQueries_simConstForgeCCA`,
  `Cslib.Crypto.constForgeExtension_cca_indistinguishableWithin_queries`,
  `Cslib.Crypto.not_ciOneTime_succWithin_constForgeExtension`: malleability and missing-integrity
  concrete separations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Chapter 9, Sections 9.1 and 9.2.1–9.2.3 (Theorem 9.1, pp. 357–365).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Section 1: Unconditional Finite `AE ⇒ CCA` and `1AE ⇒ 1CCA` Bounds -/

section FiniteAEBounds

/-- When a CCA adversary makes `0` decryption queries on empty auxiliary input, `E.ccaGame` has the
exact same output law as `E.cpaGame (ccaToCPAAdversary ctBound adversary)`. -/
theorem eval_ccaGame_of_isDecryptionQueryBounded_zero (E : SymmetricCipher)
    (ctBound : ℕ → ℕ) (adversary : CCAAdversary) (bit : Bool) (n : ℕ)
    (hq : SymmetricCipher.IsDecryptionQueryBounded (adversary n []) 0)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.ccaGame adversary bit n) =
      ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) bit n) := by
  have hle := E.advantage_ccaGame_ccaRejectGame_le_sum ctBound (fun _ => 0) adversary bit n hq
    hctBound
  rw [Finset.range_zero, Finset.sum_empty] at hle
  have hzero : Game.advantage (ProbComp.eval (E.ccaGame adversary bit n))
      (ProbComp.eval (E.ccaRejectGame adversary bit n)) = 0 := by
    exact_mod_cast le_antisymm hle (NNReal.coe_nonneg _)
  rw [E.eval_cpaGame_ccaToCPAAdversary ctBound adversary bit n hctBound]
  have hsucc : Game.succProbability (ProbComp.eval (E.ccaGame adversary bit n)) =
      Game.succProbability (ProbComp.eval (E.ccaRejectGame adversary bit n)) :=
    nnDist_eq_zero.mp hzero
  have hfail := congrArg (1 - ·) hsucc
  simp only [← Game.failProbability_eq] at hfail
  ext b
  cases b
  · exact (ENNReal.toNNReal_eq_toNNReal_iff' (PMF.apply_ne_top _ false)
      (PMF.apply_ne_top _ false)).mp hfail
  · exact (ENNReal.toNNReal_eq_toNNReal_iff' (PMF.apply_ne_top _ true)
      (PMF.apply_ne_top _ true)).mp hsucc

/-- When a CCA adversary makes `0` decryption queries on empty auxiliary input, `E.ccaOneTimeGame`
has the exact same output law as `E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary)`. -/
theorem eval_ccaOneTimeGame_of_isDecryptionQueryBounded_zero (E : SymmetricCipher)
    (ctBound : ℕ → ℕ) (adversary : CCAAdversary) (bit : Bool) (n : ℕ)
    (hq : SymmetricCipher.IsDecryptionQueryBounded (adversary n []) 0)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.ccaOneTimeGame adversary bit n) =
      ProbComp.eval
        (E.cpaOneTimeGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) bit n) := by
  have hsat : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (fun req : Bool × List Bool => req.1 = false))
      (adversary n []) := by
    refine hq.of_le ?_
    rintro (_ | ⟨_ | _, _⟩) <;> simp
  have hgame : E.ccaOneTimeGame adversary bit n = E.ccaOneTimeRejectGame adversary bit n := by
    unfold SymmetricCipher.ccaOneTimeGame SymmetricCipher.ccaOneTimeRejectGame
    congr 1
    funext k
    congr 1
    congr 1
    refine OracleComp.QueriesSatisfy.interpret_congr hsat fun q hq => ?_
    rcases q with _ | ⟨_ | _, _⟩
    · rfl
    · rfl
    · cases hq
  rw [hgame, E.eval_cpaOneTimeGame_ccaToCPAAdversary ctBound adversary bit n hctBound]

/-- **Bit-guessing `1AE ⇒ 1CCA` bound with factor `2 * Qd`**: the one-time counterpart of
`SymmetricCipher.guessingAdvantage_guessBit_ccaGame_le_two_mul`, eliminating the `dyadicSize 0 = 2`
constant term when `Qd n = 0` via `eval_ccaOneTimeGame_of_isDecryptionQueryBounded_zero`. -/
theorem guessingAdvantage_guessBit_ccaOneTimeGame_le_two_mul (E : SymmetricCipher)
    (ctBound Qd : ℕ → ℕ) (adversary : CCAAdversary) (n : ℕ)
    (hq : SymmetricCipher.IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.ccaOneTimeGame adversary b n)) : ℝ) ≤
      (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit fun b =>
        E.cpaOneTimeGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) b n)) : ℝ) +
      2 * (Qd n : ℝ) *
        (Game.succProbability (ProbComp.eval
          (E.ciOneTimeGame
            (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) : ℝ) := by
  rcases Nat.eq_zero_or_pos (Qd n) with h0 | hpos
  · have hq0 : SymmetricCipher.IsDecryptionQueryBounded (adversary n []) 0 := h0 ▸ hq
    have heq : ProbComp.eval (Experiment.guessBit fun b => E.ccaOneTimeGame adversary b n) =
        ProbComp.eval (Experiment.guessBit fun b =>
          E.cpaOneTimeGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) b n) := by
      rw [Experiment.eval_guessBit, Experiment.eval_guessBit]
      refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
      rw [eval_ccaOneTimeGame_of_isDecryptionQueryBounded_zero E ctBound adversary b n hq0 hctBound]
    rw [heq, h0, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  · have hci := NNReal.coe_nonneg (Game.succProbability (ProbComp.eval
      (E.ciOneTimeGame (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound Qd adversary) n)))
    have hd : (dyadicSize (Qd n - 1) : ℝ) ≤ 2 * (Qd n : ℝ) := by
      exact_mod_cast (dyadicSize_le (Qd n - 1)).trans_eq (by lia)
    have h94 := SymmetricCipher.guessingAdvantage_guessBit_ccaOneTimeGame_le
      E ctBound Qd adversary n hq hctBound
    nlinarith

/-- Two-world `AE ⇒ CCA` bound in sum form without `dyadicSize` overhead, directly summing over
decryption-query indices `j < Qd n`. -/
theorem advantage_ccaGame_le_sum_cpa_ci (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ)
    (hq : SymmetricCipher.IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Game.advantage (ProbComp.eval (E.ccaGame adversary false n))
        (ProbComp.eval (E.ccaGame adversary true n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) false n))
        (ProbComp.eval
          (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) true n)) : ℝ) +
      ∑ j ∈ Finset.range (Qd n),
        (Game.succProbability (ProbComp.eval
          (E.ciGame (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j false adversary) n)) :
            ℝ) +
      ∑ j ∈ Finset.range (Qd n),
        (Game.succProbability (ProbComp.eval
          (E.ciGame (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j true adversary) n)) :
            ℝ) := by
  have hfalse := E.advantage_ccaGame_ccaRejectGame_le_sum ctBound Qd adversary false n hq hctBound
  have htrue := E.advantage_ccaGame_ccaRejectGame_le_sum ctBound Qd adversary true n hq hctBound
  have hcpaF := E.eval_cpaGame_ccaToCPAAdversary ctBound adversary false n hctBound
  have hcpaT := E.eval_cpaGame_ccaToCPAAdversary ctBound adversary true n hctBound
  have hmid : Game.advantage (ProbComp.eval (E.ccaRejectGame adversary false n))
        (ProbComp.eval (E.ccaRejectGame adversary true n)) ≤
      Game.advantage
        (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) false n))
        (ProbComp.eval
          (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) true n)) := by
    rw [← hcpaF, ← hcpaT]
  game_trans [ProbComp.eval (E.ccaRejectGame adversary false n),
      ProbComp.eval (E.ccaRejectGame adversary true n)]
    using [hfalse, hmid, htrue]

private theorem two_mul_guessing_le_helper {eCCA eCPA : Bool → Experiment} {c : ℝ}
    (h : (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit eCCA)) : ℝ) ≤
      (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit eCPA)) : ℝ) + c) :
    (Game.advantage (ProbComp.eval (eCCA false)) (ProbComp.eval (eCCA true)) : ℝ) ≤
      (Game.advantage (ProbComp.eval (eCPA false)) (ProbComp.eval (eCPA true)) : ℝ) +
      2 * c := by
  have h1 : (Game.advantage (ProbComp.eval (eCCA false)) (ProbComp.eval (eCCA true)) : ℝ) =
      2 * (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit eCCA)) : ℝ) :=
    mod_cast Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit eCCA
  have h2 : (Game.advantage (ProbComp.eval (eCPA false)) (ProbComp.eval (eCPA true)) : ℝ) =
      2 * (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit eCPA)) : ℝ) :=
    mod_cast Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit eCPA
  linarith

/-- Two-world `4 * Qd` `AE ⇒ CCA` bound via `ccaToCIHiddenBitAdversary`. -/
theorem advantage_ccaGame_le_four_mul (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ)
    (hq : SymmetricCipher.IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Game.advantage (ProbComp.eval (E.ccaGame adversary false n))
        (ProbComp.eval (E.ccaGame adversary true n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) false n))
        (ProbComp.eval
          (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) true n)) : ℝ) +
      4 * (Qd n : ℝ) *
        (Game.succProbability (ProbComp.eval
          (E.ciGame (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) : ℝ) :=
  (two_mul_guessing_le_helper
    (E.guessingAdvantage_guessBit_ccaGame_le_two_mul ctBound Qd adversary n hq hctBound)).trans_eq
    (by ring)

/-- Two-world `4 * Qd` `1AE ⇒ 1CCA` bound via `ccaToCIHiddenBitAdversary`. -/
theorem advantage_ccaOneTimeGame_le_four_mul (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ)
    (hq : SymmetricCipher.IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Game.advantage (ProbComp.eval (E.ccaOneTimeGame adversary false n))
        (ProbComp.eval (E.ccaOneTimeGame adversary true n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval
          (E.cpaOneTimeGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) false n))
        (ProbComp.eval
          (E.cpaOneTimeGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) true n)) : ℝ) +
      4 * (Qd n : ℝ) *
        (Game.succProbability (ProbComp.eval
          (E.ciOneTimeGame
            (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) : ℝ) :=
  (two_mul_guessing_le_helper
    (guessingAdvantage_guessBit_ccaOneTimeGame_le_two_mul E ctBound Qd adversary n hq
      hctBound)).trans_eq (by ring)

end FiniteAEBounds

/-! ### Section 2: Query-Bounded Concrete Transfers, `< 1` Regimes, and Asymptotic Recovery -/

section ConcreteQueryTransfers

/-- Every `q`-query CCA adversary satisfies `AEWithinQueries n (q, q)`. -/
theorem aeWithinQueries_of_withinQueries {n q : ℕ} {adversary : CCAAdversary}
    (hq : Game.WithinQueries n q adversary) :
    AEWithinQueries n (q, q) adversary :=
  ⟨SymmetricCipher.isEncryptionQueryBounded_of_isQueryBounded hq,
   SymmetricCipher.isDecryptionQueryBounded_of_isQueryBounded hq⟩

/-- Enlarging encryption or decryption query budgets preserves `AEWithinQueries`. -/
theorem aeWithinQueries_mono {n : ℕ} {r₁ r₂ : ℕ × ℕ} {adversary : CCAAdversary}
    (h1 : r₁.1 ≤ r₂.1) (h2 : r₁.2 ≤ r₂.2) (h : AEWithinQueries n r₁ adversary) :
    AEWithinQueries n r₂ adversary :=
  ⟨h.1.mono h1, h.2.mono h2⟩

/-- **Concrete `AE ⇒ IND-CCA` query-bounded transfer (`AEWithinQueries`):**
an information-theoretic `(εCPA, εCI)` cipher against `Game.WithinQueries` adversaries achieves
`AEWithinQueries` IND-CCA advantage at most `εCPA n r.1 + 2 * r.2 * εCI n r.1` (without
`dyadicSize` loss). Because `Game.WithinQueries` and `AEWithinQueries` impose no runtime or `#5285`
description-size bounds, this transfer applies to information-theoretic / query-restricted
regimes. -/
theorem cca_indistinguishableWithin_queries_of_ae (E : SymmetricCipher)
    {εCPA εCI : ℕ → ℕ → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaGame adv true n)) Game.WithinQueries εCPA)
    (hCI : Game.SuccWithin
      (fun adv n => ProbComp.eval (E.ciGame adv n)) Game.WithinQueries εCI) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaGame adv true n))
      AEWithinQueries (fun n r => εCPA n r.1 + 2 * (r.2 : ℝ≥0) * εCI n r.1) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  intro n r adv hadv
  have hsum := advantage_ccaGame_le_sum_cpa_ci E ctBound (fun _ => r.2) adv n hadv.2 (hctBound n)
  have hcpaLe : Game.advantage
      (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adv) false n))
      (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adv) true n)) ≤
      εCPA n r.1 :=
    hCPA n r.1 _ (SymmetricCipher.isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded
      ctBound adv n [] hadv.1)
  have hciLe (bit : Bool) : ∑ j ∈ Finset.range r.2,
      (Game.succProbability (ProbComp.eval
        (E.ciGame (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j bit adv) n)) : ℝ) ≤
      (r.2 : ℝ) * (εCI n r.1 : ℝ) := by
    have hterm : ∀ j ∈ Finset.range r.2, (Game.succProbability (ProbComp.eval
        (E.ciGame (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j bit adv) n)) : ℝ) ≤
        εCI n r.1 := fun j _ => NNReal.coe_le_coe.mpr (hCI n r.1 _
      (SymmetricCipher.isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded
        ctBound j bit adv n [] hadv.1))
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hterm
  refine NNReal.coe_le_coe.mp (hsum.trans ?_)
  have htot : (Game.advantage
      (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adv) false n))
      (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adv) true n)) : ℝ) +
      ∑ j ∈ Finset.range r.2, (Game.succProbability (ProbComp.eval
        (E.ciGame (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j false adv) n)) : ℝ) +
      ∑ j ∈ Finset.range r.2, (Game.succProbability (ProbComp.eval
        (E.ciGame (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j true adv) n)) : ℝ) ≤
      (εCPA n r.1 : ℝ) + 2 * ((r.2 : ℝ) * (εCI n r.1 : ℝ)) := by
    linarith [NNReal.coe_le_coe.mpr hcpaLe, hciLe false, hciLe true]
  exact htot.trans_eq (by push_cast; ring)

/-- Specialization of `cca_indistinguishableWithin_queries_of_ae` to total query budgets
`Game.WithinQueries`. -/
theorem cca_withinQueries_of_ae (E : SymmetricCipher) {εCPA εCI : ℕ → ℕ → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaGame adv true n)) Game.WithinQueries εCPA)
    (hCI : Game.SuccWithin
      (fun adv n => ProbComp.eval (E.ciGame adv n)) Game.WithinQueries εCI) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaGame adv true n))
      Game.WithinQueries (fun n q => εCPA n q + 2 * (q : ℝ≥0) * εCI n q) :=
  (cca_indistinguishableWithin_queries_of_ae E hCPA hCI).of_within
    (fun _ q => (q, q)) (fun _ _ _ hq => aeWithinQueries_of_withinQueries hq)

/-- **Concrete `1AE ⇒ 1CCA` bit-guessing bound (`AEWithinQueries`):** lifts
`SymmetricCipher.guessingAdvantage_guessBit_ccaOneTimeGame_le` (with exact `0` CI error at
`r.2 = 0`) to any concrete `(ε1CPAGuess, ε1CI)` one-time AE cipher. -/
theorem ccaOneTime_guessingAdvantage_le_of_queries (E : SymmetricCipher)
    {ε1CPAGuess ε1CI : ℕ → ℕ → ℝ≥0}
    (h1CPA : ∀ n q adv, Game.WithinQueries n q adv →
      Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.cpaOneTimeGame adv b n)) ≤
        ε1CPAGuess n q)
    (h1CI : Game.SuccWithin
      (fun adv n => ProbComp.eval (E.ciOneTimeGame adv n)) Game.WithinQueries ε1CI)
    {n : ℕ} {r : ℕ × ℕ} {adv : CCAAdversary} (hadv : AEWithinQueries n r adv) :
    Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.ccaOneTimeGame adv b n)) ≤
      ε1CPAGuess n r.1 +
        (if r.2 = 0 then 0 else (dyadicSize (r.2 - 1) : ℝ≥0) * ε1CI n r.1) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  have hcpaLe := h1CPA n r.1 (SymmetricCipher.ccaToCPAAdversary ctBound adv)
    (SymmetricCipher.isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded
      ctBound adv n [] hadv.1)
  rcases Nat.eq_zero_or_pos r.2 with hr0 | hrpos
  · simp only [hr0, ↓reduceIte, add_zero]
    have hq0 : SymmetricCipher.IsDecryptionQueryBounded (adv n []) 0 := hr0 ▸ hadv.2
    have heq : ProbComp.eval (Experiment.guessBit fun b => E.ccaOneTimeGame adv b n) =
        ProbComp.eval (Experiment.guessBit fun b =>
          E.cpaOneTimeGame (SymmetricCipher.ccaToCPAAdversary ctBound adv) b n) := by
      rw [Experiment.eval_guessBit, Experiment.eval_guessBit]
      refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
      rw [eval_ccaOneTimeGame_of_isDecryptionQueryBounded_zero E ctBound adv b n hq0 (hctBound n)]
    simpa only [heq] using hcpaLe
  · have hne : r.2 ≠ 0 := hrpos.ne'
    simp only [hne, ↓reduceIte]
    have hciLe := h1CI n r.1
      (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => r.2) adv)
      (SymmetricCipher.isQueryBounded_ccaToCIHiddenBitAdversary_of_isEncryptionQueryBounded
        ctBound (fun _ => r.2) adv n [] hadv.1)
    have h94 := SymmetricCipher.guessingAdvantage_guessBit_ccaOneTimeGame_le
      E ctBound (fun _ => r.2) adv n hadv.2 (hctBound n)
    refine NNReal.coe_le_coe.mp (h94.trans ?_)
    have h1 := NNReal.coe_le_coe.mpr hcpaLe
    have h2 := NNReal.coe_le_coe.mpr hciLe
    have h3 : (0 : ℝ) ≤ (dyadicSize (r.2 - 1) : ℝ) := Nat.cast_nonneg _
    calc (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit fun b =>
            E.cpaOneTimeGame (SymmetricCipher.ccaToCPAAdversary ctBound adv) b n)) : ℝ) +
          (dyadicSize (r.2 - 1) : ℝ) *
            (Game.succProbability (ProbComp.eval
              (E.ciOneTimeGame
                (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => r.2) adv) n)) : ℝ)
        ≤ (ε1CPAGuess n r.1 : ℝ) + (dyadicSize (r.2 - 1) : ℝ) * (ε1CI n r.1 : ℝ) := by
          gcongr
      _ = ((ε1CPAGuess n r.1 + (dyadicSize (r.2 - 1) : ℝ≥0) * ε1CI n r.1 : ℝ≥0) : ℝ) := by
          simp

/-- **Concrete `1AE ⇒ 1CCA` query-bounded transfer (`AEWithinQueries`):**
an information-theoretic `(ε1CPA, ε1CI)` one-time AE cipher achieves `AEWithinQueries` 1CCA
indistinguishability with error `ε1CPA n r.1 + 2 * dyadicSize (r.2 - 1) * ε1CI n r.1` (and exact
`ε1CPA n r.1` when `r.2 = 0`). -/
theorem ccaOneTime_indistinguishableWithin_queries_of_oneTimeAE (E : SymmetricCipher)
    {ε1CPA ε1CI : ℕ → ℕ → ℝ≥0}
    (h1CPA : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv true n)) Game.WithinQueries ε1CPA)
    (h1CI : Game.SuccWithin
      (fun adv n => ProbComp.eval (E.ciOneTimeGame adv n)) Game.WithinQueries ε1CI) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaOneTimeGame adv true n))
      AEWithinQueries
      (fun n r => ε1CPA n r.1 +
        (if r.2 = 0 then 0 else 2 * (dyadicSize (r.2 - 1) : ℝ≥0) * ε1CI n r.1)) := by
  intro n r adv hadv
  have h1CPAGuess : ∀ n' q adv', Game.WithinQueries n' q adv' →
      Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.cpaOneTimeGame adv' b n')) ≤
        ε1CPA n' q / 2 := by
    intro n' q adv' hq
    have h2 := Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit
      (fun b => E.cpaOneTimeGame adv' b n')
    dsimp only [Experiment.advantage] at h2
    have hadv' := h1CPA n' q adv' hq
    rw [h2] at hadv'
    exact (le_div_iff₀' (by norm_num : (0 : ℝ≥0) < 2)).mpr hadv'
  have hguess := ccaOneTime_guessingAdvantage_le_of_queries E h1CPAGuess h1CI hadv
  have hcca := Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit
    (fun b => E.ccaOneTimeGame adv b n)
  dsimp only [Experiment.advantage] at hcca
  rw [hcca]
  refine (mul_le_mul_of_nonneg_left hguess zero_le).trans_eq ?_
  split_ifs with hr0
  · simp only [hr0, ↓reduceIte, add_zero]
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0)]
  · rw [mul_add, mul_div_cancel₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0), ← mul_assoc]
    simp [hr0]

/-- Linear `4 * r.2` form of `ccaOneTime_indistinguishableWithin_queries_of_oneTimeAE`. -/
theorem ccaOneTime_indistinguishableWithin_four_mul_queries_of_oneTimeAE (E : SymmetricCipher)
    {ε1CPA ε1CI : ℕ → ℕ → ℝ≥0}
    (h1CPA : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv true n)) Game.WithinQueries ε1CPA)
    (h1CI : Game.SuccWithin
      (fun adv n => ProbComp.eval (E.ciOneTimeGame adv n)) Game.WithinQueries ε1CI) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaOneTimeGame adv true n))
      AEWithinQueries (fun n r => ε1CPA n r.1 + 4 * (r.2 : ℝ≥0) * ε1CI n r.1) := by
  refine (ccaOneTime_indistinguishableWithin_queries_of_oneTimeAE E h1CPA h1CI).mono
    fun n r => ?_
  split_ifs with hr0
  · simp [hr0]
  · have hd : dyadicSize (r.2 - 1) ≤ 2 * r.2 :=
      (dyadicSize_le (r.2 - 1)).trans_eq (by omega)
    have hd' : (dyadicSize (r.2 - 1) : ℝ≥0) ≤ 2 * (r.2 : ℝ≥0) := by exact_mod_cast hd
    have hmul : 2 * (dyadicSize (r.2 - 1) : ℝ≥0) * ε1CI n r.1 ≤
        4 * (r.2 : ℝ≥0) * ε1CI n r.1 := by
      calc 2 * (dyadicSize (r.2 - 1) : ℝ≥0) * ε1CI n r.1
          ≤ 2 * (2 * (r.2 : ℝ≥0)) * ε1CI n r.1 := by gcongr
        _ = 4 * (r.2 : ℝ≥0) * ε1CI n r.1 := by ring
    exact add_le_add le_rfl hmul

/-- Explicit `< 1` nontriviality regime criterion for `cca_indistinguishableWithin_queries_of_ae`:
`εCPA + 2 * qd * εCI < 1` holds whenever `εCPA < 1` and `2 * qd * εCI < 1 - εCPA`. -/
theorem ae_cca_bound_lt_one_of {εCPA εCI : ℝ≥0} {qd : ℕ}
    (_hcpa : εCPA < 1) (hci : 2 * (qd : ℝ≥0) * εCI < 1 - εCPA) :
    εCPA + 2 * (qd : ℝ≥0) * εCI < 1 :=
  lt_tsub_iff_left.mp hci

/-- Explicit `< 1` nontriviality regime criterion for
`ccaOneTime_indistinguishableWithin_four_mul_queries_of_oneTimeAE`:
`ε1CPA + 4 * qd * ε1CI < 1` holds whenever `ε1CPA < 1` and `4 * qd * ε1CI < 1 - ε1CPA`. -/
theorem oneTimeAE_cca_bound_lt_one_of {ε1CPA ε1CI : ℝ≥0} {qd : ℕ}
    (_hcpa : ε1CPA < 1) (hci : 4 * (qd : ℝ≥0) * ε1CI < 1 - ε1CPA) :
    ε1CPA + 4 * (qd : ℝ≥0) * ε1CI < 1 :=
  lt_tsub_iff_left.mp hci

/-- **Asymptotic `INDCCA` recovery from query-bounded `AE`:** if `E` satisfies query-bounded CPA
and CI bounds whose errors (including `Q * εCI`) are negligible along every polynomially bounded
query schedule `Q`, then `E` satisfies `INDCCA`. -/
theorem indcca_of_ae_withinQueries (E : SymmetricCipher) {εCPA εCI : ℕ → ℕ → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaGame adv true n)) Game.WithinQueries εCPA)
    (hCI : Game.SuccWithin
      (fun adv n => ProbComp.eval (E.ciGame adv n)) Game.WithinQueries εCI)
    (hnegCPA : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible fun n => εCPA n (Q n))
    (hnegCI : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q →
      Negligible fun n => (Q n : ℝ≥0) * εCI n (Q n)) :
    E.INDCCA := by
  refine Game.Indistinguishable.of_queryBounded
    (fun n Q => εCPA n Q + 2 * (Q : ℝ≥0) * εCI n Q)
    (fun n Q adv hq => cca_withinQueries_of_ae E hCPA hCI n Q adv hq) ?_
  intro Q hQ
  have h1 := hnegCPA Q hQ
  have h2 := hnegCI Q hQ
  have hle : ∀ n, εCPA n (Q n) + 2 * (Q n : ℝ≥0) * εCI n (Q n) ≤
      εCPA n (Q n) + 2 * ((Q n : ℝ≥0) * εCI n (Q n)) := fun _ => le_of_eq (by ring)
  negligible using hle

/-- **Asymptotic `OneTimeINDCCA` recovery from query-bounded `1AE`:** if `E` satisfies
query-bounded one-time CPA and CI bounds whose errors (including `Q * ε1CI`) are negligible along
every polynomially bounded query schedule `Q`, then `E` satisfies `OneTimeINDCCA`. -/
theorem oneTimeINDCCA_of_oneTimeAE_withinQueries (E : SymmetricCipher)
    {ε1CPA ε1CI : ℕ → ℕ → ℝ≥0}
    (h1CPA : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv true n)) Game.WithinQueries ε1CPA)
    (h1CI : Game.SuccWithin
      (fun adv n => ProbComp.eval (E.ciOneTimeGame adv n)) Game.WithinQueries ε1CI)
    (hnegCPA : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible fun n => ε1CPA n (Q n))
    (hnegCI : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q →
      Negligible fun n => (Q n : ℝ≥0) * ε1CI n (Q n)) :
    E.OneTimeINDCCA := by
  refine Game.Indistinguishable.of_queryBounded
    (fun n Q => ε1CPA n Q + 4 * (Q : ℝ≥0) * ε1CI n Q)
    (fun n Q adv hq => ccaOneTime_indistinguishableWithin_four_mul_queries_of_oneTimeAE E
      h1CPA h1CI n (Q, Q) adv (aeWithinQueries_of_withinQueries hq)) ?_
  intro Q hQ
  have h1 := hnegCPA Q hQ
  have h2 := hnegCI Q hQ
  have hle : ∀ n, ε1CPA n (Q n) + 4 * (Q n : ℝ≥0) * ε1CI n (Q n) ≤
      ε1CPA n (Q n) + 4 * ((Q n : ℝ≥0) * ε1CI n (Q n)) := fun _ => le_of_eq (by ring)
  negligible using hle

end ConcreteQueryTransfers

/-! ### Section 3: Non-Vacuous `1AE ⇒ 1CCA` Witness and Linear-`Qd` Sharpness -/

section OTPLinearHashWitness

private theorem otpLinearHashKeyGen_take_drop {m n : ℕ} {kEnc kA : List Bool}
    (kB : List Bool) (hEnc : kEnc.length = n) (hA : kA.length = m * n) :
    (kEnc ++ kA ++ kB).take n = kEnc ∧
      ((kEnc ++ kA ++ kB).drop n).take (m * n) = kA ∧
      (kEnc ++ kA ++ kB).drop (n + m * n) = kB := by
  have h1 : (kEnc ++ kA).length = n + m * n := by simp [hEnc, hA]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_left' hEnc]
  · rw [List.append_assoc, List.drop_left' hEnc, List.take_left' hA]
  · rw [List.drop_left' h1]

/-- One-time pad encryption authenticated with a strongly universal binary linear-hash affine tag
`wordHash (tagLen n) kA c ⊕ kB`: achieves exact `0` one-time CPA advantage and `≤ 2 ^ (-tagLen n)`
one-time ciphertext integrity against unbounded adversaries. -/
@[expose] noncomputable def otpLinearHashCipher (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) : SymmetricCipher where
  keyGen n := do
    let kEnc ← BitString.sampleList n
    let kA ← BitString.sampleList (tagLen n * n)
    let kB ← BitString.sampleList (tagLen n)
    return kEnc ++ kA ++ kB
  encrypt n k msg :=
    let c := List.zipWith xor (k.take n) msg
    let tag := List.zipWith xor
      (BitString.LinearHash.wordHash (tagLen n) ((k.drop n).take (tagLen n * n)) c)
      (k.drop (n + tagLen n * n))
    pure (c ++ tag)
  decrypt n k ct :=
    if ct.length == n + tagLen n then
      let c := ct.take n
      let tag := ct.drop n
      let expected := List.zipWith xor
        (BitString.LinearHash.wordHash (tagLen n) ((k.drop n).take (tagLen n * n)) c)
        (k.drop (n + tagLen n * n))
      if tag == expected then some (List.zipWith xor (k.take n) c) else none
    else none
  ctSpace n ct := ct.length == n + tagLen n
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by fun_prop
  decrypt_encrypt := fun n k hk msg hmsg ct hct => by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk hct
    obtain ⟨kEnc, hkEnc, kA, hkA, kB, hkB, rfl⟩ := hk
    subst hct
    have hkEncLen := BitString.length_of_mem_support_uniformList hkEnc
    have hkALen := BitString.length_of_mem_support_uniformList hkA
    have hkBLen := BitString.length_of_mem_support_uniformList hkB
    obtain ⟨htake, hmid, hdrop⟩ := otpLinearHashKeyGen_take_drop kB hkEncLen hkALen
    rw [htake, hmid, hdrop]
    have hcLen : (List.zipWith xor kEnc msg).length = n := by simp [hkEncLen, hmsg]
    have htagLen : (List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA
        (List.zipWith xor kEnc msg)) kB).length = tagLen n := by
      simp [hkBLen]
    have hctLen : (List.zipWith xor kEnc msg ++ List.zipWith xor
        (BitString.LinearHash.wordHash (tagLen n) kA (List.zipWith xor kEnc msg)) kB).length =
        n + tagLen n := by
      rw [List.length_append, hcLen, htagLen]
    simp only [hctLen, beq_self_eq_true, ↓reduceIte, List.drop_left' hcLen, List.take_left' hcLen]
    exact congrArg some (BitString.zipWith_xor_self_left kEnc msg (hkEncLen.trans hmsg.symm))
  decrypt_eq_none_of_ctSpace_eq_false n k ct h := by simp [h]

/-- Shared one-time CPA indistinguishability lemma for XOR-pad ciphers whose ciphertext body
is `List.zipWith xor kEnc msg` with an independent uniform `n`-bit pad `kEnc`, followed by an
arbitrary `kAux`-dependent suffix. -/
private theorem eval_cpaOneTime_xorPad_eq {α : Type} (n : ℕ)
    (auxSample : ProbComp α) (mkCt : α → List Bool → ProbComp (List Bool))
    (program : FunctionOracleComp Unit Bool) (already : Bool) :
    ((BitString.uniformList n).bind fun kEnc =>
      (ProbComp.eval auxSample).bind fun kAux =>
        (ProbOracleComp.runWith
          (fun (req : Unit × List Bool) (aq : Bool) =>
            if !aq && (undelimit req.2).length == n && (dropDelimited req.2).length == n then
              (ProbComp.eval (mkCt kAux (List.zipWith xor kEnc (undelimit req.2)))).map (·, true)
            else PMF.pure ([], aq))
          program already).map Prod.fst) =
    ((BitString.uniformList n).bind fun kEnc =>
      (ProbComp.eval auxSample).bind fun kAux =>
        (ProbOracleComp.runWith
          (fun (req : Unit × List Bool) (aq : Bool) =>
            if !aq && (undelimit req.2).length == n && (dropDelimited req.2).length == n then
              (ProbComp.eval (mkCt kAux (List.zipWith xor kEnc (dropDelimited req.2)))).map
                (·, true)
            else PMF.pure ([], aq))
          program already).map Prod.fst) := by
  induction program using ProbOracleComp.induction generalizing already with
  | pure b => simp [ProbOracleComp.runWith_pure]
  | sample_bind m cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    simp_rw [PMF.bind_comm _ (ProbComp.eval (ProbComp.unifFin m))]
    exact PMF.bind_congr_on_support _ _ _ fun coin _ => ih coin already
  | query_bind req cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    by_cases hcond : (!already && (undelimit req.2).length == n &&
        (dropDelimited req.2).length == n) = true
    · simp only [hcond, ↓reduceIte, PMF.bind_map, Function.comp_def]
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
      obtain ⟨⟨rfl, hm0⟩, hm1⟩ := hcond
      have htrue (f : Unit × List Bool → Bool → PMF (List Bool × Bool))
          (hf : ∀ r, f r true = PMF.pure ([], true)) (p : FunctionOracleComp Unit Bool) :
          ProbOracleComp.runWith f p true =
            ProbOracleComp.runWith (fun _ s => PMF.pure ([], s)) p true := by
        induction p using ProbOracleComp.induction with
        | pure _ => rfl
        | sample_bind m' k' ih' =>
          simp only [ProbOracleComp.runWith_sample_bind]
          exact PMF.bind_congr_on_support _ _ _ fun y _ => ih' y
        | query_bind r' k' ih' =>
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hf, PMF.pure_bind]
          exact ih' []
      have htrueBranch (sel : List Bool → List Bool)
          (kEnc : List Bool) (kAux : α) (ct : List Bool) :
          ProbOracleComp.runWith
            (fun (req : Unit × List Bool) (aq : Bool) =>
              if !aq && (undelimit req.2).length == n && (dropDelimited req.2).length == n then
                (ProbComp.eval (mkCt kAux (List.zipWith xor kEnc (sel req.2)))).map (·, true)
              else PMF.pure ([], aq)) (cont ct) true =
            ProbOracleComp.runWith (fun _ s => PMF.pure ([], s)) (cont ct) true :=
        htrue _ (fun _ => by simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]) _
      simp_rw [htrueBranch undelimit, htrueBranch dropDelimited]
      have hswap (m : List Bool) (hm : m.length = n) :
          ((BitString.uniformList n).bind fun kEnc =>
            (ProbComp.eval auxSample).bind fun kAux =>
              (ProbComp.eval (mkCt kAux (List.zipWith xor kEnc m))).bind fun ct =>
                (ProbOracleComp.runWith (fun _ s => PMF.pure ([], s)) (cont ct) true).map
                  Prod.fst) =
          ((BitString.uniformList n).bind fun c =>
            (ProbComp.eval auxSample).bind fun kAux =>
              (ProbComp.eval (mkCt kAux c)).bind fun ct =>
                (ProbOracleComp.runWith (fun _ s => PMF.pure ([], s)) (cont ct) true).map
                  Prod.fst) := by
        have hxor : (BitString.uniformList n).map (fun pad => List.zipWith xor pad m) =
            BitString.uniformList n :=
          hm ▸ BitString.uniformList_map_zipWith_xor m
        conv_lhs => rw [← hxor]
        dsimp only [PMF.map, Function.comp_def]
        rw [PMF.bind_bind]
        refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
        have hinv : List.zipWith xor (List.zipWith xor c m) m = c := by
          refine List.ext_getElem (by simp [BitString.length_of_mem_support_uniformList hc, hm])
            fun i _ _ => by simp
        simp only [PMF.pure_bind, hinv]
      rw [hswap _ hm0, hswap _ hm1]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      exact ih [] already

/-- **Exact `0` one-time CPA advantage for `otpLinearHashCipher`:** holds unconditionally against
every `OracleDistinguisher` regardless of runtime or query count. -/
theorem otpLinearHashCipher_oneTimeCPA_zero (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary)
    (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage
      (ProbComp.eval ((otpLinearHashCipher tagLen htag).cpaOneTimeGame adversary false n))
      (ProbComp.eval ((otpLinearHashCipher tagLen htag).cpaOneTimeGame adversary true n)) = 0 := by
  have heq :
      ProbComp.eval ((otpLinearHashCipher tagLen htag).cpaOneTimeGame adversary false n) =
        ProbComp.eval ((otpLinearHashCipher tagLen htag).cpaOneTimeGame adversary true n) := by
    simp only [SymmetricCipher.cpaOneTimeGame, otpLinearHashCipher, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList, ProbOracleComp.eval_run_interpret_eq_runWith,
      SymmetricCipher.oneTimeCPAEncryptionOracle, PMF.bind_bind, PMF.pure_bind]
    have haux := eval_cpaOneTime_xorPad_eq n
      (BitString.sampleList (tagLen n * n) >>= fun kA =>
        (kA, ·) <$> BitString.sampleList (tagLen n))
      (fun (p : List Bool × List Bool) c =>
        pure (c ++ List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) p.1 c) p.2))
      (adversary n []) false
    dsimp only [PMF.map, Function.comp_def] at haux
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, BitString.eval_sampleList,
      pmf_norm, Function.comp_def] at haux
    refine (PMF.bind_congr_on_support _ _ _ fun kEnc hkEnc => ?_).trans
      (haux.trans (PMF.bind_congr_on_support _ _ _ fun kEnc hkEnc => ?_))
    · refine PMF.bind_congr_on_support _ _ _ fun kA hkA =>
        PMF.bind_congr_on_support _ _ _ fun kB hkB => ?_
      obtain ⟨ht, hm, hd⟩ := otpLinearHashKeyGen_take_drop kB
        (BitString.length_of_mem_support_uniformList hkEnc)
        (BitString.length_of_mem_support_uniformList hkA)
      simp only [ht, hm, hd, apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind, Bool.false_eq_true, ↓reduceIte]
    · refine PMF.bind_congr_on_support _ _ _ fun kA hkA =>
        PMF.bind_congr_on_support _ _ _ fun kB hkB => ?_
      obtain ⟨ht, hm, hd⟩ := otpLinearHashKeyGen_take_drop kB
        (BitString.length_of_mem_support_uniformList hkEnc)
        (BitString.length_of_mem_support_uniformList hkA)
      simp only [ht, hm, hd, apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind, eq_self, ↓reduceIte]
  rw [heq, Game.advantage_self]

private theorem wordHash_sub_uniform {n m : ℕ} {c c' : List Bool}
    (hc : c.length = n) (hc' : c'.length = n) (hne : c' ≠ c) :
    (BitString.uniformList (m * n)).map
        (fun kA => List.zipWith xor (BitString.LinearHash.wordHash m kA c')
          (BitString.LinearHash.wordHash m kA c)) =
      BitString.uniformList m := by
  have hof : c' = List.ofFn (BitString.ofList n c') ∧ c = List.ofFn (BitString.ofList n c) :=
    ⟨(BitString.ofFn_ofList hc').symm, (BitString.ofFn_ofList hc).symm⟩
  have hneq : BitString.ofList n c' ≠ BitString.ofList n c := fun h => by
    have := congrArg List.ofFn h
    rw [BitString.ofFn_ofList hc', BitString.ofFn_ofList hc] at this
    exact hne this
  have hfun : (fun kA => List.zipWith xor (BitString.LinearHash.wordHash m kA c')
      (BitString.LinearHash.wordHash m kA c)) =
      (fun rows => List.ofFn (BitString.LinearHash.hash rows (BitString.ofList n c') -
        BitString.LinearHash.hash rows (BitString.ofList n c))) ∘
      (fun kA => BitString.block (BitString.ofList (m * n) kA)) := by
    funext kA
    dsimp only [Function.comp_def]
    conv_lhs => rw [hof.1, hof.2, BitString.LinearHash.wordHash_eq_ofFn,
      BitString.LinearHash.wordHash_eq_ofFn]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp [Pi.sub_apply, Bool.sub_eq_xor]
  rw [hfun, ← PMF.map_comp, BitString.uniformList_blocks]
  rw [show (fun rows => List.ofFn (BitString.LinearHash.hash rows (BitString.ofList n c') -
        BitString.LinearHash.hash rows (BitString.ofList n c))) =
      List.ofFn ∘ (fun rows => BitString.LinearHash.hash rows (BitString.ofList n c') -
        BitString.LinearHash.hash rows (BitString.ofList n c)) from rfl,
    ← PMF.map_comp, BitString.LinearHash.uniform_hash_sub _ _ hneq]
  rfl

private theorem xor_wordHash_uniform {n m : ℕ} {c c' tag0 : List Bool}
    (hc : c.length = n) (hc' : c'.length = n) (hne : c' ≠ c) (htag0 : tag0.length = m) :
    (BitString.uniformList (m * n)).map
        (fun kA => List.zipWith xor (BitString.LinearHash.wordHash m kA c')
          (List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c))) =
      BitString.uniformList m := by
  have hreassoc : (fun kA => List.zipWith xor (BitString.LinearHash.wordHash m kA c')
      (List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c))) =
      (fun diff => List.zipWith xor diff tag0) ∘
        (fun kA => List.zipWith xor (BitString.LinearHash.wordHash m kA c')
          (BitString.LinearHash.wordHash m kA c)) := by
    funext kA
    refine List.ext_getElem (by simp [htag0]) fun i hi1 hi2 => ?_
    simp only [List.length_zipWith, BitString.LinearHash.length_wordHash, htag0, min_self] at hi1
    simp only [Function.comp_def, List.getElem_zipWith]
    have hiA : i < (BitString.LinearHash.wordHash m kA c').length := by simpa using hi1
    have hiB : i < tag0.length := htag0 ▸ hi1
    have hiC : i < (BitString.LinearHash.wordHash m kA c).length := by simpa using hi1
    cases (BitString.LinearHash.wordHash m kA c')[i] <;>
      cases tag0[i] <;> cases (BitString.LinearHash.wordHash m kA c)[i] <;> rfl
  rw [hreassoc, ← PMF.map_comp, wordHash_sub_uniform hc hc' hne, ← htag0,
    BitString.uniformList_map_zipWith_xor]

private theorem uniformList_map_beq_apply_true_le (m : ℕ) (w : List Bool) :
    ((BitString.uniformList m).map (fun d => w == d)) true ≤ (1 : ℝ≥0∞) / 2 ^ m := by
  rw [PMF.map_apply, tsum_eq_single w]
  · simp only [beq_self_eq_true, ↓reduceIte, one_div]
    simpa [one_div] using BitString.uniformList_apply_le m w
  · intro d hd
    simp [beq_false_of_ne hd.symm]

private theorem otpLinearHash_postQuery_eval_true_le {m n : ℕ}
    (kEnc c0 : List Bool) (hkEnc : kEnc.length = n) (hc0 : c0.length = n)
    (tag0 ct' : List Bool) (htag0 : tag0.length = m) (hne : ct' ≠ c0 ++ tag0) :
    ((BitString.uniformList (m * n)).bind fun kA =>
      PMF.pure ((otpLinearHashCipher (fun _ => m) (ComputableInPolyTime.const m)).decrypt n
        (kEnc ++ kA ++ List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c0))
        ct').isSome) true ≤ (1 : ℝ≥0∞) / 2 ^ m := by
  by_cases hlen : ct'.length = n + m
  · have hc' : (ct'.take n).length = n := by simp [hlen]
    by_cases hsameC : ct'.take n = c0
    · have hzero : ∀ kA ∈ (BitString.uniformList (m * n)).support,
          PMF.pure ((otpLinearHashCipher (fun _ => m) (ComputableInPolyTime.const m)).decrypt n
            (kEnc ++ kA ++ List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c0))
            ct').isSome = PMF.pure false := by
        intro kA hkA
        have hkAL := BitString.length_of_mem_support_uniformList hkA
        obtain ⟨_, hm, hd⟩ := otpLinearHashKeyGen_take_drop
          (List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c0)) hkEnc hkAL
        have hxor : List.zipWith xor (BitString.LinearHash.wordHash m kA c0)
            (List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c0)) = tag0 := by
          refine List.ext_getElem (by simp [htag0]) fun i hi1 hi2 => ?_
          simp [Bool.xor_left_comm]
        have hdropNe : ct'.drop n ≠ tag0 := fun heq =>
          hne (by rw [← List.take_append_drop n ct', hsameC, heq])
        dsimp only [otpLinearHashCipher]
        rw [hm, hd, hsameC, hxor]
        simp [hlen, beq_false_of_ne hdropNe]
      rw [PMF.bind_eq_pure_of_forall_mem_support hzero, PMF.pure_apply]
      simp
    · have hmap : ((BitString.uniformList (m * n)).bind fun kA =>
          PMF.pure ((otpLinearHashCipher (fun _ => m) (ComputableInPolyTime.const m)).decrypt n
            (kEnc ++ kA ++ List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c0))
            ct').isSome) =
          (BitString.uniformList m).map (fun d => ct'.drop n == d) := by
        rw [← xor_wordHash_uniform hc0 hc' hsameC htag0]
        dsimp only [PMF.map, Function.comp_def]
        rw [PMF.bind_bind]
        refine PMF.bind_congr_on_support _ _ _ fun kA hkA => ?_
        have hkAL := BitString.length_of_mem_support_uniformList hkA
        obtain ⟨_, hm, hd⟩ := otpLinearHashKeyGen_take_drop
          (List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c0)) hkEnc hkAL
        dsimp only [otpLinearHashCipher]
        rw [hm, hd]
        simp only [hlen, beq_self_eq_true, ↓reduceIte, PMF.pure_bind]
        cases hEq : (ct'.drop n == List.zipWith xor
            (BitString.LinearHash.wordHash m kA (ct'.take n))
            (List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c0))) <;> simp
      rw [hmap]
      exact uniformList_map_beq_apply_true_le m (ct'.drop n)
  · have hfalse : ((BitString.uniformList (m * n)).bind fun kA =>
        PMF.pure ((otpLinearHashCipher (fun _ => m) (ComputableInPolyTime.const m)).decrypt n
          (kEnc ++ kA ++ List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c0))
          ct').isSome) = PMF.pure false :=
      PMF.bind_eq_pure_of_forall_mem_support fun _ _ => by simp [otpLinearHashCipher, hlen]
    rw [hfalse, PMF.pure_apply]
    simp

private theorem otpLinearHash_ciRun_postQuery_le {m n : ℕ}
    (kEnc c0 tag0 : List Bool) (hkEnc : kEnc.length = n) (hc0 : c0.length = n)
    (htag0 : tag0.length = m) (program : FunctionOracleComp Unit (List Bool)) :
    ((BitString.uniformList (m * n)).bind fun kA =>
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((otpLinearHashCipher (fun _ => m)
          (ComputableInPolyTime.const m)).oneTimeCIEncryptionOracle n
            (kEnc ++ kA ++ List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c0))
            q s))
        program [c0 ++ tag0]).bind fun out =>
          PMF.pure (!out.2.contains out.1 &&
            ((otpLinearHashCipher (fun _ => m) (ComputableInPolyTime.const m)).decrypt n
              (kEnc ++ kA ++ List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c0))
              out.1).isSome)) true ≤ (1 : ℝ≥0∞) / 2 ^ m := by
  have hconst (kA : List Bool) :
      ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((otpLinearHashCipher (fun _ => m)
          (ComputableInPolyTime.const m)).oneTimeCIEncryptionOracle n
            (kEnc ++ kA ++ List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c0))
            q s))
        program [c0 ++ tag0] =
      ProbOracleComp.runWith (fun _ s => PMF.pure ([], s)) program [c0 ++ tag0] := by
    induction program using ProbOracleComp.induction with
    | pure _ => rfl
    | sample_bind m' cont ih =>
      simp only [ProbOracleComp.runWith_sample_bind]
      exact PMF.bind_congr_on_support _ _ _ fun y _ => ih y
    | query_bind req cont ih =>
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        SymmetricCipher.oneTimeCIEncryptionOracle, List.isEmpty_cons, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
      exact ih []
  simp_rw [hconst]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_le_on_support _ fun out hout => ?_
  have hlog : ∀ p : FunctionOracleComp Unit (List Bool),
      ∀ r ∈ (ProbOracleComp.runWith (fun _ (s : List (List Bool)) => PMF.pure ([], s))
        p [c0 ++ tag0]).support, r.2 = [c0 ++ tag0] := by
    intro p
    induction p using ProbOracleComp.induction with
    | pure _ =>
      intro r hr
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hr
      exact congrArg Prod.snd hr
    | sample_bind m' cont ih =>
      intro r hr
      simp only [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hr
      obtain ⟨coin, _, hcont⟩ := hr
      exact ih coin _ hcont
    | query_bind req cont ih =>
      intro r hr
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.pure_bind] at hr
      exact ih [] _ hr
  rw [hlog program out hout]
  by_cases hne : out.1 ≠ c0 ++ tag0
  · simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_false_of_ne hne,
      Bool.not_false, Bool.true_and]
    exact otpLinearHash_postQuery_eval_true_le kEnc c0 hkEnc hc0 tag0 out.1 htag0 hne
  · push Not at hne
    simp [hne]

private theorem otpLinearHash_preQuery_pure_le {m n : ℕ}
    (kEnc ct' : List Bool) (hkEnc : kEnc.length = n) :
    ((BitString.uniformList (m * n)).bind fun kA =>
      (BitString.uniformList m).bind fun kB =>
        PMF.pure ((otpLinearHashCipher (fun _ => m) (ComputableInPolyTime.const m)).decrypt n
          (kEnc ++ kA ++ kB) ct').isSome) true ≤ (1 : ℝ≥0∞) / 2 ^ m := by
  refine Probability.PMF.bind_apply_le_on_support _ fun kA hkA => ?_
  have hkAL := BitString.length_of_mem_support_uniformList hkA
  by_cases hlen : ct'.length = n + m
  · have hmap : ((BitString.uniformList m).bind fun kB =>
        PMF.pure ((otpLinearHashCipher (fun _ => m) (ComputableInPolyTime.const m)).decrypt n
          (kEnc ++ kA ++ kB) ct').isSome) =
        (BitString.uniformList m).map (fun tag => ct'.drop n == tag) := by
      have hxor : BitString.uniformList m = (BitString.uniformList m).map
          (fun kB => List.zipWith xor kB (BitString.LinearHash.wordHash m kA (ct'.take n))) := by
        simpa only [BitString.LinearHash.length_wordHash] using
          (BitString.uniformList_map_zipWith_xor
            (BitString.LinearHash.wordHash m kA (ct'.take n))).symm
      conv_rhs => rw [hxor]
      dsimp only [PMF.map, Function.comp_def]
      rw [PMF.bind_bind]
      simp only [PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun kB hkB => ?_
      have hkBL := BitString.length_of_mem_support_uniformList hkB
      obtain ⟨_, hm, hd⟩ := otpLinearHashKeyGen_take_drop kB hkEnc hkAL
      have hcomm : List.zipWith xor (BitString.LinearHash.wordHash m kA (ct'.take n)) kB =
          List.zipWith xor kB (BitString.LinearHash.wordHash m kA (ct'.take n)) :=
        List.ext_getElem (by simp [hkBL]) fun i _ _ => by simp [Bool.xor_comm]
      dsimp only [otpLinearHashCipher]
      rw [hm, hd]
      simp only [hlen, hcomm, beq_self_eq_true, ↓reduceIte]
      cases hEq : (ct'.drop n ==
          List.zipWith xor kB (BitString.LinearHash.wordHash m kA (ct'.take n))) <;>
        simp
    rw [hmap]
    exact uniformList_map_beq_apply_true_le m (ct'.drop n)
  · have hfalse : ((BitString.uniformList m).bind fun kB =>
        PMF.pure ((otpLinearHashCipher (fun _ => m) (ComputableInPolyTime.const m)).decrypt n
          (kEnc ++ kA ++ kB) ct').isSome) = PMF.pure false :=
      PMF.bind_eq_pure_of_forall_mem_support fun _ _ => by simp [otpLinearHashCipher, hlen]
    rw [hfalse, PMF.pure_apply]
    simp

private theorem otpLinearHash_ciRun_preQuery_le {m n : ℕ}
    (kEnc : List Bool) (hkEnc : kEnc.length = n)
    (program : FunctionOracleComp Unit (List Bool)) :
    ((BitString.uniformList (m * n)).bind fun kA =>
      (BitString.uniformList m).bind fun kB =>
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval ((otpLinearHashCipher (fun _ => m)
            (ComputableInPolyTime.const m)).oneTimeCIEncryptionOracle n
              (kEnc ++ kA ++ kB) q s))
          program []).bind fun out =>
            PMF.pure (!out.2.contains out.1 &&
              ((otpLinearHashCipher (fun _ => m) (ComputableInPolyTime.const m)).decrypt n
                (kEnc ++ kA ++ kB) out.1).isSome)) true ≤ (1 : ℝ≥0∞) / 2 ^ m := by
  induction program using ProbOracleComp.induction with
  | pure ct' =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, List.contains_nil, Bool.not_false,
      Bool.true_and]
    exact otpLinearHash_preQuery_pure_le kEnc ct' hkEnc
  | sample_bind m' cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
    simp_rw [PMF.bind_comm _ (ProbComp.eval (ProbComp.unifFin m'))]
    exact Probability.PMF.bind_apply_le_on_support _ fun coin _ => ih coin
  | query_bind req cont ih =>
    by_cases hreq : req.2.length = n
    · let c0 := List.zipWith xor kEnc req.2
      have hc0 : c0.length = n := by simp [c0, hkEnc, hreq]
      have hreparam : ((BitString.uniformList (m * n)).bind fun kA =>
          (BitString.uniformList m).bind fun kB =>
            (ProbOracleComp.runWith
              (fun q s => ProbComp.eval ((otpLinearHashCipher (fun _ => m)
                (ComputableInPolyTime.const m)).oneTimeCIEncryptionOracle n
                  (kEnc ++ kA ++ kB) q s))
              (ProbOracleComp.query req >>= cont) []).bind fun out =>
                PMF.pure (!out.2.contains out.1 &&
                  ((otpLinearHashCipher (fun _ => m) (ComputableInPolyTime.const m)).decrypt n
                    (kEnc ++ kA ++ kB) out.1).isSome)) =
          (BitString.uniformList m).bind fun tag0 =>
            (BitString.uniformList (m * n)).bind fun kA =>
              let kB := List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c0)
              (ProbOracleComp.runWith
                (fun q s => ProbComp.eval ((otpLinearHashCipher (fun _ => m)
                  (ComputableInPolyTime.const m)).oneTimeCIEncryptionOracle n
                    (kEnc ++ kA ++ kB) q s))
                (cont (c0 ++ tag0)) [c0 ++ tag0]).bind fun out =>
                  PMF.pure (!out.2.contains out.1 &&
                    ((otpLinearHashCipher (fun _ => m) (ComputableInPolyTime.const m)).decrypt n
                      (kEnc ++ kA ++ kB) out.1).isSome) := by
        have hstep1 : ((BitString.uniformList (m * n)).bind fun kA =>
            (BitString.uniformList m).bind fun kB =>
              (ProbOracleComp.runWith
                (fun q s => ProbComp.eval ((otpLinearHashCipher (fun _ => m)
                  (ComputableInPolyTime.const m)).oneTimeCIEncryptionOracle n
                    (kEnc ++ kA ++ kB) q s))
                (ProbOracleComp.query req >>= cont) []).bind fun out =>
                  PMF.pure (!out.2.contains out.1 &&
                    ((otpLinearHashCipher (fun _ => m) (ComputableInPolyTime.const m)).decrypt n
                      (kEnc ++ kA ++ kB) out.1).isSome)) =
            (BitString.uniformList (m * n)).bind fun kA =>
              (BitString.uniformList m).bind fun tag0 =>
                let kB := List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c0)
                (ProbOracleComp.runWith
                  (fun q s => ProbComp.eval ((otpLinearHashCipher (fun _ => m)
                    (ComputableInPolyTime.const m)).oneTimeCIEncryptionOracle n
                      (kEnc ++ kA ++ kB) q s))
                  (cont (c0 ++ tag0)) [c0 ++ tag0]).bind fun out =>
                    PMF.pure (!out.2.contains out.1 &&
                      ((otpLinearHashCipher (fun _ => m) (ComputableInPolyTime.const m)).decrypt n
                        (kEnc ++ kA ++ kB) out.1).isSome) := by
          refine PMF.bind_congr_on_support _ _ _ fun kA hkA => ?_
          have hkAL := BitString.length_of_mem_support_uniformList hkA
          have hxor : BitString.uniformList m = (BitString.uniformList m).map
              (fun tag0 => List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c0)) := by
            simpa only [BitString.LinearHash.length_wordHash] using
              (BitString.uniformList_map_zipWith_xor (BitString.LinearHash.wordHash m kA c0)).symm
          conv_lhs => rw [hxor]
          dsimp only [PMF.map, Function.comp_def]
          rw [PMF.bind_bind]
          refine PMF.bind_congr_on_support _ _ _ fun tag0 htag0 => ?_
          have htag0L := BitString.length_of_mem_support_uniformList htag0
          let kB := List.zipWith xor tag0 (BitString.LinearHash.wordHash m kA c0)
          have hkBL : kB.length = m := by simp [kB, htag0L]
          obtain ⟨ht, hm, hd⟩ := otpLinearHashKeyGen_take_drop kB hkEnc hkAL
          have hdouble : List.zipWith xor (BitString.LinearHash.wordHash m kA c0) kB = tag0 := by
            refine List.ext_getElem (by simp [htag0L, hkBL]) fun i _ _ => ?_
            simp [kB, Bool.xor_left_comm]
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            SymmetricCipher.oneTimeCIEncryptionOracle, List.isEmpty_nil, hreq, beq_self_eq_true,
            Bool.true_and, ↓reduceIte, otpLinearHashCipher, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.pure_bind]
          rw [ht, hm, hd, show List.zipWith xor kEnc req.2 = c0 from rfl, hdouble]
        exact hstep1.trans (PMF.bind_comm _ _ _)
      rw [hreparam]
      refine Probability.PMF.bind_apply_le_on_support _ fun tag0 htag0 => ?_
      exact otpLinearHash_ciRun_postQuery_le kEnc c0 tag0 hkEnc hc0
        (BitString.length_of_mem_support_uniformList htag0) (cont (c0 ++ tag0))
    · have hstep (kA kB : List Bool) :
          ProbOracleComp.runWith
            (fun q s => ProbComp.eval ((otpLinearHashCipher (fun _ => m)
              (ComputableInPolyTime.const m)).oneTimeCIEncryptionOracle n
                (kEnc ++ kA ++ kB) q s))
            (ProbOracleComp.query req >>= cont) [] =
          ProbOracleComp.runWith
            (fun q s => ProbComp.eval ((otpLinearHashCipher (fun _ => m)
              (ComputableInPolyTime.const m)).oneTimeCIEncryptionOracle n
                (kEnc ++ kA ++ kB) q s))
            (cont []) [] := by
        simp [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          SymmetricCipher.oneTimeCIEncryptionOracle, hreq]
      simp_rw [hstep]
      exact ih []

/-- **Information-theoretic `1CI` bound for `otpLinearHashCipher`:** every `CIAdversary`
(regardless of runtime or query count) wins `ciOneTimeGame` with probability at most
`2 ^ (-tagLen n)`. -/
theorem otpLinearHashCipher_oneTimeCI_le (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary)
    (adversary : CIAdversary) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval ((otpLinearHashCipher tagLen htag).ciOneTimeGame adversary n)) ≤
      ((2 : ℝ≥0) ^ tagLen n)⁻¹ := by
  refine Game.succProbability_le_iff_apply_true_le.mpr ?_
  rw [ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat, ← one_div]
  simp only [SymmetricCipher.ciOneTimeGame, SymmetricCipher.oneTimeCIEncryptionOracle,
    otpLinearHashCipher, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    ProbOracleComp.eval_run_interpret_eq_runWith, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_apply_le_on_support _ fun kEnc hkEnc => ?_
  have hpre := otpLinearHash_ciRun_preQuery_le (m := tagLen n) kEnc
    (BitString.length_of_mem_support_uniformList hkEnc) (adversary n [])
  simp only [SymmetricCipher.oneTimeCIEncryptionOracle, otpLinearHashCipher] at hpre
  simpa using hpre

/-- **Non-vacuous concrete `AEWithinQueries` `1CCA` bound for `otpLinearHashCipher`:**
every `(qe, qd)` adversary has `ccaOneTimeGame` advantage at most `4 * qd / 2 ^ tagLen n`
(which is strictly `< 1` whenever `4 * qd < 2 ^ tagLen n`). -/
theorem otpLinearHashCipher_ccaOneTime_indistinguishableWithin_queries (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((otpLinearHashCipher tagLen htag).ccaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval ((otpLinearHashCipher tagLen htag).ccaOneTimeGame adv true n))
      AEWithinQueries (fun n r => 4 * (r.2 : ℝ≥0) * ((2 : ℝ≥0) ^ tagLen n)⁻¹) := by
  simpa only [zero_add] using
    ccaOneTime_indistinguishableWithin_four_mul_queries_of_oneTimeAE
      (otpLinearHashCipher tagLen htag)
      (fun n _ adv _ => (otpLinearHashCipher_oneTimeCPA_zero tagLen htag adv n).le)
      (fun n _ adv _ => otpLinearHashCipher_oneTimeCI_le tagLen htag adv n)

/-- When `tagLen n = n`, `otpLinearHashCipher id` satisfies asymptotic
`OneTimeAuthenticatedEncryption` (witnessed directly from its query-bounded bounds). -/
theorem oneTimeAuthenticatedEncryption_otpLinearHashCipher :
    (otpLinearHashCipher id ComputableInPolyTime.id').OneTimeAuthenticatedEncryption :=
  ⟨fun adv _ => by
     simp only [otpLinearHashCipher_oneTimeCPA_zero]
     negligible,
   SymmetricCipher.OneTimeCiphertextIntegrity.of_negligible fun adv _ => by
     negligible using fun n => otpLinearHashCipher_oneTimeCI_le id ComputableInPolyTime.id' adv n⟩

/-- Asymptotic `OneTimeINDCCA` for `otpLinearHashCipher id`, recovered directly from its concrete
query-bounded `1AE` bounds via `oneTimeINDCCA_of_oneTimeAE_withinQueries`. -/
theorem oneTimeINDCCA_otpLinearHashCipher :
    (otpLinearHashCipher id ComputableInPolyTime.id').OneTimeINDCCA :=
  oneTimeINDCCA_of_oneTimeAE_withinQueries (otpLinearHashCipher id ComputableInPolyTime.id')
    (fun n _ adv _ => (otpLinearHashCipher_oneTimeCPA_zero id ComputableInPolyTime.id' adv n).le)
    (fun n _ adv _ => otpLinearHashCipher_oneTimeCI_le id ComputableInPolyTime.id' adv n)
    (fun _ _ => by negligible)
    fun Q hQ => by
      dsimp only [id_eq]
      negligible

private def twoTimePadCPAAdversary : OracleDistinguisher :=
  fun n _ => do
    let m0 := List.replicate n false
    let m1 := List.replicate n true
    let c1 ← List.take (2 * n) <$> ProbOracleComp.query ((), encProd encBits encBits (m0, m0))
    let c2 ← List.take (2 * n) <$> ProbOracleComp.query ((), encProd encBits encBits (m0, m1))
    return (c1.take n != c2.take n)

/-- `otpLinearHashCipher` fails multi-query `INDCPA` (`1AE ∧ 1CCA ∧ ¬ INDCPA`): two encryption
queries reuse the same pad `kEnc`, distinguishing `(0^n, 0^n)` from `(0^n, 1^n)` with advantage
`1` for every `n ≥ 1`. -/
theorem not_indcpa_otpLinearHashCipher (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) :
    ¬ (otpLinearHashCipher tagLen htag).INDCPA := by
  intro hcpa
  have hadvPPT : IsOraclePPT encBool twoTimePadCPAAdversary := by
    unfold twoTimePadCPAAdversary
    ppt
  have heval (bit : Bool) (n : ℕ) (hn : 1 ≤ n) :
      ProbComp.eval ((otpLinearHashCipher tagLen htag).cpaGame twoTimePadCPAAdversary bit n) =
        PMF.pure bit := by
    simp only [SymmetricCipher.cpaGame, symmetricCPAGameOn,
      twoTimePadCPAAdversary, otpLinearHashCipher, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList, runWith_norm, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kEnc hkEnc =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun kA hkA =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun kB hkB => ?_
    have hkEncL := BitString.length_of_mem_support_uniformList hkEnc
    have hkAL := BitString.length_of_mem_support_uniformList hkA
    obtain ⟨ht, hm, hd⟩ := otpLinearHashKeyGen_take_drop kB hkEncL hkAL
    have hpair (m0 m1 : List Bool) :
        undelimit (encProd encBits encBits (m0, m1)) = m0 ∧
          dropDelimited (encProd encBits encBits (m0, m1)) = m1 := by
      simp [encProd_apply]
    simp only [symmetricCPAReplyOn, ht, hm, hd, ProbComp.eval_pure, PMF.pure_bind,
      (hpair _ _).1, (hpair _ _).2, List.length_replicate, beq_self_eq_true, Bool.and_self,
      ↓reduceIte]
    have hl (m : List Bool) (hmL : m.length = n) :
        (List.take (2 * n) (List.zipWith xor kEnc m ++
          List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA (List.zipWith xor kEnc m))
            kB)).take n = List.zipWith xor kEnc m := by
      have hcL : (List.zipWith xor kEnc m).length = n := by simp [hkEncL, hmL]
      rw [List.take_take, Nat.min_eq_left (by omega), List.take_append_of_le_length hcL.ge,
        List.take_of_length_le hcL.le]
    cases bit
    · simp [hl _ List.length_replicate]
    · simp only [eq_self, ↓reduceIte, hl _ List.length_replicate]
      by_cases hEq : List.zipWith xor kEnc (List.replicate n false) =
          List.zipWith xor kEnc (List.replicate n true)
      · have hinv := congrArg (List.zipWith xor kEnc) hEq
        rw [BitString.zipWith_xor_self_left kEnc _ (hkEncL.trans List.length_replicate.symm),
          BitString.zipWith_xor_self_left kEnc _ (hkEncL.trans List.length_replicate.symm)]
          at hinv
        have h0 := congrArg List.head? hinv
        cases m0 : n with
        | zero => omega
        | succ m' => rw [m0] at h0; simp [List.replicate_succ] at h0
      · rw [bne_iff_ne.mpr hEq]
  have hneg := (hcpa twoTimePadCPAAdversary hadvPPT).shift 1
  have h1 : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := hneg.congr fun n => by
    dsimp only
    rw [heval false (n + 1) (by omega), heval true (n + 1) (by omega),
      Game.advantage_pure_of_ne Bool.false_ne_true]
  exact not_negligible_const one_ne_zero h1

/-- Explicit `(1, qd)`-query distinguisher proving linear-`Qd` sharpness of Theorem 9.1 against
`otpLinearHashCipher`: encrypts `(0^n, 1^n)`, flips the leading ciphertext bit via `flipHeadBit`,
and queries the first `qd n` distinct `tagLen n`-bit tags in `(BitString.enumList (tagLen n))`,
outputting `true` iff any decryption query yields `some (flipHeadBit (1^n))`. -/
@[expose] def tagGuessCCAAdv (tagLen qd : ℕ → ℕ) : CCAAdversary :=
  fun n _ => do
    let ct ← List.take (n + tagLen n) <$>
      ProbOracleComp.query (false, encProd encBits encBits
        (List.replicate n false, List.replicate n true))
    let c' := flipHeadBit (ct.take n)
    ((BitString.enumList (tagLen n)).take (qd n)).foldlM (fun acc tag => do
      let reply ← List.take (n + 1) <$> ProbOracleComp.query (true, c' ++ tag)
      return acc || (reply == encSilentOption encBits
        (some (flipHeadBit (List.replicate n true))))) false

private theorem isDecryptionQueryBounded_tagGuessLoop {n : ℕ} (c' : List Bool)
    (tags : List (List Bool)) (acc : Bool) :
    SymmetricCipher.IsDecryptionQueryBounded
      (tags.foldlM (fun acc tag => do
        let reply ← List.take (n + 1) <$> ProbOracleComp.query (true, c' ++ tag)
        return acc || (reply == encSilentOption encBits
          (some (flipHeadBit (List.replicate n true))))) acc) tags.length := by
  induction tags generalizing acc with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons tag rest ih =>
    simp only [List.foldlM_cons, List.length_cons, bind_assoc, pure_bind]
    have hq : SymmetricCipher.IsDecryptionQueryBounded
        (List.take (n + 1) <$> ProbOracleComp.query (true, c' ++ tag)) 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query (Sum.inr (true, c' ++ tag))).mono (by simp))
    exact (OracleComp.IsCostBounded.bind (n := 1) (m := rest.length) hq fun _ => ih _).mono
      (by omega)

/-- `tagGuessCCAAdv tagLen qd` satisfies `AEWithinQueries n (1, qd n)` for every `n`. -/
theorem aeWithinQueries_tagGuessCCAAdv (tagLen qd : ℕ → ℕ) (n : ℕ) :
    AEWithinQueries n (1, qd n) (tagGuessCCAAdv tagLen qd) := by
  unfold tagGuessCCAAdv
  refine ⟨?_, ?_⟩
  · have hq0 : SymmetricCipher.IsEncryptionQueryBounded
        (List.take (n + tagLen n) <$> ProbOracleComp.query (false, encProd encBits encBits
          (List.replicate n false, List.replicate n true))) 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query (Sum.inr (false, _))).mono (by simp))
    refine (OracleComp.IsCostBounded.bind (n := 1) (m := 0) hq0 fun ct => ?_).mono (by omega)
    have hloop (tags : List (List Bool)) (acc : Bool) :
        SymmetricCipher.IsEncryptionQueryBounded (tags.foldlM (fun acc tag => do
          let reply ← List.take (n + 1) <$> ProbOracleComp.query
            (true, flipHeadBit (ct.take n) ++ tag)
          return acc || (reply == encSilentOption encBits
            (some (flipHeadBit (List.replicate n true))))) acc) 0 := by
      induction tags generalizing acc with
      | nil => exact OracleComp.IsCostBounded.pure _ 0
      | cons tag rest ih =>
        simp only [List.foldlM_cons, bind_assoc, pure_bind]
        have hqd0 : SymmetricCipher.IsEncryptionQueryBounded
            (List.take (n + 1) <$> ProbOracleComp.query
              (true, flipHeadBit (ct.take n) ++ tag)) 0 :=
          (OracleComp.isCostBounded_map_iff _ _ _).mpr
            ((OracleComp.IsCostBounded.query (Sum.inr (true, _))).mono (by simp))
        exact (OracleComp.IsCostBounded.bind (n := 0) (m := 0) hqd0 fun _ => ih _).mono
          (by omega)
    exact hloop _ false
  · have hq0 : SymmetricCipher.IsDecryptionQueryBounded
        (List.take (n + tagLen n) <$> ProbOracleComp.query (false, encProd encBits encBits
          (List.replicate n false, List.replicate n true))) 0 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query (Sum.inr (false, _))).mono (by simp))
    exact (OracleComp.IsCostBounded.bind (n := 0) (m := qd n) hq0 fun ct =>
      (isDecryptionQueryBounded_tagGuessLoop _ _ false).mono
        (List.length_take_le _ _)).mono (by omega)

private theorem tagGuessLoop_runWith_eval (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) {n : ℕ}
    (kEnc kA kB c0 c' target : List Bool) (bit : Bool) (tags : List (List Bool))
    (hEnc : kEnc.length = n) (hA : kA.length = tagLen n * n)
    (hc0 : c0.length = n) (hc' : c'.length = n) (hcne : c' ≠ c0)
    (htags : ∀ tag ∈ tags, tag.length = tagLen n) (acc : Bool) :
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((otpLinearHashCipher tagLen htag).oneTimeCCAOracle n
        (kEnc ++ kA ++ kB) bit q s))
      (tags.foldlM (fun acc tag => do
        let reply ← List.take (n + 1) <$> ProbOracleComp.query (true, c' ++ tag)
        return acc || (reply == encSilentOption encBits (some target))) acc)
      [c0 ++ List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c0) kB] =
    PMF.pure (acc || (tags.contains
      (List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c') kB) &&
        (List.zipWith xor kEnc c' == target)),
      [c0 ++ List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c0) kB]) := by
  have hEncTake := otpLinearHashKeyGen_take_drop kB hEnc hA
  induction tags generalizing acc with
  | nil => simp [ProbOracleComp.runWith_pure]
  | cons tag rest ih =>
    have htagLen : tag.length = tagLen n := htags tag (by simp)
    have hneCt : c' ++ tag ≠ c0 ++
        List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c0) kB := fun h => by
      have ht := congrArg (List.take n) h
      rw [List.take_left' hc', List.take_left' hc0] at ht
      exact hcne ht
    have hctLen : (c' ++ tag).length = n + tagLen n := by simp [hc', htagLen]
    have hdec : (otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ kB) (c' ++ tag) =
        if tag == List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c') kB then
          some (List.zipWith xor kEnc c')
        else none := by
      dsimp only [otpLinearHashCipher]
      rw [hEncTake.1, hEncTake.2.1, hEncTake.2.2, List.take_left' hc', List.drop_left' hc']
      simp [hctLen]
    have hplainLen : (List.zipWith xor kEnc c').length = n := by simp [hEnc, hc']
    have hcond : (List.take (n + 1) (encSilentOption encBits
        ((otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ kB) (c' ++ tag))) ==
        encSilentOption encBits (some target)) =
        ((tag == List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c') kB) &&
          (List.zipWith xor kEnc c' == target)) := by
      rw [hdec]
      by_cases hmatch :
          tag == List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c') kB
      · by_cases heq : List.zipWith xor kEnc c' == target <;>
          simp [hmatch, heq, encSilentOption, encBits, List.take_of_length_le hplainLen.le]
      · simp [hmatch, encSilentOption, encBits]
    have hcomm : (tag == List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c') kB) =
        (List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c') kB == tag) := by
      simp [eq_comm]
    rw [List.foldlM_cons]
    simp only [bind_assoc, pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, SymmetricCipher.oneTimeCCAOracle, eq_self, ↓reduceIte,
      List.contains_cons, List.contains_nil, Bool.or_false]
    simp only [beq_false_of_ne hneCt, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.pure_map, Prod.map, id_eq, PMF.pure_bind, hcond, hcomm,
      Bool.and_or_distrib_right]
    simpa only [SymmetricCipher.oneTimeCCAOracle, eq_self, ↓reduceIte, Bool.or_assoc] using
      ih (fun t ht => htags t (by simp [ht]))
        (acc || (List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c') kB == tag &&
          List.zipWith xor kEnc c' == target))

private theorem eval_ccaOneTimeGame_tagGuess (tagLen qd : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) {n : ℕ} (hn : 1 ≤ n) (bit : Bool) :
    ProbComp.eval ((otpLinearHashCipher tagLen htag).ccaOneTimeGame
        (tagGuessCCAAdv tagLen qd) bit n) =
      if bit then
        (BitString.uniformList (tagLen n)).map
          ((BitString.enumList (tagLen n)).take (qd n)).contains
      else PMF.pure false := by
  let msg : List Bool := List.replicate n bit
  let tgt : List Bool := flipHeadBit (List.replicate n true)
  have hmsgLen : msg.length = n := List.length_replicate
  have hpair :
      undelimit (encProd encBits encBits (List.replicate n false, List.replicate n true)) =
        List.replicate n false ∧
      dropDelimited (encProd encBits encBits (List.replicate n false, List.replicate n true)) =
        List.replicate n true := by
    simp [encProd_apply]
  simp only [SymmetricCipher.ccaOneTimeGame, tagGuessCCAAdv, otpLinearHashCipher,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, SymmetricCipher.oneTimeCCAOracle,
    Bool.false_eq_true, List.isEmpty_nil, hpair.1, hpair.2,
    List.length_replicate, beq_self_eq_true, Bool.and_self, ↓reduceIte, PMF.bind_bind,
    PMF.pure_map, Prod.map, id_eq, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _
      (fun _ => if bit then
        (BitString.uniformList (tagLen n)).map
          ((BitString.enumList (tagLen n)).take (qd n)).contains
      else PMF.pure false) fun kEnc hkEnc => ?_).trans (by cases bit <;> simp [PMF.bind_const])
  refine (PMF.bind_congr_on_support _ _
      (fun _ => if bit then
        (BitString.uniformList (tagLen n)).map
          ((BitString.enumList (tagLen n)).take (qd n)).contains
      else PMF.pure false) fun kA hkA => ?_).trans (by cases bit <;> simp [PMF.bind_const])
  have hEnc := BitString.length_of_mem_support_uniformList hkEnc
  have hA := BitString.length_of_mem_support_uniformList hkA
  refine (PMF.bind_congr_on_support _ _
      (fun kB => PMF.pure (if bit then ((BitString.enumList (tagLen n)).take (qd n)).contains
        (List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA
          (flipHeadBit (List.zipWith xor kEnc msg))) kB) else false))
      fun kB _hkB => ?_).trans ?_
  · have hTake := otpLinearHashKeyGen_take_drop kB hEnc hA
    have hc0Len : (List.zipWith xor kEnc msg).length = n := by simp [hEnc, hmsgLen]
    have hc'Len : (flipHeadBit (List.zipWith xor kEnc msg)).length = n := by
      have hne := List.ne_nil_of_length_pos (by omega : 0 < (List.zipWith xor kEnc msg).length)
      exact (length_flipHeadBit_of_ne_nil hne).trans hc0Len
    have hexp : List.zipWith xor kEnc (flipHeadBit (List.zipWith xor kEnc msg)) =
        flipHeadBit msg := by
      have hkpos : 0 < kEnc.length := by omega
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hkpos) with
        ⟨k0, ks, hkcons⟩
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < msg.length)) with
        ⟨m0, ms, hmcons⟩
      have hhd : (xor k0 !(xor k0 m0)) = !m0 := by cases k0 <;> cases m0 <;> rfl
      have htail : ks.length = ms.length := by simpa [hkcons, hmcons] using hEnc.trans hmsgLen.symm
      simp only [hkcons, hmcons, flipHeadBit, List.zipWith_cons_cons, List.headD_cons,
        List.tail_cons, hhd, BitString.zipWith_xor_self_left ks ms htail]
    have hloop := tagGuessLoop_runWith_eval tagLen htag kEnc kA kB (List.zipWith xor kEnc msg)
      (flipHeadBit (List.zipWith xor kEnc msg)) tgt bit
      ((BitString.enumList (tagLen n)).take (qd n))
      hEnc hA hc0Len hc'Len (flipHeadBit_ne_self _)
      (fun t ht => BitString.length_of_mem_enumList (List.mem_of_mem_take ht)) false
    have hcmp : (flipHeadBit msg == tgt) = bit := by
      cases bit <;> cases n with
      | zero => omega
      | succ _ => simp [msg, tgt, List.replicate_succ, flipHeadBit]
    have hloop' := congrArg (PMF.map Prod.fst) hloop
    simp only [PMF.pure_map, Bool.false_or, hexp, hcmp, SymmetricCipher.oneTimeCCAOracle,
      otpLinearHashCipher] at hloop'
    have htakePfx : (List.take (n + tagLen n) (List.zipWith xor kEnc msg ++
        List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA
          (List.zipWith xor kEnc msg)) kB)).take n = List.zipWith xor kEnc msg := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.take_left' hc0Len]
    have hmsgEq : (if bit then List.replicate n true else List.replicate n false) = msg := by
      cases bit <;> rfl
    simp only [hTake.1, hTake.2.1, hTake.2.2, hmsgEq, htakePfx] at hloop' ⊢
    change (ProbOracleComp.runWith _ _ _).map Prod.fst = _
    cases bit
    · simpa only [tgt, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using hloop'
    · simpa only [tgt, Bool.and_true, eq_self, ↓reduceIte] using hloop'
  · cases bit
    · simp [PMF.bind_const]
    · simp only [↓reduceIte]
      have hxor : (BitString.uniformList (tagLen n)).map (fun kB => List.zipWith xor
          (BitString.LinearHash.wordHash (tagLen n) kA
            (flipHeadBit (List.zipWith xor kEnc msg))) kB) =
          BitString.uniformList (tagLen n) := by
        have hcomm : (fun kB => List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA
            (flipHeadBit (List.zipWith xor kEnc msg))) kB) =
            (fun kB => List.zipWith xor kB (BitString.LinearHash.wordHash (tagLen n) kA
              (flipHeadBit (List.zipWith xor kEnc msg)))) := by
          funext kB
          refine List.ext_getElem (by simp [BitString.LinearHash.length_wordHash, Nat.min_comm])
            fun i _ _ => ?_
          simp [Bool.xor_comm]
        rw [hcomm]
        simpa only [BitString.LinearHash.length_wordHash] using
          BitString.uniformList_map_zipWith_xor (BitString.LinearHash.wordHash (tagLen n) kA
            (flipHeadBit (List.zipWith xor kEnc msg)))
      change PMF.map (((BitString.enumList (tagLen n)).take (qd n)).contains ∘ _) _ = _
      rw [← PMF.map_comp, hxor]

/-- **Linear-`Qd` sharpness lower bound for Theorem 9.1 (`1AE ⇒ 1CCA`):**
for `1 ≤ n` and `qd n ≤ 2 ^ tagLen n`, `tagGuessCCAAdv tagLen qd` makes `(1, qd n)` queries
(`AEWithinQueries`) against `otpLinearHashCipher tagLen htag` and achieves exact `ccaOneTimeGame`
advantage `(qd n : ℝ≥0) / (2 : ℝ≥0) ^ tagLen n` (matching the `qd * 2^(-tagLen n)` upper bound up
to a constant factor). -/
theorem advantage_ccaOneTimeGame_otpLinearHashCipher_tagGuess (tagLen qd : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) {n : ℕ} (hn : 1 ≤ n)
    (hqd : qd n ≤ 2 ^ tagLen n) :
    Game.advantage
      (ProbComp.eval ((otpLinearHashCipher tagLen htag).ccaOneTimeGame
        (tagGuessCCAAdv tagLen qd) false n))
      (ProbComp.eval ((otpLinearHashCipher tagLen htag).ccaOneTimeGame
        (tagGuessCCAAdv tagLen qd) true n)) =
      (qd n : ℝ≥0) / (2 : ℝ≥0) ^ tagLen n := by
  let tags := (BitString.enumList (tagLen n)).take (qd n)
  rw [eval_ccaOneTimeGame_tagGuess tagLen qd htag hn false,
    eval_ccaOneTimeGame_tagGuess tagLen qd htag hn true]
  simp only [Bool.false_eq_true, ↓reduceIte, Game.advantage_pure_false_left, Game.succProbability]
  have hprob : ((BitString.uniformList (tagLen n)).map tags.contains) true =
      ((qd n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ tagLen n)⁻¹) := by
    have hmap : (BitString.uniformList (tagLen n)).map tags.contains =
        (PMF.uniformOfFintype (BitString (tagLen n))).map
          fun w => tags.contains (List.ofFn w) := by
      simp [BitString.uniformList, PMF.map_comp, Function.comp_def]
    rw [hmap, PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, BitString, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, eq_comm (a := true)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← BitString.countP_enumList (tagLen n) tags.contains]
    have hsplit : (BitString.enumList (tagLen n)).countP tags.contains =
        tags.countP tags.contains +
          ((BitString.enumList (tagLen n)).drop (qd n)).countP tags.contains := by
      conv_lhs => rw [← List.take_append_drop (qd n) (BitString.enumList (tagLen n))]
      exact List.countP_append
    have hfirst : tags.countP tags.contains = qd n := by
      rw [List.countP_eq_length.mpr (fun x hx => List.contains_iff_mem.mpr hx)]
      exact List.length_take_of_le (by simpa [BitString.length_enumList] using hqd)
    have hnodup : (tags ++ (BitString.enumList (tagLen n)).drop (qd n)).Nodup := by
      rw [List.take_append_drop]
      exact BitString.nodup_enumList (tagLen n)
    have hsecond : ((BitString.enumList (tagLen n)).drop (qd n)).countP tags.contains = 0 := by
      rw [List.countP_eq_zero]
      intro x hx hmem
      exact (List.disjoint_of_nodup_append hnodup).symm hx (List.contains_iff_mem.mp hmem)
    rw [hsplit, hfirst, hsecond, add_zero]
  rw [hprob]
  ennreal_to_nnreal
  rw [div_eq_mul_inv]

end OTPLinearHashWitness

/-! ### Section 4: Malleability and Missing-Integrity Concrete Separations -/

section ConcreteSeparations

/-- `SymmetricCipher.maulCCAAdversary` satisfies `AEWithinQueries n (1, 1)` (`1` encryption query
and `1` decryption query). -/
theorem aeWithinQueries_maulCCAAdversary (maul : ℕ → List Bool → List Bool)
    (target : Bool) (ctBound : ℕ → ℕ) (n : ℕ) :
    AEWithinQueries n (1, 1) (SymmetricCipher.maulCCAAdversary maul target ctBound) := by
  unfold SymmetricCipher.maulCCAAdversary
  refine ⟨?_, ?_⟩
  · refine OracleComp.IsCostBounded.bind (n := 1) (m := 0)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr (false, _)))) fun _ => ?_
    refine OracleComp.IsCostBounded.bind (n := 0) (m := 0)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr (true, _)))) fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  · refine OracleComp.IsCostBounded.bind (n := 0) (m := 1)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr (false, _)))) fun _ => ?_
    refine OracleComp.IsCostBounded.bind (n := 1) (m := 0)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr (true, _)))) fun _ =>
      OracleComp.IsCostBounded.pure _ 0

/-- Exact `= 1` one-time CCA advantage lower bound from a `1`-query ciphertext maul at `n ≥ 1`. -/
theorem advantage_ccaOneTimeGame_maulCCAAdversary_eq_one (E : SymmetricCipher)
    {maul : ℕ → List Bool → List Bool} (target : Bool) (ctBound : ℕ → ℕ) {n : ℕ}
    (hn : 1 ≤ n) (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hmaul : ∀ bit, ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n bit))).support,
        maul n ct ≠ ct ∧
          E.decrypt n k (maul n ct) = some (List.replicate n (cond target bit !bit))) :
    Game.advantage
      (ProbComp.eval (E.ccaOneTimeGame (SymmetricCipher.maulCCAAdversary maul target ctBound)
        false n))
      (ProbComp.eval (E.ccaOneTimeGame (SymmetricCipher.maulCCAAdversary maul target ctBound)
        true n)) = 1 := by
  rw [E.eval_ccaOneTimeGame_maulCCAAdversary_eq_pure target false ctBound (Or.inr hn) hctBound
      (hmaul false),
    E.eval_ccaOneTimeGame_maulCCAAdversary_eq_pure target true ctBound (Or.inl rfl) hctBound
      (hmaul true)]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

/-- Concrete `AEWithinQueries` `1CCA` refutation from a `1`-query ciphertext maul: no bound
`ε` with `ε n (1, 1) < 1` can hold. -/
theorem not_ccaOneTime_indistinguishableWithin_of_maul (E : SymmetricCipher)
    {maul : ℕ → List Bool → List Bool} (target : Bool) (ctBound : ℕ → ℕ) {n : ℕ}
    (hn : 1 ≤ n) (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hmaul : ∀ bit, ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n bit))).support,
        maul n ct ≠ ct ∧
          E.decrypt n k (maul n ct) = some (List.replicate n (cond target bit !bit)))
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (hlt : ε n (1, 1) < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval (E.ccaOneTimeGame adv false m))
      (fun adv m => ProbComp.eval (E.ccaOneTimeGame adv true m))
      AEWithinQueries ε :=
  Game.IndistinguishableWithin.not_of_lt n (1, 1)
    (SymmetricCipher.maulCCAAdversary maul target ctBound)
    (aeWithinQueries_maulCCAAdversary maul target ctBound n)
    (by
      rw [advantage_ccaOneTimeGame_maulCCAAdversary_eq_one E target ctBound hn hctBound hmaul]
      exact hlt)

/-- Pure unauthenticated one-time pad cipher (`encrypt n k msg = pure (k ⊕ msg)`): achieves
exact `0` one-time CPA error against all unbounded adversaries, yet is malleable under
bitwise negation. -/
@[expose] noncomputable def otpCipher : SymmetricCipher where
  keyGen := BitString.sampleList
  encrypt _ k msg := pure (List.zipWith xor k msg)
  decrypt n k ct := if ct.length == n then some (List.zipWith xor k ct) else none
  ctSpace n ct := ct.length == n
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by fun_prop
  decrypt_encrypt n k hk msg hmsg ct hct := by
    simp only [ProbComp.eval_pure, BitString.eval_sampleList, PMF.mem_support_pure_iff] at hk hct
    subst hct
    have hkL := BitString.length_of_mem_support_uniformList hk
    have hctL : (List.zipWith xor k msg).length = n := by simp [hkL, hmsg]
    simp only [hctL, beq_self_eq_true, ↓reduceIte]
    exact congrArg some (BitString.zipWith_xor_self_left k msg (hkL.trans hmsg.symm))
  decrypt_eq_none_of_ctSpace_eq_false n k ct h := by simp_all

/-- **Exact `0` one-time CPA advantage for `otpCipher`** against all unbounded adversaries. -/
theorem otpCipher_oneTimeCPA_zero (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (otpCipher.cpaOneTimeGame adversary false n))
      (ProbComp.eval (otpCipher.cpaOneTimeGame adversary true n)) = 0 := by
  have heq : ProbComp.eval (otpCipher.cpaOneTimeGame adversary false n) =
      ProbComp.eval (otpCipher.cpaOneTimeGame adversary true n) := by
    simp only [SymmetricCipher.cpaOneTimeGame, otpCipher,
      SymmetricCipher.oneTimeCPAEncryptionOracle, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbOracleComp.eval_run_interpret_eq_runWith]
    have haux := eval_cpaOneTime_xorPad_eq n (pure ())
      (fun _ c => pure c) (adversary n []) false
    dsimp only [PMF.map, Function.comp_def] at haux
    simp only [ProbComp.eval_pure, PMF.pure_bind] at haux
    refine (PMF.bind_congr_on_support _ _ _ fun _ _ => ?_).trans
      (haux.trans (PMF.bind_congr_on_support _ _ _ fun _ _ => ?_))
    · simp only [apply_ite ProbComp.eval, ProbComp.eval_pure]
      rfl
    · simp only [apply_ite ProbComp.eval, ProbComp.eval_pure]
      rfl
  rw [heq, Game.advantage_self]

/-- `otpCipher` satisfies asymptotic `OneTimeINDCPA`. -/
theorem otpCipher_oneTimeINDCPA : otpCipher.OneTimeINDCPA := fun adv _ => by
  simp only [otpCipher_oneTimeCPA_zero]
  exact negligible_zero

/-- Bitwise negation via `maulCCAAdversary (fun _ ct => ct.map Bool.not) false id`
achieves exact `1` `ccaOneTimeGame` advantage against `otpCipher` for `1 ≤ n`. -/
theorem advantage_ccaOneTimeGame_otpCipher_bitFlip_eq_one {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval (otpCipher.ccaOneTimeGame
        (SymmetricCipher.maulCCAAdversary (fun _ ct => ct.map Bool.not) false id) false n))
      (ProbComp.eval (otpCipher.ccaOneTimeGame
        (SymmetricCipher.maulCCAAdversary (fun _ ct => ct.map Bool.not) false id) true n)) =
      1 := by
  refine advantage_ccaOneTimeGame_maulCCAAdversary_eq_one otpCipher false id hn
    (fun k hk msg hmsg ct hct => by
      simp only [otpCipher, ProbComp.eval_pure, BitString.eval_sampleList,
        PMF.mem_support_pure_iff] at hk hct
      subst hct
      simp [BitString.length_of_mem_support_uniformList hk, hmsg])
    fun bit k hk ct hct => ?_
  simp only [otpCipher, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.mem_support_pure_iff] at hk hct
  subst hct
  have hkL := BitString.length_of_mem_support_uniformList hk
  have hcL : (List.zipWith xor k (List.replicate n bit)).length = n := by simp [hkL]
  refine ⟨fun hEq => ?_, ?_⟩
  · have h0 := congrArg List.head? hEq
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 <
        (List.zipWith xor k (List.replicate n bit)).length)) with ⟨b, bs, hcons⟩
    rw [hcons] at h0
    cases b <;> simp at h0
  · simp only [otpCipher, List.length_map, hcL, beq_self_eq_true, ↓reduceIte, Bool.cond_false]
    congr 1
    refine List.ext_getElem (by simp [hkL]) fun i hi1 hi2 => ?_
    simp [List.getElem_zipWith]

/-- `otpCipher` fails `OneTimeINDCCA` (separating `OneTimeINDCPA` from `OneTimeINDCCA`). -/
theorem not_oneTimeINDCCA_otpCipher : ¬ otpCipher.OneTimeINDCCA := by
  refine SymmetricCipher.not_oneTimeINDCCA_of_maul otpCipher
    (maul := fun _ ct => ct.map Bool.not) (by fun_prop) false 1 fun n hn bit k hk ct hct => ?_
  simp only [otpCipher, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.mem_support_pure_iff] at hk hct
  subst hct
  have hkL := BitString.length_of_mem_support_uniformList hk
  have hcL : (List.zipWith xor k (List.replicate n bit)).length = n := by simp [hkL]
  refine ⟨fun hEq => ?_, ?_⟩
  · have h0 := congrArg List.head? hEq
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 <
        (List.zipWith xor k (List.replicate n bit)).length)) with ⟨b, bs, hcons⟩
    rw [hcons] at h0
    cases b <;> simp at h0
  · simp only [otpCipher, List.length_map, hcL, beq_self_eq_true, ↓reduceIte, Bool.cond_false]
    congr 1
    refine List.ext_getElem (by simp [hkL]) fun i hi1 hi2 => ?_
    simp [List.getElem_zipWith]

/-- `SymmetricCipher.simConstForgeCCA` preserves `AEWithinQueries` without increasing either
encryption or decryption queries. -/
theorem aeWithinQueries_simConstForgeCCA (oneTime : Bool) (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) {n : ℕ} {r : ℕ × ℕ} {adversary : CCAAdversary}
    (h : AEWithinQueries n r adversary) :
    AEWithinQueries n r
      (SymmetricCipher.simConstForgeCCA oneTime ctBound decBound adversary) :=
  ⟨SymmetricCipher.isEncryptionQueryBounded_simConstForgeCCA h.1,
   SymmetricCipher.isDecryptionQueryBounded_simConstForgeCCA h.2⟩

/-- Concrete `AEWithinQueries` CCA preservation for `SymmetricCipher.constForgeExtension`. -/
theorem constForgeExtension_cca_indistinguishableWithin_queries (E : SymmetricCipher)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaGame adv true n)) AEWithinQueries ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((SymmetricCipher.constForgeExtension E).ccaGame adv false n))
      (fun adv n => ProbComp.eval ((SymmetricCipher.constForgeExtension E).ccaGame adv true n))
      AEWithinQueries ε := by
  obtain ⟨ctBound, _, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, _, hdec⟩ := E.exists_decryption_length_bound
  intro n r adv hadv
  dsimp only
  rw [SymmetricCipher.eval_ccaGame_constForgeExtension E ctBound decBound adv false n (hct n)
      (hdec n),
    SymmetricCipher.eval_ccaGame_constForgeExtension E ctBound decBound adv true n (hct n)
      (hdec n)]
  exact h n r _ (aeWithinQueries_simConstForgeCCA false ctBound decBound hadv)

/-- Any concrete `Game.WithinQueries` one-time CI bound `< 1` at `0` queries fails for
`constForgeExtension E` (`INDCCA ⇏ 1CI`). -/
theorem not_ciOneTime_succWithin_constForgeExtension (E : SymmetricCipher)
    {ε : ℕ → ℕ → ℝ≥0} {n : ℕ} (hlt : ε n 0 < 1) :
    ¬ Game.SuccWithin
      (fun adv m => ProbComp.eval ((SymmetricCipher.constForgeExtension E).ciOneTimeGame adv m))
      Game.WithinQueries ε := by
  refine Game.SuccWithin.not_of_lt n 0 (fun _ _ => pure [true])
    (OracleComp.IsCostBounded.pure _ 0) ?_
  have heq : Game.succProbability (ProbComp.eval
      ((SymmetricCipher.constForgeExtension E).ciOneTimeGame (fun _ _ => pure [true]) n)) = 1 := by
    rw [Game.succProbability_eq_one_iff]
    simp only [SymmetricCipher.ciOneTimeGame, SymmetricCipher.constForgeExtension_keyGen,
      SymmetricCipher.constForgeExtension_decrypt_singleton_true, runWith_norm, pmf_norm]
    exact PMF.bind_const _ _
  rw [heq]
  exact hlt

end ConcreteSeparations

end Cslib.Crypto
