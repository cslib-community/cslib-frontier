/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete finite-control IND-CPA transfers and parameter breaks for dual-Regev encryption

Complements `CslibFrontier.Crypto.Computational.LWE.DualRegev.Security` (the dual-Regev PKE scheme
of [GentryPeikertVaikuntanathan2008] via [Peikert2016], Section 5.2.2) with:

* **Finite-control concrete IND-CPA transfers:** tracks exact
  machine-dimension overheads `(kGlue, sGlue, c, d)` for `DualRegev.lweDistinguisher` via
  `Encryption.exists_twoStageWrapper_controlTime` (`exists_withinControlProfile_lweDistinguisher`,
  `exists_withinLWEControl_lweDistinguisher`), lifts both word-level (`WithinDistinguisherControl`)
  and typed (`WithinLWEControl`) finite-control concrete `(m + 1)`-sample `DecisionLWE` bounds to
  `Encryption.WithinStageControl` and scalar `Encryption.WithinStageControlUpTo` concrete IND-CPA
  bounds with additive error `dualRegevConcreteError (n k) (m k) (w k) ε = 2 * ε + hidingError`,
  and recovers uniform strict-PPT asymptotic `DecisionLWE` and `Encryption.INDCPA`.
* **Non-vacuous parameter-regime bounds:** derives `hidingError < 1` whenever `w * n < m`,
  `hidingError ≤ 1 / 2 ^ s` whenever `w * n + 2 * s ≤ m`, and `dualRegevConcreteError < 1`.
* **Unconditional parameter-necessity breaks and refutations:**
  * `w = 0` decryption collapse (`decryptSerialized_width_zero`,
    `eval_decrypt_encrypt_true_width_zero`)
    and `w ≤ 2` noisy-margin impossibility (`no_noisy_margin_of_width_le_two`);
  * `trivialScalarAdversary`: uniform strict-PPT `advantage = 1` attack when `m = 0 ∨ n = 0` and
    `4 * η < 2 ^ w`, refuting both concrete finite-control bounds `< 1` and asymptotic
    `Encryption.INDCPA` (necessity of `0 < n` and `0 < m`);
  * `keySearchAdversary`: computable `2 ^ m`-candidate binary-secret search achieving exact
    `advantage = 1` whenever decryption works (`0 < w`, `4 * (m * η + η) < 2 ^ w`), refuting any
    statistical or sub-exponential `IndistinguishableWithin` bound `< 1` even when `m ≫ w * n`;
  * `lweParityOneDistinguisher`: uniform strict-PPT mod-2 parity attack achieving advantage
    `≥ 1 - 1 / 2 ^ m` on `(m + 1)`-sample `DecisionLWE` at `n = 1, η = 0, 0 < w`, refuting
    concrete finite-control bounds `< 1 - 1 / 2 ^ m` and asymptotic `DecisionLWE`;
  * `noiselessLinearCheckAdversary`: exact `advantage = 1` linear-consistency attack at `η = 0`,
    `0 < w` for arbitrary `(n, m)`, refuting any statistical/unbounded IND-CPA bound `< 1`.

## Main definitions

* `Cslib.Crypto.DualRegev.WithinLWEControl`: finite-control `ControlProfile` predicate for typed
  `LWE.Distinguisher`.
* `Cslib.Crypto.DualRegev.dualRegevConcreteError`: total concrete IND-CPA advantage bound.
* `Cslib.Crypto.DualRegev.trivialScalarAdversary`: uniform strict-PPT attack at `m = 0` or `n = 0`.
* `Cslib.Crypto.DualRegev.keySearchAdversary`: computable `2 ^ m` binary-secret recovery attack.
* `Cslib.Crypto.DualRegev.lweParityOneDistinguisher`: uniform strict-PPT noiseless `n = 1` parity
  `DecisionLWE` distinguisher.
* `Cslib.Crypto.DualRegev.noiselessLinearCheckAdversary`: noiseless dual-Regev IND-CPA attack.

## Main results

* `Cslib.Crypto.DualRegev.hidingError_lt_one`,
  `Cslib.Crypto.DualRegev.hidingError_le_inv_two_pow`,
  `Cslib.Crypto.DualRegev.dualRegevConcreteError_lt_one_of_margin`: non-vacuous parameter-regime
  bounds.
* `Cslib.Crypto.DualRegev.exists_withinControlProfile_lweDistinguisher`,
  `Cslib.Crypto.DualRegev.indcpaControlWithin_of_distinguisherControl`,
  `Cslib.Crypto.DualRegev.indcpaControlWithin_upTo_of_distinguisherControl`,
  `Cslib.Crypto.DualRegev.indcpaControlWithin`, `Cslib.Crypto.DualRegev.indcpaControlWithin_upTo`:
  finite-control concrete IND-CPA transfers.
* `Cslib.Crypto.DualRegev.decisionLWE_of_controlWithin`,
  `Cslib.Crypto.DualRegev.indcpa_of_distinguisherControlWithin`,
  `Cslib.Crypto.DualRegev.indcpa_of_controlWithin`: asymptotic recovery from finite-control bounds.
* `Cslib.Crypto.DualRegev.not_indCPA_of_zeroDimOrSamples`,
  `Cslib.Crypto.DualRegev.not_indcpaWithin_keySearch`,
  `Cslib.Crypto.DualRegev.not_decisionLWE_of_noiseless`,
  `Cslib.Crypto.DualRegev.not_indcpaWithin_noiseless`: unconditional concrete and asymptotic
  refutations showing parameter necessity.

## References

* [C. Gentry, C. Peikert, V. Vaikuntanathan, *Trapdoors for Hard Lattices and New Cryptographic
  Constructions*][GentryPeikertVaikuntanathan2008]
* [C. Peikert, *A Decade of Lattice Cryptography*, Section 5.2.2][Peikert2016]
* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.11
  and 11.2 (concrete game-based framework).
-/

public section

namespace Cslib.Crypto.DualRegev

open Probability BitString Turing.MultiTapeTM Encryption
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Finite-control predicates and concrete advantage surface -/

/-- A typed decision-LWE distinguisher runs within finite-control profile `B` (`B.tapes`,
`B.states`, `B.profile`) on encoded inputs `LWE.encInput n m w x`. -/
abbrev WithinLWEControl (n m w : ℕ → ℕ) (security : ℕ)
    (B : Probability.ControlTime.ControlProfile) (D : LWE.Distinguisher n m w) : Prop :=
  Probability.ControlTime.WithinControlProfile (LWE.encInput n m w) encBool security B fun x =>
    D x.secParam x.matrix x.target

/-- Any word-level finite-control distinguisher `W` yields a typed `LWE.Distinguisher.ofWords W`
within the same finite-control profile `B`. -/
theorem withinLWEControl_ofWords {n m w : ℕ → ℕ} {security : ℕ}
    {B : Probability.ControlTime.ControlProfile} {W : Crypto.Distinguisher}
    (hW : WithinDistinguisherControl security B W) :
    WithinLWEControl n m w security B (LWE.Distinguisher.ofWords W) := by
  rcases hW with ⟨k, State, hfin, machine, hk, hs, hrun⟩
  exact ⟨k, State, hfin, machine, hk, hs, fun x => hrun (LWE.Input.words x)⟩

/-- Scalar length-capped variant of `withinLWEControl_ofWords`. -/
theorem withinControlProfileUpTo_lwe_ofWords {n m w maxLen : ℕ → ℕ} {security : ℕ}
    {b : Probability.StageControlBudget} {W : Crypto.Distinguisher}
    (hW : Probability.ControlTime.WithinControlProfileUpTo (encProd encUnary encBits) encBool
      maxLen security b fun x => W x.1 x.2) :
    Probability.ControlTime.WithinControlProfileUpTo (LWE.encInput n m w) encBool maxLen security
      b fun x => (LWE.Distinguisher.ofWords W) x.secParam x.matrix x.target := by
  rcases hW with ⟨T, hT, k, State, hfin, machine, hk, hs, hrun⟩
  exact ⟨T, hT, k, State, hfin, machine, hk, hs, fun x => hrun (LWE.Input.words x)⟩

/-- Total concrete single-challenge dual-Regev IND-CPA advantage bound `2 * ε + hidingError n m w`
at LWE error `ε`. -/
noncomputable abbrev dualRegevConcreteError (n m w : ℕ) (ε : ℝ≥0) : ℝ≥0 :=
  2 * ε + hidingError n m w

/-- Whenever `w * n < m`, the dual-Regev leftover-hash error is strictly below `1`. -/
theorem hidingError_lt_one {n m w : ℕ} (h : w * n < m) :
    hidingError n m w < 1 := by
  rw [← NNReal.coe_lt_coe]
  simp only [hidingError, Real.coe_sqrt, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_one]
  rw [Real.sqrt_lt' (by norm_num), one_pow, div_lt_one (by positivity)]
  exact pow_lt_pow_right₀ (by norm_num) h

/-- Whenever `w * n + 2 * s ≤ m`, `hidingError n m w ≤ 1 / 2 ^ s`. -/
theorem hidingError_le_inv_two_pow {n m w s : ℕ} (h : w * n + 2 * s ≤ m) :
    hidingError n m w ≤ (1 : ℝ≥0) / 2 ^ s := by
  rw [← NNReal.coe_le_coe]
  simp only [hidingError, Real.coe_sqrt, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_one]
  have hpow : (2 : ℝ) ^ (w * n + 2 * s) ≤ (2 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num) h
  have hdiv : (2 : ℝ) ^ (w * n) / (2 : ℝ) ^ m ≤ ((1 : ℝ) / (2 : ℝ) ^ s) ^ 2 := by
    calc (2 : ℝ) ^ (w * n) / (2 : ℝ) ^ m
        ≤ (2 : ℝ) ^ (w * n) / (2 : ℝ) ^ (w * n + 2 * s) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ = ((1 : ℝ) / (2 : ℝ) ^ s) ^ 2 := by
          have hs : (2 : ℝ) ^ (w * n + 2 * s) = (2 : ℝ) ^ (w * n) * ((2 : ℝ) ^ s) ^ 2 := by
            rw [pow_add, mul_comm 2 s, pow_mul 2 s 2]
          rw [hs, div_pow, one_pow]
          nth_rw 1 [← mul_one ((2 : ℝ) ^ (w * n))]
          rw [mul_div_mul_left _ _ (by positivity)]
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))

/-- Non-vacuous `< 1` regime criterion for `dualRegevConcreteError`: if `w * n + 2 * s ≤ m` and
`2 * ε + 1 / 2 ^ s < 1`, then `dualRegevConcreteError n m w ε < 1`. -/
theorem dualRegevConcreteError_lt_one_of_margin {n m w s : ℕ} {ε : ℝ≥0}
    (hmargin : w * n + 2 * s ≤ m) (hε : 2 * ε + (1 : ℝ≥0) / 2 ^ s < 1) :
    dualRegevConcreteError n m w ε < 1 :=
  (add_le_add le_rfl (hidingError_le_inv_two_pow hmargin)).trans_lt hε

/-! ### Finite-control wrapper timing for `lweDistinguisher` -/

section Timing

private def lwePrepChoose (n m w : ℕ → ℕ) : ℕ × List Bool → ℕ × List Bool :=
  fun ⟨security, lweWord⟩ =>
    (security, lweExtractPublicKey (n security) (m security) (w security) lweWord)

private noncomputable def lweGlue : (ℕ × List Bool) × ChoiceOut Bool → ProbComp Bool :=
  fun _ => ProbComp.uniform Bool

private def lwePrepGuess (n m w : ℕ → ℕ) :
    ((ℕ × List Bool) × ChoiceOut Bool) × Bool → ℕ × List Bool × List Bool :=
  fun ⟨⟨⟨security, lweWord⟩, choice⟩, bit⟩ =>
    (security, choice.state,
      lweExtractChallenge (m security) (n security) (w security) lweWord
        (if bit then choice.msg₁ else choice.msg₀))

private def lwePost :
    (((ℕ × List Bool) × ChoiceOut Bool) × Bool) × Bool → Bool :=
  fun ⟨⟨_, bit⟩, guess⟩ => guess ^^ bit

/-- Explicit finite-control bound for `lweDistinguisher n m w adversary`: fixed reduction
overheads `(kGlue, sGlue, c, d)` independent of `adversary` and `security` lift any
`WithinStageControl` adversary to `WithinDistinguisherControl`. -/
theorem exists_withinControlProfile_lweDistinguisher {n m w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (security : ℕ) (adversary : Encryption.Adversary) (B : StageControlProfile),
        WithinStageControl encBool security B adversary →
        WithinDistinguisherControl security
          (twoStageWrapperControlProfile kGlue sGlue c d B)
          (lweDistinguisher n m w adversary) := by
  have _ := hn
  have _ := hm
  have _ := hw
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := exists_twoStageWrapper_controlTime
    (encX := encProd encUnary encBits) (encΓ := encBool) (encOut := encBool) (encMsg := encBool)
    (prepChoose := lwePrepChoose n m w) (glue := lweGlue)
    (prepGuess := lwePrepGuess n m w) (post := lwePost)
    (by realize_ppt [lwePrepChoose]) (by realize_ppt [lweGlue])
    (by realize_ppt [lwePrepGuess]) (by realize_ppt [lwePost])
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun security adversary B hA =>
    (h security adversary B hA).congr fun x => ?_⟩
  simp only [lweDistinguisher, lwePrepChoose, lweGlue, lwePrepGuess, lwePost,
    ProbComp.eval_bind, ProbComp.eval_pure]

/-- Typed `WithinLWEControl` lift for `LWE.Distinguisher.ofWords (lweDistinguisher n m w adversary)`
with the same fixed overheads `(kGlue, sGlue, c, d)`. -/
theorem exists_withinLWEControl_lweDistinguisher {n m w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (security : ℕ) (adversary : Encryption.Adversary) (B : StageControlProfile),
        WithinStageControl encBool security B adversary →
        WithinLWEControl n (fun k => m k + 1) w security
          (twoStageWrapperControlProfile kGlue sGlue c d B)
          (LWE.Distinguisher.ofWords (lweDistinguisher n m w adversary)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := exists_withinControlProfile_lweDistinguisher hn hm hw
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun security adversary B hA =>
    withinLWEControl_ofWords (h security adversary B hA)⟩

end Timing

/-! ### Finite-control concrete IND-CPA transfers and asymptotic recovery -/

/-- **Finite-control concrete IND-CPA transfer from word-level LWE**: lifts any
`WithinDistinguisherControl` concrete bound `ε` on `(m + 1)`-sample `LWE.realEnsemble` vs.
`LWE.uniformEnsemble` to `WithinStageControl` IND-CPA security for dual-Regev encryption. -/
theorem indcpaControlWithin_of_distinguisherControl {n m w η : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D security => distinguishingGame
        (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
        (D security))
      (fun D security =>
        distinguishingGame (LWE.uniformEnsemble n (fun k => m k + 1) w security) (D security))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary false security))
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary true security))
      (WithinStageControl encBool)
      fun security B => dualRegevConcreteError (n security) (m security) (w security)
        (ε security (twoStageWrapperControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ :=
    exists_withinControlProfile_lweDistinguisher hn hm hw
  refine ⟨kGlue, sGlue, c, d, fun security B adversary hA =>
    (advantage_game_le n m w η adversary security).trans ?_⟩
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hLWE security _ _ (htime security adversary B hA)) zero_le)
    le_rfl

/-- Scalar `StageControlBudget` variant of `indcpaControlWithin_of_distinguisherControl`. -/
theorem indcpaControlWithin_upTo_of_distinguisherControl {n m w η maxLen : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    {ε : ℕ → Probability.StageControlBudget → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (D : Crypto.Distinguisher) security => distinguishingGame
        (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
        (D security))
      (fun (D : Crypto.Distinguisher) security =>
        distinguishingGame (LWE.uniformEnsemble n (fun k => m k + 1) w security) (D security))
      (fun security b (D : Crypto.Distinguisher) => Probability.ControlTime.WithinControlProfileUpTo
        (encProd encUnary encBits) encBool maxLen security b fun x => D x.1 x.2)
      ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary false security))
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary true security))
      (WithinStageControlUpTo encBool
        (fun k => Probability.ControlTime.gluePoly c d (maxLen k))
        (fun k tChoose => stageGuessControlLen c d tChoose (maxLen k)))
      fun security B => dualRegevConcreteError (n security) (m security) (w security)
        (ε security (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen security))) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ :=
    exists_withinControlProfile_lweDistinguisher hn hm hw
  refine ⟨kGlue, sGlue, c, d, fun security B adversary hA =>
    (advantage_game_le n m w η adversary security).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hLWE security _ _
    (withinControlProfileUpTo_of_twoStageWrapperControl
      (fun B' hB' => htime security adversary B' hB') hA)) zero_le) le_rfl

/-- **Finite-control concrete `(k, s, t, ε)` IND-CPA transfer for dual-Regev encryption**
(formal adaptation of [GentryPeikertVaikuntanathan2008] / [Peikert2016], Section 5.2.2): transfers
any typed `WithinLWEControl` bound on `(m + 1)`-sample `LWE.realGame` vs. `LWE.randomGame` to
`WithinStageControl` IND-CPA security with bound `2 * ε + hidingError`. -/
theorem indcpaControlWithin {n m w η : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D security => LWE.realGame
        (PMF.uniformOfFintype (Fin (n security) → ZMod (2 ^ w security)))
        (PMF.pi fun _ : Fin (m security + 1) => LWE.noiseLaw (w security) (η security))
        (D security))
      (fun D security => LWE.randomGame (D security))
      (WithinLWEControl n (fun k => m k + 1) w) ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary false security))
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary true security))
      (WithinStageControl encBool)
      fun security B => dualRegevConcreteError (n security) (m security) (w security)
        (ε security (twoStageWrapperControlProfile kGlue sGlue c d B)) := by
  refine indcpaControlWithin_of_distinguisherControl hn hm hw (fun security B W hW => ?_)
  dsimp only
  rw [LWE.distinguishingGame_realEnsemble, LWE.distinguishingGame_uniformEnsemble]
  exact hLWE security B (LWE.Distinguisher.ofWords W) (withinLWEControl_ofWords hW)

/-- Scalar `StageControlBudget` variant of `indcpaControlWithin`. -/
theorem indcpaControlWithin_upTo {n m w η maxLen : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    {ε : ℕ → Probability.StageControlBudget → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher n (fun k => m k + 1) w) security => LWE.realGame
        (PMF.uniformOfFintype (Fin (n security) → ZMod (2 ^ w security)))
        (PMF.pi fun _ : Fin (m security + 1) => LWE.noiseLaw (w security) (η security))
        (D security))
      (fun (D : LWE.Distinguisher n (fun k => m k + 1) w) security =>
        LWE.randomGame (D security))
      (fun security b (D : LWE.Distinguisher n (fun k => m k + 1) w) =>
        Probability.ControlTime.WithinControlProfileUpTo
          (LWE.encInput n (fun k => m k + 1) w) encBool maxLen security b
          fun x => D x.secParam x.matrix x.target)
      ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary false security))
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary true security))
      (WithinStageControlUpTo encBool
        (fun k => Probability.ControlTime.gluePoly c d (maxLen k))
        (fun k tChoose => stageGuessControlLen c d tChoose (maxLen k)))
      fun security B => dualRegevConcreteError (n security) (m security) (w security)
        (ε security (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen security))) := by
  refine indcpaControlWithin_upTo_of_distinguisherControl hn hm hw (fun security b W hW => ?_)
  dsimp only
  rw [LWE.distinguishingGame_realEnsemble, LWE.distinguishingGame_uniformEnsemble]
  exact hLWE security b (LWE.Distinguisher.ofWords W) (withinControlProfileUpTo_lwe_ofWords hW)

/-- Recover uniform strict-PPT asymptotic `DecisionLWE` from finite-control `WithinLWEControl`
bounds whose error surface is negligible for every polynomially bounded `ControlProfile`. -/
theorem decisionLWE_of_controlWithin {n m w : ℕ → ℕ}
    {noise : (security : ℕ) → PMF (ZMod (2 ^ w security))}
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D security => LWE.realGame
        (PMF.uniformOfFintype (Fin (n security) → ZMod (2 ^ w security)))
        (PMF.pi fun _ : Fin (m security) => noise security) (D security))
      (fun D security => LWE.randomGame (D security)) (WithinLWEControl n m w) ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun security => ε security b) :
    DecisionLWE n m w noise := by
  intro D hD
  obtain ⟨b, hb, hw⟩ := Probability.ControlTime.exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg b hb) fun security => hLWE security b D (hw security)

open Filter in
/-- Recover asymptotic `Encryption.INDCPA` directly from finite-control `WithinDistinguisherControl`
bounds on `(m + 1)`-sample LWE and an eventual entropy margin `w * n + 2 * security ≤ m`. -/
theorem indcpa_of_distinguisherControlWithin {n m w η : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hmargin : ∀ᶠ security in atTop, w security * n security + 2 * security ≤ m security)
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D security => distinguishingGame
        (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
        (D security))
      (fun D security =>
        distinguishingGame (LWE.uniformEnsemble n (fun k => m k + 1) w security) (D security))
      WithinDistinguisherControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun security => ε security b) :
    Encryption.INDCPA (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) := by
  obtain ⟨kGlue, sGlue, c, d, hconc⟩ := indcpaControlWithin_of_distinguisherControl hn hm hw hLWE
  intro adversary hA
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hA.exists_withinStageControl
  have _ := hneg (twoStageWrapperControlProfile kGlue sGlue c d B)
    (polynomiallyBounded_twoStageWrapperSteps hB₁ hB₂)
  have _ := negligible_sqrt_pow_two_div_pow_two hmargin
  negligible [hidingError, dualRegevConcreteError] using
    fun security => hconc security B adversary (hwB security)

open Filter in
/-- Recover asymptotic `Encryption.INDCPA` directly from typed `WithinLWEControl` concrete bounds
and an eventual entropy margin `w * n + 2 * security ≤ m`. -/
theorem indcpa_of_controlWithin {n m w η : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hmargin : ∀ᶠ security in atTop, w security * n security + 2 * security ≤ m security)
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D security => LWE.realGame
        (PMF.uniformOfFintype (Fin (n security) → ZMod (2 ^ w security)))
        (PMF.pi fun _ : Fin (m security + 1) => LWE.noiseLaw (w security) (η security))
        (D security))
      (fun D security => LWE.randomGame (D security))
      (WithinLWEControl n (fun k => m k + 1) w) ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun security => ε security b) :
    Encryption.INDCPA (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) :=
  indCPA_of_decisionLWE hn hm hw hmargin (decisionLWE_of_controlWithin hLWE hneg)

/-! ### Unconditional width-zero collapse and small-width correctness limits -/

/-- At width zero, `decryptSerialized` collapses to `false` on every secret and ciphertext. -/
@[simp] theorem decryptSerialized_width_zero (m : ℕ) (secretWord ciphertextWord : List Bool) :
    decryptSerialized m 0 secretWord ciphertextWord = false := by
  simp [decryptSerialized]

/-- At width zero, encrypting `true` and decrypting always outputs `false` (decryption
correctness fails with probability `1`). -/
theorem eval_decrypt_encrypt_true_width_zero (n m η : ℕ) (publicWord secretWord : List Bool) :
    ProbComp.eval (do
      let ct ← encryptSerialized n m 0 η publicWord true
      return decryptSerialized m 0 secretWord ct) = PMF.pure false := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, decryptSerialized_width_zero]
  exact PMF.bind_const _ _

/-- For any positive noise parameter `η > 0`, width `w ≤ 2` cannot satisfy the zero-error
decryption margin `4 * (m * η + η) < 2 ^ w`. -/
theorem no_noisy_margin_of_width_le_two {m w η : ℕ} (hw : w ≤ 2) (hη : 0 < η) :
    ¬ 4 * (m * η + η) < 2 ^ w := by
  have h2 : 2 ^ w ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hw
  have h4 : 4 ≤ 4 * (m * η + η) := by nlinarith
  omega

/-! ### Common concrete game-evaluation helpers for `advantage = 1` attacks -/

private theorem binaryEntry_one_serializeCiphertext_zero {m w : ℕ} (c : Ciphertext m w) :
    Cslib.Matrix.binaryEntry 1 w (serializeCiphertext c) 0 0 = c.scalar.val := by
  have hcols : Cslib.Matrix.binaryEntry 1 w (serializeCiphertext c) 0 0 =
      Cslib.Matrix.binaryEntry (m + 1) w
        (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => Fin.cons c.scalar c.vector))
        0 0 := by
    simp [Cslib.Matrix.binaryEntry, serializeCiphertext]
  rw [hcols, ← ZMod.val_natCast_of_lt (Cslib.Matrix.binaryEntry_lt (m + 1) w _ 0 0)]
  congr 1
  simpa using Cslib.Matrix.binaryEntry_toBinary
    (_root_.Matrix.of fun _ : Fin 1 => Fin.cons c.scalar c.vector) 0 0

private theorem advantage_eq_one_of_eval_pure {experiment : Bool → ℕ → ProbComp Bool}
    {security : ℕ}
    (h0 : ProbComp.eval (experiment false security) = PMF.pure false)
    (h1 : ProbComp.eval (experiment true security) = PMF.pure true) :
    Encryption.advantage experiment security = 1 := by
  rw [Encryption.advantage, h0, h1, Game.advantage_pure_false_left,
    Game.succProbability_eq_one_iff]

private theorem not_negligible_of_frequently_ge {f : ℕ → ℝ≥0} {c : ℝ≥0} (hc : 0 < c)
    (hf : ∃ᶠ k in Filter.atTop, c ≤ f k) : ¬ Negligible f := by
  intro hneg
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hneg 1).eventually (gt_mem_nhds one_pos))
  obtain ⟨k, hkN, hck⟩ := hf.forall_exists_of_atTop (max N (Nat.ceil (1 / (c : ℝ)) + 1))
  have hlt : (k : ℝ) ^ 1 * (f k : ℝ) < 1 := hN k ((le_max_left _ _).trans hkN)
  have hk2 : (Nat.ceil (1 / (c : ℝ)) : ℝ) + 1 ≤ (k : ℝ) := by
    exact_mod_cast (le_max_right N (Nat.ceil (1 / (c : ℝ)) + 1)).trans hkN
  have hposC : (0 : ℝ) < (c : ℝ) := hc
  have hkR : 1 / (c : ℝ) < (k : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
  have h1 : 1 < (k : ℝ) * (c : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hposC).mp hkR
  have hcR : (c : ℝ) ≤ (f k : ℝ) := by exact_mod_cast hck
  have h2 : (k : ℝ) * (c : ℝ) ≤ (k : ℝ) * (f k : ℝ) :=
    mul_le_mul_of_nonneg_left hcR (by positivity)
  have hlt1 : (k : ℝ) * (f k : ℝ) < 1 := by simpa using hlt
  linarith

/-! ### Strict-PPT attack for degenerate `m = 0` or `n = 0` -/

/-- Uniform adversary reading only the leading ciphertext scalar `c₀` and rounding via
`LWE.decodeResidue`. When `m = 0` or `n = 0`, `pk.syndrome ⬝ᵥ s = 0` so `c₀` encrypts `bit`
without masking and this adversary recovers `bit` with probability `1`. -/
@[expose] def trivialScalarAdversary (w : ℕ → ℕ) : Encryption.Adversary where
  choose _ _ := pure { msg₀ := false, msg₁ := true, state := [] }
  guess security _ ctWord :=
    pure (LWE.decodeResidue (w security) (Cslib.Matrix.binaryEntry 1 (w security) ctWord 0 0))

/-- Whenever `w` is computable in polynomial time in unary, `trivialScalarAdversary w` is uniform
strict PPT. -/
theorem isPPT_trivialScalarAdversary {w : ℕ → ℕ}
    (hw : ComputableInPolyTime w encUnary encUnary) :
    (trivialScalarAdversary w).IsPPT where
  choose := by realize_ppt [trivialScalarAdversary]
  guess := by
    have _ := hw
    realize_ppt [trivialScalarAdversary]

private theorem syndrome_dotProduct_eq_zero_of_degenerate {n m w : ℕ}
    (hdeg : m = 0 ∨ n = 0) {pk : PublicKey n m w} {e : Fin m → ℤ}
    (hkeys : (pk, e) ∈ (ProbComp.eval (keyGen n m w)).support) (s : Fin n → ZMod (2 ^ w)) :
    pk.syndrome ⬝ᵥ s = 0 := by
  rcases hdeg with rfl | rfl
  · obtain ⟨hpk, -⟩ := mem_support_keyGen hkeys
    rw [hpk]
    simp [publicKeyOf, dotProduct]
  · simp [dotProduct]

/-- Under `m k = 0 ∨ n k = 0`, `0 < w k`, and `4 * η k < 2 ^ w k`, the IND-CPA experiment against
`trivialScalarAdversary w` outputs the exact challenge bit `bit` with probability `1`. -/
theorem eval_game_trivialScalarAdversary {n m w η : ℕ → ℕ} {security : ℕ}
    (hdeg : m security = 0 ∨ n security = 0) (hw : 0 < w security)
    (hmargin : 4 * η security < 2 ^ w security) (bit : Bool) :
    ProbComp.eval (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) (trivialScalarAdversary w) bit
      security) = PMF.pure bit := by
  simp only [Encryption.eval_game, eval_keyGenSerialized_fst, pmf_norm, PMF.bind_map]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, e⟩ hkeys => ?_
  simp only [trivialScalarAdversary, ProbComp.eval_pure, pmf_norm,
    eval_encryptSerialized_serializePublicKey, PMF.bind_map, Function.comp_def]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c hc => ?_
  obtain ⟨s, x, x₀, -, hx₀, rfl⟩ := mem_support_encrypt hc
  have hdot := syndrome_dotProduct_eq_zero_of_degenerate hdeg hkeys s
  have hsc : (encryptWithCoins pk (if bit then true else false) s x x₀).scalar =
      (((bit.toNat : ℤ) * 2 ^ (w security - 1) + x₀ : ℤ) : ZMod (2 ^ w security)) := by
    simp only [encryptWithCoins, hdot, zero_add, LWE.encodeBit]
    cases bit <;> simp [add_comm]
  congr 1
  rw [binaryEntry_one_serializeCiphertext_zero, ← LWE.decode, hsc,
    LWE.decode_eq_of_error hw bit x₀ ((Nat.mul_le_mul_left 4 hx₀).trans_lt hmargin)]

/-- Exact `advantage = 1` under `m k = 0 ∨ n k = 0`, `0 < w k`, and `4 * η k < 2 ^ w k`. -/
theorem advantage_game_trivialScalarAdversary_eq_one {n m w η : ℕ → ℕ} {security : ℕ}
    (hdeg : m security = 0 ∨ n security = 0) (hw : 0 < w security)
    (hmargin : 4 * η security < 2 ^ w security) :
    Encryption.advantage (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) (trivialScalarAdversary w)) security =
      1 :=
  advantage_eq_one_of_eval_pure
    (experiment := Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) (trivialScalarAdversary w))
    (eval_game_trivialScalarAdversary hdeg hw hmargin false)
    (eval_game_trivialScalarAdversary hdeg hw hmargin true)

/-- Concrete refutation for any resource predicate `Within` admitting `trivialScalarAdversary w`
at `(security, r)` with budget `ε security r < 1`. -/
theorem not_indcpaWithin_of_zeroDimOrSamples {Resource : Type*} {n m w η : ℕ → ℕ}
    {Within : ℕ → Resource → Encryption.Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {security : ℕ} {r : Resource}
    (hwWithin : Within security r (trivialScalarAdversary w))
    (hdeg : m security = 0 ∨ n security = 0) (hw : 0 < w security)
    (hmargin : 4 * η security < 2 ^ w security) (hε : ε security r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => keyGenSerialized (n j) (m j) (w j))
        (fun j => encryptSerialized (n j) (m j) (w j) (η j)) adversary false k))
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => keyGenSerialized (n j) (m j) (w j))
        (fun j => encryptSerialized (n j) (m j) (w j) (η j)) adversary true k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt security r (trivialScalarAdversary w) hwWithin
    (hε.trans_eq (advantage_game_trivialScalarAdversary_eq_one hdeg hw hmargin).symm)

/-- Asymptotic `¬ Encryption.INDCPA` whenever `w` is unary polynomial-time computable and
`(m k = 0 ∨ n k = 0) ∧ 0 < w k ∧ 4 * η k < 2 ^ w k` holds infinitely often (strict necessity of
both `0 < n` and `0 < m`). -/
theorem not_indCPA_of_zeroDimOrSamples {n m w η : ℕ → ℕ}
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hfreq : ∃ᶠ security in Filter.atTop,
      (m security = 0 ∨ n security = 0) ∧ 0 < w security ∧ 4 * η security < 2 ^ w security) :
    ¬ Encryption.INDCPA (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) := by
  intro hind
  have hfreq1 : ∃ᶠ security in Filter.atTop,
      (1 : ℝ≥0) ≤ Encryption.advantage (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k))
        (trivialScalarAdversary w)) security :=
    hfreq.mono fun security ⟨hdeg, hwPos, hm⟩ =>
      (advantage_game_trivialScalarAdversary_eq_one hdeg hwPos hm).symm.le
  exact not_negligible_of_frequently_ge one_pos hfreq1
    (hind (trivialScalarAdversary w) (isPPT_trivialScalarAdversary hw))

/-! ### Computable `2 ^ m` binary-secret search (necessity of computational bounds) -/

/-- Search `BitString.enumList m` for a binary vector `bits` whose syndrome matches `pkWord`
(`castVector w (decodeSecret m bits) ᵥ* pk.matrix = pk.syndrome`). -/
@[expose] def findBinarySecret (n m w : ℕ) (pkWord : List Bool) : List Bool :=
  let pk := decodePublicKey n m w pkWord
  ((BitString.enumList m).find? fun bits =>
    decide ((publicKeyOf pk.matrix (decodeSecret m bits)).syndrome = pk.syndrome)).getD []

/-- Computable `2 ^ m`-candidate brute-force IND-CPA adversary: recovers an equivalent binary
decryption key via `findBinarySecret` and decrypts the challenge ciphertext with
`decryptSerialized`. -/
@[expose] def keySearchAdversary (n m w : ℕ → ℕ) : Encryption.Adversary where
  choose security pkWord :=
    pure { msg₀ := false, msg₁ := true,
           state := findBinarySecret (n security) (m security) (w security) pkWord }
  guess security skFound ctWord :=
    pure (decryptSerialized (m security) (w security) skFound ctWord)

private theorem findBinarySecret_correct {n m w : ℕ} {pk : PublicKey n m w} {e : Fin m → ℤ}
    (hkeys : (pk, e) ∈ (ProbComp.eval (keyGen n m w)).support) :
    let bitsFound := findBinarySecret n m w (serializePublicKey pk)
    pk = publicKeyOf pk.matrix (decodeSecret m bitsFound) ∧
      ∀ i, (decodeSecret m bitsFound i).natAbs ≤ 1 := by
  supp_cases hkeys [keyGen] with ⟨A, -, bits, -, rfl, -⟩
  let cand : List Bool := List.ofFn bits
  have hmem : cand ∈ BitString.enumList m := by
    simp [BitString.mem_enumList, cand]
  have hdec : decodeSecret m cand = fun i => ((bits i).toNat : ℤ) := by
    funext i
    simp [decodeSecret, cand]
  have hpred : decide ((publicKeyOf (publicKeyOf A fun i => ((bits i).toNat : ℤ)).matrix
        (decodeSecret m cand)).syndrome =
      (publicKeyOf A fun i => ((bits i).toNat : ℤ)).syndrome) = true := by
    rw [decide_eq_true_eq, hdec]
    rfl
  have hsome : ((BitString.enumList m).find? fun candBits =>
      decide ((publicKeyOf (publicKeyOf A fun i => ((bits i).toNat : ℤ)).matrix
          (decodeSecret m candBits)).syndrome =
        (publicKeyOf A fun i => ((bits i).toNat : ℤ)).syndrome)).isSome :=
    List.find?_isSome.mpr ⟨cand, hmem, hpred⟩
  obtain ⟨bits', hfind⟩ := Option.isSome_iff_exists.mp hsome
  have hbits' := List.find?_some hfind
  simp only [decide_eq_true_eq] at hbits'
  have hfound : findBinarySecret n m w
        (serializePublicKey (publicKeyOf A fun i => ((bits i).toNat : ℤ))) =
      bits' := by
    simp [findBinarySecret, decodePublicKey_serializePublicKey, hfind]
  rw [hfound]
  exact ⟨PublicKey.ext rfl hbits'.symm, fun i => by simpa [decodeSecret] using Bool.toNat_le _⟩

/-- Whenever zero-error decryption holds (`0 < w k`, `4 * (m k * η k + η k) < 2 ^ w k`), the
computable `2 ^ m` search adversary `keySearchAdversary n m w` recovers `bit` with probability
`1`. -/
theorem eval_game_keySearchAdversary {n m w η : ℕ → ℕ} {security : ℕ}
    (hw : 0 < w security)
    (hmargin : 4 * (m security * η security + η security) < 2 ^ w security) (bit : Bool) :
    ProbComp.eval (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) (keySearchAdversary n m w) bit
      security) = PMF.pure bit := by
  simp only [Encryption.eval_game, eval_keyGenSerialized_fst, pmf_norm, PMF.bind_map]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, e⟩ hkeys => ?_
  simp only [keySearchAdversary, ProbComp.eval_pure, pmf_norm,
    eval_encryptSerialized_serializePublicKey, PMF.bind_map, Function.comp_def]
  obtain ⟨hpk, he'⟩ := findBinarySecret_correct hkeys
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c hc => ?_
  obtain ⟨s, x, x₀, hx, hx₀, rfl⟩ := mem_support_encrypt hc
  congr 1
  rw [decryptSerialized_eq, decodeCiphertext_serializeCiphertext]
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    conv_lhs => arg 2; rw [hpk]
    exact decrypt_encryptWithCoins pk.matrix _ false s x x₀ hw he' hx hx₀
      (by simpa [one_mul] using hmargin)
  · simp only [↓reduceIte]
    conv_lhs => arg 2; rw [hpk]
    exact decrypt_encryptWithCoins pk.matrix _ true s x x₀ hw he' hx hx₀
      (by simpa [one_mul] using hmargin)

/-- Exact `advantage = 1` for `keySearchAdversary n m w` whenever decryption works. -/
theorem advantage_game_keySearchAdversary_eq_one {n m w η : ℕ → ℕ} {security : ℕ}
    (hw : 0 < w security)
    (hmargin : 4 * (m security * η security + η security) < 2 ^ w security) :
    Encryption.advantage (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) (keySearchAdversary n m w)) security =
      1 :=
  advantage_eq_one_of_eval_pure
    (experiment := Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) (keySearchAdversary n m w))
    (eval_game_keySearchAdversary hw hmargin false)
    (eval_game_keySearchAdversary hw hmargin true)

/-- Concrete refutation showing computational hardness is necessary even when `m ≫ w * n`: any
`(Within, ε)` admitting `keySearchAdversary n m w` with `ε security r < 1` fails. -/
theorem not_indcpaWithin_keySearch {Resource : Type*} {n m w η : ℕ → ℕ}
    {Within : ℕ → Resource → Encryption.Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {security : ℕ} {r : Resource}
    (hwWithin : Within security r (keySearchAdversary n m w))
    (hw : 0 < w security)
    (hmargin : 4 * (m security * η security + η security) < 2 ^ w security)
    (hε : ε security r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => keyGenSerialized (n j) (m j) (w j))
        (fun j => encryptSerialized (n j) (m j) (w j) (η j)) adversary false k))
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => keyGenSerialized (n j) (m j) (w j))
        (fun j => encryptSerialized (n j) (m j) (w j) (η j)) adversary true k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt security r (keySearchAdversary n m w) hwWithin
    (hε.trans_eq (advantage_game_keySearchAdversary_eq_one hw hmargin).symm)

/-! ### Strict-PPT parity break for noiseless `DecisionLWE` and general noiseless IND-CPA break -/

/-- Uniform strict-PPT `n = 1` parity distinguisher checking whether `[b | A]` satisfies
`b_i ≡ A_{i,0} * s₀ (mod 2)` for either `s₀ = 0` or `s₀ = 1` across all `m + 1` rows. -/
@[expose] def lweParityOneDistinguisher (m w : ℕ → ℕ) : Crypto.Distinguisher :=
  fun security lweWord =>
    let allZero := (List.range (m security + 1)).all fun i =>
      Cslib.Matrix.binaryEntry 2 (w security) lweWord i 0 % 2 == 0
    let allEq := (List.range (m security + 1)).all fun i =>
      Cslib.Matrix.binaryEntry 2 (w security) lweWord i 0 % 2 ==
        Cslib.Matrix.binaryEntry 2 (w security) lweWord i 1 % 2
    pure (allZero || allEq)

/-- Whenever `m` and `w` are unary polynomial-time computable, `lweParityOneDistinguisher m w` is
uniform strict PPT. -/
theorem isPPT_lweParityOneDistinguisher {m w : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    IsPPT encBool (lweParityOneDistinguisher m w) := by
  have _ := hm
  have _ := hw
  realize_ppt [lweParityOneDistinguisher]

private theorem noiseLaw_zero (w : ℕ) : LWE.noiseLaw w 0 = PMF.pure 0 := by
  simp [LWE.noiseLaw]

private theorem lweParityOne_ofWords_eq {n m w : ℕ} (hn : n = 1)
    (A : _root_.Matrix (Fin (m + 1)) (Fin n) (ZMod (2 ^ w)))
    (b : Fin (m + 1) → ZMod (2 ^ w)) :
    lweParityOneDistinguisher (fun _ => m) (fun _ => w) 0
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) =
      pure (decide (∀ i : Fin (m + 1), (b i).val % 2 = 0) ||
        decide (∀ i : Fin (m + 1), (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2)) := by
  subst hn
  have hzero : ∀ i : Fin (m + 1),
      Cslib.Matrix.binaryEntry 2 w (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) i.val 0 =
        (b i).val := fun i => by
    rw [← ZMod.val_natCast_of_lt (Cslib.Matrix.binaryEntry_lt 2 w _ i.val 0)]
    exact congrArg ZMod.val (LWE.binaryEntry_toBinary_augmentedMatrix_zero A b i)
  have hone : ∀ i : Fin (m + 1),
      Cslib.Matrix.binaryEntry 2 w (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) i.val 1 =
        (A i ⟨0, by omega⟩).val := fun i => by
    rw [← ZMod.val_natCast_of_lt (Cslib.Matrix.binaryEntry_lt 2 w _ i.val 1)]
    exact congrArg ZMod.val (LWE.binaryEntry_toBinary_augmentedMatrix_succ A b i ⟨0, by omega⟩)
  unfold lweParityOneDistinguisher
  dsimp only
  congr 1
  refine congrArg₂ (· || ·) ?_ ?_
  · rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
    refine ⟨fun h i => ?_, fun h i hi => ?_⟩
    · simpa [hzero i] using h i.val i.isLt
    · simpa [hzero ⟨i, hi⟩] using h ⟨i, hi⟩
  · rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
    refine ⟨fun h i => ?_, fun h i hi => ?_⟩
    · simpa [hzero i, hone i] using h i.val i.isLt
    · simpa [hzero ⟨i, hi⟩, hone ⟨i, hi⟩] using h ⟨i, hi⟩

/-- At `n security = 1` and `η security = 0`, `lweParityOneDistinguisher` accepts the real LWE
ensemble with probability `1`. -/
theorem succProbability_realEnsemble_lweParityOne {n m w η : ℕ → ℕ} {security : ℕ}
    (hn : n security = 1) (hη : η security = 0) :
    Game.succProbability (distinguishingGame
      (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
      (lweParityOneDistinguisher m w security)) = 1 := by
  rw [Game.succProbability_eq_one_iff, LWE.distinguishingGame_realEnsemble, LWE.realGame,
    hη, noiseLaw_zero]
  have hpi : (PMF.pi fun _ : Fin (m security + 1) => PMF.pure (0 : ZMod (2 ^ w security))) =
      PMF.pure 0 := by
    ext v
    by_cases hv : v = 0
    · subst hv; simp [Probability.PMF.pi_apply]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      have hi0 : v i ≠ 0 := hi
      simp only [Probability.PMF.pi_apply, PMF.pure_apply, hv, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi0)
  rw [hpi]
  simp only [pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
  rw [LWE.eval_realExperiment]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun A _ => ?_
  have heq : lweParityOneDistinguisher m w security
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix A (A *ᵥ s + 0))) =
      lweParityOneDistinguisher (fun _ => m security) (fun _ => w security) 0
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix A (A *ᵥ s + 0))) := by
    simp only [lweParityOneDistinguisher]
  rw [LWE.Distinguisher.ofWords, heq, lweParityOne_ofWords_eq hn]
  simp only [ProbComp.eval_pure]
  congr 1
  simp only [Bool.or_eq_true, decide_eq_true_eq, add_zero, _root_.Matrix.mulVec, dotProduct]
  rcases Nat.eq_zero_or_pos (w security) with hw0 | hw
  · refine Or.inl fun i => ?_
    have hlt : (∑ j : Fin (n security), A i j * s j).val < 1 := by
      simpa [hw0] using ZMod.val_lt (∑ j : Fin (n security), A i j * s j)
    omega
  · have hmod : ∀ x y : ZMod (2 ^ w security),
        (x * y).val % 2 = (x.val % 2) * (y.val % 2) % 2 := fun x y => by
      rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 hw.ne'), Nat.mul_mod]
    have his : ∀ i,
        (∑ j : Fin (n security), A i j * s j) = A i ⟨0, by omega⟩ * s ⟨0, by omega⟩ :=
      fun i => Fintype.sum_eq_single ⟨0, by omega⟩ fun j hj =>
        absurd (Fin.ext (by omega : j.val = (⟨0, by omega⟩ : Fin (n security)).val)) hj
    rcases Nat.mod_two_eq_zero_or_one (s ⟨0, by omega⟩).val with hs0 | hs1
    · exact Or.inl fun i => by rw [his, hmod, hs0, Nat.mul_zero, Nat.zero_mod]
    · exact Or.inr fun i => by
        rw [his, hmod, hs1, Nat.mul_one, Nat.mod_mod_of_dvd _ (by norm_num)]

private theorem map_parity_zmod_two_pow {w : ℕ} (hw : 0 < w) :
    (PMF.uniformOfFintype (ZMod (2 ^ w))).map (fun x => decide (x.val % 2 = 0)) =
      PMF.uniformOfFintype Bool := by
  let μ := PMF.uniformOfFintype (ZMod (2 ^ w))
  let p : ZMod (2 ^ w) → Bool := fun x => decide (x.val % 2 = 0)
  have hflip : ∀ x : ZMod (2 ^ w), p (x + 1) = !p x := fun x => by
    have : Fact (1 < 2 ^ w) := ⟨Nat.one_lt_pow hw.ne' (by norm_num)⟩
    have hdvd : (2 : ℕ) ∣ 2 ^ w := dvd_pow_self 2 hw.ne'
    have hval : (x + 1 : ZMod (2 ^ w)).val % 2 = (x.val + 1) % 2 := by
      rw [ZMod.val_add, ZMod.val_one (2 ^ w), Nat.mod_mod_of_dvd _ hdvd]
    rcases Nat.mod_two_eq_zero_or_one x.val with hx | hx <;>
      simp [p, hval, hx, Nat.add_mod]
  have heq : (μ.map p) true = (μ.map p) false := by
    have hinv : μ.map (· + (1 : ZMod (2 ^ w))) = μ :=
      Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight (1 : ZMod (2 ^ w)))
    calc (μ.map p) true = ((μ.map (· + (1 : ZMod (2 ^ w)))).map p) true := by rw [hinv]
      _ = (μ.map (fun x => !p x)) true := by
          rw [PMF.map_comp]
          have hfn : p ∘ (· + (1 : ZMod (2 ^ w))) = fun x => !p x := funext hflip
          rw [hfn]
      _ = (μ.map p) false := by
          simp only [PMF.map_apply]
          refine tsum_congr fun x => ?_
          cases p x <;> simp
  have hsum : (μ.map p) true + (μ.map p) false = 1 := by
    simpa [tsum_fintype] using (μ.map p).tsum_coe
  have hhalf : (μ.map p) true = (2 : ℝ≥0∞)⁻¹ := by
    rw [← heq, ← two_mul] at hsum
    exact ENNReal.eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hsum)
  ext b
  cases b
  · rw [← heq, hhalf]; simp [PMF.uniformOfFintype_apply]
  · rw [hhalf]; simp [PMF.uniformOfFintype_apply]

private theorem prob_all_parity_eq_target {m w : ℕ} (hw : 0 < w) (t : Fin m → Bool) :
    (PMF.uniformOfFintype (Fin m → ZMod (2 ^ w))).toOuterMeasure
        {b | ∀ i : Fin m, decide ((b i).val % 2 = 0) = t i} =
      (2 : ℝ≥0∞)⁻¹ ^ m := by
  let g : (Fin m → ZMod (2 ^ w)) → (Fin m → Bool) := fun b i => decide ((b i).val % 2 = 0)
  have hmap : (PMF.uniformOfFintype (Fin m → ZMod (2 ^ w))).map g =
      PMF.uniformOfFintype (Fin m → Bool) := by
    dsimp only [g]
    rw [← Probability.PMF.pi_uniformOfFintype,
      ← Probability.PMF.pi_map (fun _ : Fin m => PMF.uniformOfFintype (ZMod (2 ^ w)))
        (fun _ (x : ZMod (2 ^ w)) => decide (x.val % 2 = 0))]
    simp_rw [map_parity_zmod_two_pow hw]
    exact Probability.PMF.pi_uniformOfFintype
  have hmem : ∀ b, b ∈ {b : Fin m → ZMod (2 ^ w) | ∀ i, decide ((b i).val % 2 = 0) = t i} ↔
      g b = t := fun b => by simp [g, funext_iff]
  rw [show {b : Fin m → ZMod (2 ^ w) | ∀ i, decide ((b i).val % 2 = 0) = t i} = g ⁻¹' {t} by
      ext b; simp [hmem]]
  rw [← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [ENNReal.inv_pow]

private theorem lweParityOne_uniform_row_le {n₀ m w : ℕ} (hn : n₀ = 1) (hw : 0 < w)
    (A : _root_.Matrix (Fin (m + 1)) (Fin n₀) (ZMod (2 ^ w))) :
    ((PMF.uniformOfFintype (Fin (m + 1) → ZMod (2 ^ w))).bind fun b =>
        PMF.pure (decide (∀ i, (b i).val % 2 = 0) ||
          decide (∀ i, (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2))) true ≤
      (2 : ℝ≥0∞)⁻¹ ^ m := by
  let μb := PMF.uniformOfFintype (Fin (m + 1) → ZMod (2 ^ w))
  let S₀ : Set (Fin (m + 1) → ZMod (2 ^ w)) :=
    {b | ∀ i, decide ((b i).val % 2 = 0) = true}
  let S₁ : Set (Fin (m + 1) → ZMod (2 ^ w)) :=
    {b | ∀ i, decide ((b i).val % 2 = 0) = decide ((A i ⟨0, by omega⟩).val % 2 = 0)}
  have hbind : (μb.bind fun b => PMF.pure (decide (∀ i, (b i).val % 2 = 0) ||
      decide (∀ i, (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2))) true =
      μb.toOuterMeasure (S₀ ∪ S₁) := by
    rw [PMF.toOuterMeasure_apply, PMF.bind_apply]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ S₀ ∪ S₁
    · have hdec : (decide (∀ i, (b i).val % 2 = 0) ||
          decide (∀ i, (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2)) = true := by
        rcases hb with h0 | h1
        · simp [decide_eq_true fun i => by simpa using h0 i]
        · have hmatch : ∀ i : Fin (m + 1), (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2 :=
              fun i => by
            have hi := h1 i
            rcases Nat.mod_two_eq_zero_or_one (b i).val with hb0 | hb1 <;>
              rcases Nat.mod_two_eq_zero_or_one (A i ⟨0, by omega⟩).val with ha0 | ha1 <;>
              simp_all
          simp [hmatch]
      simp [Set.indicator_of_mem hb, hdec]
    · have hdec : (decide (∀ i, (b i).val % 2 = 0) ||
          decide (∀ i, (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2)) = false := by
        by_contra h
        simp only [Bool.not_eq_false, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h0 | h1
        · exact hb (Or.inl fun i => by simp [h0 i])
        · exact hb (Or.inr fun i => by simp [h1 i])
      simp [Set.indicator_of_notMem hb, hdec]
  rw [hbind]
  refine (MeasureTheory.measure_union_le S₀ S₁).trans ?_
  rw [prob_all_parity_eq_target hw, prob_all_parity_eq_target hw, ← two_mul, pow_succ', ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by norm_num), one_mul]

/-- At `n security = 1` and `0 < w security`, `lweParityOneDistinguisher` accepts the uniform
ensemble with probability at most `1 / 2 ^ (m security)`. -/
theorem succProbability_uniformEnsemble_lweParityOne_le {n m w : ℕ → ℕ} {security : ℕ}
    (hn : n security = 1) (hw : 0 < w security) :
    Game.succProbability (distinguishingGame
      (LWE.uniformEnsemble n (fun k => m k + 1) w security)
      (lweParityOneDistinguisher m w security)) ≤ (1 : ℝ≥0) / 2 ^ m security := by
  have hle : (distinguishingGame
      (LWE.uniformEnsemble n (fun k => m k + 1) w security)
      (lweParityOneDistinguisher m w security)) true ≤ (1 : ℝ≥0∞) / 2 ^ m security := by
    rw [LWE.distinguishingGame_uniformEnsemble, LWE.randomGame, LWE.eval_randomExperiment]
    refine Probability.PMF.bind_apply_le_on_support _ fun A _ => ?_
    have hev : (fun b : Fin (m security + 1) → ZMod (2 ^ w security) =>
        ProbComp.eval (LWE.Distinguisher.ofWords (n := n) (m := fun k => m k + 1) (w := w)
          (lweParityOneDistinguisher m w) security A b)) =
        fun b => PMF.pure (decide (∀ i, (b i).val % 2 = 0) ||
          decide (∀ i, (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2)) := funext fun b => by
      change ProbComp.eval (lweParityOneDistinguisher m w security
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b))) = _
      have hW : lweParityOneDistinguisher m w security
            (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) =
          lweParityOneDistinguisher (fun _ => m security) (fun _ => w security) 0
            (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) := rfl
      rw [hW, lweParityOne_ofWords_eq hn, ProbComp.eval_pure]
    rw [hev]
    exact (lweParityOne_uniform_row_le hn hw A).trans_eq (by rw [one_div, ENNReal.inv_pow])
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Advantage lower bound `1 - 1 / 2 ^ (m security)` for `lweParityOneDistinguisher` on noiseless
`(m + 1)`-sample LWE at `n security = 1`, `0 < w security`, `η security = 0`. -/
theorem advantage_lweParityOne_ge {n m w η : ℕ → ℕ} {security : ℕ}
    (hn : n security = 1) (hw : 0 < w security) (hη : η security = 0) :
    1 - (1 : ℝ≥0) / 2 ^ m security ≤
      Game.advantage
        (distinguishingGame
          (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
          (lweParityOneDistinguisher m w security))
        (distinguishingGame
          (LWE.uniformEnsemble n (fun k => m k + 1) w security)
          (lweParityOneDistinguisher m w security)) := by
  have h1 := succProbability_realEnsemble_lweParityOne (m := m) (w := w) hn hη
  have h2 := succProbability_uniformEnsemble_lweParityOne_le (n := n) (m := m) (w := w) hn hw
  have hpow1 : (1 : ℝ≥0) / 2 ^ m security ≤ 1 :=
    div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  have h2R : (Game.succProbability (distinguishingGame
      (LWE.uniformEnsemble n (fun k => m k + 1) w security)
      (lweParityOneDistinguisher m w security)) : ℝ) ≤ 1 / (2 : ℝ) ^ m security := by
    simpa using NNReal.coe_le_coe.mpr h2
  rw [← NNReal.coe_le_coe, NNReal.coe_sub hpow1, Game.coe_advantage, h1]
  push_cast
  exact (by linarith : (1 : ℝ) - 1 / (2 : ℝ) ^ m security ≤
    1 - (Game.succProbability (distinguishingGame
      (LWE.uniformEnsemble n (fun k => m k + 1) w security)
      (lweParityOneDistinguisher m w security)) : ℝ)).trans (le_abs_self _)

/-- Concrete refutation for finite-control `WithinDistinguisherControl` LWE bounds below
`1 - 1 / 2 ^ m` when `n = 1, 0 < w, η = 0`. -/
theorem not_decisionLWEControlWithin_of_noiseless {Resource : Type*} {n m w η : ℕ → ℕ}
    {Within : ℕ → Resource → Crypto.Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    {security : ℕ} {r : Resource}
    (hwWithin : Within security r (lweParityOneDistinguisher m w))
    (hn : n security = 1) (hw : 0 < w security) (hη : η security = 0)
    (hε : ε security r < 1 - (1 : ℝ≥0) / 2 ^ m security) :
    ¬ Game.IndistinguishableWithin
      (fun D k => distinguishingGame
        (LWE.realEnsemble n (fun j => m j + 1) w (fun j => LWE.noiseLaw (w j) (η j)) k) (D k))
      (fun D k => distinguishingGame (LWE.uniformEnsemble n (fun j => m j + 1) w k) (D k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt security r (lweParityOneDistinguisher m w) hwWithin
    (hε.trans_le (advantage_lweParityOne_ge hn hw hη))

/-- Asymptotic refutation of `(m + 1)`-sample `DecisionLWE` whenever `m` and `w` are unary
polynomial-time computable and `n k = 1 ∧ 0 < w k ∧ 1 ≤ m k ∧ η k = 0` holds infinitely often. -/
theorem not_decisionLWE_of_noiseless {n m w η : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hfreq : ∃ᶠ security in Filter.atTop,
      n security = 1 ∧ 0 < w security ∧ 1 ≤ m security ∧ η security = 0) :
    ¬ DecisionLWE n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) := by
  intro hLWE
  have hfreqHalf : ∃ᶠ security in Filter.atTop,
      (1 / 2 : ℝ≥0) ≤ Game.advantage
        (distinguishingGame
          (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
          (lweParityOneDistinguisher m w security))
        (distinguishingGame
          (LWE.uniformEnsemble n (fun k => m k + 1) w security)
          (lweParityOneDistinguisher m w security)) :=
    hfreq.mono fun security ⟨hn, hwPos, hmPos, hη⟩ => by
      have hpow : (1 : ℝ≥0) / 2 ^ m security ≤ 1 / 2 := by
        rw [← NNReal.coe_le_coe]
        push_cast
        have hp : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m security := pow_le_pow_right₀ (by norm_num) hmPos
        exact one_div_le_one_div_of_le (by norm_num) (by simpa using hp)
      have hge := advantage_lweParityOne_ge (m := m) hn hwPos hη
      have hhalf : (1 / 2 : ℝ≥0) ≤ 1 - (1 : ℝ≥0) / 2 ^ m security :=
        le_tsub_of_add_le_right ((add_le_add le_rfl hpow).trans_eq (by norm_num))
      exact hhalf.trans hge
  exact not_negligible_of_frequently_ge (by norm_num) hfreqHalf
    (hLWE.encoded (lweParityOneDistinguisher m w) (isPPT_lweParityOneDistinguisher hm hw))

open Classical in
/-- Linear-consistency IND-CPA adversary against noiseless dual-Regev encryption (`η = 0`,
`0 < w`): tests whether `(ct.vector, ct.scalar)` lies in the column span of
`(pk.matrix, pk.syndrome)` over `ZMod (2 ^ w)`. -/
@[expose] noncomputable def noiselessLinearCheckAdversary (n m w : ℕ → ℕ) :
    Encryption.Adversary where
  choose _ pkWord := pure { msg₀ := false, msg₁ := true, state := pkWord }
  guess security pkWord ctWord :=
    let pk := decodePublicKey (n security) (m security) (w security) pkWord
    let ct := decodeCiphertext (m security) (w security) ctWord
    pure (!decide (∃ s : Fin (n security) → ZMod (2 ^ w security),
      pk.matrix *ᵥ s = ct.vector ∧ pk.syndrome ⬝ᵥ s = ct.scalar))

private theorem half_pow_ne_zero {w : ℕ} (hw : 0 < w) :
    (2 ^ (w - 1) : ZMod (2 ^ w)) ≠ 0 := by
  intro h0
  rw [show (2 ^ (w - 1) : ZMod (2 ^ w)) = ((2 ^ (w - 1) : ℕ) : ZMod (2 ^ w)) by norm_cast,
    ZMod.natCast_eq_zero_iff] at h0
  have hlt : 2 ^ (w - 1) < 2 ^ w :=
    Nat.pow_lt_pow_right (by norm_num) (Nat.sub_lt hw Nat.one_pos)
  exact absurd (Nat.le_of_dvd (Nat.two_pow_pos _) h0) (not_le_of_gt hlt)

/-- At `0 < w security` and `η security = 0`, `noiselessLinearCheckAdversary` recovers `bit` with
probability `1` for arbitrary `(n, m)`. -/
theorem eval_game_noiselessLinearCheckAdversary {n m w η : ℕ → ℕ} {security : ℕ}
    (hw : 0 < w security) (hη : η security = 0) (bit : Bool) :
    ProbComp.eval (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k))
      (noiselessLinearCheckAdversary n m w) bit security) = PMF.pure bit := by
  simp only [Encryption.eval_game, eval_keyGenSerialized_fst, pmf_norm, PMF.bind_map]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, e⟩ hkeys => ?_
  obtain ⟨hpk, -⟩ := mem_support_keyGen hkeys
  simp only [noiselessLinearCheckAdversary, ProbComp.eval_pure, pmf_norm,
    eval_encryptSerialized_serializePublicKey, PMF.bind_map, Function.comp_def]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c hc => ?_
  rw [hη] at hc
  obtain ⟨s, x, x₀, hx, hx₀, rfl⟩ := mem_support_encrypt hc
  have hx' : x = 0 := funext fun i => Int.natAbs_eq_zero.mp (Nat.le_zero.mp (hx i))
  have hx₀' : x₀ = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hx₀)
  subst hx' hx₀'
  have hzero : castVector (w security) (0 : Fin (m security) → ℤ) = 0 :=
    funext fun i => by simp [castVector]
  rw [decodePublicKey_serializePublicKey, decodeCiphertext_serializeCiphertext]
  congr 1
  cases bit
  · simp only [↓reduceIte, Bool.false_eq_true, Bool.not_eq_false', decide_eq_true_eq]
    refine ⟨s, ?_, ?_⟩
    · simp [encryptWithCoins, hzero]
    · simp [encryptWithCoins, LWE.encodeBit]
  · simp only [↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
    rintro ⟨s', hvec, hsc⟩
    have hmul : pk.syndrome ⬝ᵥ s' = pk.syndrome ⬝ᵥ s := by
      conv_lhs => rw [hpk]
      conv_rhs => rw [hpk]
      simp only [publicKeyOf]
      rw [← _root_.Matrix.dotProduct_mulVec, ← _root_.Matrix.dotProduct_mulVec]
      have hvec' : pk.matrix *ᵥ s' = pk.matrix *ᵥ s := by
        simpa [encryptWithCoins, hzero] using hvec
      rw [hvec']
    have hct : (encryptWithCoins pk true s 0 0).scalar =
        pk.syndrome ⬝ᵥ s + 2 ^ (w security - 1) := by
      simp [encryptWithCoins, LWE.encodeBit]
    rw [hmul, hct] at hsc
    have hz : (2 ^ (w security - 1) : ZMod (2 ^ w security)) = 0 :=
      add_left_cancel (show pk.syndrome ⬝ᵥ s + (2 ^ (w security - 1) : ZMod (2 ^ w security)) =
        pk.syndrome ⬝ᵥ s + 0 by rw [add_zero]; exact hsc.symm)
    exact half_pow_ne_zero hw hz

/-- Exact `advantage = 1` for `noiselessLinearCheckAdversary n m w` when `0 < w` and `η = 0`. -/
theorem advantage_game_noiselessLinearCheckAdversary_eq_one {n m w η : ℕ → ℕ} {security : ℕ}
    (hw : 0 < w security) (hη : η security = 0) :
    Encryption.advantage (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k))
      (noiselessLinearCheckAdversary n m w)) security = 1 :=
  advantage_eq_one_of_eval_pure
    (experiment := Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k))
      (noiselessLinearCheckAdversary n m w))
    (eval_game_noiselessLinearCheckAdversary hw hη false)
    (eval_game_noiselessLinearCheckAdversary hw hη true)

/-- Concrete refutation showing nonzero noise (`0 < η`) is necessary even when `m ≫ w * n`: any
`(Within, ε)` admitting `noiselessLinearCheckAdversary n m w` with `ε security r < 1` fails. -/
theorem not_indcpaWithin_noiseless {Resource : Type*} {n m w η : ℕ → ℕ}
    {Within : ℕ → Resource → Encryption.Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {security : ℕ} {r : Resource}
    (hwWithin : Within security r (noiselessLinearCheckAdversary n m w))
    (hw : 0 < w security) (hη : η security = 0) (hε : ε security r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => keyGenSerialized (n j) (m j) (w j))
        (fun j => encryptSerialized (n j) (m j) (w j) (η j)) adversary false k))
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => keyGenSerialized (n j) (m j) (w j))
        (fun j => encryptSerialized (n j) (m j) (w j) (η j)) adversary true k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt security r (noiselessLinearCheckAdversary n m w) hwWithin
    (hε.trans_eq (advantage_game_noiselessLinearCheckAdversary_eq_one hw hη).symm)

end Cslib.Crypto.DualRegev
