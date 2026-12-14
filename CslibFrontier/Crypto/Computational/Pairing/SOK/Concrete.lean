/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.ControlConcrete
public import CslibFrontier.Crypto.Computational.Pairing.SOK
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete security and refutations for passive single-session SOK

Lifts the single-session, identity-free passive `KeyExchange` reduction of
`CslibFrontier/Crypto/Computational/Pairing/SOK.lean` ([SakaiOhgishiKasahara2000];
[BonehShoup2023], Exercise 15.20, printed p. 679 / PDF p. 695) to concrete finite-control
`ControlProfile` resource bounds (`WithinSOKEavControl` over `WithinDBDHControl`), bidirectional
DBDH transfers, asymptotic recovery, and unconditional non-vacuity refutations (`#4088`, `#5285`).

Full multi-party ID-NIKE adversaries with `Extract` / `Reveal` queries and random-oracle identity
hashing remain open in `#5739` and `#4894`.

## Main definitions

* `Cslib.Crypto.PairingGroupFamily.WithinSOKEavControl`: finite-control concrete admissibility
  predicate for passive SOK eavesdroppers over `KeyExchange.encEavInput`.
* `Cslib.Crypto.PairingGroupFamily.dbdhToSOKEav`: inverse view map sending a Decision BDH
  distinguisher to a passive SOK eavesdropper.
* `Cslib.Crypto.PairingGroupFamily.sokZeroKeyTester`: uniform strict-PPT eavesdropper checking
  whether the KGC first-group public key and derived target-group key are both zero.

## Main results

* `Cslib.Crypto.PairingGroupFamily.exists_withinDBDHControl_sokEavToDBDH`,
  `Cslib.Crypto.PairingGroupFamily.exists_withinSOKEavControl_dbdhToSOKEav`: uniform
  `prepareControlProfile` resource lifts in both directions between `WithinSOKEavControl` and
  `WithinDBDHControl`.
* `Cslib.Crypto.PairingGroupFamily.sokKeyExchangeProb_controlWithin_of_dbdh`: self-contained
  finite-control passive SOK bound under `WithinDBDHControl` with `6 / 2 ^ n` sampling loss.
* `Cslib.Crypto.PairingGroupFamily.sokKeyExchangeProb_eavSecure_of_controlWithin`: asymptotic
  recovery of `(P.sokKeyExchangeProb setup).EavSecure` from `WithinSOKEavControl`.
* `Cslib.Crypto.PairingGroupFamily.dbdh_controlWithin_of_sokKeyExchangeProb`: converse
  finite-control `WithinDBDHControl` transfer from `WithinSOKEavControl` SOK security.
* `Cslib.Crypto.PairingGroupFamily.exists_withinSOKEavControl_sokZeroKeyTester`,
  `Cslib.Crypto.PairingGroupFamily.expected_inv_order_le_sokKeyExchangeProb_advantage`,
  `Cslib.Crypto.PairingGroupFamily.not_sokKeyExchangeProb_controlWithin_lt`,
  `Cslib.Crypto.PairingGroupFamily.not_sokKeyExchangeProb_eavSecure_const`: concrete
  expected-inverse-order lower bound `(∑' d, setup n d * (P.G₀.order d)⁻¹) ≤ 2 * adv + 4 / 2 ^ n`,
  finite-control refutation below that threshold, and unconditional fixed-group `EavSecure`
  refutation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.6.3.2 (Attack Game 15.8 & Definition 15.12,
  pp. 649–650) and Chapter 15 Exercises (Exercise 15.20, printed p. 679 / PDF p. 695).
* [R. Sakai, K. Ohgishi, M. Kasahara, *Cryptosystems Based on Pairing*,
  SCIS 2000][SakaiOhgishiKasahara2000].
-/

public section

namespace Cslib.Crypto.PairingGroupFamily

open KeyExchange Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

variable (P : PairingGroupFamily)

/-! ### Section 1: Finite-control `WithinSOKEavControl` and two-way DBDH transfers -/

/-- Finite-control concrete admissibility predicate for passive SOK eavesdroppers over
`KeyExchange.encEavInput P.encSOKTranscript P.encSOKKey`. -/
abbrev WithinSOKEavControl (n : ℕ) (B : ControlProfile)
    (adversary : KeyExchange.Eavesdropper P.SOKTranscript P.SOKKey) : Prop :=
  WithinControlProfile (encEavInput P.encSOKTranscript P.encSOKKey) encBool n B fun input =>
    adversary input.1 input.2

/-- Inverse view map turning a Decision BDH distinguisher into a passive SOK eavesdropper by
unpacking `SOKTranscript` and `SOKKey`. -/
@[expose] def dbdhToSOKEav (distinguisher : P.DBDHDistinguisher) :
    Eavesdropper P.SOKTranscript P.SOKKey :=
  fun n view =>
    distinguisher n view.transcript.groupParameters view.transcript.masterPubZero
      view.transcript.masterPubOne view.transcript.aliceShare view.transcript.bobShare view.key

private def dbdhInputToSOKInput (x : P.DBDHInput) :
    ℕ × View P.SOKTranscript P.SOKKey :=
  (x.secParam,
    ⟨⟨x.groupParameters, x.leftZero, x.leftOne, x.rightZero, x.thirdOne⟩, x.candidateTarget⟩)

private def sokInputToDBDHInput (input : ℕ × View P.SOKTranscript P.SOKKey) :
    P.DBDHInput :=
  ⟨input.1, input.2.transcript.groupParameters, input.2.transcript.masterPubZero,
    input.2.transcript.masterPubOne, input.2.transcript.aliceShare,
    input.2.transcript.bobShare, input.2.key⟩

private theorem computableInPolyTime_dbdhInputToSOKInput :
    ComputableInPolyTime P.dbdhInputToSOKInput
      P.encDBDHInput (encEavInput P.encSOKTranscript P.encSOKKey) := by
  have hkey : ComputableInPolyTime
      (fun x : P.DBDHInput => P.encSOKKey
        ⟨x.groupParameters, x.leftZero, x.leftOne, x.rightZero, x.thirdOne⟩
        x.candidateTarget)
      P.encDBDHInput encBits :=
    P.computableInPolyTime_encSOKKey (by polytime)
  polytime [dbdhInputToSOKInput]

private theorem computableInPolyTime_sokInputToDBDHInput :
    ComputableInPolyTime P.sokInputToDBDHInput
      (encEavInput P.encSOKTranscript P.encSOKKey) P.encDBDHInput := by
  have hkey : ComputableInPolyTime
      (fun input : ℕ × View P.SOKTranscript P.SOKKey =>
        P.GT.encode input.2.transcript.groupParameters input.2.key)
      (encEavInput P.encSOKTranscript P.encSOKKey) encBits := by
    change ComputableInPolyTime
      (fun input : ℕ × View P.SOKTranscript P.SOKKey =>
        P.encSOKKey input.2.transcript input.2.key) _ _
    fun_prop
  polytime [sokInputToDBDHInput]

/-- Fixed `prepareControlProfile` resource lift from `WithinSOKEavControl` to
`WithinDBDHControl` for `P.sokEavToDBDH`: reduction overheads `(kGlue, sGlue, c, d)` are
independent of both the eavesdropper and the security parameter `n`. -/
theorem exists_withinDBDHControl_sokEavToDBDH :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Eavesdropper P.SOKTranscript P.SOKKey),
        P.WithinSOKEavControl n B adversary →
        P.WithinDBDHControl n (prepareControlProfile kGlue sGlue c d B)
          (P.sokEavToDBDH adversary) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hprep⟩ :=
    exists_withinControlProfile_prepare P.computableInPolyTime_dbdhInputToSOKInput
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hadv => ?_⟩
  exact hprep n B (fun input => adversary input.1 input.2) hadv

/-- Fixed `prepareControlProfile` resource lift from `WithinDBDHControl` to
`WithinSOKEavControl` for `P.dbdhToSOKEav`. -/
theorem exists_withinSOKEavControl_dbdhToSOKEav :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (distinguisher : P.DBDHDistinguisher),
        P.WithinDBDHControl n B distinguisher →
        P.WithinSOKEavControl n (prepareControlProfile kGlue sGlue c d B)
          (P.dbdhToSOKEav distinguisher) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hprep⟩ :=
    exists_withinControlProfile_prepare P.computableInPolyTime_sokInputToDBDHInput
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B distinguisher hdist => ?_⟩
  exact hprep n B _ hdist

/-- **Self-contained concrete finite-control passive SOK transfer under `WithinDBDHControl`**:
bounds the distinguishing advantage of every `WithinSOKEavControl` adversary against
`P.sokKeyExchangeProb setup` by `εDBDH n (prepareControlProfile kGlue sGlue c d B) + 6 / 2 ^ n`,
for fixed `(kGlue, sGlue, c, d)` independent of the adversary and `n`. -/
theorem sokKeyExchangeProb_controlWithin_of_dbdh {P : PairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} {εDBDH : ℕ → ControlProfile → ℝ≥0}
    (hDBDH : Game.IndistinguishableWithin (P.dbdhRealGame setup) (P.dbdhRandomGame setup)
      (WithinDBDHControl P) εDBDH) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (P.sokKeyExchangeProb setup).realGame
      ((P.sokKeyExchangeProb setup).idealGame fun _ => P.sokIdealKey)
      (WithinSOKEavControl P)
      (fun n B => εDBDH n (prepareControlProfile kGlue sGlue c d B) + 6 / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hctrl⟩ := P.exists_withinDBDHControl_sokEavToDBDH
  refine ⟨kGlue, sGlue, c, d, fun n B adversary hadv => ?_⟩
  exact (P.advantage_eavGame_sokKeyExchangeProb_le setup adversary n).trans
    (add_le_add (hDBDH n _ _ (hctrl n B adversary hadv)) le_rfl)

/-- **Asymptotic recovery of passive `KeyExchange.EavSecure`** for `P.sokKeyExchangeProb setup`
from any `WithinSOKEavControl` bound negligible on polynomially bounded step profiles. -/
theorem sokKeyExchangeProb_eavSecure_of_controlWithin {P : PairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} {ε : ℕ → ControlProfile → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (P.sokKeyExchangeProb setup).realGame
      ((P.sokKeyExchangeProb setup).idealGame fun _ => P.sokIdealKey)
      (WithinSOKEavControl P) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    (P.sokKeyExchangeProb setup).EavSecure P.encSOKTranscript P.encSOKKey
      fun _ => P.sokIdealKey := by
  intro adversary hA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg B hB) fun n => hsec n B adversary (hw n)

/-- **Converse concrete finite-control transfer**: any `WithinSOKEavControl` eavesdropper bound
for `P.sokKeyExchangeProb setup` implies a `WithinDBDHControl` bound with
`prepareControlProfile kGlue sGlue c d B` and `6 / 2 ^ n` sampling loss. -/
theorem dbdh_controlWithin_of_sokKeyExchangeProb {P : PairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} {εSOK : ℕ → ControlProfile → ℝ≥0}
    (hSOK : Game.IndistinguishableWithin
      (P.sokKeyExchangeProb setup).realGame
      ((P.sokKeyExchangeProb setup).idealGame fun _ => P.sokIdealKey)
      (WithinSOKEavControl P) εSOK) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (P.dbdhRealGame setup) (P.dbdhRandomGame setup)
      (WithinDBDHControl P)
      (fun n B => εSOK n (prepareControlProfile kGlue sGlue c d B) + 6 / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hctrl⟩ := P.exists_withinSOKEavControl_dbdhToSOKEav
  refine ⟨kGlue, sGlue, c, d, fun n B distinguisher hdist => ?_⟩
  have hreal : Game.advantage (P.dbdhRealGame setup distinguisher n)
      ((P.sokKeyExchangeProb setup).realGame (P.dbdhToSOKEav distinguisher) n) ≤ 3 / 2 ^ n := by
    rw [show P.dbdhRealGame setup distinguisher n =
        (P.sokKeyExchange setup).realGame (P.dbdhToSOKEav distinguisher) n from
      (P.realGame_sokKeyExchange setup (P.dbdhToSOKEav distinguisher) n).symm,
      Game.advantage_comm]
    simpa only [KeyExchange.realGame, Game.withSetup, KeyExchange.realView, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
      P.advantage_bind_sokKeyExchangeProb_le setup n
        (fun outcome => ProbComp.eval
          (P.dbdhToSOKEav distinguisher n ⟨outcome.transcript, outcome.aliceKey⟩))
  have hideal : Game.advantage
      ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey)
        (P.dbdhToSOKEav distinguisher) n)
      (P.dbdhRandomGame setup distinguisher n) ≤ 3 / 2 ^ n := by
    rw [show P.dbdhRandomGame setup distinguisher n =
        (P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey)
          (P.dbdhToSOKEav distinguisher) n from
      (P.idealGame_sokKeyExchange setup (P.dbdhToSOKEav distinguisher) n).symm]
    simpa only [KeyExchange.idealGame, Game.withSetup, KeyExchange.idealView,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
      P.advantage_bind_sokKeyExchangeProb_le setup n
        (fun outcome => (P.sokIdealKey outcome.transcript).bind fun key =>
          ProbComp.eval (P.dbdhToSOKEav distinguisher n ⟨outcome.transcript, key⟩))
  game_trans
    ((P.sokKeyExchangeProb setup).realGame (P.dbdhToSOKEav distinguisher) n),
    ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey)
      (P.dbdhToSOKEav distinguisher) n)
    using [hreal, hSOK n _ _ (hctrl n B distinguisher hdist), hideal]

/-! ### Section 2: Concrete expected-order lower bound and non-vacuity refutations -/

/-- Uniform strict-PPT eavesdropper testing whether `masterPubZero = 0` and `key = 0`. -/
@[expose] def sokZeroKeyTester : Eavesdropper P.SOKTranscript P.SOKKey :=
  fun _ view => pure (decide (view.transcript.masterPubZero = 0) && decide (view.key = 0))

private theorem isPPT_sokZeroKeyTester :
    P.sokZeroKeyTester.IsPPT P.encSOKTranscript P.encSOKKey := by
  refine (by realize_ppt : IsPPTOn (encEavInput P.encSOKTranscript P.encSOKKey) encBool
      fun input =>
        pure (decide (P.G₀.encode input.2.transcript.groupParameters
            input.2.transcript.masterPubZero =
            P.G₀.encode input.2.transcript.groupParameters 0) &&
          decide (P.encSOKKey input.2.transcript input.2.key =
            P.encSOKKey input.2.transcript 0))).congr fun input => ?_
  simp only [sokZeroKeyTester, encSOKKey_apply, ProbComp.eval_pure,
    (P.G₀.encode_injective _).eq_iff, (P.GT.encode_injective _).eq_iff]

/-- Finite-control admissibility witness for `sokZeroKeyTester` across all `n`. -/
theorem exists_withinSOKEavControl_sokZeroKeyTester :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, P.WithinSOKEavControl n B P.sokZeroKeyTester :=
  exists_withinControlProfile_of_isPPTOn P.isPPT_sokZeroKeyTester

private theorem sokZeroKeyTester_real_close (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) :
    Game.advantage ((P.sokKeyExchangeProb setup).realGame P.sokZeroKeyTester n)
      ((P.sokKeyExchange setup).realGame P.sokZeroKeyTester n) ≤ 1 / 2 ^ n := by
  have hprob : (P.sokKeyExchangeProb setup).realGame P.sokZeroKeyTester n =
      (setup n).bind fun d => (ProbComp.eval (P.G₀.sampleExp n d)).bind fun a =>
        PMF.pure (decide ((a : ZMod (P.G₀.order d)) = 0)) := by
    simp only [KeyExchange.realGame, Game.withSetup, sokKeyExchangeProb, KeyExchange.realView,
      sokExecutionProb, sokZeroKeyTester, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
      smul_smul, P.pair_smul_generator_smul_generator, smul_eq_zero, P.G₀.generator_ne_zero,
      P.GT.generator_ne_zero, or_false]
    refine PMF.bind_congr_on_support _ _ _ fun d _ =>
      PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    have hcond : ∀ b c : ZMod (P.G₀.order d),
        (decide ((a : ZMod (P.G₀.order d)) = 0) &&
          decide ((a : ZMod (P.G₀.order d)) * b * c = 0)) =
          decide ((a : ZMod (P.G₀.order d)) = 0) :=
      fun b c => by by_cases ha : (a : ZMod (P.G₀.order d)) = 0 <;> simp [ha]
    simp only [hcond, PMF.bind_const]
  have hideal : (P.sokKeyExchange setup).realGame P.sokZeroKeyTester n =
      (setup n).bind fun d => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        PMF.pure (decide (α = 0)) := by
    simp only [KeyExchange.realGame, Game.withSetup, sokKeyExchange, KeyExchange.realView,
      sokExecution, sokZeroKeyTester, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, smul_smul,
      P.pair_smul_generator_smul_generator, smul_eq_zero, P.G₀.generator_ne_zero,
      P.GT.generator_ne_zero, or_false]
    refine PMF.bind_congr_on_support _ _ _ fun d _ =>
      PMF.bind_congr_on_support _ _ _ fun α _ => ?_
    have hcond : ∀ β γ : ZMod (P.G₀.order d),
        (decide (α = 0) && decide (α * β * γ = 0)) = decide (α = 0) :=
      fun β γ => by by_cases hα : α = 0 <;> simp [hα]
    simp only [hcond, PMF.bind_const]
  rw [hprob, hideal]
  exact Game.advantage_bind_le (setup n) _ _ fun d =>
    P.G₀.advantage_bind_sampleExp_le n d fun α => PMF.pure (decide (α = 0))

private theorem sokZeroKeyTester_ideal_close (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) :
    Game.advantage
      ((P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey) P.sokZeroKeyTester n)
      ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey) P.sokZeroKeyTester n) ≤
      1 / 2 ^ n := by
  have hprob : (P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey)
      P.sokZeroKeyTester n =
      (setup n).bind fun d => (ProbComp.eval (P.G₀.sampleExp n d)).bind fun a =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
          PMF.pure (decide ((a : ZMod (P.G₀.order d)) = 0) && decide (δ = 0)) := by
    simp only [KeyExchange.idealGame, Game.withSetup, sokKeyExchangeProb, KeyExchange.idealView,
      sokExecutionProb, sokIdealKey, sokZeroKeyTester, pmf_norm, smul_eq_zero,
      P.G₀.generator_ne_zero, P.GT.generator_ne_zero, or_false]
    refine PMF.bind_congr_on_support _ _ _ fun d _ =>
      PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    refine (PMF.bind_congr_on_support _ _ _ fun _ _ =>
      (PMF.bind_congr_on_support _ _ _ fun _ _ => ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    congr!
  have hideal : (P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey)
      P.sokZeroKeyTester n =
      (setup n).bind fun d => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
          PMF.pure (decide (α = 0) && decide (δ = 0)) := by
    simp only [KeyExchange.idealGame, Game.withSetup, sokKeyExchange, KeyExchange.idealView,
      sokExecution, sokIdealKey, sokZeroKeyTester, pmf_norm, smul_eq_zero,
      P.G₀.generator_ne_zero, P.GT.generator_ne_zero, or_false]
    refine PMF.bind_congr_on_support _ _ _ fun d _ =>
      PMF.bind_congr_on_support _ _ _ fun α _ => ?_
    refine (PMF.bind_congr_on_support _ _ _ fun _ _ =>
      (PMF.bind_congr_on_support _ _ _ fun _ _ => ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    congr!
  rw [hideal, hprob, Game.advantage_comm]
  exact Game.advantage_bind_le (setup n) _ _ fun d =>
    P.G₀.advantage_bind_sampleExp_le n d fun α =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
        PMF.pure (decide (α = 0) && decide (δ = 0))

/-- **Concrete expected inverse group-order lower bound**: over any setup distribution `setup`,
the expected inverse group order is bounded by twice `sokZeroKeyTester`'s distinguishing advantage
against `P.sokKeyExchangeProb setup` plus `4 / 2 ^ n`. -/
theorem expected_inv_order_le_sokKeyExchangeProb_advantage (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) :
    (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      2 * Game.advantage
          ((P.sokKeyExchangeProb setup).realGame P.sokZeroKeyTester n)
          ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey) P.sokZeroKeyTester n) +
        4 / 2 ^ n := by
  have hidealExp : (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      2 * Game.advantage
        ((P.sokKeyExchange setup).realGame P.sokZeroKeyTester n)
        ((P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey) P.sokZeroKeyTester n) := by
    rw [P.realGame_sokKeyExchange, P.idealGame_sokKeyExchange]
    refine P.G₀.expected_inv_order_le_two_mul_advantage_of_inv_sq (setup n) _ _
      (fun d => ?_) (fun d => ?_)
    · simp only [eval_dbdhRealExperiment, sokEavToDBDH, sokZeroKeyTester, ProbComp.eval_pure,
        smul_eq_zero, P.G₀.generator_ne_zero, P.GT.generator_ne_zero, or_false]
      have hcond (a b c : ZMod (P.G₀.order d)) :
          (decide (a = 0) && decide (a * b * c = 0)) = decide (a = 0) := by
        by_cases ha : a = 0 <;> simp [ha]
      simp only [hcond, PMF.bind_const]
      simpa only [ZMod.card, eq_comm (a := (0 : ZMod (P.G₀.order d)))] using
        Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod (P.G₀.order d))
    · simp only [eval_dbdhRandomExperiment, sokEavToDBDH, sokZeroKeyTester, ProbComp.eval_pure,
        smul_eq_zero, P.G₀.generator_ne_zero, P.GT.generator_ne_zero, or_false, PMF.bind_const]
      rw [Probability.PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true,
        PMF.uniformOfFintype_apply, ZMod.card]
  have hrealClose : Game.advantage
        ((P.sokKeyExchange setup).realGame P.sokZeroKeyTester n)
        ((P.sokKeyExchangeProb setup).realGame P.sokZeroKeyTester n) ≤ 1 / 2 ^ n := by
    rw [Game.advantage_comm]
    exact P.sokZeroKeyTester_real_close setup n
  have hadv : Game.advantage
        ((P.sokKeyExchange setup).realGame P.sokZeroKeyTester n)
        ((P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey) P.sokZeroKeyTester n) ≤
      Game.advantage
        ((P.sokKeyExchangeProb setup).realGame P.sokZeroKeyTester n)
        ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey) P.sokZeroKeyTester n) +
        2 / 2 ^ n := by
    game_trans
      ((P.sokKeyExchangeProb setup).realGame P.sokZeroKeyTester n),
      ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey) P.sokZeroKeyTester n)
      using [hrealClose, le_rfl, P.sokZeroKeyTester_ideal_close setup n]
  calc
    (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal
      ≤ 2 * Game.advantage
          ((P.sokKeyExchange setup).realGame P.sokZeroKeyTester n)
          ((P.sokKeyExchange setup).idealGame
            (fun _ => P.sokIdealKey) P.sokZeroKeyTester n) := hidealExp
    _ ≤ 2 * (Game.advantage
          ((P.sokKeyExchangeProb setup).realGame P.sokZeroKeyTester n)
          ((P.sokKeyExchangeProb setup).idealGame
            (fun _ => P.sokIdealKey) P.sokZeroKeyTester n) + 2 / 2 ^ n) :=
      mul_le_mul_of_nonneg_left hadv zero_le_two
    _ = 2 * Game.advantage
          ((P.sokKeyExchangeProb setup).realGame P.sokZeroKeyTester n)
          ((P.sokKeyExchangeProb setup).idealGame
            (fun _ => P.sokIdealKey) P.sokZeroKeyTester n) + 4 / 2 ^ n := by
      ring

/-- **Concrete finite-control refutation**: at any `(n₀, B₀)` where `sokZeroKeyTester` is
`WithinSOKEavControl`-admissible, no `Game.IndistinguishableWithin` bound `ε` satisfying
`2 * ε n₀ B₀ + 4 / 2 ^ n₀ < (∑' d, setup n₀ d * (P.G₀.order d)⁻¹).toNNReal` can hold. -/
theorem not_sokKeyExchangeProb_controlWithin_lt (setup : ℕ → PMF P.G₀.Desc)
    {n₀ : ℕ} {B₀ : ControlProfile} {ε : ℕ → ControlProfile → ℝ≥0}
    (hw : P.WithinSOKEavControl n₀ B₀ P.sokZeroKeyTester)
    (hlt : 2 * ε n₀ B₀ + 4 / 2 ^ n₀ <
      (∑' d, setup n₀ d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal) :
    ¬ Game.IndistinguishableWithin
      (P.sokKeyExchangeProb setup).realGame
      ((P.sokKeyExchangeProb setup).idealGame fun _ => P.sokIdealKey)
      (WithinSOKEavControl P) ε := by
  intro hind
  have hge := P.expected_inv_order_le_sokKeyExchangeProb_advantage setup n₀
  have hle : 2 * Game.advantage
        ((P.sokKeyExchangeProb setup).realGame P.sokZeroKeyTester n₀)
        ((P.sokKeyExchangeProb setup).idealGame
          (fun _ => P.sokIdealKey) P.sokZeroKeyTester n₀) + 4 / 2 ^ n₀ ≤
      2 * ε n₀ B₀ + 4 / 2 ^ n₀ :=
    add_le_add (mul_le_mul_of_nonneg_left (hind n₀ B₀ P.sokZeroKeyTester hw) zero_le_two) le_rfl
  exact hlt.not_ge (hge.trans hle)

/-- **Unconditional fixed-group asymptotic refutation**: over any fixed pairing group `d`, the
fair-coin SOK protocol `P.sokKeyExchangeProb fun _ => PMF.pure d` fails `KeyExchange.EavSecure`
because `sokZeroKeyTester` achieves non-negligible distinguishing advantage. -/
theorem not_sokKeyExchangeProb_eavSecure_const (d : P.G₀.Desc) :
    ¬ (P.sokKeyExchangeProb fun _ => PMF.pure d).EavSecure
        P.encSOKTranscript P.encSOKKey fun _ => P.sokIdealKey := by
  intro hsec
  have hneg := hsec P.sokZeroKeyTester P.isPPT_sokZeroKeyTester
  have hsum : (∑' d', (PMF.pure d) d' * (P.G₀.order d' : ℝ≥0∞)⁻¹).toNNReal =
      (P.G₀.order d : ℝ≥0)⁻¹ := by
    rw [tsum_eq_single d fun _ hx => by simp [PMF.pure_apply, hx]]
    simp [PMF.pure_apply]
  have hgap : ∀ n : ℕ, (P.G₀.order d : ℝ≥0)⁻¹ ≤
      2 * Game.advantage
          ((P.sokKeyExchangeProb fun _ => PMF.pure d).realGame P.sokZeroKeyTester n)
          ((P.sokKeyExchangeProb fun _ => PMF.pure d).idealGame
            (fun _ => P.sokIdealKey) P.sokZeroKeyTester n) + 4 / 2 ^ n := fun n =>
    hsum ▸ P.expected_inv_order_le_sokKeyExchangeProb_advantage (fun _ => PMF.pure d) n
  have hconst := negligible_of_le ((hneg.const_mul 2).add (negligible_const_div_two_pow 4)) hgap
  exact not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)) hconst

end Cslib.Crypto.PairingGroupFamily
