/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.ElGamal.Decodable
public import CslibFrontier.Crypto.Computational.ElGamal.KDF
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete security and sharpness witnesses for ElGamal

Provides resource-indexed finite-control concrete security bounds (`Game.IndistinguishableWithin`)
and matching concrete refutation witnesses for multiplicative ElGamal and Hashed ElGamal over a
`PrimeOrderGroupFamily` (`CslibFrontier.Crypto.Computational.ElGamal`,
`CslibFrontier.Crypto.Computational.ElGamal.ProbComp`,
`CslibFrontier.Crypto.Computational.ElGamal.Decodable`, and
`CslibFrontier.Crypto.Computational.ElGamal.KDF`, `#4088`, `#5285`, `#11120`):

* **Finite-control KDF predicate and deterministic preparation (`WithinKDFControl`,
  `prepareControlProfile`)**: tracks fixed finite work-tape counts, control-state cardinalities,
  and step schedules (`ControlProfile`) for `KDFDistinguisher`s, lifts `WithinDistinguisherControl`
  through `kemToKDFDistinguisher` and `WithinKDFControl` through `kdfToDDHDistinguisher H`, and
  recovers uniform strict-PPT `SecureKDF` (`kdf_of_controlWithin`).
* **Multiplicative and bit ElGamal IND-CPA (`indcpaControlWithin_elGamalMsgCPAGameOn`,
  `indcpaControlWithin_elGamalEncryptProb`, `indcpaControlWithin_upTo_elGamalEncryptProb`,
  `indcpaControlWithin_elGamalBitEncryptProb`, `indcpaControlWithin_elGamalGroupEncryptProb`)**:
  self-contained finite-control concrete reductions from `elGamalMsgCPAGameOn` and native
  `Encryption.gameOn (elGamalKeyGenProb, elGamalEncryptProb)` to `WithinDDHControl` with explicit
  two-stage wrapper overheads `(kGlue, sGlue, c, d)` independent of the adversary, factor `2` on
  `εDDH`, and `4 / 2 ^ n` fair-coin sampling error, plus asymptotic recovery
  (`indcpaOn_elGamalEncryptProb_of_controlWithin`, formal adaptation of [BonehShoup2023],
  Exercise 11.5(a), p. 459).
* **Leftover Hash Lemma KDF, Hashed ElGamal KEM, and Hybrid IND-CPA
  (`kdfControlWithin_linearHashKDF`, `kemControlWithin_hashedElGamalEncapsProb`,
  `indcpaControlWithin_hybrid_hashedElGamal`)**: unconditional Leftover Hash Lemma concrete KDF
  bound `sqrt (2 ^ msgLen n / qMin n) / 2`, finite-control Hashed ElGamal KEM bound
  `εDDH + εKDF + 4 / 2 ^ n`, and self-contained finite-control KEM–DEM hybrid IND-CPA bound
  `2 * εDDH + 2 * εKDF + εDEM + 8 / 2 ^ n` ([BonehShoup2023], Remark 11.1, Theorem 11.5, and
  Exercise 11.9).
* **Sharpness and refutation witnesses (`elGamalZeroExponentAdversary`,
  `constKdfKEMDistinguisher`, `constKdfHybridAdversary`)**:
  - `elGamalZeroExponentAdversary` detects zero key or ephemeral exponents (`u = 0` or `v = 0`)
    against bit ElGamal at any group `d₀`, achieving ideal advantage at least `(F.order d₀)⁻¹`
    and native `gameOn` advantage at least `(F.order d₀)⁻¹ - 2 / 2 ^ n`, refuting every tighter
    concrete IND-CPA bound (and constant-group security) via
    `Game.IndistinguishableWithin.not_of_lt`.
  - Under a constant KDF `fun _ => List.replicate k false` (`1 ≤ k`), `constKdfKEMDistinguisher k`
    breaks Hashed ElGamal KEM with advantage `1 - 2⁻ᵏ` and `constKdfHybridAdversary k` breaks its
    one-time-pad hybrid with exact IND-CPA advantage `1`, refuting every concrete bound below `1`
    even when `DDH` holds.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.prepareSteps`,
  `Cslib.Crypto.PrimeOrderGroupFamily.prepareControlProfile`: deterministic preparation step
  schedule and finite-control profile.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinKDFControl`: finite-control concrete predicate on
  `KDFDistinguisher`s.
* `Cslib.Crypto.PrimeOrderGroupFamily.hybridDEMChooseSteps`,
  `Cslib.Crypto.PrimeOrderGroupFamily.hybridToDEMControlProfile`: finite-control
  `StageControlProfile` overheads for `Encryption.hybridToDEMAdversary`.
* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalZeroExponentAdversary`: zero-exponent bit-ElGamal
  distinguisher witnessing `(F.order d₀)⁻¹` order-floor and constant-group refutations.
* `Cslib.Crypto.PrimeOrderGroupFamily.constKdfKEMDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.constKdfHybridAdversary`: constant-KDF KEM and OTP-hybrid
  distinguishers.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.kdf_of_controlWithin`: recover `SecureKDF` from negligible
  `WithinKDFControl` bounds.
* `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinControlProfile_elGamalMsgToDDHDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpaControlWithin_elGamalMsgCPAGameOn`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpaControlWithin_elGamalEncryptProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpaControlWithin_upTo_elGamalEncryptProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpaControlWithin_elGamalBitEncryptProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpaControlWithin_elGamalGroupEncryptProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpaOn_elGamalEncryptProb_of_controlWithin`: concrete
  finite-control IND-CPA transfers for multiplicative and bit ElGamal and asymptotic recovery.
* `Cslib.Crypto.PrimeOrderGroupFamily.kdfControlWithin_linearHashKDF`,
  `Cslib.Crypto.PrimeOrderGroupFamily.kemControlWithin_hashedElGamalEncapsProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpaControlWithin_hybrid_hashedElGamal`: concrete LHL KDF,
  Hashed ElGamal KEM, and Hashed ElGamal hybrid IND-CPA transfers.
* `Cslib.Crypto.PrimeOrderGroupFamily.not_indcpaControlWithin_elGamalBitEncryptProb_const`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_kemControlWithin_constKdf`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_indcpaControlWithin_hybrid_constKdf`: concrete
  `Game.IndistinguishableWithin.not_of_lt` refutations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.10.4 (Theorem 8.11, p. 334), Section 11.5.2 (Remark 11.1, Attack Game 11.3,
  Definition 11.5, Theorem 11.5, pp. 446–451), Exercise 11.5 (p. 459), Exercise 11.9 (pp. 460–461).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Encryption Game Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Deterministic preparation and finite-control KDF predicate -/

section PrepareAndKDF

/-- Step schedule of deterministic polynomial-time preparation `(c, d)` ahead of a subroutine with
step schedule `t`. -/
@[expose] def prepareSteps (c d : ℕ) (t : ℕ → ℕ) (m : ℕ) : ℕ :=
  2 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4

/-- Finite-control profile lifted across deterministic polynomial-time input preparation with
reduction overheads `(kGlue, sGlue, c, d)`. -/
@[expose] def prepareControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := prepareSteps c d B.profile

/-- Polynomial closure of `prepareSteps`. -/
theorem polynomiallyBounded_prepareSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (prepareSteps c d t) :=
  (((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c d)).add
    ((polynomiallyBounded_stepEnvelope ht).comp (polynomiallyBounded_gluePoly c d))).add
    (.const 4)

private theorem exists_withinControlProfile_prepare {α β γ : Type}
    {input : α ↪ List Bool} {target : β ↪ List Bool} {output : γ ↪ List Bool}
    {prep : α → β} (hprep : ComputableInPolyTime prep input target) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (program : β → ProbComp γ),
        WithinControlProfile target output n B program →
        WithinControlProfile input output n (prepareControlProfile kGlue sGlue c d B)
          (fun a => program (prep a)) := by
  obtain ⟨t₀, s₀, c, d, hc, hd, hwrap⟩ := exists_prepare_controlTime hprep
  refine ⟨t₀ + 2, s₀ + compOverheadStates, c, d, hc, hd, fun n B program hP => ?_⟩
  exact (hwrap hP).mono (by dsimp only [prepareControlProfile]; omega)
    (by dsimp only [prepareControlProfile]; omega) (fun _ => le_rfl)

/-- A key-derivation distinguisher over `F` runs within finite-control profile `B` on
`F.encKDFInput`. -/
abbrev WithinKDFControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (distinguisher : F.KDFDistinguisher) : Prop :=
  WithinControlProfile F.encKDFInput encBool n B fun x =>
    distinguisher x.secParam x.groupParameters x.leftPublic x.rightPublic x.key

/-- Recover asymptotic `PrimeOrderGroupFamily.SecureKDF` from finite-control concrete
`WithinKDFControl` bounds that are negligible for every polynomially bounded step profile. -/
theorem kdf_of_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame setup H) (F.kdfIdealGame setup msgLen)
      (WithinKDFControl F) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    F.SecureKDF setup H msgLen := by
  intro D hD
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg b hb) fun n => hKDF n b D (hw n)

/-- Explicit finite-control lift from `WithinKDFControl F` to `WithinDDHControl F` across
`F.kdfToDDHDistinguisher H`. -/
theorem exists_withinControlProfile_kdfToDDHDistinguisher {F : PrimeOrderGroupFamily}
    {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (distinguisher : F.KDFDistinguisher),
        WithinKDFControl F n B distinguisher →
        WithinDDHControl F n (prepareControlProfile kGlue sGlue c d B)
          (F.kdfToDDHDistinguisher H distinguisher) := by
  have hprep : ComputableInPolyTime
      (fun x : F.DDHInput =>
        ({ toCDHInput := x.toCDHInput,
           key := H (x.groupParameters, F.encode x.groupParameters x.candidateShared) } :
          F.KDFInput))
      F.encDDHInput F.encKDFInput :=
    F.encKDFInput_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (hH.comp (by fun_prop))
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ := exists_withinControlProfile_prepare hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B D hD => hmap n B _ hD⟩

/-- Explicit finite-control lift from `WithinDistinguisherControl` to `WithinKDFControl F`
across `F.kemToKDFDistinguisher`. -/
theorem exists_withinControlProfile_kemToKDFDistinguisher {F : PrimeOrderGroupFamily} :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (distinguisher : Distinguisher),
        WithinDistinguisherControl n B distinguisher →
        WithinKDFControl F n (prepareControlProfile kGlue sGlue c d B)
          (F.kemToKDFDistinguisher distinguisher) := by
  have hprep : ComputableInPolyTime
      (fun x : F.KDFInput =>
        (x.secParam,
          encProd encBits (encProd encBits encBits)
            (encProd F.encDesc encBits (x.groupParameters, F.encode x.groupParameters x.leftPublic),
              (x.key, F.encode x.groupParameters x.rightPublic))))
      F.encKDFInput (encProd encUnary encBits) := by
    realize_ppt
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ := exists_withinControlProfile_prepare hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B D hD => hmap n B _ hD⟩

end PrepareAndKDF

/-! ### Finite-control IND-CPA transfers for multiplicative and bit ElGamal -/

section MultiplicativeElGamal

private def elGamalPrepChoose (F : PrimeOrderGroupFamily) : F.DDHInput → ℕ × List Bool :=
  fun x => (x.secParam, encProd F.encDesc encBits
    (x.groupParameters, F.encode x.groupParameters x.leftPublic))

private def elGamalPrepGuess (F : PrimeOrderGroupFamily) {Msg : Type}
    (encodeMsg : F.Desc → Msg → List Bool) (bit : Bool) :
    (F.DDHInput × ChoiceOut Msg) × Unit → ℕ × List Bool × List Bool :=
  fun ⟨⟨x, choice⟩, _⟩ =>
    (x.secParam, choice.state,
      encProd encBits encBits
        (F.encode x.groupParameters x.rightPublic,
          F.add (x.groupParameters, F.encode x.groupParameters x.candidateShared,
            encodeMsg x.groupParameters (if bit then choice.msg₁ else choice.msg₀))))

private def elGamalPost (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) :
    ((F.DDHInput × ChoiceOut Msg) × Unit) × Bool → Bool :=
  fun ⟨⟨⟨x, choice⟩, _⟩, b⟩ =>
    valid x.secParam
      (encProd F.encDesc encBits (x.groupParameters, F.encode x.groupParameters x.leftPublic))
      choice.msg₀ choice.msg₁ && b

private theorem computableInPolyTime_elGamalPrepGuess {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) (bit : Bool) :
    ComputableInPolyTime (elGamalPrepGuess F encodeMsg bit)
      (encProd (encProd F.encDDHInput (encChoiceOut encMsg)) (encFinEnum Unit)) encGuessInput := by
  cases bit <;> realize_ppt [elGamalPrepGuess]

private theorem computableInPolyTime_elGamalPost {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool) :
    ComputableInPolyTime (elGamalPost F valid)
      (encProd (encProd (encProd F.encDDHInput (encChoiceOut encMsg)) (encFinEnum Unit)) encBool)
      encBool := by
  realize_ppt [elGamalPost]

/-- Explicit finite-control bound for `F.elGamalMsgToDDHDistinguisher valid encodeMsg`: fixed
reduction overheads `(kGlue, sGlue, c, d)` independent of `adversary`, `n`, and `bit` lift any
`WithinStageControl` adversary to `WithinDDHControl F`. -/
theorem exists_withinControlProfile_elGamalMsgToDDHDistinguisher {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : AdversaryOf Msg) (B : StageControlProfile) (bit : Bool),
        WithinStageControl encMsg n B adversary →
        WithinDDHControl F n (twoStageWrapperControlProfile kGlue sGlue c d B)
          (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary bit) := by
  have hwrap (bit : Bool) := exists_twoStageWrapper_controlTime
    (hpost := computableInPolyTime_elGamalPost hvalid)
    (prepChoose := elGamalPrepChoose F) (glue := fun _ => (pure () : ProbComp Unit))
    (prepGuess := elGamalPrepGuess F encodeMsg bit)
    (by realize_ppt [elGamalPrepChoose]) (by realize_ppt)
    (computableInPolyTime_elGamalPrepGuess hencMsg bit)
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, h₀⟩ := hwrap false
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h₁⟩ := hwrap true
  refine ⟨k₀ + k₁, s₀ + s₁, c₀ + c₁, d₀ + d₁, by omega, by omega,
    fun n adversary B bit hA => ?_⟩
  have hbit : ∃ k s c d, k ≤ k₀ + k₁ ∧ s ≤ s₀ + s₁ ∧ c ≤ c₀ + c₁ ∧ d ≤ d₀ + d₁ ∧
      WithinControlProfile F.encDDHInput encBool n
        (twoStageWrapperControlProfile k s c d B) fun x => do
          let choice ← adversary.choose (elGamalPrepChoose F x).1 (elGamalPrepChoose F x).2
          let g ← (pure () : ProbComp Unit)
          let b ← adversary.guess (elGamalPrepGuess F encodeMsg bit ((x, choice), g)).1
            (elGamalPrepGuess F encodeMsg bit ((x, choice), g)).2.1
            (elGamalPrepGuess F encodeMsg bit ((x, choice), g)).2.2
          return elGamalPost F valid (((x, choice), g), b) := by
    cases bit
    · exact ⟨k₀, s₀, c₀, d₀, by omega, by omega, by omega, by omega, h₀ n adversary B hA⟩
    · exact ⟨k₁, s₁, c₁, d₁, by omega, by omega, by omega, by omega, h₁ n adversary B hA⟩
  obtain ⟨k, s, c, d, hk, hs, hc, hd, hctrl⟩ := hbit
  have hmono : WithinControlProfile F.encDDHInput encBool n
      (twoStageWrapperControlProfile (k₀ + k₁) (s₀ + s₁) (c₀ + c₁) (d₀ + d₁) B)
      (fun x => do
        let choice ← adversary.choose (elGamalPrepChoose F x).1 (elGamalPrepChoose F x).2
        let g ← (pure () : ProbComp Unit)
        let b ← adversary.guess (elGamalPrepGuess F encodeMsg bit ((x, choice), g)).1
          (elGamalPrepGuess F encodeMsg bit ((x, choice), g)).2.1
          (elGamalPrepGuess F encodeMsg bit ((x, choice), g)).2.2
        return elGamalPost F valid (((x, choice), g), b)) :=
    hctrl.mono (by dsimp only [twoStageWrapperControlProfile]; omega)
      (by dsimp only [twoStageWrapperControlProfile]; omega) fun _ =>
      twoStageWrapperSteps_le hc hd (fun _ => le_rfl) (fun _ => le_rfl) _
  refine hmono.congr fun x => ?_
  simp only [elGamalMsgToDDHDistinguisher, elGamalPrepChoose, elGamalPrepGuess, elGamalPost,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : valid x.secParam
      (encProd F.encDesc encBits (x.groupParameters, F.encode x.groupParameters x.leftPublic))
      choice.msg₀ choice.msg₁
  · simp only [hv, Bool.true_and, ↓reduceIte, PMF.bind_pure]
  · simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.bind_const,
      ProbComp.eval_pure]

/-- Finite-control concrete IND-CPA transfer for the ideal-exponent game
`F.elGamalMsgCPAGameOn` under `WithinDDHControl F`. -/
theorem indcpaControlWithin_elGamalMsgCPAGameOn {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHControl F) ε)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : F.AdmitsGroupElementsOn setup encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.IndistinguishableWithin
      (fun adversary n => F.elGamalMsgCPAGameOn valid encodeMsg setup adversary false n)
      (fun adversary n => F.elGamalMsgCPAGameOn valid encodeMsg setup adversary true n)
      (WithinStageControl encMsg)
      fun n B => 2 * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htime⟩ :=
    exists_withinControlProfile_elGamalMsgToDDHDistinguisher hvalid hencMsg
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hA => ?_⟩
  refine (F.advantage_elGamalMsgCPAGameOn_le_ideal valid encodeMsg setup adversary n
    (hsound n)).trans ?_
  dsimp only
  rw [two_mul]
  exact add_le_add (hDDH n _ _ (htime n adversary B false hA))
    (hDDH n _ _ (htime n adversary B true hA))

/-- **Finite-control concrete `(k, s, t, ε)` IND-CPA transfer for native multiplicative ElGamal**
(`F.elGamalKeyGenProb desc`, `F.elGamalEncryptProb encodeMsg desc`; formal adaptation of
[BonehShoup2023], Exercise 11.5(a), p. 459). Adds exact fair-coin sampling error `4 / 2 ^ n` to
twice the concrete DDH advantage at `twoStageWrapperControlProfile kGlue sGlue c d B`. -/
theorem indcpaControlWithin_elGamalEncryptProb {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    {desc : ℕ → F.Desc} {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (desc n))
      (F.ddhRandomGame fun n => PMF.pure (desc n)) (WithinDDHControl F) ε)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : F.AdmitsGroupElementsOn (fun n => PMF.pure (desc n)) encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          (gameOn valid (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb encodeMsg desc)
            adversary false n))
      (fun adversary n =>
        ProbComp.eval
          (gameOn valid (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb encodeMsg desc)
            adversary true n))
      (WithinStageControl encMsg)
      fun n B => 2 * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) + 4 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hid⟩ :=
    indcpaControlWithin_elGamalMsgCPAGameOn hDDH hvalid hsound hencMsg
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hA => ?_⟩
  have hfour := Game.advantage_four_hop_le
    (F.advantage_gameOn_elGamalMsgCPAGameOn_le valid encodeMsg desc adversary false n)
    (F.advantage_gameOn_elGamalMsgCPAGameOn_le valid encodeMsg desc adversary true n)
  have hmid := hid n B adversary hA
  dsimp only at hmid ⊢
  calc
    Game.advantage _ _
      ≤ 2 / 2 ^ n +
          Game.advantage
            (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (desc m)) adversary false n)
            (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (desc m)) adversary true n) +
          2 / 2 ^ n := hfour
    _ ≤ 2 * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) + 4 / 2 ^ n := by
        have hring : (2 / 2 ^ n + 2 / 2 ^ n : ℝ≥0) = 4 / 2 ^ n := by ring
        calc
          _ = Game.advantage
                (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (desc m))
                  adversary false n)
                (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (desc m))
                  adversary true n) +
              (2 / 2 ^ n + 2 / 2 ^ n) := by ring
          _ ≤ 2 * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) + 4 / 2 ^ n := by
              rw [hring]
              exact add_le_add hmid le_rfl

/-- Scalar finite-control concrete IND-CPA transfer for native multiplicative ElGamal
(`WithinStageControlUpTo` and `StageControlBudgets`), under `WithinControlProfileUpTo` DDH
security up to length cap `maxLen n`. -/
theorem indcpaControlWithin_upTo_elGamalEncryptProb {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    {desc : ℕ → F.Desc} {maxLen : ℕ → ℕ} {ε : ℕ → StageControlBudget → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (desc n))
      (F.ddhRandomGame fun n => PMF.pure (desc n))
      (fun n b D => WithinControlProfileUpTo F.encDDHInput encBool maxLen n b fun x =>
        D x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) ε)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : F.AdmitsGroupElementsOn (fun n => PMF.pure (desc n)) encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          (gameOn valid (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb encodeMsg desc)
            adversary false n))
      (fun adversary n =>
        ProbComp.eval
          (gameOn valid (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb encodeMsg desc)
            adversary true n))
      (WithinStageControlUpTo encMsg
        (fun n => gluePoly c d (maxLen n))
        (fun n tChoose => stageGuessControlLen c d tChoose (maxLen n)))
      fun n B =>
        2 * ε n (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) + 4 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htime⟩ :=
    exists_withinControlProfile_elGamalMsgToDDHDistinguisher hvalid hencMsg
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hA => ?_⟩
  have hfour := Game.advantage_four_hop_le
    (F.advantage_gameOn_elGamalMsgCPAGameOn_le valid encodeMsg desc adversary false n)
    (F.advantage_gameOn_elGamalMsgCPAGameOn_le valid encodeMsg desc adversary true n)
  have hid := F.advantage_elGamalMsgCPAGameOn_le_ideal valid encodeMsg
    (fun m => PMF.pure (desc m)) adversary n (hsound n)
  have hddh (bit : Bool) := hDDH n _ _ (withinControlProfileUpTo_of_twoStageWrapperControl
    (fun B' hB' => htime n adversary B' bit hB') hA)
  have hring : (2 / 2 ^ n + 2 / 2 ^ n : ℝ≥0) = 4 / 2 ^ n := by ring
  dsimp only
  calc
    Game.advantage _ _
      ≤ 2 / 2 ^ n +
          Game.advantage
            (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (desc m)) adversary false n)
            (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (desc m)) adversary true n) +
          2 / 2 ^ n := hfour
    _ = Game.advantage
          (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (desc m)) adversary false n)
          (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (desc m)) adversary true n) +
        4 / 2 ^ n := by rw [← hring]; ring
    _ ≤ 2 * ε n (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) +
          4 / 2 ^ n := by
        rw [two_mul]
        exact add_le_add (hid.trans (add_le_add (hddh false) (hddh true))) le_rfl

/-- Finite-control concrete IND-CPA transfer for bit ElGamal (`F.encodeBit`). -/
theorem indcpaControlWithin_elGamalBitEncryptProb {F : PrimeOrderGroupFamily}
    {desc : ℕ → F.Desc} {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (desc n))
      (F.ddhRandomGame fun n => PMF.pure (desc n)) (WithinDDHControl F) ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          (game (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb F.encodeBit desc)
            adversary false n))
      (fun adversary n =>
        ProbComp.eval
          (game (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb F.encodeBit desc)
            adversary true n))
      (WithinStageControl encBool)
      fun n B => 2 * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) + 4 / 2 ^ n :=
  indcpaControlWithin_elGamalEncryptProb hDDH (ComputableInPolyTime.const true)
    F.admitsGroupElements_encodeBit.on F.computableInPolyTime_encodeBit

/-- Finite-control concrete IND-CPA transfer for group-element ElGamal over a
`DecodablePrimeOrderGroupFamily`, using `F.elGamalGroupValid desc`. -/
theorem indcpaControlWithin_elGamalGroupEncryptProb {F : DecodablePrimeOrderGroupFamily}
    {desc : ℕ → F.Desc} {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => PMF.pure (desc n))
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => PMF.pure (desc n))
      (WithinDDHControl F.toPrimeOrderGroupFamily) ε)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          (gameOn (F.elGamalGroupValid desc) (F.elGamalKeyGenProb desc)
            (F.elGamalEncryptProb (fun _ m => m) desc) adversary false n))
      (fun adversary n =>
        ProbComp.eval
          (gameOn (F.elGamalGroupValid desc) (F.elGamalKeyGenProb desc)
            (F.elGamalEncryptProb (fun _ m => m) desc) adversary true n))
      (WithinStageControl encBits)
      fun n B => 2 * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) + 4 / 2 ^ n :=
  indcpaControlWithin_elGamalEncryptProb hDDH (F.computableInPolyTime_elGamalGroupValid hdesc)
    (F.admitsGroupElementsOn_elGamalGroupValid desc) (by fun_prop)

/-- Recover uniform strict-PPT `Encryption.INDCPAOn` for multiplicative ElGamal directly from
finite-control concrete DDH security `hDDH` and negligibility along polynomially bounded
`ControlProfile`s. -/
theorem indcpaOn_elGamalEncryptProb_of_controlWithin {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    {desc : ℕ → F.Desc} {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (desc n))
      (F.ddhRandomGame fun n => PMF.pure (desc n)) (WithinDDHControl F) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : F.AdmitsGroupElementsOn (fun n => PMF.pure (desc n)) encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    INDCPAOn valid encMsg (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb encodeMsg desc) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hconc⟩ :=
    indcpaControlWithin_elGamalEncryptProb hDDH hvalid hsound hencMsg
  intro adversary hA
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hA.exists_withinStageControl
  have _ := hneg (twoStageWrapperControlProfile kGlue sGlue c d B)
    (polynomiallyBounded_twoStageWrapperSteps hB₁ hB₂)
  negligible using fun n => hconc n B adversary (hwB n)

end MultiplicativeElGamal

/-! ### Concrete KDF, Hashed ElGamal KEM, and Hybrid IND-CPA bounds -/

section HashedElGamal

/-- Unconditional concrete Leftover Hash Lemma bound for `F.withSeed.linearHashKDF`, holding
against arbitrary `(Resource, Within)` distinguishers ([BonehShoup2023], Section 8.10.4,
Theorem 8.11, p. 334). -/
theorem kdfControlWithin_linearHashKDF {F : PrimeOrderGroupFamily}
    {Resource : Type*} (Within : ℕ → Resource → F.withSeed.KDFDistinguisher → Prop)
    (setup : ℕ → PMF F.Desc) (keyLen bound : F.Desc → ℕ) (msgLen qMin : ℕ → ℕ)
    (hq0 : ∀ n, 0 < qMin n)
    (hkey : ∀ n, ∀ d ∈ (setup n).support, keyLen d = msgLen n)
    (hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq : ∀ n, ∀ d ∈ (setup n).support, qMin n ≤ F.order d) :
    Game.IndistinguishableWithin
      (F.withSeed.kdfRealGame (F.seededSetup setup (F.linearHashSeedLen msgLen bound))
        (F.linearHashKDF keyLen bound))
      (F.withSeed.kdfIdealGame (F.seededSetup setup (F.linearHashSeedLen msgLen bound)) msgLen)
      Within
      (fun n _ => NNReal.sqrt ((2 : ℝ≥0) ^ (msgLen n) / (qMin n : ℝ≥0)) / 2) :=
  fun n _ distinguisher _ =>
    F.advantage_kdfGame_linearHashKDF_le setup keyLen bound msgLen distinguisher n (qMin n)
      (hq0 n) (hkey n) (hbound n) (hq n)

/-- **Finite-control concrete KEM IND-CPA transfer for Hashed ElGamal**
(`elGamalKeyGenProb desc`, `hashedElGamalEncapsProb H desc`; [BonehShoup2023], Remark 11.1 and
Section 11.5.2, Theorem 11.5): bounds `WithinDistinguisherControl` KEM advantage by concrete DDH
and concrete KDF advantages plus fair-coin sampling error `4 / 2 ^ n`. -/
theorem kemControlWithin_hashedElGamalEncapsProb {F : PrimeOrderGroupFamily}
    {keyLen : ℕ → ℕ} {H : F.Desc × List Bool → List Bool} {desc : ℕ → F.Desc}
    {εDDH εKDF : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (desc n))
      (F.ddhRandomGame fun n => PMF.pure (desc n)) (WithinDDHControl F) εDDH)
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame (fun n => PMF.pure (desc n)) H)
      (F.kdfIdealGame (fun n => PMF.pure (desc n)) keyLen) (WithinKDFControl F) εKDF)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits) :
    ∃ kD sD cD dD kK sK cK dK : ℕ, 1 ≤ cD ∧ 1 ≤ dD ∧ 1 ≤ cK ∧ 1 ≤ dK ∧
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval
          (kemRealGame (F.elGamalKeyGenProb desc) (F.hashedElGamalEncapsProb H desc) D n))
        (fun D n => ProbComp.eval
          (kemIdealGame keyLen (F.elGamalKeyGenProb desc) (F.hashedElGamalEncapsProb H desc) D n))
        WithinDistinguisherControl
        fun n B =>
          εDDH n (prepareControlProfile kD sD cD dD B) +
            εKDF n (prepareControlProfile kK sK cK dK B) + 4 / 2 ^ n := by
  have hprepD : ComputableInPolyTime
      (fun x : F.DDHInput =>
        (x.secParam,
          encProd encBits (encProd encBits encBits)
            (encProd F.encDesc encBits (x.groupParameters, F.encode x.groupParameters x.leftPublic),
              (H (x.groupParameters, F.encode x.groupParameters x.candidateShared),
                F.encode x.groupParameters x.rightPublic))))
      F.encDDHInput (encProd encUnary encBits) := by
    have _ := hH
    realize_ppt
  obtain ⟨kD, sD, cD, dD, hcD, hdD, hKemToDdh⟩ := exists_withinControlProfile_prepare hprepD
  obtain ⟨kK, sK, cK, dK, hcK, hdK, hKemToKdf⟩ :=
    exists_withinControlProfile_kemToKDFDistinguisher (F := F)
  refine ⟨kD, sD, cD, dD, kK, sK, cK, dK, hcD, hdD, hcK, hdK, fun n B D hD => ?_⟩
  have hddhCtrl : WithinDDHControl F n (prepareControlProfile kD sD cD dD B)
      (F.kemToDDHDistinguisher H D) := hKemToDdh n B (fun x => D x.1 x.2) hD
  have hkdfCtrl := hKemToKdf n B D hD
  refine (F.advantage_kemGame_hashedElGamalEncapsProb_le keyLen H desc D n).trans ?_
  exact add_le_add (add_le_add (hDDH n _ _ hddhCtrl) (hKDF n _ _ hkdfCtrl)) le_rfl

/-- Step schedule achieved by the three-stage `hybridToDEMAdversary.choose` wrapper
(`keyGen`, `adversary.choose`, `encaps`, and output pairing) with glue constants `(c, d)`. -/
@[expose] def hybridDEMChooseSteps (c d : ℕ) (tChoose : ℕ → ℕ) : ℕ → ℕ :=
  seqTime
    (seqTime
      (seqTime (fun m => 2 * gluePoly c d m)
        (fun m => 3 * gluePoly c d m + stepEnvelope tChoose (gluePoly c d m) + 4))
      (fun m => 2 * gluePoly c d m))
    (gluePoly c d)

/-- Finite-control `StageControlProfile` lifted across `Encryption.hybridToDEMAdversary`. -/
@[expose] def hybridToDEMControlProfile (kC sC cC dC kG sG cG dG : ℕ)
    (B : StageControlProfile) : StageControlProfile where
  choose := ⟨B.choose.tapes + kC, B.choose.states + sC, hybridDEMChooseSteps cC dC B.choose.profile⟩
  guess := prepareControlProfile kG sG cG dG B.guess

/-- Polynomial closure of `hybridDEMChooseSteps`. -/
theorem polynomiallyBounded_hybridDEMChooseSteps {c d : ℕ} {tChoose : ℕ → ℕ}
    (ht : PolynomiallyBounded tChoose) :
    PolynomiallyBounded (hybridDEMChooseSteps c d tChoose) := by
  have hg := polynomiallyBounded_gluePoly c d
  have hs2 : PolynomiallyBounded
      (fun m => 3 * gluePoly c d m + stepEnvelope tChoose (gluePoly c d m) + 4) :=
    (((PolynomiallyBounded.const 3).mul hg).add
      ((polynomiallyBounded_stepEnvelope ht).comp hg)).add (.const 4)
  exact polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime
      (polynomiallyBounded_seqTime ((PolynomiallyBounded.const 2).mul hg) hs2)
      ((PolynomiallyBounded.const 2).mul hg))
    hg

/-- Finite-control wrapper transfer for `Encryption.hybridToKEMDistinguisher encryptSym`. -/
theorem exists_withinControlProfile_hybridToKEMDistinguisher
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg)) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : AdversaryOf Msg) (B : StageControlProfile) (bit : Bool),
        WithinStageControl encMsg n B adversary →
        WithinDistinguisherControl n (twoStageWrapperControlProfile kGlue sGlue c d B)
          (hybridToKEMDistinguisher encryptSym adversary bit) := by
  have hwrap (bit : Bool) := exists_twoStageWrapper_controlTime
    (encX := encProd encUnary encBits) (encΓ := encBits) (encOut := encBool) (encMsg := encMsg)
    (prepChoose := fun x => (x.1, undelimit x.2))
    (glue := fun ⟨x, choice⟩ =>
      encryptSym x.1 (undelimit (dropDelimited x.2)) (if bit then choice.msg₁ else choice.msg₀))
    (prepGuess := fun ⟨⟨x, choice⟩, ctDem⟩ =>
      (x.1, choice.state, encProd encBits encBits (dropDelimited (dropDelimited x.2), ctDem)))
    (post := fun ⟨_, b⟩ => b)
    (by realize_ppt)
    (by cases bit <;> realize_ppt)
    (by realize_ppt)
    (by realize_ppt)
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, h₀⟩ := hwrap false
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h₁⟩ := hwrap true
  refine ⟨k₀ + k₁, s₀ + s₁, c₀ + c₁, d₀ + d₁, by omega, by omega,
    fun n adversary B bit hA => ?_⟩
  have hbit : ∃ k s c d, k ≤ k₀ + k₁ ∧ s ≤ s₀ + s₁ ∧ c ≤ c₀ + c₁ ∧ d ≤ d₀ + d₁ ∧
      WithinControlProfile (encProd encUnary encBits) encBool n
        (twoStageWrapperControlProfile k s c d B)
        (fun x => hybridToKEMDistinguisher encryptSym adversary bit x.1 x.2) := by
    cases bit
    · refine ⟨k₀, s₀, c₀, d₀, by omega, by omega, by omega, by omega, ?_⟩
      exact (h₀ n adversary B hA).congr fun x => by
        simp [hybridToKEMDistinguisher, ProbComp.eval_bind]
    · refine ⟨k₁, s₁, c₁, d₁, by omega, by omega, by omega, by omega, ?_⟩
      exact (h₁ n adversary B hA).congr fun x => by
        simp [hybridToKEMDistinguisher, ProbComp.eval_bind]
  obtain ⟨k, s, c, d, hk, hs, hc, hd, hctrl⟩ := hbit
  exact hctrl.mono (by dsimp only [twoStageWrapperControlProfile]; omega)
    (by dsimp only [twoStageWrapperControlProfile]; omega) fun _ =>
    twoStageWrapperSteps_le hc hd (fun _ => le_rfl) (fun _ => le_rfl) _

private theorem gluePoly_le_of {c d c' d' m : ℕ} (hc : c ≤ c') (hd : d ≤ d') :
    gluePoly c d m ≤ gluePoly c' d' m :=
  gluePoly_mono hc hd le_rfl

private theorem demChooseStep2_mono (c d : ℕ) (tChoose : ℕ → ℕ) :
    Monotone (fun m => 3 * gluePoly c d m + stepEnvelope tChoose (gluePoly c d m) + 4) :=
  fun _ _ h => by
    have h₁ := gluePoly_mono_right c d h
    have h₂ := stepEnvelope_mono tChoose h₁
    dsimp only
    omega

/-- Finite-control wrapper transfer for `Encryption.hybridToDEMAdversary keyGen encaps`. -/
theorem exists_withinStageControl_hybridToDEMAdversary
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2)) :
    ∃ kC sC cC dC kG sG cG dG : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
      ∀ (n : ℕ) (adversary : AdversaryOf Msg) (B : StageControlProfile),
        WithinStageControl encMsg n B adversary →
        WithinStageControl encMsg n (hybridToDEMControlProfile kC sC cC dC kG sG cG dG B)
          (hybridToDEMAdversary keyGen encaps adversary) := by
  have hkg : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits) (fun x => keyGen x.1) :=
    hkeyGen.preprocess (by fun_prop)
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_keep_ppt_controlTime hkg
  have hp₂ : ComputableInPolyTime (fun z : (ℕ × List Bool) × (List Bool × List Bool) =>
      (z.1.1, z.2.1)) (encProd (encProd encUnary encBits) (encProd encBits encBits))
      (encProd encUnary encBits) := by realize_ppt
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_prepare_controlTime hp₂
  obtain ⟨t₂k, s₂k, c₂k, d₂k, hc₂k, hd₂k, h2k⟩ := exists_keep_controlTime
    (ComputableInPolyTime.of_eq (f := id)
      (encIn := encProd (encProd encUnary encBits) (encProd encBits encBits)) fun _ => rfl)
  have hencapsPrep := hencaps.preprocess
    (input := encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
      (encChoiceOut encMsg)) (prepare := fun z => (z.1.1.1, z.1.2.1)) (by fun_prop)
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_keep_ppt_controlTime hencapsPrep
  have hp₄ : ComputableInPolyTime (fun z : (((ℕ × List Bool) × (List Bool × List Bool)) ×
      ChoiceOut Msg) × (List Bool × List Bool) => (⟨z.1.2.toMessagePair, encProd encBits encBits
      (z.2.2, z.1.2.state)⟩ : ChoiceOut Msg)) (encProd (encProd (encProd (encProd encUnary encBits)
      (encProd encBits encBits)) (encChoiceOut encMsg)) (encProd encBits encBits))
      (encChoiceOut encMsg) := by realize_ppt
  obtain ⟨t₄, s₄, c₄, d₄, hc₄, hd₄, h4⟩ := exists_pure_controlTime hp₄
  have hpG : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool =>
      (x.1, dropDelimited x.2.1, encProd encBits encBits (undelimit x.2.1, x.2.2)))
      encGuessInput encGuessInput := by realize_ppt
  obtain ⟨kG, sG, cG, dG, hcG, hdG, hguess⟩ := exists_withinControlProfile_prepare hpG
  let cC := c₁ + c₂ + c₂k + c₃ + c₄
  let dC := d₁ + d₂ + d₂k + d₃ + d₄
  have hbnd : c₁ ≤ cC ∧ c₂ ≤ cC ∧ c₂k ≤ cC ∧ c₃ ≤ cC ∧ c₄ ≤ cC ∧
      d₁ ≤ dC ∧ d₂ ≤ dC ∧ d₂k ≤ dC ∧ d₃ ≤ dC ∧ d₄ ≤ dC := by dsimp only [cC, dC]; omega
  refine ⟨t₄ + (t₃ + (t₂k + t₂ + 2) + 2) + t₁ + 4, s₁ + s₂k + s₂ + compOverheadStates +
      compOverheadStates + s₃ + compOverheadStates + s₄ + compOverheadStates, cC, dC, kG, sG,
    cG, dG, by omega, by omega, hcG, hdG, fun n adversary B ⟨hchoose, hguessB⟩ => ?_⟩
  have hs1 := h1.mono le_rfl le_rfl fun _ =>
    Nat.mul_le_mul_left 2 (gluePoly_le_of hbnd.1 hbnd.2.2.2.2.2.1)
  have hs2 := (h2k (h2 hchoose)).mono le_rfl le_rfl (t₂ := fun z =>
    3 * gluePoly cC dC ((encProd (encProd encUnary encBits) (encProd encBits encBits)) z).length +
      stepEnvelope B.choose.profile (gluePoly cC dC ((encProd (encProd encUnary encBits)
        (encProd encBits encBits)) z).length) + 4) fun z => by
      set m := ((encProd (encProd encUnary encBits) (encProd encBits encBits)) z).length
      have ha := gluePoly_le_of (m := m) hbnd.2.1 hbnd.2.2.2.2.2.2.1
      have hb := gluePoly_le_of (m := m) hbnd.2.2.1 hbnd.2.2.2.2.2.2.2.1
      have hc := stepEnvelope_mono B.choose.profile ha
      omega
  have hs12 := hs1.bind_seqTime (t₁ := fun m => 2 * gluePoly cC dC m)
    (demChooseStep2_mono cC dC B.choose.profile) hs2
  have hs3 := h3.mono le_rfl le_rfl fun _ =>
    Nat.mul_le_mul_left 2 (gluePoly_le_of hbnd.2.2.2.1 hbnd.2.2.2.2.2.2.2.2.1)
  have hs123 := hs12.bind_seqTime (t₁ := seqTime (fun m => 2 * gluePoly cC dC m)
    (fun m => 3 * gluePoly cC dC m + stepEnvelope B.choose.profile (gluePoly cC dC m) + 4))
    (fun _ _ h => Nat.mul_le_mul_left 2 (gluePoly_mono_right cC dC h)) hs3
  have hs4 := h4.mono le_rfl le_rfl fun _ => gluePoly_le_of hbnd.2.2.2.2.1 hbnd.2.2.2.2.2.2.2.2.2
  have hcomb := (hs123.bind_seqTime (t₁ := seqTime (seqTime (fun m => 2 * gluePoly cC dC m)
    (fun m => 3 * gluePoly cC dC m + stepEnvelope B.choose.profile (gluePoly cC dC m) + 4))
    (fun m => 2 * gluePoly cC dC m)) (gluePoly_mono_right cC dC) hs4).mono
    (tapes₂ := B.choose.tapes + (t₄ + (t₃ + (t₂k + t₂ + 2) + 2) + t₁ + 4))
    (states₂ := B.choose.states + (s₁ + s₂k + s₂ + compOverheadStates + compOverheadStates + s₃ +
      compOverheadStates + s₄ + compOverheadStates)) (by omega) (by omega) (fun _ => le_rfl)
  refine ⟨hcomb.congr fun _ => by simp [hybridToDEMAdversary, ProbComp.eval_bind,
    ProbComp.eval_map], (hguess n B.guess (fun x => adversary.guess x.1 x.2.1 x.2.2)
    hguessB).congr fun _ => rfl⟩

/-- **Finite-control concrete IND-CPA transfer for Hybrid Hashed ElGamal**
(`hybridEncrypt (F.hashedElGamalEncapsProb H desc) encryptSym`; [BonehShoup2023], Remark 11.1,
Theorem 11.5, and Exercise 11.9): combines concrete DDH, concrete KDF, and concrete one-time DEM
bounds in `WithinStageControl` with explicit fair-coin sampling error `8 / 2 ^ n`. -/
theorem indcpaControlWithin_hybrid_hashedElGamal {F : PrimeOrderGroupFamily}
    {keyLen : ℕ → ℕ} {Msg : Type} {encMsg : Msg ↪ List Bool}
    {H : F.Desc × List Bool → List Bool} {desc : ℕ → F.Desc}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {εDDH εKDF : ℕ → ControlProfile → ℝ≥0} {εDEM : ℕ → StageControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (desc n))
      (F.ddhRandomGame fun n => PMF.pure (desc n)) (WithinDDHControl F) εDDH)
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame (fun n => PMF.pure (desc n)) H)
      (F.kdfIdealGame (fun n => PMF.pure (desc n)) keyLen) (WithinKDFControl F) εKDF)
    (hDEM : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (demKeyGame keyLen encryptSym A false n))
      (fun A n => ProbComp.eval (demKeyGame keyLen encryptSym A true n))
      (WithinStageControl encMsg) εDEM)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg)) :
    ∃ (kD sD cD dD kK sK cK dK kT sT cT dT kC sC cC dC kG sG cG dG : ℕ),
      1 ≤ cD ∧ 1 ≤ dD ∧ 1 ≤ cK ∧ 1 ≤ dK ∧ 1 ≤ cT ∧ 1 ≤ dT ∧ 1 ≤ cC ∧ 1 ≤ dC ∧
        1 ≤ cG ∧ 1 ≤ dG ∧
      Game.IndistinguishableWithin
        (fun adversary n =>
          ProbComp.eval
            (game (F.elGamalKeyGenProb desc)
              (hybridEncrypt (F.hashedElGamalEncapsProb H desc) encryptSym) adversary false n))
        (fun adversary n =>
          ProbComp.eval
            (game (F.elGamalKeyGenProb desc)
              (hybridEncrypt (F.hashedElGamalEncapsProb H desc) encryptSym) adversary true n))
        (WithinStageControl encMsg)
        fun n B =>
          2 * εDDH n
              (prepareControlProfile kD sD cD dD (twoStageWrapperControlProfile kT sT cT dT B)) +
            2 * εKDF n
              (prepareControlProfile kK sK cK dK (twoStageWrapperControlProfile kT sT cT dT B)) +
            εDEM n (hybridToDEMControlProfile kC sC cC dC kG sG cG dG B) +
            8 / 2 ^ n := by
  obtain ⟨kD, sD, cD, dD, kK, sK, cK, dK, hcD, hdD, hcK, hdK, hkem⟩ :=
    kemControlWithin_hashedElGamalEncapsProb hDDH hKDF hH
  obtain ⟨kT, sT, cT, dT, hcT, hdT, hkemWrap⟩ :=
    exists_withinControlProfile_hybridToKEMDistinguisher hencryptSym
  obtain ⟨kC, sC, cC, dC, kG, sG, cG, dG, hcC, hdC, hcG, hdG, hdemWrap⟩ :=
    exists_withinStageControl_hybridToDEMAdversary (Msg := Msg) (encMsg := encMsg)
      (F.isPPTOn_elGamalKeyGenProb hdesc) (F.isPPTOn_hashedElGamalEncapsProb hH hdesc)
  refine ⟨kD, sD, cD, dD, kK, sK, cK, dK, kT, sT, cT, dT, kC, sC, cC, dC, kG, sG, cG, dG,
    hcD, hdD, hcK, hdK, hcT, hdT, hcC, hdC, hcG, hdG, fun n B adversary hA => ?_⟩
  have hhyb := advantage_hybridGame_le keyLen (F.elGamalKeyGenProb desc)
    (F.hashedElGamalEncapsProb H desc) encryptSym adversary n
  have hkemF := hkem n _ _ (hkemWrap n adversary B false hA)
  have hkemT := hkem n _ _ (hkemWrap n adversary B true hA)
  have hdemB := hDEM n _ _ (hdemWrap n adversary B hA)
  dsimp only at hkemF hkemT hdemB ⊢
  calc
    Game.advantage _ _
      ≤ _ := hhyb
    _ ≤ (εDDH n (prepareControlProfile kD sD cD dD (twoStageWrapperControlProfile kT sT cT dT B)) +
          εKDF n (prepareControlProfile kK sK cK dK (twoStageWrapperControlProfile kT sT cT dT B)) +
          4 / 2 ^ n) +
        (εDDH n (prepareControlProfile kD sD cD dD (twoStageWrapperControlProfile kT sT cT dT B)) +
          εKDF n (prepareControlProfile kK sK cK dK (twoStageWrapperControlProfile kT sT cT dT B)) +
          4 / 2 ^ n) +
        εDEM n (hybridToDEMControlProfile kC sC cC dC kG sG cG dG B) :=
        add_le_add (add_le_add hkemF hkemT) hdemB
    _ = _ := by ring

end HashedElGamal

/-! ### Sharpness and concrete refutation witnesses -/

section Refutations

/-- Explicit bit-ElGamal distinguisher testing whether either the public key `u = α • g` or the
ephemeral element `v = β • g` is the identity `0`: when `u = 0` or `v = 0`, the mask
`(α * β) • g` vanishes and `ct.2 = encode m` directly reveals the challenge bit
`m ∈ {false, true}`. -/
def elGamalZeroExponentAdversary (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) :
    Encryption.Adversary where
  choose _ pk := pure ⟨⟨false, true⟩, pk⟩
  guess n state ct := pure <|
    (decide (dropDelimited state = F.encodeBit (desc n) false) ||
      decide (undelimit ct = F.encodeBit (desc n) false)) &&
    decide (dropDelimited ct = F.encodeBit (desc n) true)

/-- `elGamalZeroExponentAdversary F desc` is uniform strict PPT whenever `desc` is polynomial-time
computable. -/
theorem isPPT_elGamalZeroExponentAdversary (F : PrimeOrderGroupFamily) {desc : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    (elGamalZeroExponentAdversary F desc).IsPPT :=
  ⟨by realize_ppt [elGamalZeroExponentAdversary],
   by
     have _ := F.computableInPolyTime_encodeBit
     have _ := hdesc
     realize_ppt [elGamalZeroExponentAdversary]⟩

private theorem prob_elGamalMsgCPAGameOn_zeroExp_false (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (n : ℕ) :
    F.elGamalMsgCPAGameOn (fun _ _ _ _ => true) F.encodeBit (fun k => PMF.pure (desc k))
      (elGamalZeroExponentAdversary F desc) false n = PMF.pure false := by
  have hzero (c : ZMod (F.order (desc n))) :
      c • F.generator (desc n) = 0 ↔ c = 0 := by
    simpa [zero_smul] using (F.smul_generator_bijective (desc n)).injective.eq_iff (b := 0)
  have hdisj (α β : ZMod (F.order (desc n))) :
      ((decide (α • F.generator (desc n) = 0) || decide (β • F.generator (desc n) = 0)) &&
        decide ((α * β) • F.generator (desc n) = F.generator (desc n))) = false := by
    by_cases hα : α = 0
    · simp [hα, (F.generator_ne_zero (desc n)).symm]
    · by_cases hβ : β = 0
      · simp [hβ, (F.generator_ne_zero (desc n)).symm]
      · simp [hzero, hα, hβ]
  simp only [elGamalMsgCPAGameOn, elGamalZeroExponentAdversary, pmf_norm, ↓reduceIte,
    Bool.false_eq_true, dropDelimited_encProd_encBits, undelimit_encProd_encBits,
    F.encodeBit_eq_encode_bitElement, bitElement, add_zero, F.add_encode,
    (F.encode_injective (desc n)).eq_iff, hdisj, PMF.bind_const]

/-- In `elGamalMsgCPAGameOn` for bit ElGamal at any schedule `desc`, `elGamalZeroExponentAdversary`
achieves distinguishing advantage at least `(F.order (desc n) : ℝ≥0)⁻¹` (witnessing `Ω(1 / q)`
order-floor sharpness). -/
theorem inv_order_le_advantage_elGamalMsgCPAGameOn_zeroExp (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (n : ℕ) :
    (F.order (desc n) : ℝ≥0)⁻¹ ≤
      Game.advantage
        (F.elGamalMsgCPAGameOn (fun _ _ _ _ => true) F.encodeBit (fun k => PMF.pure (desc k))
          (elGamalZeroExponentAdversary F desc) false n)
        (F.elGamalMsgCPAGameOn (fun _ _ _ _ => true) F.encodeBit (fun k => PMF.pure (desc k))
          (elGamalZeroExponentAdversary F desc) true n) := by
  rw [prob_elGamalMsgCPAGameOn_zeroExp_false, Game.advantage_comm, Game.advantage_pure_false]
  simp only [Game.succProbability, elGamalMsgCPAGameOn, elGamalZeroExponentAdversary, pmf_norm,
    Bool.false_eq_true, ↓reduceIte, dropDelimited_encProd_encBits, undelimit_encProd_encBits,
    F.encodeBit_eq_encode_bitElement, bitElement, F.add_encode]
  have hle : (F.order (desc n) : ℝ≥0∞)⁻¹ ≤
      ((PMF.uniformOfFintype (ZMod (F.order (desc n)))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order (desc n)))).bind fun β =>
          PMF.pure ((decide (F.encode (desc n) (α • F.generator (desc n)) = F.encode (desc n) 0) ||
            decide (F.encode (desc n) (β • F.generator (desc n)) = F.encode (desc n) 0)) &&
            decide (F.encode (desc n) ((α * β) • F.generator (desc n) + F.generator (desc n)) =
              F.encode (desc n) (F.generator (desc n))))) true := by
    have hsingle : (F.order (desc n) : ℝ≥0∞)⁻¹ =
        (PMF.uniformOfFintype (ZMod (F.order (desc n)))) 0 *
          ((PMF.uniformOfFintype (ZMod (F.order (desc n)))).bind fun β =>
            PMF.pure ((decide (F.encode (desc n) ((0 : ZMod (F.order (desc n))) •
                F.generator (desc n)) = F.encode (desc n) 0) ||
              decide (F.encode (desc n) (β • F.generator (desc n)) = F.encode (desc n) 0)) &&
              decide (F.encode (desc n) ((0 * β) • F.generator (desc n) + F.generator (desc n)) =
                F.encode (desc n) (F.generator (desc n))))) true := by
      simp [PMF.bind_const, ZMod.card]
    rw [hsingle, PMF.bind_apply]
    refine (le_tsum (f := fun a : ZMod (F.order (desc n)) =>
      (PMF.uniformOfFintype (ZMod (F.order (desc n)))) a *
        ((PMF.uniformOfFintype (ZMod (F.order (desc n)))).bind fun β =>
          PMF.pure ((decide (F.encode (desc n) (a • F.generator (desc n)) = F.encode (desc n) 0) ||
            decide (F.encode (desc n) (β • F.generator (desc n)) = F.encode (desc n) 0)) &&
            decide (F.encode (desc n) ((a * β) • F.generator (desc n) + F.generator (desc n)) =
              F.encode (desc n) (F.generator (desc n))))) true) 0).trans_eq' ?_
    simp only [PMF.uniformOfFintype_apply, ZMod.card, zero_smul, decide_true, Bool.true_or,
      zero_mul, zero_add, Bool.and_self, PMF.bind_const, PMF.pure_apply, ↓reduceIte, mul_one,
      tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (F.prime_order (desc n)).ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]
  ennreal_to_nnreal at hle
  exact hle

private theorem prob_gameOn_elGamalBit_zeroExp_false (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (n : ℕ) :
    ProbComp.eval
      (game (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb F.encodeBit desc)
        (elGamalZeroExponentAdversary F desc) false n) = PMF.pure false := by
  have hzero (c : ZMod (F.order (desc n))) :
      c • F.generator (desc n) = 0 ↔ c = 0 := by
    simpa [zero_smul] using (F.smul_generator_bijective (desc n)).injective.eq_iff (b := 0)
  have hdisj (a b : ℕ) :
      ((decide ((a : ZMod (F.order (desc n))) • F.generator (desc n) = 0) ||
          decide ((b : ZMod (F.order (desc n))) • F.generator (desc n) = 0)) &&
        decide (((a : ZMod (F.order (desc n))) * (b : ZMod (F.order (desc n)))) •
          F.generator (desc n) = F.generator (desc n))) = false := by
    by_cases ha : (a : ZMod (F.order (desc n))) = 0
    · simp [ha, (F.generator_ne_zero (desc n)).symm]
    · by_cases hb : (b : ZMod (F.order (desc n))) = 0
      · simp [hb, (F.generator_ne_zero (desc n)).symm]
      · simp [hzero, ha, hb]
  simp only [game, gameOn, elGamalKeyGenProb, elGamalEncryptProb, elGamalZeroExponentAdversary,
    pmf_norm, ↓reduceIte, Bool.false_eq_true, encodeElGamalPublicKey_eq_encode,
    dropDelimited_encProd_encBits, undelimit_encProd_encBits, F.encodeBit_eq_encode_bitElement,
    bitElement, encodeElGamalEncrypt, F.smul_encode, F.add_encode, add_zero, smul_smul,
    (F.encode_injective (desc n)).eq_iff]
  simp_rw [mul_comm (_ : ZMod (F.order (desc n))) _, hdisj, PMF.bind_const]

/-- In native `game (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb F.encodeBit desc)`,
`elGamalZeroExponentAdversary` achieves advantage at least
`(F.order (desc n) : ℝ≥0)⁻¹ - 2 / 2 ^ n`. -/
theorem inv_order_sub_le_advantage_gameOn_elGamalBit_zeroExp (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (n : ℕ) :
    (F.order (desc n) : ℝ≥0)⁻¹ - 2 / 2 ^ n ≤
      Encryption.advantage
        (game (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb F.encodeBit desc)
          (elGamalZeroExponentAdversary F desc)) n := by
  have hid := F.inv_order_le_advantage_elGamalMsgCPAGameOn_zeroExp desc n
  have hhop := F.advantage_gameOn_elGamalMsgCPAGameOn_le (fun _ _ _ _ => true) F.encodeBit desc
    (elGamalZeroExponentAdversary F desc) true n
  rw [prob_elGamalMsgCPAGameOn_zeroExp_false, Game.advantage_comm, Game.advantage_pure_false] at hid
  rw [Encryption.advantage, prob_gameOn_elGamalBit_zeroExp_false, Game.advantage_comm,
    Game.advantage_pure_false]
  rw [← Game.advantage_pure_false] at hid ⊢
  have htri :
      Game.advantage
        (F.elGamalMsgCPAGameOn (fun _ _ _ _ => true) F.encodeBit (fun k => PMF.pure (desc k))
          (elGamalZeroExponentAdversary F desc) true n)
        (PMF.pure false) ≤
      Game.advantage
        (ProbComp.eval
          (gameOn (fun _ _ _ _ => true) (F.elGamalKeyGenProb desc)
            (F.elGamalEncryptProb F.encodeBit desc) (elGamalZeroExponentAdversary F desc) true n))
        (PMF.pure false) + 2 / 2 ^ n := by
    have htr := Game.advantage_triangle
      (F.elGamalMsgCPAGameOn (fun _ _ _ _ => true) F.encodeBit (fun k => PMF.pure (desc k))
        (elGamalZeroExponentAdversary F desc) true n)
      (ProbComp.eval
        (gameOn (fun _ _ _ _ => true) (F.elGamalKeyGenProb desc)
          (F.elGamalEncryptProb F.encodeBit desc) (elGamalZeroExponentAdversary F desc) true n))
      (PMF.pure false)
    rw [add_comm _ (2 / 2 ^ n)]
    exact htr.trans (add_le_add ((Game.advantage_comm _ _).trans_le hhop) le_rfl)
  exact tsub_le_iff_right.mpr (hid.trans htri)

/-- Concrete refutation for bit ElGamal (`Game.IndistinguishableWithin.not_of_lt`): no
finite-control IND-CPA bound strictly below `(F.order (desc n) : ℝ≥0)⁻¹ - 2 / 2 ^ n` can hold on
any budget `B` covering `elGamalZeroExponentAdversary F desc`
(including constant-group families). -/
theorem not_indcpaControlWithin_elGamalBitEncryptProb_const (F : PrimeOrderGroupFamily)
    {desc : ℕ → F.Desc} {ε : ℕ → StageControlProfile → ℝ≥0}
    (n : ℕ) (B : StageControlProfile)
    (hw : WithinStageControl encBool n B (elGamalZeroExponentAdversary F desc))
    (hlt : ε n B < (F.order (desc n) : ℝ≥0)⁻¹ - 2 / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
        (fun adversary k =>
          ProbComp.eval
            (game (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb F.encodeBit desc)
              adversary false k))
        (fun adversary k =>
          ProbComp.eval
            (game (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb F.encodeBit desc)
              adversary true k))
        (WithinStageControl encBool) ε :=
  Game.IndistinguishableWithin.not_of_lt n B (elGamalZeroExponentAdversary F desc) hw
    (hlt.trans_le (inv_order_sub_le_advantage_gameOn_elGamalBit_zeroExp F desc n))

/-- Constant-KDF KEM distinguisher checking whether the encapsulated key equals
`List.replicate k false`. -/
def constKdfKEMDistinguisher (k : ℕ) : Distinguisher :=
  fun _ input => pure (decide (undelimit (dropDelimited input) = List.replicate k false))

/-- `constKdfKEMDistinguisher k` is uniform strict PPT. -/
theorem isPPT_constKdfKEMDistinguisher (k : ℕ) :
    IsPPT encBool (constKdfKEMDistinguisher k) := by
  realize_ppt [constKdfKEMDistinguisher]

/-- Under the constant KDF `fun _ => List.replicate k false`, `constKdfKEMDistinguisher k` breaks
Hashed ElGamal KEM with exact advantage `1 - (1 : ℝ≥0) / 2 ^ k`, witnessing that `SecureKDF` is
essential even when `DDH` holds and the KDF outputs `k` bits. -/
theorem advantage_kemGame_constKdf (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (k n : ℕ) :
    Game.advantage
      (ProbComp.eval
        (kemRealGame (F.elGamalKeyGenProb desc)
          (F.hashedElGamalEncapsProb (fun _ => List.replicate k false) desc)
          (constKdfKEMDistinguisher k) n))
      (ProbComp.eval
        (kemIdealGame (fun _ => k) (F.elGamalKeyGenProb desc)
          (F.hashedElGamalEncapsProb (fun _ => List.replicate k false) desc)
          (constKdfKEMDistinguisher k) n)) =
      1 - (1 : ℝ≥0) / 2 ^ k := by
  have hreal :
      ProbComp.eval
        (kemRealGame (F.elGamalKeyGenProb desc)
          (F.hashedElGamalEncapsProb (fun _ => List.replicate k false) desc)
          (constKdfKEMDistinguisher k) n) = PMF.pure true := by
    simp [kemRealGame, kemRealGameWith, hashedElGamalEncapsProb, constKdfKEMDistinguisher,
      pmf_norm, PMF.map]
  have hideal :
      ProbComp.eval
        (kemIdealGame (fun _ => k) (F.elGamalKeyGenProb desc)
          (F.hashedElGamalEncapsProb (fun _ => List.replicate k false) desc)
          (constKdfKEMDistinguisher k) n) =
        (Cslib.BitString.uniformList k).map fun pad =>
          decide (pad = List.replicate k false) := by
    simp [kemIdealGame, kemIdealGameWith, kemRealGameWith, constKdfKEMDistinguisher,
      Cslib.BitString.eval_sampleList, pmf_norm, PMF.map]
  rw [hreal, hideal, Game.advantage, show Game.succProbability (PMF.pure true) = 1 by
      simp [Game.succProbability],
    Game.succProbability, Probability.PMF.map_decide_eq_apply_true]
  have hunif :
      ((Cslib.BitString.uniformList k) (List.replicate k false)).toNNReal =
        (1 : ℝ≥0) / 2 ^ k := by
    have hmap := Cslib.BitString.uniformList_map_apply id k (List.replicate k false)
    simp only [PMF.map_id, id_eq] at hmap
    have hcard :
        (Finset.univ.filter fun r : Fin k → Bool =>
          List.ofFn r = List.replicate k false).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨fun _ => false, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun r hr => ?_⟩⟩
      · simp
      · exact List.ofFn_injective ((Finset.mem_filter.mp hr).2.trans (by simp))
    have hunifE : (Cslib.BitString.uniformList k) (List.replicate k false) =
        ((2 : ℝ≥0∞) ^ k)⁻¹ := by
      rw [hmap, hcard, Nat.cast_one, one_div]
    rw [hunifE]
    ennreal_to_nnreal [one_div]
  rw [hunif]
  have hle : (1 : ℝ≥0) / 2 ^ k ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  rw [← NNReal.coe_inj, coe_nnDist, NNReal.dist_eq, NNReal.coe_sub hle,
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]

/-- Refute any concrete KEM bound strictly below `1 - 2⁻ᵏ` under constant KDF. -/
theorem not_kemControlWithin_constKdf (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    {k n : ℕ} {ε : ℕ → ControlProfile → ℝ≥0} (B : ControlProfile)
    (hw : WithinDistinguisherControl n B (constKdfKEMDistinguisher k))
    (hlt : ε n B < 1 - (1 : ℝ≥0) / 2 ^ k) :
    ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval
          (kemRealGame (F.elGamalKeyGenProb desc)
            (F.hashedElGamalEncapsProb (fun _ => List.replicate k false) desc) D m))
        (fun D m => ProbComp.eval
          (kemIdealGame (fun _ => k) (F.elGamalKeyGenProb desc)
            (F.hashedElGamalEncapsProb (fun _ => List.replicate k false) desc) D m))
        WithinDistinguisherControl ε :=
  Game.IndistinguishableWithin.not_of_lt n B (constKdfKEMDistinguisher k) hw
    (hlt.trans_eq (advantage_kemGame_constKdf F desc k n).symm)

/-- Constant-KDF hybrid adversary choosing distinct `(k + 1)`-bit plaintexts and checking whether
the DEM ciphertext equals `msg₁`. -/
def constKdfHybridAdversary (k : ℕ) : WordAdversary where
  choose _ _ := pure ⟨⟨List.replicate (k + 1) false, true :: List.replicate k false⟩, []⟩
  guess _ _ ct := pure (decide (dropDelimited ct = true :: List.replicate k false))

/-- `constKdfHybridAdversary k` is uniform strict PPT. -/
theorem isPPT_constKdfHybridAdversary (k : ℕ) :
    (constKdfHybridAdversary k).IsPPT :=
  ⟨by realize_ppt [constKdfHybridAdversary], by realize_ppt [constKdfHybridAdversary]⟩

/-- Under constant KDF `fun _ => List.replicate (k + 1) false`, coupling Hashed ElGamal KEM with
`otpKeyWordEncrypt (fun _ => k + 1)` gives `constKdfHybridAdversary k` exact IND-CPA advantage
`1`. -/
theorem advantage_hybrid_constKdf_eq_one (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (k n : ℕ) :
    Encryption.advantage
      (game (F.elGamalKeyGenProb desc)
        (hybridEncrypt (F.hashedElGamalEncapsProb (fun _ => List.replicate (k + 1) false) desc)
          (otpKeyWordEncrypt (fun _ => k + 1)))
        (constKdfHybridAdversary k)) n = 1 := by
  have hzeroXor (m : List Bool) (hm : m.length = k + 1) :
      Cslib.BitString.listXor (k + 1) [List.replicate (k + 1) false, m] = m := by
    have hz : Cslib.BitString.ofList (k + 1) (List.replicate (k + 1) false) = 0 := by
      ext i
      simp [Cslib.BitString.ofList, Bool.zero_eq_false, i.isLt]
    rw [Cslib.BitString.listXor_pair, hz, zero_add, Cslib.BitString.ofFn_ofList hm]
  have hfalse :
      ProbComp.eval
        (game (F.elGamalKeyGenProb desc)
          (hybridEncrypt (F.hashedElGamalEncapsProb (fun _ => List.replicate (k + 1) false) desc)
            (otpKeyWordEncrypt (fun _ => k + 1)))
          (constKdfHybridAdversary k) false n) = PMF.pure false := by
    have h0 := hzeroXor (List.replicate (k + 1) false) List.length_replicate
    simp only [game, gameOn, hybridEncrypt, hashedElGamalEncapsProb, otpKeyWordEncrypt,
      constKdfHybridAdversary, pmf_norm, ↓reduceIte, Bool.false_eq_true,
      dropDelimited_encProd_encBits, h0, PMF.bind_const]
    simp [List.replicate_succ]
  have htrue :
      ProbComp.eval
        (game (F.elGamalKeyGenProb desc)
          (hybridEncrypt (F.hashedElGamalEncapsProb (fun _ => List.replicate (k + 1) false) desc)
            (otpKeyWordEncrypt (fun _ => k + 1)))
          (constKdfHybridAdversary k) true n) = PMF.pure true := by
    have h1 := hzeroXor (true :: List.replicate k false) (by simp)
    simp [game, gameOn, hybridEncrypt, hashedElGamalEncapsProb, otpKeyWordEncrypt,
      constKdfHybridAdversary, pmf_norm, h1, PMF.map]
  simp [Encryption.advantage, Game.succProbability, hfalse, htrue]

/-- Refute every concrete hybrid IND-CPA bound strictly below `1` under a constant KDF. -/
theorem not_indcpaControlWithin_hybrid_constKdf (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    {k n : ℕ} {ε : ℕ → StageControlProfile → ℝ≥0} (B : StageControlProfile)
    (hw : WithinStageControl encBits n B (constKdfHybridAdversary k))
    (hlt : ε n B < 1) :
    ¬ Game.IndistinguishableWithin
        (fun adversary m =>
          ProbComp.eval
            (game (F.elGamalKeyGenProb desc)
              (hybridEncrypt
                (F.hashedElGamalEncapsProb (fun _ => List.replicate (k + 1) false) desc)
                (otpKeyWordEncrypt (fun _ => k + 1)))
              adversary false m))
        (fun adversary m =>
          ProbComp.eval
            (game (F.elGamalKeyGenProb desc)
              (hybridEncrypt
                (F.hashedElGamalEncapsProb (fun _ => List.replicate (k + 1) false) desc)
                (otpKeyWordEncrypt (fun _ => k + 1)))
              adversary true m))
        (WithinStageControl encBits) ε :=
  Game.IndistinguishableWithin.not_of_lt n B (constKdfHybridAdversary k) hw
    (hlt.trans_eq (advantage_hybrid_constKdf_eq_one F desc k n).symm)

end Refutations

end Cslib.Crypto.PrimeOrderGroupFamily
