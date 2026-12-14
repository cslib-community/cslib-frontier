/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.BBGHIBE.Security
public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc.Concrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security bounds and refutations for word-level BBG '05 HIBE

This module develops concrete security bounds, finite-control `ControlProfile` lifts,
concrete-to-asymptotic recovery, and concrete `0`-query refutations for the word-level
Boneh–Boyen–Goh (`BBG '05`) hierarchical identity-based encryption scheme
(`CslibFrontier.Crypto.Computational.BBGHIBE.Security`, after [BonehBoyenGoh2005]):

1. **Concrete query/time bounds:** `bbgConcreteSlack`, `bbgChooseInputLen`,
   `bbgGuessInputLen`, `advantage_bbgWordHIBE_le_of_queryBounds`,
   `advantage_bbgWordHIBE_le_of_computesOracleInTimeAndQueriesOn`, and
   `advantage_bbgWordHIBE_le_of_computesOracleInTimeOn` give pointwise selective-to-BDHE
   advantage bounds tracking explicit query counts, hierarchy depth `depth n`, and native
   halting-time schedules (`ComputesOracleInTimeAndQueriesOn` and `ComputesOracleInTimeOn`).
2. **Finite-control `ControlProfile` reduction & concrete-to-asymptotic recovery:**
   `exists_withinBDHEControl_bbgWordSelectiveToBDHE` extracts a fixed finite-control
   `ControlProfile` certifying `BGWBroadcastEnc.WithinBDHEControl` for `bbgWordSelectiveToBDHE`,
   and `bbgWordHIBE_selective_of_controlWithin` recovers asymptotic `BBGWordSelectiveSecure`
   from concrete `WithinBDHEControl`-indistinguishability against `bdheRealGame`/`bdheRandomGame`.
3. **Concrete and asymptotic `0`-query refutations:**
   * `bbgZeroQueryDLogAdversary` breaks `bbgWordSelectiveExperiment` with exact advantage `1`
     whenever `G₁` generator exponents are decodable on supported group descriptors.
   * `bbgConstOrderAdversary` specializes that `0`-query attack to any fixed setup descriptor
     `d` (`ProbComp.eval (gen n) = PMF.pure d`) via bounded brute-force exponent recovery,
     refuting concrete and asymptotic security for every fixed prime-order parameter choice.
   * `bbgUnsoundElemAdversary` exhibits a `0`-query break with exact advantage `1` when
     `isElemT` violates `G_T`-membership soundness in a word-level distinguishable way.

## Main definitions

* `Cslib.Crypto.BBGHIBE.bbgConcreteSlack`: exact `2 * (6 + 2 * depth + 2 * (q₁ + q₂)) / 2 ^ n`
  concrete sampling slack.
* `Cslib.Crypto.BBGHIBE.bbgChooseInputLen`, `Cslib.Crypto.BBGHIBE.bbgGuessInputLen`: explicit
  stage-1 and stage-2 encoded input-length caps.
* `Cslib.Crypto.BBGHIBE.bbgZeroQueryDLogAdversary`,
  `Cslib.Crypto.BBGHIBE.bbgConstOrderAdversary`,
  `Cslib.Crypto.BBGHIBE.bbgUnsoundElemAdversary`: concrete `0`-query selective adversaries.

## Main results

* `Cslib.Crypto.BBGHIBE.advantage_bbgWordHIBE_le_of_queryBounds`,
  `Cslib.Crypto.BBGHIBE.advantage_bbgWordHIBE_le_of_computesOracleInTimeAndQueriesOn`,
  `Cslib.Crypto.BBGHIBE.advantage_bbgWordHIBE_le_of_computesOracleInTimeOn`: pointwise
  selective-to-BDHE advantage inequalities.
* `Cslib.Crypto.BBGHIBE.exists_withinBDHEControl_bbgWordSelectiveToBDHE`,
  `Cslib.Crypto.BBGHIBE.bbgWordHIBE_selective_of_controlWithin`: finite-control `ControlProfile`
  certificate and concrete-to-asymptotic recovery.
* `Cslib.Crypto.BBGHIBE.advantage_bbgZeroQueryDLogAdversary_eq_one`,
  `Cslib.Crypto.BBGHIBE.not_bbgWordSelective_indistinguishableWithin_of_zeroQueryDLog`,
  `Cslib.Crypto.BBGHIBE.not_bbgWordSelective_of_zeroQueryDLog`,
  `Cslib.Crypto.BBGHIBE.not_bbgWordSelective_indistinguishableWithin_const`,
  `Cslib.Crypto.BBGHIBE.not_bbgWordSelective_const`,
  `Cslib.Crypto.BBGHIBE.advantage_bbgUnsoundElemAdversary_eq_one`,
  `Cslib.Crypto.BBGHIBE.not_bbgWordSelective_indistinguishableWithin_of_unsoundElem`,
  `Cslib.Crypto.BBGHIBE.not_bbgWordSelective_of_unsoundElem`.

## References

* [D. Boneh, X. Boyen, E.-J. Goh, "Hierarchical Identity Based Encryption with Constant Size
  Ciphertext", EUROCRYPT 2005][BonehBoyenGoh2005], Sections 3–4.
-/

public section

namespace Cslib.Crypto.BBGHIBE

open Cslib.Probability Cslib.Probability.ControlTime
open Turing.MultiTapeTM
open Filter
open scoped ENNReal NNReal Encryption BGWBroadcastEnc

/-! ### 1. Concrete sampling slack and encoded input-length helpers -/

/-- Exact concrete additive sampling slack in the `BBG '05` selective-to-BDHE bound at depth
`ℓ`, stage query caps `(q₁, q₂)`, and sampling precision parameter `n`:
`(12 + 4 * ℓ + 4 * (q₁ + q₂)) / 2 ^ n`. -/
@[expose] noncomputable def bbgConcreteSlack (ℓ q₁ q₂ n : ℕ) : ℝ≥0 :=
  ((12 + 4 * ℓ + 4 * (q₁ + q₂) : ℕ) : ℝ≥0) / 2 ^ n

private theorem two_mul_bbgHalfSlack_eq (ℓ q₁ q₂ n : ℕ) :
    ((6 + 2 * ℓ + 2 * (q₁ + q₂) : ℕ) : ℝ≥0) / 2 ^ n +
        ((6 + 2 * ℓ + 2 * (q₁ + q₂) : ℕ) : ℝ≥0) / 2 ^ n =
      bbgConcreteSlack ℓ q₁ q₂ n := by
  unfold bbgConcreteSlack
  rw [← add_div]
  congr 1
  norm_cast
  omega

/-- Encoded input-length cap for stage `choose` of a selective `BBG '05` adversary when
descriptors have length `≤ LD`, group-element words have length `≤ EL`, hierarchy depth is `ℓ`,
target output state has length `≤ stLen`, and security parameter is `n`. -/
@[expose] def bbgChooseInputLen (ℓ LD EL stLen n : ℕ) : ℕ :=
  2 * n + 1 + (2 * stLen + 1 + (2 * LD + 1 + (2 * EL + 1 + (2 * EL + 1 + (2 * EL + 1 +
    (2 * (ℓ * (2 * EL + 1)) + 1 + (2 * EL + 1 + ℓ * (2 * EL + 1))))))))

/-- Encoded input-length cap for stage `guess` of a selective `BBG '05` adversary when
group-element words have length `≤ EL`, stage-1 state has length `≤ st₁Len`, and security
parameter is `n`. -/
@[expose] def bbgGuessInputLen (EL st₁Len n : ℕ) : ℕ :=
  2 * n + 1 + (2 * st₁Len + 1 + (2 * EL + 1 + (2 * EL + 1 + EL)))

private theorem length_bbgChooseInput_le (P : PairingGroupFamily) {d : P.G₀.Desc}
    {ℓ LD EL stLen : ℕ} (n : ℕ) {st₀ : List Bool}
    (hdesc : (P.G₀.encDesc d).length ≤ LD)
    (hE₀ : ∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ EL)
    (hE₁ : ∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ EL)
    (hst : st₀.length ≤ stLen) (mpk : BBGMPK P d ℓ) :
    (encProd encUnary (encProd encBits encBits)
      (n, st₀, encBBGWordMPK P (bbgWordMPKOfTyped P mpk))).length ≤
      bbgChooseInputLen ℓ LD EL stLen n := by
  have hmpk := bbgWordMPKOfTyped_length_le P hdesc hE₀ hE₁ mpk
  dsimp only [bbgChooseInputLen]
  enc_len

private theorem length_bbgGuessInput_le (P : PairingGroupFamily) {d : P.G₀.Desc}
    {EL st₁Len : ℕ} (n : ℕ) {st₁ : List Bool}
    (hE₁ : ∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ EL)
    (hET : ∀ x : P.GT.Carrier d, (P.GT.encode d x).length ≤ EL)
    (hst : st₁.length ≤ st₁Len) (c₀ c₁ : P.G₁.Carrier d) (c₂ : P.GT.Carrier d) :
    (Encryption.encGuessInput
      (n, st₁, encBBGWordCT ⟨P.G₁.encode d c₀, P.G₁.encode d c₁, P.GT.encode d c₂⟩)).length ≤
      bbgGuessInputLen EL st₁Len n := by
  have hct := bbgWordCT_length_le P hE₁ hET c₀ c₁ c₂
  dsimp only [bbgGuessInputLen, Encryption.encGuessInput]
  enc_len

/-! ### 2. Pointwise selective-to-BDHE advantage bounds -/

/-- **Pointwise selective-to-BDHE inequality for explicit query caps `(Q₁, Q₂)`**: at any fixed
security parameter `n` with `1 ≤ depth n`, bounds the selective advantage of `A` against
`bbgWordSelectiveExperiment` by the sum of the two `BGWBroadcastEnc` BDHE advantages of
`bbgWordSelectiveToBDHE` plus `bbgConcreteSlack (depth n) Q₁ Q₂ n`. -/
theorem advantage_bbgWordHIBE_le_of_queryBounds (P : PairingGroupFamily)
    {depth : ℕ → ℕ} (hdepth_pos : ∀ n, 1 ≤ depth n)
    {gen : ℕ → ProbComp P.G₀.Desc} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (n Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∀ t ∈ (ProbComp.eval (A.target n)).support,
      ∀ msk : BBGMSK P d (depth n),
        (A.choose n t.2
          (encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk)))).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∀ t ∈ (ProbComp.eval (A.target n)).support,
      ∀ (msk : BBGMSK P d (depth n))
        (O : Unit × List Bool → StateT Unit PMF (List Bool))
        (out₁ : Encryption.ChoiceOut (List Bool)),
        (out₁, ()) ∈ (ProbOracleComp.runWith O (A.choose n t.2
          (encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk)))) ()).support →
        isElemT (d, out₁.msg₀) = true → isElemT (d, out₁.msg₁) = true →
        ∀ (c₀ c₁ : P.G₁.Carrier d) (c₂ : P.GT.Carrier d),
          (A.guess n out₁.state
            (encBBGWordCT ⟨P.G₁.encode d c₀, P.G₁.encode d c₁, P.GT.encode d c₂⟩)).IsQueryBounded
            Q₂) :
    Game.advantage
      (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A false n))
      (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A true n)) ≤
      Game.advantage
          (BGWBroadcastEnc.bdheRealGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A false) n)
          (BGWBroadcastEnc.bdheRandomGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A false) n) +
        Game.advantage
          (BGWBroadcastEnc.bdheRealGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A true) n)
          (BGWBroadcastEnc.bdheRandomGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A true) n) +
        bbgConcreteSlack (depth n) Q₁ Q₂ n := by
  set setup : ℕ → PMF P.G₀.Desc := fun n => ProbComp.eval (gen n)
  set R : Bool → Game := fun bit =>
    BGWBroadcastEnc.bdheRealGame P depth setup (bbgWordSelectiveToBDHE P isElemT A bit) n
  set W : Bool → Game := fun bit =>
    BGWBroadcastEnc.bdheRandomGame P depth setup (bbgWordSelectiveToBDHE P isElemT A bit) n
  have hW : W false = W true :=
    bdheRandomGame_bbgWordSelectiveToBDHE_false_eq_true P isElemT hTsound A setup n
  have hfalse := advantage_bbgWord_bdheReal_le P hdepth_pos hTsound A n false Q₁ Q₂ hQ₁ hQ₂
  have htrue := advantage_bbgWord_bdheReal_le P hdepth_pos hTsound A n true Q₁ Q₂ hQ₁ hQ₂
  rw [← two_mul_bbgHalfSlack_eq (depth n) Q₁ Q₂ n]
  game_trans [R false, W false, W true, R true] using
    [hfalse, le_rfl, hW, le_rfl, htrue]

/-- **Pointwise selective-to-BDHE advantage inequality from explicit query and time bounds**:
given halting time `t₀` for `A.target`, a `ComputesOracleInTimeAndQueriesOn` contract
`(t₁, q₁)` for `A.choose`, a query cap `q₂` for `A.guess` on inputs of length at most
`bbgGuessInputLen EL (t₁ chooseLen) n`, and descriptor/element length bounds `(LD, EL)` on the
support of `gen n`, bounds the selective advantage by the two `BDHE` advantages plus
`bbgConcreteSlack (depth n) (q₁ chooseLen) (q₂ guessLen) n`. -/
theorem advantage_bbgWordHIBE_le_of_computesOracleInTimeAndQueriesOn (P : PairingGroupFamily)
    {depth : ℕ → ℕ} (hdepth_pos : ∀ n, 1 ≤ depth n)
    {gen : ℕ → ProbComp P.G₀.Desc} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (n LD EL : ℕ)
    (t₀ q₂ : ℕ → ℕ) (t₁ q₁ : ℕ → ℕ)
    (ht₁ : Monotone t₁) (hq₁ : Monotone q₁) (hq₂ : Monotone q₂)
    (hDesc : ∀ d ∈ (ProbComp.eval (gen n)).support, (P.G₀.encDesc d).length ≤ LD)
    (hE₀ : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ x : P.G₀.Carrier d,
      (P.G₀.encode d x).length ≤ EL)
    (hE₁ : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ x : P.G₁.Carrier d,
      (P.G₁.encode d x).length ≤ EL)
    (hET : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ x : P.GT.Carrier d,
      (P.GT.encode d x).length ≤ EL)
    (hTarget : ComputesInTimeOn encUnary (encProd encBits encBits) t₀ A.target)
    (hChoose : ComputesOracleInTimeAndQueriesOn (encProd encUnary (encProd encBits encBits))
      (Encryption.encChoiceOut encBits)
      (fun x => t₁ (encProd encUnary (encProd encBits encBits) x).length)
      (fun x => q₁ (encProd encUnary (encProd encBits encBits) x).length)
      (fun x => A.choose x.1 x.2.1 x.2.2))
    (hQ₂ : ∀ st ct,
      (Encryption.encGuessInput (n, st, ct)).length ≤
        bbgGuessInputLen EL (t₁ (bbgChooseInputLen (depth n) LD EL (t₀ n) n)) n →
      (A.guess n st ct).IsQueryBounded
        (q₂ (Encryption.encGuessInput (n, st, ct)).length)) :
    let chooseLen := bbgChooseInputLen (depth n) LD EL (t₀ n) n
    let guessLen := bbgGuessInputLen EL (t₁ chooseLen) n
    Game.advantage
      (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A false n))
      (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A true n)) ≤
      Game.advantage
          (BGWBroadcastEnc.bdheRealGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A false) n)
          (BGWBroadcastEnc.bdheRandomGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A false) n) +
        Game.advantage
          (BGWBroadcastEnc.bdheRealGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A true) n)
          (BGWBroadcastEnc.bdheRandomGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A true) n) +
        bbgConcreteSlack (depth n) (q₁ chooseLen) (q₂ guessLen) n := by
  intro chooseLen guessLen
  have hIn {d} (hd : d ∈ (ProbComp.eval (gen n)).support) {t}
      (ht : t ∈ (ProbComp.eval (A.target n)).support) (msk : BBGMSK P d (depth n)) :
      (encProd encUnary (encProd encBits encBits)
        (n, t.2, encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk)))).length ≤
        chooseLen := by
    have hst : t.2.length ≤ t₀ n :=
      (length_le_encProd_right encBits encBits t).trans (hTarget.length_le n ht)
    exact length_bbgChooseInput_le P n (hDesc d hd) (hE₀ d hd) (hE₁ d hd) hst (bbgMPKOf P msk)
  refine advantage_bbgWordHIBE_le_of_queryBounds P hdepth_pos hTsound A n
    (q₁ chooseLen) (q₂ guessLen)
    (fun d hd t ht msk =>
      (hChoose.2 (n, t.2, encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk)))).mono
        (hq₁ (hIn hd ht msk)))
    fun d hd t ht msk O out₁ hout _ _ c₀ c₁ c₂ => ?_
  have hin := hIn hd ht msk
  have houtLen : out₁.state.length ≤ t₁ chooseLen := by
    have hrun := hChoose.1.length_le
      (n, t.2, encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk))) O () () hout
    exact (Encryption.encChoiceOut_state_length_le encBits out₁).trans
      (hrun.trans (ht₁ hin))
  have hguessLen :
      (Encryption.encGuessInput
        (n, out₁.state,
          encBBGWordCT ⟨P.G₁.encode d c₀, P.G₁.encode d c₁, P.GT.encode d c₂⟩)).length ≤
        guessLen :=
    length_bbgGuessInput_le P n (hE₁ d hd) (hET d hd) houtLen c₀ c₁ c₂
  exact (hQ₂ out₁.state _ hguessLen).mono (hq₂ hguessLen)

/-- **Pointwise selective-to-BDHE advantage inequality from native `ComputesOracleInTimeOn`
clocks alone**: derives stage-1 and stage-2 query bounds directly from halting step schedules
`t₁` and `t₂`. -/
theorem advantage_bbgWordHIBE_le_of_computesOracleInTimeOn (P : PairingGroupFamily)
    {depth : ℕ → ℕ} (hdepth_pos : ∀ n, 1 ≤ depth n)
    {gen : ℕ → ProbComp P.G₀.Desc} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (n LD EL : ℕ)
    (t₀ t₁ t₂ : ℕ → ℕ) (ht₁ : Monotone t₁) (ht₂ : Monotone t₂)
    (hDesc : ∀ d ∈ (ProbComp.eval (gen n)).support, (P.G₀.encDesc d).length ≤ LD)
    (hE₀ : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ x : P.G₀.Carrier d,
      (P.G₀.encode d x).length ≤ EL)
    (hE₁ : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ x : P.G₁.Carrier d,
      (P.G₁.encode d x).length ≤ EL)
    (hET : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ x : P.GT.Carrier d,
      (P.GT.encode d x).length ≤ EL)
    (hTarget : ComputesInTimeOn encUnary (encProd encBits encBits) t₀ A.target)
    (hChoose : ComputesOracleInTimeOn (encProd encUnary (encProd encBits encBits))
      (Encryption.encChoiceOut encBits)
      (fun x => t₁ (encProd encUnary (encProd encBits encBits) x).length)
      (fun x => A.choose x.1 x.2.1 x.2.2))
    (hGuess : ComputesOracleInTimeOn Encryption.encGuessInput encBool
      (fun x => t₂ (Encryption.encGuessInput x).length)
      (fun x => A.guess x.1 x.2.1 x.2.2)) :
    let chooseLen := bbgChooseInputLen (depth n) LD EL (t₀ n) n
    let guessLen := bbgGuessInputLen EL (t₁ chooseLen) n
    Game.advantage
      (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A false n))
      (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A true n)) ≤
      Game.advantage
          (BGWBroadcastEnc.bdheRealGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A false) n)
          (BGWBroadcastEnc.bdheRandomGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A false) n) +
        Game.advantage
          (BGWBroadcastEnc.bdheRealGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A true) n)
          (BGWBroadcastEnc.bdheRandomGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A true) n) +
        bbgConcreteSlack (depth n) (t₁ chooseLen) (t₂ guessLen) n :=
  advantage_bbgWordHIBE_le_of_computesOracleInTimeAndQueriesOn P hdepth_pos hTsound A n LD EL
    t₀ t₂ t₁ t₁ ht₁ ht₁ ht₂ hDesc hE₀ hE₁ hET hTarget hChoose.computesOracleInTimeAndQueriesOn
    fun st ct _ => hGuess.isQueryBounded (n, st, ct)

/-! ### 3. Finite-control `ControlProfile` reduction and concrete-to-asymptotic recovery -/

/-- **Finite-control `ControlProfile` certificate for `bbgWordSelectiveToBDHE`**: every
uniform strict (oracle) PPT selective adversary `A` and polynomial-time `G_T` membership test
`isElemT` yield a single fixed finite-control machine profile `B` witnessing
`BGWBroadcastEnc.WithinBDHEControl P n B (bbgWordSelectiveToBDHE P isElemT A bit)` for all `n`. -/
theorem exists_withinBDHEControl_bbgWordSelectiveToBDHE (P : PairingGroupFamily)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) (bit : Bool) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, BGWBroadcastEnc.WithinBDHEControl P n B (bbgWordSelectiveToBDHE P isElemT A bit) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_bbgWordSelectiveToBDHE P hT hA bit)

/-- **Concrete-to-asymptotic recovery for word-level `BBG '05` HIBE**: concrete
`BGWBroadcastEnc.WithinBDHEControl`-indistinguishability of `bdheRealGame` and `bdheRandomGame`
along `depth` with negligible error profiles recovers asymptotic `BBGWordSelectiveSecure`. -/
theorem bbgWordHIBE_selective_of_controlWithin (P : PairingGroupFamily)
    {depth : ℕ → ℕ} (hdepth_pos : ∀ n, 1 ≤ depth n) (hdepth_poly : PolynomiallyBounded depth)
    {gen : ℕ → ProbComp P.G₀.Desc}
    (hgen : ∃ c k, ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hBDHE : Game.IndistinguishableWithin
      (BGWBroadcastEnc.bdheRealGame P depth (fun n => ProbComp.eval (gen n)))
      (BGWBroadcastEnc.bdheRandomGame P depth (fun n => ProbComp.eval (gen n)))
      (BGWBroadcastEnc.WithinBDHEControl P) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => ε n B) :
    BBGWordSelectiveSecure P depth gen isElemT := by
  intro A hA
  obtain ⟨p, hp, hle⟩ := exists_advantage_bbgWordHIBE_le P hdepth_pos hdepth_poly hgen hTsound hA
  obtain ⟨B₀, hB₀p, hB₀⟩ := exists_withinBDHEControl_bbgWordSelectiveToBDHE P hT hA false
  obtain ⟨B₁, hB₁p, hB₁⟩ := exists_withinBDHEControl_bbgWordSelectiveToBDHE P hT hA true
  have h₀ : Negligible fun n => Game.advantage
      (BGWBroadcastEnc.bdheRealGame P depth (fun n => ProbComp.eval (gen n))
        (bbgWordSelectiveToBDHE P isElemT A false) n)
      (BGWBroadcastEnc.bdheRandomGame P depth (fun n => ProbComp.eval (gen n))
        (bbgWordSelectiveToBDHE P isElemT A false) n) :=
    negligible_of_le (hneg B₀ hB₀p) fun n => hBDHE n B₀ _ (hB₀ n)
  have h₁ : Negligible fun n => Game.advantage
      (BGWBroadcastEnc.bdheRealGame P depth (fun n => ProbComp.eval (gen n))
        (bbgWordSelectiveToBDHE P isElemT A true) n)
      (BGWBroadcastEnc.bdheRandomGame P depth (fun n => ProbComp.eval (gen n))
        (bbgWordSelectiveToBDHE P isElemT A true) n) :=
    negligible_of_le (hneg B₁ hB₁p) fun n => hBDHE n B₁ _ (hB₁ n)
  have hpNeg : Negligible fun n => (p n : ℝ≥0) / 2 ^ n + (p n : ℝ≥0) / 2 ^ n := by
    negligible
  exact negligible_of_le ((h₀.add h₁).add hpNeg) hle

/-! ### 4. Concrete `0`-query discrete-logarithm, fixed-parameter, and unsound-test refutations -/

/-- Explicit `0`-query selective `BBG '05` adversary breaking confidentiality whenever `G₁`
generator exponents are recovered by `decodeG1Exp` and descriptors by `decodeDesc`: targets the
empty root identity `[]`, submits `(0, g_T)`, and recomputes `s • e(g₂, u₁) + g_T` from
`ct.c₀`. -/
@[expose] noncomputable def bbgZeroQueryDLogAdversary (P : PairingGroupFamily)
    (decodeDesc : List Bool → P.G₀.Desc) (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) :
    Encryption.SelectiveIBEAdversaryOf (List Bool) where
  target _ := pure ([], [])
  choose _ _ mpkW :=
    let (descWord, u₁Word, g₂Word, _) :=
      (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).decode mpkW
    let d := decodeDesc descWord
    pure
      { msg₀ := P.GT.encode d 0
        msg₁ := P.GT.encode d (P.GT.generator d)
        state := encProd encBits (encProd encBits encBits) (descWord, u₁Word, g₂Word) }
  guess _ st ctW :=
    let (descWord, u₁Word, g₂Word) :=
      (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode st
    let (c₀Word, _, c₂Word) :=
      (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode ctW
    let d := decodeDesc descWord
    let sHat := decodeG1Exp (d, c₀Word)
    let pairWord := P.pairEncoded (d, g₂Word, u₁Word)
    let maskWord := P.GT.toFamily.smul (d, sHat, pairWord)
    let m₁Word := P.GT.encode d (P.GT.generator d)
    pure (c₂Word == P.GT.toFamily.add (d, maskWord, m₁Word))

/-- `bbgZeroQueryDLogAdversary` makes `0` key-extraction oracle queries in both `choose` and
`guess`. -/
theorem isQueryBounded_bbgZeroQueryDLogAdversary (P : PairingGroupFamily)
    (decodeDesc : List Bool → P.G₀.Desc) (decodeG1Exp : P.G₀.Desc × List Bool → ℕ)
    (n : ℕ) (st mpk ct : List Bool) :
    ((bbgZeroQueryDLogAdversary P decodeDesc decodeG1Exp).choose n st mpk).IsQueryBounded 0 ∧
      ((bbgZeroQueryDLogAdversary P decodeDesc decodeG1Exp).guess n st ct).IsQueryBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩

/-- `bbgZeroQueryDLogAdversary` is uniform strict (oracle) PPT whenever `decodeDesc` and
`decodeG1Exp` are `ComputableInPolyTime`. -/
theorem isPPT_bbgZeroQueryDLogAdversary (P : PairingGroupFamily)
    {decodeDesc : List Bool → P.G₀.Desc} {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hDesc : ComputableInPolyTime decodeDesc encBits P.G₀.encDesc)
    (hExp : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat) :
    (bbgZeroQueryDLogAdversary P decodeDesc decodeG1Exp).IsPPT encBits where
  target := by
    have h : ComputableInPolyTime (fun _ : ℕ => (([] : List Bool), ([] : List Bool)))
        encUnary (encProd encBits encBits) := by fun_prop
    exact h.isPPTOn
  choose := by
    let D := Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))
    have hD : ComputableInPolyTime D.decode encBits
        (encProd encBits (encProd encBits (encProd encBits encBits))) := D.computableInPolyTime
    have h : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool =>
          let (descWord, u₁Word, g₂Word, _) := D.decode x.2.2
          let d := decodeDesc descWord
          ({ msg₀ := P.GT.encode d 0
             msg₁ := P.GT.encode d (P.GT.generator d)
             state := encProd encBits (encProd encBits encBits) (descWord, u₁Word, g₂Word) } :
            Encryption.ChoiceOut (List Bool)))
        (encProd encUnary (encProd encBits encBits)) (Encryption.encChoiceOut encBits) := by
      have hd : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool =>
          decodeDesc (D.decode x.2.2).1)
          (encProd encUnary (encProd encBits encBits)) P.G₀.encDesc := by fun_prop
      have hm₀ : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool =>
          P.GT.encode (decodeDesc (D.decode x.2.2).1) 0)
          (encProd encUnary (encProd encBits encBits)) encBits :=
        P.GT.computableInPolyTime_encode_zero hd
      have hm₁ : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool =>
          P.GT.encode (decodeDesc (D.decode x.2.2).1) (P.GT.generator _))
          (encProd encUnary (encProd encBits encBits)) encBits :=
        P.GT.computableInPolyTime_encode_generator hd
      realize_ppt [Encryption.encChoiceOut]
    exact h.isOraclePPTOn
  guess := by
    let D := Decoder.bits.pair (Decoder.bits.pair Decoder.bits)
    have _ : ComputableInPolyTime D.decode encBits
        (encProd encBits (encProd encBits encBits)) := D.computableInPolyTime
    have h : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool =>
          let (descWord, u₁Word, g₂Word) := D.decode x.2.1
          let (c₀Word, _, c₂Word) := D.decode x.2.2
          let d := decodeDesc descWord
          let sHat := decodeG1Exp (d, c₀Word)
          let pairWord := P.pairEncoded (d, g₂Word, u₁Word)
          let maskWord := P.GT.toFamily.smul (d, sHat, pairWord)
          let m₁Word := P.GT.encode d (P.GT.generator d)
          (c₂Word == P.GT.toFamily.add (d, maskWord, m₁Word)))
        Encryption.encGuessInput encBool := by
      realize_ppt [Encryption.encGuessInput]
    exact h.isOraclePPTOn

private theorem decode_encBBGWordMPK_prefix (P : PairingGroupFamily) (mpk : BBGWordMPK P) :
    let d := (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).decode
      (encBBGWordMPK P mpk)
    d.1 = P.G₀.encDesc mpk.desc ∧ d.2.1 = mpk.u₁ ∧ d.2.2.1 = mpk.g₂ := by
  rw [encBBGWordMPK_apply]
  simp [Decoder.pair, Decoder.bits, encProd_apply,
    undelimit_delimit_append, dropDelimited_delimit_append]

private theorem bbgDLogChoose_apply (P : PairingGroupFamily)
    (decodeDesc : List Bool → P.G₀.Desc) (decodeG1Exp : P.G₀.Desc × List Bool → ℕ)
    (n : ℕ) (st : List Bool) (mpk : BBGWordMPK P) (d : P.G₀.Desc)
    (hDesc : decodeDesc (P.G₀.encDesc mpk.desc) = d) :
    (bbgZeroQueryDLogAdversary P decodeDesc decodeG1Exp).choose n st (encBBGWordMPK P mpk) =
      pure
        { msg₀ := P.GT.encode d 0
          msg₁ := P.GT.encode d (P.GT.generator d)
          state := encProd encBits (encProd encBits encBits)
            (P.G₀.encDesc mpk.desc, mpk.u₁, mpk.g₂) } := by
  dsimp only [bbgZeroQueryDLogAdversary]
  obtain ⟨h1, h2, h3⟩ := decode_encBBGWordMPK_prefix P mpk
  rw [h1, h2, h3, hDesc]

private theorem bbgDLogGuess_apply (P : PairingGroupFamily)
    (decodeDesc : List Bool → P.G₀.Desc) (decodeG1Exp : P.G₀.Desc × List Bool → ℕ)
    (n : ℕ) (d : P.G₀.Desc) (u₁Word g₂Word : List Bool) (ct : BBGWordCT)
    (hDesc : decodeDesc (P.G₀.encDesc d) = d) :
    (bbgZeroQueryDLogAdversary P decodeDesc decodeG1Exp).guess n
      (encProd encBits (encProd encBits encBits) (P.G₀.encDesc d, u₁Word, g₂Word))
      (encBBGWordCT ct) =
      pure (ct.c₂ == P.GT.toFamily.add (d,
        P.GT.toFamily.smul (d, decodeG1Exp (d, ct.c₀), P.pairEncoded (d, g₂Word, u₁Word)),
        P.GT.encode d (P.GT.generator d))) := by
  dsimp only [bbgZeroQueryDLogAdversary]
  simp only [encBBGWordCT_apply,
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode_enc]
  have h1 : (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode
      (encProd encBits (encProd encBits encBits) (P.G₀.encDesc d, u₁Word, g₂Word)) =
      (P.G₀.encDesc d, u₁Word, g₂Word) :=
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode_enc _
  have hdd : decodeDesc ((Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode
      (encProd encBits (encProd encBits encBits) (P.G₀.encDesc d, u₁Word, g₂Word))).1 = d := by
    rw [h1, hDesc]
  generalize decodeDesc ((Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode
      (encProd encBits (encProd encBits encBits) (P.G₀.encDesc d, u₁Word, g₂Word))).1 = d'
    at hdd ⊢
  subst hdd
  rw [hDesc]

private theorem eval_bbgZeroQueryDLogAdversary (P : PairingGroupFamily)
    (depth : ℕ → ℕ) (gen : ℕ → ProbComp P.G₀.Desc)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (decodeDesc : List Bool → P.G₀.Desc) (decodeG1Exp : P.G₀.Desc × List Bool → ℕ)
    (n : ℕ) (bit : Bool)
    (hDesc : ∀ d ∈ (ProbComp.eval (gen n)).support, decodeDesc (P.G₀.encDesc d) = d)
    (hExp : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (hm₀ : ∀ d ∈ (ProbComp.eval (gen n)).support, isElemT (d, P.GT.encode d 0) = true)
    (hm₁ : ∀ d ∈ (ProbComp.eval (gen n)).support,
      isElemT (d, P.GT.encode d (P.GT.generator d)) = true) :
    ProbComp.eval
        (bbgWordSelectiveExperiment P depth gen isElemT
          (bbgZeroQueryDLogAdversary P decodeDesc decodeG1Exp) bit n) =
      PMF.pure bit := by
  rw [bbgWordSelectiveExperiment]
  rw [show (bbgZeroQueryDLogAdversary P decodeDesc decodeG1Exp).target n = pure ([], []) from rfl]
  simp only [bbgWordSetup, ProbComp.eval_bind, ProbComp.eval_pure, bind_assoc, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun d hd => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun α _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun β _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun δ _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun hs _ => ?_
  have hdecID : decodeValidBBGID (P.G₀.order d) (depth n) [] = some [] :=
    decodeValidBBGID_eq_some_iff.mpr ⟨rfl, Nat.zero_le _, fun _ h => nomatch h⟩
  rw [show (bbgWordMPKOf P d α β δ hs).desc = d from rfl, hdecID, Option.elim_some]
  rw [bbgDLogChoose_apply P decodeDesc decodeG1Exp n [] (bbgWordMPKOf P d α β δ hs) d
    (by simp [bbgWordMPKOf, hDesc d hd])]
  rw [ProbComp.eval_bind, ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind]
  dsimp only [bbgWordMPKOf]
  simp only [hm₀ d hd, hm₁ d hd, Bool.and_self, ↓reduceIte]
  rw [bbgWordEncrypt, ProbComp.eval_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hct
  obtain ⟨s, -, rfl⟩ := hct
  rw [bbgDLogGuess_apply P decodeDesc decodeG1Exp n d _ _ _ (hDesc d hd),
    ProbOracleComp.run_pure, ProbComp.eval_pure]
  dsimp only [bbgWordEncryptDet]
  have hu₁ : P.G₁.toFamily.smul (d, α, P.G₁.encode d (P.G₁.generator d)) =
      P.G₁.encode d ((α : ZMod (P.G₀.order d)) • P.G₁.generator d) :=
    P.G₁.toFamily.smul_encode d α (P.G₁.generator d)
  have hg₂ : P.G₀.smul (d, β, P.G₀.encode d (P.G₀.generator d)) =
      P.G₀.encode d ((β : ZMod (P.G₀.order d)) • P.G₀.generator d) :=
    P.G₀.smul_encode d β (P.G₀.generator d)
  have hc₀ : P.G₁.toFamily.smul (d, s, P.G₁.encode d (P.G₁.generator d)) =
      P.G₁.encode d ((s : ZMod (P.G₀.order d)) • P.G₁.generator d) :=
    P.G₁.toFamily.smul_encode d s (P.G₁.generator d)
  have hsHat : (decodeG1Exp (d, P.G₁.encode d ((s : ZMod (P.G₀.order d)) • P.G₁.generator d)) :
      ZMod (P.G₀.order d)) = (s : ZMod (P.G₀.order d)) := hExp d hd _
  let z := (s : ZMod (P.G₀.order d)) • P.pair d
    ((β : ZMod (P.G₀.order d)) • P.G₀.generator d)
    ((α : ZMod (P.G₀.order d)) • P.G₁.generator d)
  have hpair : P.pairEncoded (d,
      P.G₀.smul (d, β, P.G₀.encode d (P.G₀.generator d)),
      P.G₁.toFamily.smul (d, α, P.G₁.encode d (P.G₁.generator d))) =
      P.GT.encode d (P.pair d
        ((β : ZMod (P.G₀.order d)) • P.G₀.generator d)
        ((α : ZMod (P.G₀.order d)) • P.G₁.generator d)) := by
    rw [hg₂, hu₁, P.pairEncoded_encode]
  have hmask₁ : P.GT.toFamily.smul (d, s, P.pairEncoded (d,
      P.G₀.smul (d, β, P.G₀.encode d (P.G₀.generator d)),
      P.G₁.toFamily.smul (d, α, P.G₁.encode d (P.G₁.generator d)))) = P.GT.encode d z := by
    rw [hpair, P.GT.toFamily.smul_encode]
  have hmask₂ : P.GT.toFamily.smul (d, decodeG1Exp (d,
      P.G₁.toFamily.smul (d, s, P.G₁.encode d (P.G₁.generator d))),
      P.pairEncoded (d, P.G₀.smul (d, β, P.G₀.encode d (P.G₀.generator d)),
        P.G₁.toFamily.smul (d, α, P.G₁.encode d (P.G₁.generator d)))) = P.GT.encode d z := by
    rw [hc₀, hpair, P.GT.toFamily.smul_encode, hsHat]
  dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at hmask₁ hmask₂
  simp only [hmask₁, hmask₂]
  cases bit
  · have hneq : z + 0 ≠ z + P.GT.generator d := by
      intro h
      rw [add_zero] at h
      exact P.GT.generator_ne_zero d ((add_left_cancel (by rw [add_zero]; exact h))).symm
    have hbeq : (P.GT.toFamily.add (d, P.GT.encode d z, P.GT.encode d 0) ==
        P.GT.toFamily.add (d, P.GT.encode d z, P.GT.encode d (P.GT.generator d))) = false := by
      rw [P.GT.toFamily.add_encode, P.GT.toFamily.add_encode, beq_eq_false_iff_ne]
      exact (P.GT.encode_injective d).ne hneq
    dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at hbeq
    simp [hbeq]
  · simp

/-- `bbgZeroQueryDLogAdversary` achieves exact advantage `1` at `n` whenever descriptors and
`G₁` generator exponents are recovered on the support of `gen n` and `isElemT` accepts `0`
and `g_T`. -/
theorem advantage_bbgZeroQueryDLogAdversary_eq_one (P : PairingGroupFamily)
    (depth : ℕ → ℕ) (gen : ℕ → ProbComp P.G₀.Desc)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (decodeDesc : List Bool → P.G₀.Desc) (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) (n : ℕ)
    (hDesc : ∀ d ∈ (ProbComp.eval (gen n)).support, decodeDesc (P.G₀.encDesc d) = d)
    (hExp : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (hm₀ : ∀ d ∈ (ProbComp.eval (gen n)).support, isElemT (d, P.GT.encode d 0) = true)
    (hm₁ : ∀ d ∈ (ProbComp.eval (gen n)).support,
      isElemT (d, P.GT.encode d (P.GT.generator d)) = true) :
    Game.advantage
      (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT
        (bbgZeroQueryDLogAdversary P decodeDesc decodeG1Exp) false n))
      (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT
        (bbgZeroQueryDLogAdversary P decodeDesc decodeG1Exp) true n)) = 1 := by
  rw [eval_bbgZeroQueryDLogAdversary P depth gen isElemT decodeDesc decodeG1Exp n false
        hDesc hExp hm₀ hm₁,
      eval_bbgZeroQueryDLogAdversary P depth gen isElemT decodeDesc decodeG1Exp n true
        hDesc hExp hm₀ hm₁,
      Game.advantage_pure_of_ne Bool.false_ne_true]

/-- Any concrete resource predicate `Within` admitting `bbgZeroQueryDLogAdversary` at `(n, r)`
cannot achieve selective `IndistinguishableWithin` security below `1`. -/
theorem not_bbgWordSelective_indistinguishableWithin_of_zeroQueryDLog (P : PairingGroupFamily)
    (depth : ℕ → ℕ) (gen : ℕ → ProbComp P.G₀.Desc)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (decodeDesc : List Bool → P.G₀.Desc) (decodeG1Exp : P.G₀.Desc × List Bool → ℕ)
    {Resource : Type*}
    {Within : ℕ → Resource → Encryption.SelectiveIBEAdversaryOf (List Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (bbgZeroQueryDLogAdversary P decodeDesc decodeG1Exp))
    (hDesc : ∀ d ∈ (ProbComp.eval (gen n)).support, decodeDesc (P.G₀.encDesc d) = d)
    (hExp : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (hm₀ : ∀ d ∈ (ProbComp.eval (gen n)).support, isElemT (d, P.GT.encode d 0) = true)
    (hm₁ : ∀ d ∈ (ProbComp.eval (gen n)).support,
      isElemT (d, P.GT.encode d (P.GT.generator d)) = true)
    (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A false n))
        (fun A n => ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A true n))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r
    (bbgZeroQueryDLogAdversary P decodeDesc decodeG1Exp) hw (by
      rwa [advantage_bbgZeroQueryDLogAdversary_eq_one P depth gen isElemT decodeDesc decodeG1Exp n
        hDesc hExp hm₀ hm₁])

/-- **Asymptotic selective-ID refutation via `0`-query discrete-log decoding**: whenever group
descriptors and `G₁` generator exponents are efficiently decodable on `gen` and `isElemT` accepts
`0` and `g_T` infinitely often, `BBGWordSelectiveSecure` fails. -/
theorem not_bbgWordSelective_of_zeroQueryDLog (P : PairingGroupFamily)
    (depth : ℕ → ℕ) (gen : ℕ → ProbComp P.G₀.Desc)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    {decodeDesc : List Bool → P.G₀.Desc} {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hDescPoly : ComputableInPolyTime decodeDesc encBits P.G₀.encDesc)
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (hfreq : ∃ᶠ n in atTop,
      (∀ d ∈ (ProbComp.eval (gen n)).support, decodeDesc (P.G₀.encDesc d) = d) ∧
      (∀ d ∈ (ProbComp.eval (gen n)).support, ∀ s : ZMod (P.G₀.order d),
        (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s) ∧
      (∀ d ∈ (ProbComp.eval (gen n)).support, isElemT (d, P.GT.encode d 0) = true) ∧
      (∀ d ∈ (ProbComp.eval (gen n)).support,
        isElemT (d, P.GT.encode d (P.GT.generator d)) = true)) :
    ¬ BBGWordSelectiveSecure P depth gen isElemT := fun hsec =>
  not_negligible_of_frequently_ge one_ne_zero
    (hfreq.mono fun n ⟨hDesc, hExp, hm₀, hm₁⟩ =>
      (advantage_bbgZeroQueryDLogAdversary_eq_one P depth gen isElemT decodeDesc decodeG1Exp n
        hDesc hExp hm₀ hm₁).symm.le)
    (hsec _ (isPPT_bbgZeroQueryDLogAdversary P hDescPoly hExpPoly))

private def findG1Exp (P : PairingGroupFamily) (d : P.G₀.Desc) (w : List Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if P.G₁.toFamily.smul (d, k + 1, P.G₁.encode d (P.G₁.generator d)) == w then k + 1
    else findG1Exp P d w k

private theorem computableInPolyTime_findG1Exp (P : PairingGroupFamily) (d : P.G₀.Desc)
    (M : ℕ) :
    ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => findG1Exp P d p.2 M)
      (encProd P.G₀.encDesc encBits) encNat := by
  induction M with
  | zero => dsimp only [findG1Exp]; fun_prop
  | succ k ih =>
    dsimp only [findG1Exp]
    have hsmul : ComputableInPolyTime
        (fun _ : P.G₀.Desc × List Bool =>
          P.G₁.toFamily.smul (d, k + 1, P.G₁.encode d (P.G₁.generator d)))
        (encProd P.G₀.encDesc encBits) encBits :=
      .const _
    have hw : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => p.2)
        (encProd P.G₀.encDesc encBits) encBits := by fun_prop
    exact ComputableInPolyTime.ite (hsmul.beq hw) (.const (k + 1)) ih

private theorem natCast_findG1Exp_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) :
    ∀ k : ℕ, s.val ≤ k →
      (findG1Exp P d (P.G₁.encode d (s • P.G₁.generator d)) k : ZMod (P.G₀.order d)) = s
  | 0, hle => by
    have hs : s = 0 := by rw [← ZMod.natCast_zmod_val s, Nat.le_zero.mp hle, Nat.cast_zero]
    simp [findG1Exp, hs]
  | k + 1, hle => by
    dsimp only [findG1Exp]
    by_cases hmatch : (P.G₁.toFamily.smul (d, k + 1, P.G₁.encode d (P.G₁.generator d)) ==
        P.G₁.encode d (s • P.G₁.generator d)) = true
    · simp only [hmatch, ↓reduceIte]
      rw [beq_iff_eq] at hmatch
      have hsmul := P.G₁.toFamily.smul_encode d (k + 1) (P.G₁.generator d)
      dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at hsmul
      have heq : P.G₁.encode d (((k + 1 : ℕ) : ZMod (P.G₀.order d)) • P.G₁.generator d) =
          P.G₁.encode d (s • P.G₁.generator d) := hsmul.symm.trans hmatch
      exact P.G₁.toFamily.smul_generator_injective d (P.G₁.toFamily.encode_injective d heq)
    · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
      have hne : s.val ≠ k + 1 := by
        intro hval
        apply hmatch
        rw [beq_iff_eq, P.G₁.toFamily.smul_encode, ← hval, ZMod.natCast_zmod_val]
      exact natCast_findG1Exp_eq P d s k (Nat.lt_succ_iff.mp (lt_of_le_of_ne hle hne))

/-- Explicit `0`-query selective adversary specialized to a fixed group descriptor `d`:
recovers the encryption exponent `s` by bounded search over `0..P.G₀.order d`. -/
noncomputable def bbgConstOrderAdversary (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Encryption.SelectiveIBEAdversaryOf (List Bool) :=
  bbgZeroQueryDLogAdversary P (fun _ => d) (fun p => findG1Exp P d p.2 (P.G₀.order d))

/-- `bbgConstOrderAdversary P d` is uniform strict (oracle) PPT for every fixed `d`. -/
theorem isPPT_bbgConstOrderAdversary (P : PairingGroupFamily) (d : P.G₀.Desc) :
    (bbgConstOrderAdversary P d).IsPPT encBits :=
  isPPT_bbgZeroQueryDLogAdversary P (.const d) (computableInPolyTime_findG1Exp P d (P.G₀.order d))

/-- Under any fixed descriptor `d` (`ProbComp.eval (gen n) = PMF.pure d`) where `isElemT` accepts
`0` and `g_T`, `bbgConstOrderAdversary P d` achieves exact advantage `1`. -/
theorem advantage_bbgConstOrderAdversary_eq_one (P : PairingGroupFamily)
    (depth : ℕ → ℕ) (gen : ℕ → ProbComp P.G₀.Desc)
    (isElemT : P.G₀.Desc × List Bool → Bool) (d : P.G₀.Desc) (n : ℕ)
    (hgen : ProbComp.eval (gen n) = PMF.pure d)
    (hm₀ : isElemT (d, P.GT.encode d 0) = true)
    (hm₁ : isElemT (d, P.GT.encode d (P.GT.generator d)) = true) :
    Game.advantage
      (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT
        (bbgConstOrderAdversary P d) false n))
      (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT
        (bbgConstOrderAdversary P d) true n)) = 1 :=
  advantage_bbgZeroQueryDLogAdversary_eq_one P depth gen isElemT _ _ n
    (fun d' hd' => by rw [hgen, PMF.mem_support_pure_iff] at hd'; exact hd'.symm)
    (fun d' hd' s => by
      rw [hgen, PMF.mem_support_pure_iff] at hd'
      rcases hd' with rfl
      exact natCast_findG1Exp_eq P d' s (P.G₀.order d') (Nat.le_of_lt (ZMod.val_lt s)))
    (fun d' hd' => by
      rw [hgen, PMF.mem_support_pure_iff] at hd'
      rcases hd' with rfl
      exact hm₀)
    (fun d' hd' => by
      rw [hgen, PMF.mem_support_pure_iff] at hd'
      rcases hd' with rfl
      exact hm₁)

/-- Any concrete resource predicate `Within` admitting `bbgConstOrderAdversary P d` at `(n, r)`
cannot satisfy `IndistinguishableWithin` below `1` when `ProbComp.eval (gen n) = PMF.pure d`. -/
theorem not_bbgWordSelective_indistinguishableWithin_const (P : PairingGroupFamily)
    (depth : ℕ → ℕ) (gen : ℕ → ProbComp P.G₀.Desc)
    (isElemT : P.G₀.Desc × List Bool → Bool) (d : P.G₀.Desc)
    {Resource : Type*}
    {Within : ℕ → Resource → Encryption.SelectiveIBEAdversaryOf (List Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (bbgConstOrderAdversary P d))
    (hgen : ProbComp.eval (gen n) = PMF.pure d)
    (hm₀ : isElemT (d, P.GT.encode d 0) = true)
    (hm₁ : isElemT (d, P.GT.encode d (P.GT.generator d)) = true)
    (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A false n))
        (fun A n => ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A true n))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (bbgConstOrderAdversary P d) hw (by
    rwa [advantage_bbgConstOrderAdversary_eq_one P depth gen isElemT d n hgen hm₀ hm₁])

/-- **Asymptotic fixed-parameter refutation**: for any fixed group descriptor `d` accepted at
`0` and `g_T`, `BBGWordSelectiveSecure` fails under constant setup `gen` with
`ProbComp.eval (gen n) = PMF.pure d`. -/
theorem not_bbgWordSelective_const (P : PairingGroupFamily)
    (depth : ℕ → ℕ) (gen : ℕ → ProbComp P.G₀.Desc)
    (isElemT : P.G₀.Desc × List Bool → Bool) (d : P.G₀.Desc)
    (hgen : ∃ᶠ n in atTop, ProbComp.eval (gen n) = PMF.pure d)
    (hm₀ : isElemT (d, P.GT.encode d 0) = true)
    (hm₁ : isElemT (d, P.GT.encode d (P.GT.generator d)) = true) :
    ¬ BBGWordSelectiveSecure P depth gen isElemT := fun hsec =>
  not_negligible_of_frequently_ge one_ne_zero
    (hgen.mono fun n hn =>
      (advantage_bbgConstOrderAdversary_eq_one P depth gen isElemT d n hn hm₀ hm₁).symm.le)
    (hsec _ (isPPT_bbgConstOrderAdversary P d))

/-- Explicit `0`-query adversary exploiting an unsound `G_T` membership test `isElemT`: submits
messages `(m₀ d, m₁ d)` accepted by `isElemT` whose ciphertexts are separated on `ct.c₂` by a
predicate `pred`. -/
@[expose] def bbgUnsoundElemAdversary (P : PairingGroupFamily) (decodeDesc : List Bool → P.G₀.Desc)
    (m₀ m₁ : P.G₀.Desc → List Bool) (pred : P.G₀.Desc × List Bool → Bool) :
    Encryption.SelectiveIBEAdversaryOf (List Bool) where
  target _ := pure ([], [])
  choose _ _ mpkW :=
    let (descWord, _, _, _) :=
      (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).decode mpkW
    let d := decodeDesc descWord
    pure { msg₀ := m₀ d, msg₁ := m₁ d, state := descWord }
  guess _ descWord ctW :=
    let (_, _, c₂Word) := (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode ctW
    pure (pred (decodeDesc descWord, c₂Word))

/-- `bbgUnsoundElemAdversary` makes `0` key-extraction oracle queries in both `choose` and
`guess`. -/
theorem isQueryBounded_bbgUnsoundElemAdversary (P : PairingGroupFamily)
    (decodeDesc : List Bool → P.G₀.Desc) (m₀ m₁ : P.G₀.Desc → List Bool)
    (pred : P.G₀.Desc × List Bool → Bool) (n : ℕ) (st mpk ct : List Bool) :
    ((bbgUnsoundElemAdversary P decodeDesc m₀ m₁ pred).choose n st mpk).IsQueryBounded 0 ∧
      ((bbgUnsoundElemAdversary P decodeDesc m₀ m₁ pred).guess n st ct).IsQueryBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩

/-- `bbgUnsoundElemAdversary` is uniform strict (oracle) PPT whenever `decodeDesc`, `m₀`, `m₁`,
and `pred` are `ComputableInPolyTime`. -/
theorem isPPT_bbgUnsoundElemAdversary (P : PairingGroupFamily)
    {decodeDesc : List Bool → P.G₀.Desc} {m₀ m₁ : P.G₀.Desc → List Bool}
    {pred : P.G₀.Desc × List Bool → Bool}
    (hDesc : ComputableInPolyTime decodeDesc encBits P.G₀.encDesc)
    (hm₀ : ComputableInPolyTime m₀ P.G₀.encDesc encBits)
    (hm₁ : ComputableInPolyTime m₁ P.G₀.encDesc encBits)
    (hpred : ComputableInPolyTime pred (encProd P.G₀.encDesc encBits) encBool) :
    (bbgUnsoundElemAdversary P decodeDesc m₀ m₁ pred).IsPPT encBits where
  target := by
    have h : ComputableInPolyTime (fun _ : ℕ => (([] : List Bool), ([] : List Bool)))
        encUnary (encProd encBits encBits) := by fun_prop
    exact h.isPPTOn
  choose := by
    let D := Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))
    have _ : ComputableInPolyTime D.decode encBits
        (encProd encBits (encProd encBits (encProd encBits encBits))) := D.computableInPolyTime
    have h : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool =>
          let (descWord, _, _, _) := D.decode x.2.2
          let d := decodeDesc descWord
          ({ msg₀ := m₀ d, msg₁ := m₁ d, state := descWord } :
            Encryption.ChoiceOut (List Bool)))
        (encProd encUnary (encProd encBits encBits)) (Encryption.encChoiceOut encBits) := by
      realize_ppt [Encryption.encChoiceOut]
    exact h.isOraclePPTOn
  guess := by
    let D := Decoder.bits.pair (Decoder.bits.pair Decoder.bits)
    have _ : ComputableInPolyTime D.decode encBits
        (encProd encBits (encProd encBits encBits)) := D.computableInPolyTime
    have h : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool =>
          let (_, _, c₂Word) := D.decode x.2.2
          pred (decodeDesc x.2.1, c₂Word))
        Encryption.encGuessInput encBool := by
      realize_ppt [Encryption.encGuessInput]
    exact h.isOraclePPTOn

/-- Whenever `isElemT` accepts `(m₀ d, m₁ d)` on `gen n` while `pred` separates
`P.GT.toFamily.add (d, P.GT.encode d z, m₀ d)` (`false`) from
`P.GT.toFamily.add (d, P.GT.encode d z, m₁ d)` (`true`) for all `z : P.GT.Carrier d`,
`bbgUnsoundElemAdversary` achieves exact advantage `1`. -/
theorem advantage_bbgUnsoundElemAdversary_eq_one (P : PairingGroupFamily)
    (depth : ℕ → ℕ) (gen : ℕ → ProbComp P.G₀.Desc)
    (isElemT : P.G₀.Desc × List Bool → Bool) (decodeDesc : List Bool → P.G₀.Desc)
    (m₀ m₁ : P.G₀.Desc → List Bool) (pred : P.G₀.Desc × List Bool → Bool) (n : ℕ)
    (hDesc : ∀ d ∈ (ProbComp.eval (gen n)).support, decodeDesc (P.G₀.encDesc d) = d)
    (helem : ∀ d ∈ (ProbComp.eval (gen n)).support,
      isElemT (d, m₀ d) = true ∧ isElemT (d, m₁ d) = true)
    (h0 : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ z : P.GT.Carrier d,
      pred (d, P.GT.toFamily.add (d, P.GT.encode d z, m₀ d)) = false)
    (h1 : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ z : P.GT.Carrier d,
      pred (d, P.GT.toFamily.add (d, P.GT.encode d z, m₁ d)) = true) :
    Game.advantage
      (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT
        (bbgUnsoundElemAdversary P decodeDesc m₀ m₁ pred) false n))
      (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT
        (bbgUnsoundElemAdversary P decodeDesc m₀ m₁ pred) true n)) = 1 := by
  have heval (bit : Bool) :
      ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT
        (bbgUnsoundElemAdversary P decodeDesc m₀ m₁ pred) bit n) = PMF.pure bit := by
    simp only [bbgWordSelectiveExperiment, bbgUnsoundElemAdversary, bbgWordSetup,
      ProbComp.eval_bind, ProbComp.eval_pure, bind_assoc, PMF.pure_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun d hd => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun α _ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun β _ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun δ _ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun hs _ => ?_
    have hdecID : decodeValidBBGID (P.G₀.order d) (depth n) [] = some [] :=
      decodeValidBBGID_eq_some_iff.mpr ⟨rfl, Nat.zero_le _, fun _ h => nomatch h⟩
    obtain ⟨hm₀, hm₁⟩ := helem d hd
    obtain ⟨hmpk1, -, -⟩ := decode_encBBGWordMPK_prefix P (bbgWordMPKOf P d α β δ hs)
    dsimp only [bbgWordMPKOf, Decoder.decode] at hmpk1 ⊢
    simp only [hdecID, Option.elim_some, hmpk1, hDesc d hd,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      hm₀, hm₁, Bool.and_self, ↓reduceIte, bbgWordEncrypt]
    refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hct
    obtain ⟨s, -, rfl⟩ := hct
    dsimp only [bbgWordEncryptDet]
    simp only [encBBGWordCT_apply,
      (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode_enc]
    have hpair : P.GT.toFamily.smul (d, s, P.pairEncoded (d,
        P.G₀.smul (d, β, P.G₀.encode d (P.G₀.generator d)),
        P.G₁.toFamily.smul (d, α, P.G₁.encode d (P.G₁.generator d)))) =
        P.GT.encode d ((s : ZMod (P.G₀.order d)) • P.pair d
          ((β : ZMod (P.G₀.order d)) • P.G₀.generator d)
          ((α : ZMod (P.G₀.order d)) • P.G₁.generator d)) := by
      rw [P.G₀.smul_encode, P.G₁.toFamily.smul_encode, P.pairEncoded_encode,
        P.GT.toFamily.smul_encode]
    dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at hpair
    rw [hpair]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha0 := h0 d hd ((s : ZMod (P.G₀.order d)) • P.pair d
        ((β : ZMod (P.G₀.order d)) • P.G₀.generator d)
        ((α : ZMod (P.G₀.order d)) • P.G₁.generator d))
      dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at ha0
      rw [ha0]
    · simp only [↓reduceIte]
      have ha1 := h1 d hd ((s : ZMod (P.G₀.order d)) • P.pair d
        ((β : ZMod (P.G₀.order d)) • P.G₀.generator d)
        ((α : ZMod (P.G₀.order d)) • P.G₁.generator d))
      dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at ha1
      rw [ha1]
  rw [heval false, heval true, Game.advantage_pure_of_ne Bool.false_ne_true]

/-- Concrete selective refutation for an unsound `G_T` membership test `isElemT`. -/
theorem not_bbgWordSelective_indistinguishableWithin_of_unsoundElem (P : PairingGroupFamily)
    (depth : ℕ → ℕ) (gen : ℕ → ProbComp P.G₀.Desc)
    (isElemT : P.G₀.Desc × List Bool → Bool) (decodeDesc : List Bool → P.G₀.Desc)
    (m₀ m₁ : P.G₀.Desc → List Bool) (pred : P.G₀.Desc × List Bool → Bool)
    {Resource : Type*}
    {Within : ℕ → Resource → Encryption.SelectiveIBEAdversaryOf (List Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (bbgUnsoundElemAdversary P decodeDesc m₀ m₁ pred))
    (hDesc : ∀ d ∈ (ProbComp.eval (gen n)).support, decodeDesc (P.G₀.encDesc d) = d)
    (helem : ∀ d ∈ (ProbComp.eval (gen n)).support,
      isElemT (d, m₀ d) = true ∧ isElemT (d, m₁ d) = true)
    (h0 : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ z : P.GT.Carrier d,
      pred (d, P.GT.toFamily.add (d, P.GT.encode d z, m₀ d)) = false)
    (h1 : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ z : P.GT.Carrier d,
      pred (d, P.GT.toFamily.add (d, P.GT.encode d z, m₁ d)) = true)
    (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A false n))
        (fun A n => ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A true n))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r
    (bbgUnsoundElemAdversary P decodeDesc m₀ m₁ pred) hw (by
      rwa [advantage_bbgUnsoundElemAdversary_eq_one P depth gen isElemT decodeDesc m₀ m₁ pred n
        hDesc helem h0 h1])

/-- **Asymptotic selective-ID refutation from an unsound `G_T` membership test `isElemT`**:
if `isElemT` accepts `(m₀ d, m₁ d)` while `pred` distinguishes `P.GT.toFamily.add` ciphertexts
infinitely often, `BBGWordSelectiveSecure` fails even under hard `DecisionBDHEHard`. -/
theorem not_bbgWordSelective_of_unsoundElem (P : PairingGroupFamily)
    (depth : ℕ → ℕ) (gen : ℕ → ProbComp P.G₀.Desc)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    {decodeDesc : List Bool → P.G₀.Desc} {m₀ m₁ : P.G₀.Desc → List Bool}
    {pred : P.G₀.Desc × List Bool → Bool}
    (hDescPoly : ComputableInPolyTime decodeDesc encBits P.G₀.encDesc)
    (hm₀ : ComputableInPolyTime m₀ P.G₀.encDesc encBits)
    (hm₁ : ComputableInPolyTime m₁ P.G₀.encDesc encBits)
    (hpred : ComputableInPolyTime pred (encProd P.G₀.encDesc encBits) encBool)
    (hfreq : ∃ᶠ n in atTop,
      (∀ d ∈ (ProbComp.eval (gen n)).support, decodeDesc (P.G₀.encDesc d) = d) ∧
      (∀ d ∈ (ProbComp.eval (gen n)).support,
        isElemT (d, m₀ d) = true ∧ isElemT (d, m₁ d) = true) ∧
      (∀ d ∈ (ProbComp.eval (gen n)).support, ∀ z : P.GT.Carrier d,
        pred (d, P.GT.toFamily.add (d, P.GT.encode d z, m₀ d)) = false) ∧
      (∀ d ∈ (ProbComp.eval (gen n)).support, ∀ z : P.GT.Carrier d,
        pred (d, P.GT.toFamily.add (d, P.GT.encode d z, m₁ d)) = true)) :
    ¬ BBGWordSelectiveSecure P depth gen isElemT := fun hsec =>
  not_negligible_of_frequently_ge one_ne_zero
    (hfreq.mono fun n ⟨hDesc, helem, h0, h1⟩ =>
      (advantage_bbgUnsoundElemAdversary_eq_one P depth gen isElemT decodeDesc m₀ m₁ pred n
        hDesc helem h0 h1).symm.le)
    (hsec _ (isPPT_bbgUnsoundElemAdversary P hDescPoly hm₀ hm₁ hpred))

end Cslib.Crypto.BBGHIBE
