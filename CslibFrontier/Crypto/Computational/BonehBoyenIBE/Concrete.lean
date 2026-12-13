/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Efficiency
public import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete `(t, q, ε)` security, finite-control DBDH bounds, and refutations for `BB₁`

Packages the Boneh–Boyen `BB₁` selective-ID Decision BDH reduction of
`CslibFrontier.Crypto.Computational.BonehBoyenIBE.Security` and
`CslibFrontier.Crypto.Computational.BonehBoyenIBE.Efficiency` into concrete `(t, q, ε)` and
finite-control bounds ([BonehBoyen2004], [BonehShoup2023]):

* **Explicit stage input-length and `(t, q, ε)` advantage bounds**: `bb1ChooseInputLen`,
  `bb1GuessInputLen`, and `bb1ConcreteSlack q₁ q₂ n = (10 + 4 * (q₁ + q₂)) / 2 ^ n`, lifting
  explicit query caps (`advantage_bb1WordIBE_le_of_queryBounds`), native
  `ComputesOracleInTimeAndQueriesOn` `(t, q)` budgets
  (`advantage_bb1WordIBE_le_of_computesOracleInTimeAndQueriesOn`), and native
  `ComputesOracleInTimeOn` clocks (`advantage_bb1WordIBE_le_of_computesOracleInTimeOn`) with zero
  duplicated hybrid proofs.
* **Finite-control concrete DBDH and reduction runtime certificates**: `WithinDBDHControl`,
  `BB1ControlResources`, `WithinBB1ControlResources`, and
  `bb1WordIBE_indistinguishableWithin_of_control` (tracking caller-supplied finite-control DBDH
  bounds on `bb1SelectiveToDBDH`), explicit `ComputesInTimeOn` / `WithinDBDHControl`
  extraction for `bb1SelectiveToDBDH` (`exists_computesInTimeOn_bb1SelectiveToDBDH`,
  `exists_withinDBDHControl_bb1SelectiveToDBDH`), and finite-control asymptotic recovery
  (`ibeSelectiveOn_bb1WordIBE_of_controlWithin`, recovering `Encryption.IBESelectiveOn` directly
  from `bb1WordIBE_indistinguishableWithin_of_control` via
  `exists_withinDBDHControl_bb1SelectiveToDBDH`, alongside the separate DBDH recovery theorem
  `dbdh_of_controlWithin`).
* **Non-vacuous `< 1` slack regimes and `0`-query sharpness/refutation witnesses**: explicit `< 1`
  error regimes (`bb1ConcreteSlack_lt_one`) and a `0`-query uniform strict-PPT selective adversary
  `bb1ZeroQueryDLogAdversary` achieving exact advantage `1` whenever `G₁` generator exponents are
  efficiently decodable (`advantage_bb1ZeroQueryDLogAdversary_eq_one`), refuting concrete selective
  `Game.IndistinguishableWithin` below `1`
  (`not_bb1WordIBE_indistinguishableWithin_of_zeroQueryDLog`) and refuting `P.DecisionBDH` via
  `ibeSelectiveOn_bb1WordIBE` (`not_decisionBDH_of_zeroQueryDLog`).

## Main definitions

* `Cslib.Crypto.BonehBoyenIBE.bb1ConcreteSlack`: concrete `sampleExp` sampling slack
  `((10 + 4 * (q₁ + q₂) : ℕ) : ℝ≥0) / 2 ^ n`.
* `Cslib.Crypto.BonehBoyenIBE.bb1ChooseInputLen`,
  `Cslib.Crypto.BonehBoyenIBE.bb1GuessInputLen`: explicit encoded input-length envelopes for the
  adversary's `choose` and `guess` stages inside `bb1SelectiveToDBDH`.
* `Cslib.Crypto.BonehBoyenIBE.WithinDBDHControl`: finite-control concrete predicate for
  `PairingGroupFamily.DBDHDistinguisher` over `P.encDBDHInput`.
* `Cslib.Crypto.BonehBoyenIBE.BB1ControlResources`,
  `Cslib.Crypto.BonehBoyenIBE.WithinBB1ControlResources`,
  `Cslib.Crypto.BonehBoyenIBE.bb1ConcreteError`: concrete finite-control resource bundle,
  caller-supplied admissibility predicate, and error surface for `bb1WordIBE`.
* `Cslib.Crypto.BonehBoyenIBE.bb1ZeroQueryDLogAdversary`: `0`-query uniform strict-PPT selective
  adversary exploiting efficiently decodable `G₁` generator exponents.

## Main results

* `Cslib.Crypto.BonehBoyenIBE.advantage_bb1WordIBE_le_of_computesOracleInTimeAndQueriesOn`,
  `Cslib.Crypto.BonehBoyenIBE.advantage_bb1WordIBE_le_of_computesOracleInTimeOn`: concrete
  `(t, q, ε)` selective-to-DBDH advantage inequalities from native
  `ComputesOracleInTimeAndQueriesOn` and `ComputesOracleInTimeOn` certificates.
* `Cslib.Crypto.BonehBoyenIBE.exists_withinDBDHControl_bb1SelectiveToDBDH`,
  `Cslib.Crypto.BonehBoyenIBE.exists_computesInTimeOn_bb1SelectiveToDBDH`: explicit
  `WithinDBDHControl` and polynomial-clock `ComputesInTimeOn` runtime overhead certificates for
  `bb1SelectiveToDBDH`.
* `Cslib.Crypto.BonehBoyenIBE.bb1WordIBE_indistinguishableWithin_of_control`,
  `Cslib.Crypto.BonehBoyenIBE.dbdh_of_controlWithin`,
  `Cslib.Crypto.BonehBoyenIBE.ibeSelectiveOn_bb1WordIBE_of_controlWithin`: concrete
  finite-control IBE transfer and asymptotic recovery of `Encryption.IBESelectiveOn`.
* `Cslib.Crypto.BonehBoyenIBE.bb1ConcreteSlack_lt_one`,
  `Cslib.Crypto.BonehBoyenIBE.advantage_bb1ZeroQueryDLogAdversary_eq_one`,
  `Cslib.Crypto.BonehBoyenIBE.not_bb1WordIBE_indistinguishableWithin_of_zeroQueryDLog`,
  `Cslib.Crypto.BonehBoyenIBE.not_decisionBDH_of_zeroQueryDLog`: concrete `< 1` regime check and
  `0`-query sharpness/refutation witnesses.

## References

* [D. Boneh, X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004][BonehBoyen2004].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 3.11, 15.6.1–15.6.2 (pp. 645–650).
-/

public section

namespace Cslib.Crypto.BonehBoyenIBE

open Cslib Cslib.Crypto Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete slack, stage input-length envelopes, and native `(t, q)` bounds -/

/-- Concrete `sampleExp` sampling slack for `bb1WordIBE` at security parameter `n` with stage query
caps `(q₁, q₂)`: `2 * (5 + 2 * (q₁ + q₂)) / 2 ^ n = (10 + 4 * (q₁ + q₂)) / 2 ^ n`. -/
@[expose] noncomputable def bb1ConcreteSlack (q₁ q₂ n : ℕ) : ℝ≥0 :=
  ((10 + 4 * (q₁ + q₂) : ℕ) : ℝ≥0) / 2 ^ n

/-- Rewrites the split two-bit sampling slack of `advantage_bb1WordIBE_le_of_queryBounds` to
`bb1ConcreteSlack`. -/
theorem two_mul_bb1HalfSlack_eq (q₁ q₂ n : ℕ) :
    (((5 + 2 * (q₁ + q₂) : ℕ) : ℝ≥0) / 2 ^ n + ((5 + 2 * (q₁ + q₂) : ℕ) : ℝ≥0) / 2 ^ n) =
      bb1ConcreteSlack q₁ q₂ n := by
  simp only [bb1ConcreteSlack]
  push_cast
  ring

/-- `bb1ConcreteSlack` is strictly positive whenever `0 < 2 ^ n` (always true in `ℕ`). -/
theorem bb1ConcreteSlack_pos (q₁ q₂ n : ℕ) : 0 < bb1ConcreteSlack q₁ q₂ n := by
  unfold bb1ConcreteSlack
  positivity

/-- Concrete `< 1` regime criterion for `bb1ConcreteSlack`. -/
theorem bb1ConcreteSlack_lt_one {q₁ q₂ n : ℕ} (h : 10 + 4 * (q₁ + q₂) < 2 ^ n) :
    bb1ConcreteSlack q₁ q₂ n < 1 := by
  unfold bb1ConcreteSlack
  rw [div_lt_one (by positivity)]
  exact_mod_cast h

/-- Encoded input-length envelope passed to `A.choose` in `bb1WordIBE` / `bb1SelectiveToDBDH`
given target state length `≤ LT`, group-parameter encoding length `≤ LD`, `G₁` encoding length
`≤ LE₁`, and `G_T` encoding length `≤ LET`. -/
@[expose] def bb1ChooseInputLen (n LT LD LE₁ LET : ℕ) : ℕ :=
  2 * n + 1 + (2 * LT + 1 + (2 * LD + 1 + (2 * LE₁ + 1 + (2 * LE₁ + 1 + LET))))

/-- Encoded input-length envelope passed to `A.guess` given saved state length `≤ LO`, `G₁`
encoding length `≤ LE₁`, and `G_T` encoding length `≤ LET`. -/
@[expose] def bb1GuessInputLen (n LO LE₁ LET : ℕ) : ℕ :=
  2 * n + 1 + (2 * LO + 1 + (2 * LE₁ + 1 + (2 * LE₁ + 1 + LET)))

private theorem length_chooseInput_le (P : PairingGroupFamily) (n : ℕ) {LT LD LE₁ LET : ℕ}
    {d : P.G₀.Desc} {st : List Bool} {u₁ h₁ : P.G₁.Carrier d} {T : P.GT.Carrier d}
    (hst : st.length ≤ LT) (hd : (P.G₀.encDesc d).length ≤ LD)
    (hu : (P.G₁.encode d u₁).length ≤ LE₁) (hh : (P.G₁.encode d h₁).length ≤ LE₁)
    (hT : (P.GT.encode d T).length ≤ LET) :
    (encProd encUnary (encProd encBits encBits)
      (n, st, encBB1MPK P (d, P.G₁.encode d u₁, P.G₁.encode d h₁, P.GT.encode d T))).length ≤
      bb1ChooseInputLen n LT LD LE₁ LET := by
  dsimp only [bb1ChooseInputLen, encBB1MPK]
  enc_len

private theorem length_guessInput_le (P : PairingGroupFamily) (n : ℕ) {LO LE₁ LET : ℕ}
    {d : P.G₀.Desc} {st : List Bool} {c₀ c₁ : P.G₁.Carrier d} {c₂ : P.GT.Carrier d}
    (hst : st.length ≤ LO) (hc₀ : (P.G₁.encode d c₀).length ≤ LE₁)
    (hc₁ : (P.G₁.encode d c₁).length ≤ LE₁) (hc₂ : (P.GT.encode d c₂).length ≤ LET) :
    (Encryption.encGuessInput
      (n, st, encBB1CT (P.G₁.encode d c₀, P.G₁.encode d c₁, P.GT.encode d c₂))).length ≤
      bb1GuessInputLen n LO LE₁ LET := by
  dsimp only [bb1GuessInputLen, Encryption.encGuessInput, encBB1CT]
  enc_len

/-- **Concrete `(t, q, ε)` Decision BDH reduction bound from native
`ComputesOracleInTimeAndQueriesOn`**: tracks the exact `stepEnvelope`-bounded stage query counts
`(Q₁, Q₂)` induced by the explicit `bb1ChooseInputLen` and `bb1GuessInputLen` input-length formulas
without existential schedule unpacking. -/
theorem advantage_bb1WordIBE_le_of_computesOracleInTimeAndQueriesOn
    (P : PairingGroupFamily) {gen : ℕ → ProbComp P.G₀.Desc}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (n : ℕ)
    {LT LD LE₁ LET : ℕ} {t₁ q₁ t₂ q₂ : ℕ → ℕ}
    (hTarget : ∀ t ∈ (ProbComp.eval (A.target n)).support, t.2.length ≤ LT)
    (hGroup : ∀ d ∈ (ProbComp.eval (gen n)).support,
      (P.G₀.encDesc d).length ≤ LD ∧
        (∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ LE₁) ∧
        (∀ x : P.GT.Carrier d, (P.GT.encode d x).length ≤ LET))
    (hChoose : ComputesOracleInTimeAndQueriesOn (encProd encUnary (encProd encBits encBits))
      (Encryption.encChoiceOut encBits)
      (fun x => t₁ (encProd encUnary (encProd encBits encBits) x).length)
      (fun x => q₁ (encProd encUnary (encProd encBits encBits) x).length)
      (fun ⟨n, st, mpk⟩ => A.choose n st mpk))
    (hGuess : ComputesOracleInTimeAndQueriesOn Encryption.encGuessInput encBool
      (fun x => t₂ (Encryption.encGuessInput x).length)
      (fun x => q₂ (Encryption.encGuessInput x).length)
      (fun ⟨n, st, ct⟩ => A.guess n st ct)) :
    let I₁ := bb1ChooseInputLen n LT LD LE₁ LET
    let Q₁ := stepEnvelope q₁ I₁
    let LO := stepEnvelope t₁ I₁
    let Q₂ := stepEnvelope q₂ (bb1GuessInputLen n LO LE₁ LET)
    Game.advantage
      (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P isElemT) (bb1WordIBE P gen)
        A.toAdaptive.toPrivate false n))
      (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P isElemT) (bb1WordIBE P gen)
        A.toAdaptive.toPrivate true n)) ≤
      Game.advantage
          (P.dbdhRealGame (fun n => ProbComp.eval (gen n)) (bb1SelectiveToDBDH P isElemT A false) n)
          (P.dbdhRandomGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P isElemT A false) n) +
        Game.advantage
          (P.dbdhRealGame (fun n => ProbComp.eval (gen n)) (bb1SelectiveToDBDH P isElemT A true) n)
          (P.dbdhRandomGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P isElemT A true) n) +
        bb1ConcreteSlack Q₁ Q₂ n := by
  intro I₁ Q₁ LO Q₂
  have hbound := advantage_bb1WordIBE_le_of_queryBounds P hTsound A n Q₁ Q₂
    (fun d hd t ht u₁ h₁ T => by
      obtain ⟨hdLen, hE₁, hET⟩ := hGroup d hd
      have hlen := length_chooseInput_le P n (hTarget t ht) hdLen (hE₁ u₁) (hE₁ h₁) (hET T)
      exact (hChoose.2 (n, t.2, encBB1MPK P (d, P.G₁.encode d u₁, P.G₁.encode d h₁,
        P.GT.encode d T))).mono (le_stepEnvelope q₁ hlen))
    (fun d hd t ht u₁ h₁ T O out₁ hout _ _ c₀ c₁ c₂ => by
      obtain ⟨hdLen, hE₁, hET⟩ := hGroup d hd
      have hlen₁ := length_chooseInput_le P n (hTarget t ht) hdLen (hE₁ u₁) (hE₁ h₁) (hET T)
      have houtLen : (Encryption.encChoiceOut encBits out₁.1).length ≤
          t₁ (encProd encUnary (encProd encBits encBits) (n, t.2,
            encBB1MPK P (d, P.G₁.encode d u₁, P.G₁.encode d h₁, P.GT.encode d T))).length :=
        hChoose.1.length_le _ O [] out₁.2 (by simpa using hout)
      have hstLen : out₁.1.state.length ≤ LO :=
        (Encryption.encChoiceOut_state_length_le encBits out₁.1).trans
          (houtLen.trans (le_stepEnvelope t₁ hlen₁))
      have hlen₂ := length_guessInput_le P n hstLen (hE₁ c₀) (hE₁ c₁) (hET c₂)
      exact (hGuess.2 (n, out₁.1.state,
        encBB1CT (P.G₁.encode d c₀, P.G₁.encode d c₁, P.GT.encode d c₂))).mono
        (le_stepEnvelope q₂ hlen₂))
  rwa [two_mul_bb1HalfSlack_eq] at hbound

/-- **Concrete `(t, ε)` Decision BDH reduction bound from native `ComputesOracleInTimeOn` clocks
alone**: derives the stage query caps directly from `ComputesOracleInTimeOn.isQueryBounded` and
`ComputesInTimeOn.length_le`. -/
theorem advantage_bb1WordIBE_le_of_computesOracleInTimeOn
    (P : PairingGroupFamily) {gen : ℕ → ProbComp P.G₀.Desc}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (n : ℕ)
    {LD LE₁ LET : ℕ} {tTarget t₁ t₂ : ℕ → ℕ}
    (hTarget : ComputesInTimeOn encUnary (encProd encBits encBits)
      (fun k => tTarget (encUnary k).length) A.target)
    (hGroup : ∀ d ∈ (ProbComp.eval (gen n)).support,
      (P.G₀.encDesc d).length ≤ LD ∧
        (∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ LE₁) ∧
        (∀ x : P.GT.Carrier d, (P.GT.encode d x).length ≤ LET))
    (hChoose : ComputesOracleInTimeOn (encProd encUnary (encProd encBits encBits))
      (Encryption.encChoiceOut encBits)
      (fun x => t₁ (encProd encUnary (encProd encBits encBits) x).length)
      (fun ⟨n, st, mpk⟩ => A.choose n st mpk))
    (hGuess : ComputesOracleInTimeOn Encryption.encGuessInput encBool
      (fun x => t₂ (Encryption.encGuessInput x).length)
      (fun ⟨n, st, ct⟩ => A.guess n st ct)) :
    let I₁ := bb1ChooseInputLen n (tTarget n) LD LE₁ LET
    let Q₁ := stepEnvelope t₁ I₁
    let Q₂ := stepEnvelope t₂ (bb1GuessInputLen n Q₁ LE₁ LET)
    Game.advantage
      (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P isElemT) (bb1WordIBE P gen)
        A.toAdaptive.toPrivate false n))
      (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P isElemT) (bb1WordIBE P gen)
        A.toAdaptive.toPrivate true n)) ≤
      Game.advantage
          (P.dbdhRealGame (fun n => ProbComp.eval (gen n)) (bb1SelectiveToDBDH P isElemT A false) n)
          (P.dbdhRandomGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P isElemT A false) n) +
        Game.advantage
          (P.dbdhRealGame (fun n => ProbComp.eval (gen n)) (bb1SelectiveToDBDH P isElemT A true) n)
          (P.dbdhRandomGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P isElemT A true) n) +
        bb1ConcreteSlack Q₁ Q₂ n := by
  refine advantage_bb1WordIBE_le_of_computesOracleInTimeAndQueriesOn P hTsound A n
    (fun t ht => ?_) hGroup ⟨hChoose, fun _ => hChoose.isQueryBounded _⟩
    ⟨hGuess, fun _ => hGuess.isQueryBounded _⟩
  have hlen := hTarget.length_le n ht
  simp only [encUnary_apply, List.length_replicate] at hlen
  enc_len at hlen ⊢

/-! ### Finite-control DBDH predicates, reduction runtime certificates, and asymptotic recovery -/

/-- Finite-control concrete predicate on Decision BDH distinguishers over `P.encDBDHInput`. -/
abbrev WithinDBDHControl (P : PairingGroupFamily) (n : ℕ) (B : ControlProfile)
    (distinguisher : P.DBDHDistinguisher) : Prop :=
  WithinControlProfile P.encDBDHInput encBool n B fun x =>
    distinguisher x.secParam x.groupParameters x.leftZero x.leftOne x.rightZero x.thirdOne
      x.candidateTarget

/-- Recover asymptotic `PairingGroupFamily.DecisionBDH` from finite-control `WithinDBDHControl`
bounds that are negligible for every polynomially bounded step profile. -/
theorem dbdh_of_controlWithin {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDBDH : Game.IndistinguishableWithin (P.dbdhRealGame setup) (P.dbdhRandomGame setup)
      (WithinDBDHControl P) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    P.DecisionBDH setup := by
  intro D hD
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg b hb) fun n => hDBDH n b D (hw n)

/-- Finite-control and stage-query resource bundle for `bb1WordIBE` reductions. -/
structure BB1ControlResources where
  /-- Stage-1 (`choose`) key-oracle query bound. -/
  q₁ : ℕ
  /-- Stage-2 (`guess`) key-oracle query bound. -/
  q₂ : ℕ
  /-- Finite-control profile for the `bb1SelectiveToDBDH` reduction distinguishers. -/
  dbdh : ControlProfile

/-- Concrete selective-ID `BB₁` error bound from a Decision BDH error surface `εDBDH` and stage
query caps `(r.q₁, r.q₂)`. -/
@[expose] noncomputable def bb1ConcreteError (εDBDH : ℕ → ControlProfile → ℝ≥0) (n : ℕ)
    (r : BB1ControlResources) : ℝ≥0 :=
  2 * εDBDH n r.dbdh + bb1ConcreteSlack r.q₁ r.q₂ n

/-- Caller-supplied concrete admissibility predicate for a selective adversary `A` relative to
`BB1ControlResources`: caps `(q₁, q₂)` queries on supported master/challenge inputs and assumes
`WithinDBDHControl` directly on the constructed `bb1SelectiveToDBDH` distinguishers. -/
@[expose] def WithinBB1ControlResources (P : PairingGroupFamily)
    (gen : ℕ → ProbComp P.G₀.Desc) (isElemT : P.G₀.Desc × List Bool → Bool) (n : ℕ)
    (r : BB1ControlResources) (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) : Prop :=
  (∀ d ∈ (ProbComp.eval (gen n)).support,
    ∀ t ∈ (ProbComp.eval (A.target n)).support,
      ∀ (u₁ h₁ : P.G₁.Carrier d) (T : P.GT.Carrier d),
        (A.choose n t.2
          (encBB1MPK P (d, P.G₁.encode d u₁, P.G₁.encode d h₁, P.GT.encode d T))).IsQueryBounded
          r.q₁) ∧
    (∀ d ∈ (ProbComp.eval (gen n)).support,
      ∀ t ∈ (ProbComp.eval (A.target n)).support,
        ∀ (u₁ h₁ : P.G₁.Carrier d) (T : P.GT.Carrier d)
          (O : Unit × List Bool → List (List Bool) → PMF (List Bool × List (List Bool))) out₁,
          out₁ ∈ (ProbOracleComp.runWith O (A.choose n t.2
            (encBB1MPK P (d, P.G₁.encode d u₁, P.G₁.encode d h₁, P.GT.encode d T))) []).support →
          isElemT (d, out₁.1.msg₀) = true → isElemT (d, out₁.1.msg₁) = true →
          ∀ (c₀ c₁ : P.G₁.Carrier d) (c₂ : P.GT.Carrier d),
            (A.guess n out₁.1.state
              (encBB1CT (P.G₁.encode d c₀, P.G₁.encode d c₁, P.GT.encode d c₂))).IsQueryBounded
              r.q₂) ∧
    (∀ bit, WithinDBDHControl P n r.dbdh (bb1SelectiveToDBDH P isElemT A bit))

/-- **Concrete finite-control selective-ID bound for `bb1WordIBE`**. -/
theorem bb1WordIBE_indistinguishableWithin_of_control
    (P : PairingGroupFamily) {gen : ℕ → ProbComp P.G₀.Desc}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    {εDBDH : ℕ → ControlProfile → ℝ≥0}
    (hDBDH : Game.IndistinguishableWithin
      (P.dbdhRealGame fun n => ProbComp.eval (gen n))
      (P.dbdhRandomGame fun n => ProbComp.eval (gen n)) (WithinDBDHControl P) εDBDH) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P isElemT) (bb1WordIBE P gen)
        A.toAdaptive.toPrivate false n))
      (fun A n => ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P isElemT) (bb1WordIBE P gen)
        A.toAdaptive.toPrivate true n))
      (WithinBB1ControlResources P gen isElemT)
      (bb1ConcreteError εDBDH) := by
  intro n r A ⟨hq₁, hq₂, hdb⟩
  have hbound := advantage_bb1WordIBE_le_of_queryBounds P hTsound A n r.q₁ r.q₂ hq₁ hq₂
  have hd0 := hDBDH n r.dbdh _ (hdb false)
  have hd1 := hDBDH n r.dbdh _ (hdb true)
  rw [two_mul_bb1HalfSlack_eq] at hbound
  dsimp only [bb1ConcreteError]
  exact hbound.trans (by calc
    _ ≤ εDBDH n r.dbdh + εDBDH n r.dbdh + bb1ConcreteSlack r.q₁ r.q₂ n :=
      add_le_add (add_le_add hd0 hd1) le_rfl
    _ = 2 * εDBDH n r.dbdh + bb1ConcreteSlack r.q₁ r.q₂ n := by ring)

/-- Every uniform strict-PPT selective adversary `A` and polynomial-time `isElemT` yield one
polynomially bounded finite-control `ControlProfile` covering `bb1SelectiveToDBDH P isElemT A bit`
for both `bit ∈ {false, true}` across all `n`. -/
theorem exists_withinDBDHControl_bb1SelectiveToDBDH
    (P : PairingGroupFamily) {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n bit, WithinDBDHControl P n B (bb1SelectiveToDBDH P isElemT A bit) := by
  obtain ⟨b₀, hb₀, hw₀⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_bb1SelectiveToDBDH P hT hA false)
  obtain ⟨b₁, hb₁, hw₁⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_bb1SelectiveToDBDH P hT hA true)
  let B : ControlProfile :=
    ⟨max b₀.tapes b₁.tapes, max b₀.states b₁.states, fun m => b₀.profile m + b₁.profile m⟩
  refine ⟨B, hb₀.add hb₁, fun n bit => ?_⟩
  cases bit
  · exact (hw₀ n).mono (le_max_left _ _) (le_max_left _ _) fun _ => Nat.le_add_right _ _
  · exact (hw₁ n).mono (le_max_right _ _) (le_max_right _ _) fun _ => Nat.le_add_left _ _

/-- Explicit polynomial `ComputesInTimeOn` runtime overhead certificate for `bb1SelectiveToDBDH`
covering both challenge bits `bit ∈ {false, true}`. -/
theorem exists_computesInTimeOn_bb1SelectiveToDBDH
    (P : PairingGroupFamily) {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    ∃ c d : ℕ, ∀ bit : Bool,
      ComputesInTimeOn P.encDBDHInput encBool
        (fun x => c * ((P.encDBDHInput x).length + 1) ^ d)
        (fun x => bb1SelectiveToDBDH P isElemT A bit x.secParam x.groupParameters x.leftZero
          x.leftOne x.rightZero x.thirdOne x.candidateTarget) := by
  obtain ⟨T₀, hT₀, hc₀⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp (isPPT_bb1SelectiveToDBDH P hT hA false)
  obtain ⟨T₁, hT₁, hc₁⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp (isPPT_bb1SelectiveToDBDH P hT hA true)
  obtain ⟨c₀, d₀, hle₀⟩ := hT₀.exists_le
  obtain ⟨c₁, d₁, hle₁⟩ := hT₁.exists_le
  refine ⟨max c₀ c₁, max d₀ d₁, fun bit => ?_⟩
  cases bit
  · refine hc₀.mono fun x => (hle₀ _).trans ?_
    exact Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  · refine hc₁.mono fun x => (hle₁ _).trans ?_
    exact Nat.mul_le_mul (le_max_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))

private theorem exists_poly_bb1QueryBounds
    (P : PairingGroupFamily) {gen : ℕ → ProbComp P.G₀.Desc}
    (hgen : IsPPTOn encUnary P.G₀.encDesc gen)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    ∃ Q₁ Q₂ : ℕ → ℕ, PolynomiallyBounded Q₁ ∧ PolynomiallyBounded Q₂ ∧
      ∀ n,
        (∀ d ∈ (ProbComp.eval (gen n)).support,
          ∀ t ∈ (ProbComp.eval (A.target n)).support,
            ∀ (u₁ h₁ : P.G₁.Carrier d) (T : P.GT.Carrier d),
              (A.choose n t.2
                (encBB1MPK P (d, P.G₁.encode d u₁, P.G₁.encode d h₁,
                  P.GT.encode d T))).IsQueryBounded (Q₁ n)) ∧
        (∀ d ∈ (ProbComp.eval (gen n)).support,
          ∀ t ∈ (ProbComp.eval (A.target n)).support,
            ∀ (u₁ h₁ : P.G₁.Carrier d) (T : P.GT.Carrier d)
              (O : Unit × List Bool → List (List Bool) → PMF (List Bool × List (List Bool))) out₁,
              out₁ ∈ (ProbOracleComp.runWith O (A.choose n t.2
                (encBB1MPK P (d, P.G₁.encode d u₁, P.G₁.encode d h₁,
                  P.GT.encode d T))) []).support →
              isElemT (d, out₁.1.msg₀) = true → isElemT (d, out₁.1.msg₁) = true →
              ∀ (c₀ c₁ : P.G₁.Carrier d) (c₂ : P.GT.Carrier d),
                (A.guess n out₁.1.state
                  (encBB1CT (P.G₁.encode d c₀, P.G₁.encode d c₁,
                    P.GT.encode d c₂))).IsQueryBounded (Q₂ n)) := by
  obtain ⟨cG, kG, hG⟩ := hgen.length_le
  obtain ⟨cT, kT, hTl⟩ := hA.target.length_le
  obtain ⟨c₁, k₁, hq₁⟩ := hA.choose.query_bounds
  obtain ⟨c₂, k₂, hq₂⟩ := hA.guess.query_bounds
  obtain ⟨cO, kO, hO⟩ := hA.choose.length_le
  obtain ⟨cE, kE, hE⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨cF, kF, hF⟩ := P.GT.toFamily.exists_length_encode_le
  let LD : ℕ → ℕ := fun n => cG * (n + 1) ^ kG
  let EL : ℕ → ℕ := fun L => cE * (L + 1) ^ kE + cF * (L + 1) ^ kF
  let LT : ℕ → ℕ := fun n => cT * (n + 1) ^ kT
  let I₁ : ℕ → ℕ := fun n => bb1ChooseInputLen n (LT n) (LD n) (EL (LD n)) (EL (LD n))
  let O₁ : ℕ → ℕ := fun n => cO * (I₁ n + 1) ^ kO
  let I₂ : ℕ → ℕ := fun n => bb1GuessInputLen n (O₁ n) (EL (LD n)) (EL (LD n))
  let Q₁ : ℕ → ℕ := fun n => c₁ * (I₁ n + 1) ^ k₁
  let Q₂ : ℕ → ℕ := fun n => c₂ * (I₂ n + 1) ^ k₂
  have hEmono {a b : ℕ} (h : a ≤ b) : EL a ≤ EL b := by dsimp only [EL]; gcongr
  have hQ₁poly : PolynomiallyBounded Q₁ := by
    dsimp only [Q₁, I₁, bb1ChooseInputLen, LT, LD, EL]; fun_prop
  have hQ₂poly : PolynomiallyBounded Q₂ := by
    dsimp only [Q₂, I₂, bb1GuessInputLen, O₁, I₁, bb1ChooseInputLen, LT, LD, EL]; fun_prop
  refine ⟨Q₁, Q₂, hQ₁poly, hQ₂poly, fun n => ⟨fun d hd t ht u₁ h₁ T => ?_,
      fun d hd t ht u₁ h₁ T O out₁ hout _ _ c₀ c₁ c₂ => ?_⟩⟩
  · have hdLen : (P.G₀.encDesc d).length ≤ LD n := by simpa [LD] using hG n d hd
    have htLen : t.2.length ≤ LT n := by
      have := hTl n t ht
      dsimp only [LT]; enc_len at this ⊢
    have hlen := length_chooseInput_le P n htLen hdLen
      ((hE d u₁).trans ((Nat.le_add_right _ _).trans (hEmono hdLen)))
      ((hE d h₁).trans ((Nat.le_add_right _ _).trans (hEmono hdLen)))
      ((hF d T).trans ((Nat.le_add_left _ _).trans (hEmono hdLen)))
    exact (hq₁ (n, t.2, encBB1MPK P (d, P.G₁.encode d u₁, P.G₁.encode d h₁,
      P.GT.encode d T))).1.mono (by dsimp only [Q₁, I₁]; gcongr)
  · have hdLen : (P.G₀.encDesc d).length ≤ LD n := by simpa [LD] using hG n d hd
    have htLen : t.2.length ≤ LT n := by
      have := hTl n t ht
      dsimp only [LT]; enc_len at this ⊢
    have hlen₁ := length_chooseInput_le P n htLen hdLen
      ((hE d u₁).trans ((Nat.le_add_right _ _).trans (hEmono hdLen)))
      ((hE d h₁).trans ((Nat.le_add_right _ _).trans (hEmono hdLen)))
      ((hF d T).trans ((Nat.le_add_left _ _).trans (hEmono hdLen)))
    have houtLen : (Encryption.encChoiceOut encBits out₁.1).length ≤ O₁ n :=
      (hO (n, t.2, encBB1MPK P (d, P.G₁.encode d u₁, P.G₁.encode d h₁, P.GT.encode d T))
        (List (List Bool)) O [] out₁.2 out₁.1 (by simpa using hout)).trans
        (by dsimp only [O₁, I₁]; gcongr)
    have hstLen : out₁.1.state.length ≤ O₁ n :=
      (Encryption.encChoiceOut_state_length_le encBits out₁.1).trans houtLen
    have hlen₂ := length_guessInput_le P n hstLen
      ((hE d c₀).trans ((Nat.le_add_right _ _).trans (hEmono hdLen)))
      ((hE d c₁).trans ((Nat.le_add_right _ _).trans (hEmono hdLen)))
      ((hF d c₂).trans ((Nat.le_add_left _ _).trans (hEmono hdLen)))
    exact (hq₂ (n, out₁.1.state, encBB1CT (P.G₁.encode d c₀, P.G₁.encode d c₁,
      P.GT.encode d c₂))).1.mono (by dsimp only [Q₂, I₂]; gcongr)

/-- **Asymptotic recovery from concrete finite-control DBDH**: whenever concrete DBDH advantage
against `WithinDBDHControl P` is negligible along every polynomially bounded `ControlProfile`,
`bb1WordIBE_indistinguishableWithin_of_control` recovers `Encryption.IBESelectiveOn`. -/
theorem ibeSelectiveOn_bb1WordIBE_of_controlWithin
    (P : PairingGroupFamily) {gen : ℕ → ProbComp P.G₀.Desc}
    (hgen : IsPPTOn encUnary P.G₀.encDesc gen)
    {εDBDH : ℕ → ControlProfile → ℝ≥0}
    (hDBDH : Game.IndistinguishableWithin
      (P.dbdhRealGame fun n => ProbComp.eval (gen n))
      (P.dbdhRandomGame fun n => ProbComp.eval (gen n)) (WithinDBDHControl P) εDBDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => εDBDH n B)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d)) :
    Encryption.IBESelectiveOn (bb1Valid P isElemT) encBits (bb1WordIBE P gen) := by
  have hconc := bb1WordIBE_indistinguishableWithin_of_control P hTsound hDBDH
  intro A hA
  obtain ⟨B, hBpoly, hB⟩ := exists_withinDBDHControl_bb1SelectiveToDBDH P hT hA
  obtain ⟨Q₁, Q₂, hQ₁poly, hQ₂poly, hQ⟩ :=
    exists_poly_bb1QueryBounds P hgen (isElemT := isElemT) hA
  have hslack : Negligible fun n => bb1ConcreteSlack (Q₁ n) (Q₂ n) n := by
    dsimp only [bb1ConcreteSlack]
    negligible
  refine negligible_of_le (((hneg B hBpoly).const_mul 2).add hslack) fun n => ?_
  exact hconc n ⟨Q₁ n, Q₂ n, B⟩ A ⟨(hQ n).1, (hQ n).2, hB n⟩

/-! ### `0`-query uniform strict-PPT sharpness and refutation witnesses -/

/-- A `0`-query selective adversary exploiting any deterministic `G₁`-exponent extractor
`decodeG1Exp` and MPK word decoder `decodeMPK`: it targets `encNat 0`, saves `mpk` in its state,
chooses `(m₀ d, m₁ d)`, extracts `(d, _, _, T)` and `(c₀, _, c₂)`, computes
`P.GT.add (d, P.GT.smul (d, decodeG1Exp (d, c₀), T), m₁ d)`, and outputs `c₂ == expected`. -/
@[expose] def bb1ZeroQueryDLogAdversary (P : PairingGroupFamily)
    (decodeMPK : List Bool → P.G₀.Desc × List Bool × List Bool × List Bool)
    (m₀ m₁ : P.G₀.Desc → List Bool)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) :
    Encryption.SelectiveIBEAdversaryOf (List Bool) where
  target _ := pure (encNat 0, [])
  choose _ _ mpk :=
    let d := (decodeMPK mpk).1
    pure ⟨⟨m₀ d, m₁ d⟩, mpk⟩
  guess _ mpk ct :=
    let (d, _, _, T) := decodeMPK mpk
    let (c₀, _, c₂) := (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode ct
    let expected := P.GT.add (d, P.GT.smul (d, decodeG1Exp (d, c₀), T), m₁ d)
    pure (c₂ == expected)

/-- `bb1ZeroQueryDLogAdversary` makes `0` key-oracle queries in both stages. -/
theorem isQueryBounded_bb1ZeroQueryDLogAdversary (P : PairingGroupFamily)
    (decodeMPK : List Bool → P.G₀.Desc × List Bool × List Bool × List Bool)
    (m₀ m₁ : P.G₀.Desc → List Bool) (decodeG1Exp : P.G₀.Desc × List Bool → ℕ)
    (n : ℕ) (st mpk ct : List Bool) :
    ((bb1ZeroQueryDLogAdversary P decodeMPK m₀ m₁ decodeG1Exp).choose n st mpk).IsQueryBounded 0 ∧
      ((bb1ZeroQueryDLogAdversary P decodeMPK m₀ m₁ decodeG1Exp).guess n st ct).IsQueryBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩

/-- `bb1ZeroQueryDLogAdversary` is uniform strict (oracle) PPT whenever `decodeMPK`, `m₀`, `m₁`,
and `decodeG1Exp` are computable in polynomial time. -/
theorem isPPT_bb1ZeroQueryDLogAdversary (P : PairingGroupFamily)
    {decodeMPK : List Bool → P.G₀.Desc × List Bool × List Bool × List Bool}
    {m₀ m₁ : P.G₀.Desc → List Bool} {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hMPK : ComputableInPolyTime decodeMPK encBits
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
    (hm₀ : ComputableInPolyTime m₀ P.G₀.encDesc encBits)
    (hm₁ : ComputableInPolyTime m₁ P.G₀.encDesc encBits)
    (hExp : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat) :
    (bb1ZeroQueryDLogAdversary P decodeMPK m₀ m₁ decodeG1Exp).IsPPT encBits where
  target := by realize_ppt [bb1ZeroQueryDLogAdversary]
  choose :=
    let hmpk : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => (decodeMPK x.2.2).1)
        (encProd encUnary (encProd encBits encBits)) P.G₀.encDesc :=
      (hMPK.comp ComputableInPolyTime.id'.snd'.snd').fst'
    let hmsg : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool =>
          (⟨m₀ (decodeMPK x.2.2).1, m₁ (decodeMPK x.2.2).1⟩ : MessagePair (List Bool)))
        (encProd encUnary (encProd encBits encBits)) (encMessagePair encBits) :=
      ((hm₀.comp hmpk).prod (hm₁.comp hmpk)).of_enc_eq fun _ => rfl
    ((Encryption.encChoiceOut_mk_polyTime encBits hmsg
      (ComputableInPolyTime.id'.snd'.snd')).of_enc_eq fun _ => rfl).isOraclePPTOn
  guess := by
    have _ : ComputableInPolyTime
        (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode encBits
        (encProd encBits (encProd encBits encBits)) :=
      (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).computableInPolyTime
    realize_ppt [bb1ZeroQueryDLogAdversary]

private theorem eval_bb1ZeroQueryDLogAdversary_ct
    (P : PairingGroupFamily) {d : P.G₀.Desc} {a b δ : ℕ}
    {m₀ m₁ : P.G₀.Desc → List Bool} {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    {x₀ x₁ : P.GT.Carrier d} (hxne : x₀ ≠ x₁)
    (hx₀ : m₀ d = P.GT.encode d x₀) (hx₁ : m₁ d = P.GT.encode d x₁) (bit : Bool) (s : ℕ) :
    let mpk := bb1MPKOf P ⟨(a : ZMod (P.G₀.order d)), (b : ZMod (P.G₀.order d)),
      (δ : ZMod (P.G₀.order d))⟩
    let ct := encBB1CT (P.G₁.encode d ((s : ZMod (P.G₀.order d)) • P.G₁.generator d),
      P.G₁.encode d ((s : ZMod (P.G₀.order d)) •
        ((ofBits (encNat 0) : ZMod (P.G₀.order d)) • mpk.u₁ + mpk.h₁)),
      P.GT.add (d, P.GT.encode d ((s : ZMod (P.G₀.order d)) • mpk.targetT),
        if bit then m₁ d else m₀ d))
    let decCT := (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode ct
    (decCT.2.2 == P.GT.add (d, P.GT.encode d ((decodeG1Exp (d, decCT.1) : ZMod (P.G₀.order d)) •
      mpk.targetT), m₁ d)) = bit := by
  intro mpk ct decCT
  have hdecCT : decCT = (P.G₁.encode d ((s : ZMod (P.G₀.order d)) • P.G₁.generator d),
      P.G₁.encode d ((s : ZMod (P.G₀.order d)) •
        ((ofBits (encNat 0) : ZMod (P.G₀.order d)) • mpk.u₁ + mpk.h₁)),
      P.GT.add (d, P.GT.encode d ((s : ZMod (P.G₀.order d)) • mpk.targetT),
        if bit then m₁ d else m₀ d)) :=
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode_enc _
  dsimp only [decCT] at hdecCT ⊢
  rw [hdecCT]
  dsimp only
  rw [hExp d (s : ZMod (P.G₀.order d))]
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, hx₀, hx₁, P.GT.add_encode]
    have hne : P.GT.encode d ((s : ZMod (P.G₀.order d)) • mpk.targetT + x₀) ≠
        P.GT.encode d ((s : ZMod (P.G₀.order d)) • mpk.targetT + x₁) :=
      fun h => hxne (add_left_cancel ((P.GT.encode_injective d) h))
    rw [beq_eq_false_iff_ne.2 hne]
  · simp only [↓reduceIte, hx₁, P.GT.add_encode, beq_self_eq_true]

private theorem eval_bb1ZeroQueryDLogAdversary
    (P : PairingGroupFamily) (gen : ℕ → ProbComp P.G₀.Desc)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    {decodeMPK : List Bool → P.G₀.Desc × List Bool × List Bool × List Bool}
    (hMPK : ∀ d u₁ h₁ T, decodeMPK (encBB1MPK P (d, u₁, h₁, T)) = (d, u₁, h₁, T))
    {m₀ m₁ : P.G₀.Desc → List Bool}
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (n : ℕ)
    (hmValid : ∀ d ∈ (ProbComp.eval (gen n)).support,
      isElemT (d, m₀ d) = true ∧ isElemT (d, m₁ d) = true)
    (hmGt : ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∃ x₀ x₁ : P.GT.Carrier d, x₀ ≠ x₁ ∧ m₀ d = P.GT.encode d x₀ ∧ m₁ d = P.GT.encode d x₁)
    (bit : Bool) :
    ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P isElemT) (bb1WordIBE P gen)
        (bb1ZeroQueryDLogAdversary P decodeMPK m₀ m₁ decodeG1Exp).toAdaptive.toPrivate bit n) =
      PMF.pure bit := by
  rw [Encryption.eval_privateIBEGameOn_toAdaptive]
  simp only [bb1ZeroQueryDLogAdversary, ProbComp.eval_pure, PMF.pure_bind,
    OracleComp.run_interpret_pure, ProbComp.eval_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  obtain ⟨d, a, b, δ, hkeysEq, _⟩ := bb1WordIBE_correct P gen n keys hkeys
  have hd : d ∈ (ProbComp.eval (gen n)).support := by
    simp only [bb1WordIBE, ProbComp.eval_bind, ProbComp.eval_pure] at hkeys
    supp_cases hkeys with ⟨d', hd', a', -, b', -, δ', -, hEq⟩
    rw [hkeysEq] at hEq
    cases congrArg Prod.fst ((encBB1MSK P).injective (congrArg Prod.snd hEq))
    exact hd'
  obtain ⟨hm₀v, hm₁v⟩ := hmValid d hd
  obtain ⟨x₀, x₁, hxne, hx₀, hx₁⟩ := hmGt d hd
  have hdecMPK : decodeMPK (bb1MPKWord P d a b δ) =
      (d, P.G₁.encode d (bb1MPKOf P ⟨(a : ZMod (P.G₀.order d)), (b : ZMod (P.G₀.order d)),
        (δ : ZMod (P.G₀.order d))⟩).u₁,
        P.G₁.encode d (bb1MPKOf P ⟨(a : ZMod (P.G₀.order d)), (b : ZMod (P.G₀.order d)),
        (δ : ZMod (P.G₀.order d))⟩).h₁,
        P.GT.encode d (bb1MPKOf P ⟨(a : ZMod (P.G₀.order d)), (b : ZMod (P.G₀.order d)),
        (δ : ZMod (P.G₀.order d))⟩).targetT) :=
    hMPK d _ _ _
  have hvalid : bb1Valid P isElemT n (bb1MPKWord P d a b δ) (encNat 0, m₀ d) (encNat 0, m₁ d) =
      true := by
    have h0 : isCanonicalIdWord (P.G₀.order d) (encNat 0) = true := by
      simpa only [ZMod.val_zero] using isCanonicalIdWord_encNat_val (q := P.G₀.order d) 0
    simp only [bb1Valid, bb1MPKWord, Function.partialInv_left (encBB1MPK P).injective,
      beq_self_eq_true, h0, hm₀v, hm₁v, Bool.and_self]
  rw [hkeysEq]
  dsimp only
  rw [hdecMPK, hvalid]
  simp only [ite_true, bb1WordIBE, bb1MPKWord,
    Function.partialInv_left (encBB1MPK P).injective, ProbComp.eval_map, ProbComp.eval_bind,
    PMF.bind_map, bb1EncryptWord, P.G₁.smul_encode, P.G₁.add_encode, P.GT.smul_encode]
  refine PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
  simp only [ProbComp.eval_pure, PMF.pure_bind, List.contains_nil, Bool.not_false,
    Bool.and_true, Function.comp_def]
  rw [eval_bb1ZeroQueryDLogAdversary_ct P hExp hxne hx₀ hx₁ bit s]

/-- `bb1ZeroQueryDLogAdversary` achieves exact selective advantage `1`. -/
theorem advantage_bb1ZeroQueryDLogAdversary_eq_one
    (P : PairingGroupFamily) (gen : ℕ → ProbComp P.G₀.Desc)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    {decodeMPK : List Bool → P.G₀.Desc × List Bool × List Bool × List Bool}
    (hMPK : ∀ d u₁ h₁ T, decodeMPK (encBB1MPK P (d, u₁, h₁, T)) = (d, u₁, h₁, T))
    {m₀ m₁ : P.G₀.Desc → List Bool}
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (n : ℕ)
    (hmValid : ∀ d ∈ (ProbComp.eval (gen n)).support,
      isElemT (d, m₀ d) = true ∧ isElemT (d, m₁ d) = true)
    (hmGt : ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∃ x₀ x₁ : P.GT.Carrier d, x₀ ≠ x₁ ∧ m₀ d = P.GT.encode d x₀ ∧ m₁ d = P.GT.encode d x₁) :
    Game.advantage
      (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P isElemT) (bb1WordIBE P gen)
        (bb1ZeroQueryDLogAdversary P decodeMPK m₀ m₁ decodeG1Exp).toAdaptive.toPrivate false n))
      (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P isElemT) (bb1WordIBE P gen)
        (bb1ZeroQueryDLogAdversary P decodeMPK m₀ m₁ decodeG1Exp).toAdaptive.toPrivate true n)) =
      1 := by
  rw [eval_bb1ZeroQueryDLogAdversary P gen hMPK hExp n hmValid hmGt false,
    eval_bb1ZeroQueryDLogAdversary P gen hMPK hExp n hmValid hmGt true]
  simp [Game.succProbability]

/-- Any concrete resource predicate `Within` admitting `bb1ZeroQueryDLogAdversary` at `(n, r)`
cannot satisfy `Game.IndistinguishableWithin` below `1`. -/
theorem not_bb1WordIBE_indistinguishableWithin_of_zeroQueryDLog
    (P : PairingGroupFamily) (gen : ℕ → ProbComp P.G₀.Desc)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    {decodeMPK : List Bool → P.G₀.Desc × List Bool × List Bool × List Bool}
    (hMPK : ∀ d u₁ h₁ T, decodeMPK (encBB1MPK P (d, u₁, h₁, T)) = (d, u₁, h₁, T))
    {m₀ m₁ : P.G₀.Desc → List Bool}
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    {Resource : Type*}
    {Within : ℕ → Resource → Encryption.SelectiveIBEAdversaryOf (List Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hW : Within n r (bb1ZeroQueryDLogAdversary P decodeMPK m₀ m₁ decodeG1Exp))
    (hmValid : ∀ d ∈ (ProbComp.eval (gen n)).support,
      isElemT (d, m₀ d) = true ∧ isElemT (d, m₁ d) = true)
    (hmGt : ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∃ x₀ x₁ : P.GT.Carrier d, x₀ ≠ x₁ ∧ m₀ d = P.GT.encode d x₀ ∧ m₁ d = P.GT.encode d x₁)
    (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P isElemT) (bb1WordIBE P gen)
        A.toAdaptive.toPrivate false k))
      (fun A k => ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P isElemT) (bb1WordIBE P gen)
        A.toAdaptive.toPrivate true k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r
    (bb1ZeroQueryDLogAdversary P decodeMPK m₀ m₁ decodeG1Exp) hW (by
      rwa [advantage_bb1ZeroQueryDLogAdversary_eq_one P gen hMPK hExp n hmValid hmGt])

/-- Asymptotic Decision BDH refutation via `ibeSelectiveOn_bb1WordIBE` and
`advantage_bb1ZeroQueryDLogAdversary_eq_one`: any efficient `G₁` exponent decoder refutes
`P.DecisionBDH` when `gen` is PPT. -/
theorem not_decisionBDH_of_zeroQueryDLog
    (P : PairingGroupFamily) {gen : ℕ → ProbComp P.G₀.Desc}
    (hgen : IsPPTOn encUnary P.G₀.encDesc gen)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    {decodeMPK : List Bool → P.G₀.Desc × List Bool × List Bool × List Bool}
    (hMPKpoly : ComputableInPolyTime decodeMPK encBits
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
    (hMPK : ∀ d u₁ h₁ T, decodeMPK (encBB1MPK P (d, u₁, h₁, T)) = (d, u₁, h₁, T))
    {m₀ m₁ : P.G₀.Desc → List Bool}
    (hm₀poly : ComputableInPolyTime m₀ P.G₀.encDesc encBits)
    (hm₁poly : ComputableInPolyTime m₁ P.G₀.encDesc encBits)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (hmValid : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      isElemT (d, m₀ d) = true ∧ isElemT (d, m₁ d) = true)
    (hmGt : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∃ x₀ x₁ : P.GT.Carrier d, x₀ ≠ x₁ ∧ m₀ d = P.GT.encode d x₀ ∧ m₁ d = P.GT.encode d x₁) :
    ¬ P.DecisionBDH fun n => ProbComp.eval (gen n) := by
  intro hDBDH
  have hSel := ibeSelectiveOn_bb1WordIBE P hgen hDBDH hT hTsound
  have hAdvPPT := isPPT_bb1ZeroQueryDLogAdversary P hMPKpoly hm₀poly hm₁poly hExpPoly
  refine not_negligible_const (c := 1) one_ne_zero ?_
  refine (hSel _ hAdvPPT).congr fun n => ?_
  exact advantage_bb1ZeroQueryDLogAdversary_eq_one P gen hMPK hExp n (hmValid n) (hmGt n)

end Cslib.Crypto.BonehBoyenIBE
