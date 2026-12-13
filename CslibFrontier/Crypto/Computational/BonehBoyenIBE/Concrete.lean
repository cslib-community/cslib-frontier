/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.BonehBoyenIBE
public import CslibFrontier.Crypto.Computational.Pairing.ControlConcrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Efficiency
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Security
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete `(t, q, ε)` bounds, conditional reduction steps, and refutations for `BB₁`

Packages the Boneh–Boyen `BB₁` selective-ID Decision BDH reduction of
`CslibFrontier.Crypto.Computational.BonehBoyenIBE.Security` and
`CslibFrontier.Crypto.Computational.BonehBoyenIBE.Efficiency` into concrete `(t, q, ε)`
inequalities, conditional algebraic reduction steps, finite-control Decision BDH certificates,
and `0`-query sharpness/refutation witnesses ([BonehBoyen2004], [BonehShoup2023]):

## Scope and honest caveats

* This module is an **unregistered development step** after `[BonehBoyen2004]` (the primary
  EUROCRYPT 2004 PDF was not inspected locally, so no internal section or theorem locators are
  asserted; full adaptive/symmetric-pairing verification and theorem-level source registration
  remain tracked in `#5739`).
* `bb1WordIBE_indistinguishableWithin_of_reduction_within` is a **conditional algebraic helper
  step**—not a self-contained concrete security reduction—taking caller-supplied resource
  predicates `{Within, WithinDBDH}`, stage query-bound admissibility `hqueries`, and explicit
  reduction admissibility `hwithin` directly on the constructed distinguishers
  `bb1SelectiveToDBDH` without deriving a concrete control-profile overhead map from the
  adversary's stages (`#4088`, `#5285`, `#5739`, matching
  `CslibFrontier/Crypto/Computational/SchnorrEavesdrop/Concrete.lean` and
  `CslibFrontier/Crypto/Computational/PseudorandomFunction/ToPRGConcrete.lean`). Subject to
  `#5285`, predicates `Within` / `WithinDBDH` that omit finite-control state count, work-tape
  count, transition-table size, or description-size bounds permit per-parameter lookup witnesses
  under pointwise `Game.IndistinguishableWithin`.
* `exists_withinDBDHControl_bb1SelectiveToDBDH` unpacks asymptotic `isPPT_bb1SelectiveToDBDH`
  existentially rather than computing an explicit overhead function from adversary resources.

## Main additions

* **Explicit stage input-length and `(t, q, ε)` advantage bounds**: `bb1ChooseInputLen`,
  `bb1GuessInputLen`, and `bb1ConcreteSlack q₁ q₂ n = (10 + 4 * (q₁ + q₂)) / 2 ^ n`, lifting
  explicit query caps (`advantage_bb1WordIBE_le_of_queryBounds`), stage-1
  `ComputesOracleInTimeAndQueriesOn` plus stage-2 query bounds
  (`advantage_bb1WordIBE_le_of_computesOracleInTimeAndQueriesOn`), and native
  `ComputesOracleInTimeOn` clocks (`advantage_bb1WordIBE_le_of_computesOracleInTimeOn`) with zero
  duplicated hybrid proofs.
* **Conditional algebraic helper step & asymptotic recovery**: `WithinBB1QueryBounds` (adversary
  stage query caps without constructed-reduction premises),
  `bb1WordIBE_indistinguishableWithin_of_reduction_within`, existential finite-control extraction
  `exists_withinDBDHControl_bb1SelectiveToDBDH` from `isPPT_bb1SelectiveToDBDH`, and asymptotic
  recovery `ibeSelectiveOn_bb1WordIBE_of_controlWithin` via `WithinDBDHControl`
  (`CslibFrontier.Crypto.Computational.Pairing.ControlConcrete`).
* **Non-vacuous `< 1` slack regimes and `0`-query sharpness/refutation witnesses**: explicit `< 1`
  error regimes (`bb1ConcreteSlack_lt_one`) and a `0`-query uniform strict-PPT selective adversary
  `bb1ZeroQueryDLogAdversary` achieving exact advantage `1` whenever `G₁` generator exponents are
  efficiently decodable (`advantage_bb1ZeroQueryDLogAdversary_eq_one`), refuting concrete selective
  `Game.IndistinguishableWithin` below `1`
  (`not_bb1WordIBE_indistinguishableWithin_of_zeroQueryDLog`) and refuting
  `Encryption.IBESelectiveOn` (`not_ibeSelectiveOn_bb1WordIBE_of_zeroQueryDLog`).

## Main definitions

* `Cslib.Crypto.BonehBoyenIBE.bb1ConcreteSlack`: concrete `sampleExp` sampling slack
  `((10 + 4 * (q₁ + q₂) : ℕ) : ℝ≥0) / 2 ^ n`.
* `Cslib.Crypto.BonehBoyenIBE.bb1ChooseInputLen`,
  `Cslib.Crypto.BonehBoyenIBE.bb1GuessInputLen`: explicit encoded input-length envelopes for the
  adversary's `choose` and `guess` stages inside `bb1SelectiveToDBDH`.
* `Cslib.Crypto.BonehBoyenIBE.WithinBB1QueryBounds`: stage-1 and stage-2 oracle query-bound
  predicate on selective `BB₁` adversaries (no constructed-reduction premise).
* `Cslib.Crypto.BonehBoyenIBE.bb1ZeroQueryDLogAdversary`: `0`-query uniform strict-PPT selective
  adversary exploiting efficiently decodable `G₁` generator exponents.

## Main results

* `Cslib.Crypto.BonehBoyenIBE.advantage_bb1WordIBE_le_of_computesOracleInTimeAndQueriesOn`,
  `Cslib.Crypto.BonehBoyenIBE.advantage_bb1WordIBE_le_of_computesOracleInTimeOn`: concrete
  `(t, q, ε)` selective-to-DBDH advantage inequalities.
* `Cslib.Crypto.BonehBoyenIBE.bb1WordIBE_indistinguishableWithin_of_reduction_within`:
  conditional algebraic helper step transferring caller-supplied `Game.IndistinguishableWithin`
  DBDH bounds via `hqueries` and `hwithin` (`#4088`, `#5285`, `#5739`).
* `Cslib.Crypto.BonehBoyenIBE.exists_withinDBDHControl_bb1SelectiveToDBDH`: existential
  `PairingGroupFamily.WithinDBDHControl` extraction unpacking `isPPT_bb1SelectiveToDBDH`.
* `Cslib.Crypto.BonehBoyenIBE.ibeSelectiveOn_bb1WordIBE_of_controlWithin`: asymptotic recovery of
  `Encryption.IBESelectiveOn` from concrete finite-control `WithinDBDHControl` bounds.
* `Cslib.Crypto.BonehBoyenIBE.bb1ConcreteSlack_lt_one`,
  `Cslib.Crypto.BonehBoyenIBE.advantage_bb1ZeroQueryDLogAdversary_eq_one`,
  `Cslib.Crypto.BonehBoyenIBE.not_bb1WordIBE_indistinguishableWithin_of_zeroQueryDLog`,
  `Cslib.Crypto.BonehBoyenIBE.not_ibeSelectiveOn_bb1WordIBE_of_zeroQueryDLog`: concrete `< 1`
  regime check and `0`-query sharpness/refutation witnesses.

## References

* [D. Boneh, X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004][BonehBoyen2004].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 3.11 (p. 82), 15.6.1–15.6.2 (pp. 645–647), and
  15.6.3.2 (pp. 649–650).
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

private theorem two_mul_bb1HalfSlack_eq (q₁ q₂ n : ℕ) :
    (((5 + 2 * (q₁ + q₂) : ℕ) : ℝ≥0) / 2 ^ n + ((5 + 2 * (q₁ + q₂) : ℕ) : ℝ≥0) / 2 ^ n) =
      bb1ConcreteSlack q₁ q₂ n := by
  simp only [bb1ConcreteSlack]
  push_cast
  ring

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

/-- **Concrete `(t, q, ε)` Decision BDH reduction bound from stage-1
`ComputesOracleInTimeAndQueriesOn` and a stage-2 oracle query cap**: tracks the exact
`stepEnvelope`-bounded stage query counts `(Q₁, Q₂)` induced by `bb1ChooseInputLen` and
`bb1GuessInputLen` without existential schedule unpacking or a redundant halting certificate on
`A.guess`. -/
theorem advantage_bb1WordIBE_le_of_computesOracleInTimeAndQueriesOn
    (P : PairingGroupFamily) {gen : ℕ → ProbComp P.G₀.Desc}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (n : ℕ)
    {LT LD LE₁ LET : ℕ} {t₁ q₁ q₂ : ℕ → ℕ}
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
    (hGuess : ∀ n st ct,
      (A.guess n st ct).IsQueryBounded (q₂ (Encryption.encGuessInput (n, st, ct)).length)) :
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
      exact (hGuess n out₁.1.state
        (encBB1CT (P.G₁.encode d c₀, P.G₁.encode d c₁, P.GT.encode d c₂))).mono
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
    (fun n st ct => hGuess.isQueryBounded (n, st, ct))
  have hlen := hTarget.length_le n ht
  simp only [encUnary_apply, List.length_replicate] at hlen
  enc_len at hlen ⊢

/-! ### Conditional reduction transfer, existential finite-control extraction, and recovery -/

/-- Stage-1 and stage-2 key-oracle query caps `q = (q₁, q₂)` for a selective `BB₁` adversary on
supported group parameters and encoded master/challenge inputs. Constrains only `A` (no
constructed-reduction premise). -/
@[expose] def WithinBB1QueryBounds (P : PairingGroupFamily)
    (gen : ℕ → ProbComp P.G₀.Desc) (isElemT : P.G₀.Desc × List Bool → Bool) (n : ℕ)
    (q : ℕ × ℕ) (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) : Prop :=
  (∀ d ∈ (ProbComp.eval (gen n)).support,
    ∀ t ∈ (ProbComp.eval (A.target n)).support,
      ∀ (u₁ h₁ : P.G₁.Carrier d) (T : P.GT.Carrier d),
        (A.choose n t.2
          (encBB1MPK P (d, P.G₁.encode d u₁, P.G₁.encode d h₁, P.GT.encode d T))).IsQueryBounded
          q.1) ∧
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
              q.2)

/-- Conditional algebraic helper step—not a self-contained concrete security reduction—lifting a
Decision BDH `Game.IndistinguishableWithin` bound over `{Within, WithinDBDH}` (`#4088`, `#5285`,
`#5739`; cf. `CslibFrontier/Crypto/Computational/SchnorrEavesdrop/Concrete.lean` and
`CslibFrontier/Crypto/Computational/PseudorandomFunction/ToPRGConcrete.lean`).
Assumes caller-supplied stage query-cap admissibility `hqueries` (`WithinBB1QueryBounds`) and
explicit reduction admissibility `hwithin` directly on the constructed distinguishers
`bb1SelectiveToDBDH` rather than deriving a finite-control `ControlProfile` overhead map from the
adversary's stages. Subject to `#5285`, predicates `Within` / `WithinDBDH` omitting finite-control
state count, work-tape count, transition-table size, or description-size bounds (unlike
`PairingGroupFamily.WithinDBDHControl`) permit per-parameter table-lookup witnesses under
pointwise `Game.IndistinguishableWithin`. -/
theorem bb1WordIBE_indistinguishableWithin_of_reduction_within
    {Res DBDHRes : Type*}
    (P : PairingGroupFamily) {gen : ℕ → ProbComp P.G₀.Desc}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    {Within : ℕ → Res → Encryption.SelectiveIBEAdversaryOf (List Bool) → Prop}
    {WithinDBDH : ℕ → DBDHRes → P.DBDHDistinguisher → Prop}
    {εDBDH : ℕ → DBDHRes → ℝ≥0}
    (hDBDH : Game.IndistinguishableWithin
      (P.dbdhRealGame fun n => ProbComp.eval (gen n))
      (P.dbdhRandomGame fun n => ProbComp.eval (gen n)) WithinDBDH εDBDH)
    (q₁ q₂ : ℕ → Res → ℕ) (mapRes : ℕ → Res → DBDHRes)
    (hqueries : ∀ n r A, Within n r A →
      WithinBB1QueryBounds P gen isElemT n (q₁ n r, q₂ n r) A)
    (hwithin : ∀ n r A, Within n r A →
      ∀ bit, WithinDBDH n (mapRes n r) (bb1SelectiveToDBDH P isElemT A bit)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P isElemT) (bb1WordIBE P gen)
        A.toAdaptive.toPrivate false n))
      (fun A n => ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P isElemT) (bb1WordIBE P gen)
        A.toAdaptive.toPrivate true n))
      Within (fun n r => 2 * εDBDH n (mapRes n r) + bb1ConcreteSlack (q₁ n r) (q₂ n r) n) := by
  intro n r A hA
  obtain ⟨hq₁, hq₂⟩ := hqueries n r A hA
  have hbound := advantage_bb1WordIBE_le_of_queryBounds P hTsound A n (q₁ n r) (q₂ n r) hq₁ hq₂
  have hd0 := hDBDH n (mapRes n r) _ (hwithin n r A hA false)
  have hd1 := hDBDH n (mapRes n r) _ (hwithin n r A hA true)
  rw [two_mul_bb1HalfSlack_eq] at hbound
  exact hbound.trans (by calc
    _ ≤ εDBDH n (mapRes n r) + εDBDH n (mapRes n r) +
        bb1ConcreteSlack (q₁ n r) (q₂ n r) n :=
      add_le_add (add_le_add hd0 hd1) le_rfl
    _ = 2 * εDBDH n (mapRes n r) + bb1ConcreteSlack (q₁ n r) (q₂ n r) n := by ring)

/-- Existential finite-control `WithinDBDHControl` extraction unpacking asymptotic
`isPPT_bb1SelectiveToDBDH` for a uniform strict-PPT adversary `A` and polynomial-time `isElemT`
(yielding some polynomially bounded `ControlProfile` for both `bit ∈ {false, true}`, rather than an
explicit concrete overhead map from adversary stage resources). -/
theorem exists_withinDBDHControl_bb1SelectiveToDBDH
    (P : PairingGroupFamily) {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n bit, PairingGroupFamily.WithinDBDHControl P n B (bb1SelectiveToDBDH P isElemT A bit) := by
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

/-- **Asymptotic recovery from concrete finite-control DBDH**: whenever concrete DBDH advantage
against `PairingGroupFamily.WithinDBDHControl P` is negligible along every polynomially bounded
`ControlProfile`, `bb1WordIBE_indistinguishableWithin_of_reduction_within` together with
`exists_withinDBDHControl_bb1SelectiveToDBDH` recovers `Encryption.IBESelectiveOn`. -/
theorem ibeSelectiveOn_bb1WordIBE_of_controlWithin
    (P : PairingGroupFamily) {gen : ℕ → ProbComp P.G₀.Desc}
    (hgen : IsPPTOn encUnary P.G₀.encDesc gen)
    {εDBDH : ℕ → ControlProfile → ℝ≥0}
    (hDBDH : Game.IndistinguishableWithin
      (P.dbdhRealGame fun n => ProbComp.eval (gen n))
      (P.dbdhRandomGame fun n => ProbComp.eval (gen n))
      (PairingGroupFamily.WithinDBDHControl P) εDBDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => εDBDH n B)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d)) :
    Encryption.IBESelectiveOn (bb1Valid P isElemT) encBits (bb1WordIBE P gen) := by
  intro A hA
  obtain ⟨B, hBpoly, hB⟩ := exists_withinDBDHControl_bb1SelectiveToDBDH P hT hA
  obtain ⟨Q₁, Q₂, hQ₁poly, hQ₂poly, hQ⟩ := exists_bb1QueryBounds_of_isPPT P hgen hA
  have hconc := bb1WordIBE_indistinguishableWithin_of_reduction_within P hTsound hDBDH
    (Within := fun _ (_ : Unit) adv => adv = A)
    (fun n _ => Q₁ n) (fun n _ => Q₂ n) (fun _ _ => B)
    (fun n _ adv hadv => hadv ▸ hQ n) (fun n _ adv hadv bit => hadv ▸ hB n bit)
  have hslack : Negligible fun n => bb1ConcreteSlack (Q₁ n) (Q₂ n) n := by
    dsimp only [bb1ConcreteSlack]
    negligible
  exact negligible_of_le (((hneg B hBpoly).const_mul 2).add hslack) fun n => hconc n () A rfl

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

/-- Asymptotic selective-ID refutation via `advantage_bb1ZeroQueryDLogAdversary_eq_one`: any
efficient `G₁` exponent decoder refutes `Encryption.IBESelectiveOn` for `bb1WordIBE`. -/
theorem not_ibeSelectiveOn_bb1WordIBE_of_zeroQueryDLog
    (P : PairingGroupFamily) (gen : ℕ → ProbComp P.G₀.Desc)
    {isElemT : P.G₀.Desc × List Bool → Bool}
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
    ¬ Encryption.IBESelectiveOn (bb1Valid P isElemT) encBits (bb1WordIBE P gen) := by
  intro hSel
  have hAdvPPT := isPPT_bb1ZeroQueryDLogAdversary P hMPKpoly hm₀poly hm₁poly hExpPoly
  refine not_negligible_const (c := 1) one_ne_zero ?_
  refine (hSel _ hAdvPPT).congr fun n => ?_
  exact advantage_bb1ZeroQueryDLogAdversary_eq_one P gen hMPK hExp n (hmValid n) (hmGt n)

end Cslib.Crypto.BonehBoyenIBE
