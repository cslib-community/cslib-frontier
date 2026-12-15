/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.BBSPlusSig.Security
public import CslibFrontier.Crypto.Computational.BBSPlusSig.SelectiveDisclosure
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Security Bounds and Refutations for Vector BBS+ Signatures

Concrete query-cap reduction inequalities, zero-query refutations, and selective-disclosure
interactive/Fiat–Shamir bounds complementing
`CslibFrontier.Crypto.Computational.BBSPlusSig.Security` and
`CslibFrontier.Crypto.Computational.BBSPlusSig.SelectiveDisclosure`. These bounds are
library-level/original results (not a registered cited theorem); fixed-arity asymptotic EUF-CMA
recovery reduces to `BonehBoyenSig.QSDHHard` (`BonehBoyenSig.qsdhGame`), which is registered as
**novel** to this library (`manual/programs-crypto-and-probability/assumptions.md`).

1. **Concrete EUF-CMA query-cap bounds and per-adversary `q`-SDH recovery**
   (`Cslib.Crypto.BBSPlusSig`):
   * `bbsConcreteSlack`: concrete `2⁻ⁿ` slack term in the fixed-arity vector BBS+ EUF-CMA bound.
   * `succProbability_bbsVectorEufCmaGame_le`,
     `succProbability_bbsVectorEufCmaGame_le_of_queryBounded`, and
     `succProbability_bbsVectorEufCmaGame_le_of_computesOracleInTime`: per-parameter `ℝ≥0`
     EUF-CMA query-cap reduction inequalities to `(qMax + 1)`-SDH and `qsdhGuessGen`
     (including query-cap instantiation via `stepEnvelope` and `bbsPKUpper` from
     `ComputesOracleInTime`, without bounding the running time of `bbsToQSDHAdversary`; oracle
     finite-control lifting remains tracked under `#5285` / `#4088`).
   * `exists_withinQSDHControl_bbsToQSDHAdversary` and `bbsVectorEufCma_of_qsdhControlWithin`:
     per-adversary `WithinQSDHControl` profile extraction for `bbsToQSDHAdversary` from
     `IsOraclePPT`, and fixed-arity asymptotic recovery of vector BBS+ EUF-CMA security from
     concrete `WithinQSDHControl` bounds against the library-novel `BonehBoyenSig.QSDHHard`
     assumption (`BonehBoyenSig.qsdhHard_of_controlWithin`).
2. **Word-level zero-query tightness and refutations**:
   * `bbsZeroKeyGuessForger`: uniform oracle-PPT `0`-query forger guessing `x = 0`, matching the
     `E[1 / order d]` guess-order term (and the `qMax² + 6 * qMax + 2` multiplier, which is `2`
     at `qMax = 0`) up to `2⁻ⁿ`
     (`guess_sub_two_pow_le_succProbability_bbsVectorEufCmaGame_zeroKeyGuess`), refuting any
     admitting concrete resource class below that expectation
     (`not_bbsVectorEufCma_succWithin_of_zeroKeyGuess`), and refuting fixed-group asymptotic
     security (`not_bbsVectorEufCma_of_const_setup`).
   * `bbsZeroQueryDLogForger`: `0`-query forger using polytime descriptor decoding `decDesc` and an
     exact deterministic `G₁` discrete-log solver `solveX` (without modular inversion, setting
     `e = 1 - x` and `A = g₀`), winning with probability `1` and refuting concrete `Game.SuccWithin`
     (whenever admissible via `not_bbsVectorEufCma_succWithin_of_zeroQueryDLog`), while
     `not_bbsVectorEufCma_of_zeroQueryDLog` extends any `ComputableInPolyTime` solver `solveX` via
     `ComputableInPolyTime.exists_bits_extension` without requiring `decDesc`.
3. **Selective-disclosure interactive and Fiat–Shamir NIZK concrete bounds**
   (`Cslib.Crypto.BBSPlusSig.SelectiveDisclosure`):
   * `bbsSDSampleCommit` and `bbsSDSimComp`: `ProbComp` realizations of commitment sampling and
     the exact-uniform / `PMF`-level simulator `simulate`, giving zero-error concrete interactive
     HVZK (`bbsSD_hvzk_indistinguishableWithin`, without a PPT efficiency certificate for the
     simulator; `#5293`) and exact `0`-advantage presentation unlinkability
     (`bbsSD_unlinkable_indistinguishableWithin`) when `|G₁| = q` (for prime `q`) and `h₀ ≠ 0`.
   * `bbsSDZeroH0Distinguisher`: when `h₀ = 0`, distinguishes presentations across distinct
     signatures with advantage `1` (`not_bbsSD_unlinkable_of_h0_eq_zero`) and separates real
     conversations from `bbsSDSimComp` with exact advantage `1 - |G₁|⁻¹`
     (`advantage_bbsSDZeroH0Distinguisher_hvzk_eq`).
   * `bbsSDSingleChallengeProver`, `succProbability_bbsSD_soundGame_singleChallenge_eq_one`, and
     `not_bbsSD_soundGame_succWithin_of_fixed`: exact `1`-probability cheating and `Game.SuccWithin`
     refutation when `|C| = 1`.
   * `bbsSD_nizk_zk_withinQueries` and `bbsSD_nizk_zk_queryBounded`: query-bounded concrete and
     asymptotic Fiat–Shamir ROM zero-knowledge (against exact-uniform / `PMF`-level `simulate`,
     with no simulator PPT certificate; `#5293`).
   * Omitted false-statement soundness: over prime `q`, `Rel params D` is total not only when
     `pk ∈ ⟨g₂⟩` or when `|G₁| = q` with `h₀ ≠ 0` or `∃ i ∉ D, h i ≠ 0`, but also whenever
     `|G₂| ≤ q` or `|GT| ≤ q` (hence on every `toBBSParams P d r` from any `PairingGroupFamily`);
     callers on non-prime-order modules can apply generic `SigmaProtocol` theorems directly to
     `sigmaProtocol_specialSoundness`, while proof-of-knowledge extraction with PPT/query-bounded
     extractor certificates remains tracked under `#5293` (cf.
     `CslibFrontier/Crypto/Protocols/SigmaProtocol/FiatShamir/Concrete.lean`).

## Main definitions

* `Cslib.Crypto.BBSPlusSig.bbsConcreteSlack`: `2⁻ⁿ` slack term in the concrete EUF-CMA bound.
* `Cslib.Crypto.BBSPlusSig.bbsZeroKeyGuessForger`: `0`-query forger guessing `x = 0`.
* `Cslib.Crypto.BBSPlusSig.bbsZeroQueryDLogForger`: `0`-query DLog-solver-backed forger.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.bbsSDSampleCommit`: `ProbComp` commitment sampler.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.bbsSDSimComp`: `ProbComp` simulator realization.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.bbsSDZeroH0Distinguisher`: `h₀ = 0` distinguisher.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.bbsSDSingleChallengeProver`: fixed-challenge prover.

## Main results

* `Cslib.Crypto.BBSPlusSig.succProbability_bbsVectorEufCmaGame_le`,
  `.succProbability_bbsVectorEufCmaGame_le_of_queryBounded`,
  `.succProbability_bbsVectorEufCmaGame_le_of_computesOracleInTime`: concrete EUF-CMA query-cap
  reduction inequalities to `(qMax + 1)`-SDH and `qsdhGuessGen`.
* `Cslib.Crypto.BBSPlusSig.exists_withinQSDHControl_bbsToQSDHAdversary`,
  `.bbsVectorEufCma_of_qsdhControlWithin`: per-adversary finite-control extraction and fixed-arity
  asymptotic EUF-CMA recovery under the library-novel `BonehBoyenSig.QSDHHard` assumption.
* `Cslib.Crypto.BBSPlusSig.isQueryBounded_bbsZeroKeyGuessForger`,
  `.isOraclePPT_bbsZeroKeyGuessForger`,
  `.guess_sub_two_pow_le_succProbability_bbsVectorEufCmaGame_zeroKeyGuess`,
  `.not_bbsVectorEufCma_succWithin_of_zeroKeyGuess`,
  `.not_bbsVectorEufCma_of_const_setup`: `0`-query key-guess tightness and refutations.
* `Cslib.Crypto.BBSPlusSig.isQueryBounded_bbsZeroQueryDLogForger`,
  `.isOraclePPT_bbsZeroQueryDLogForger`,
  `.bbsVectorEufCmaGame_bbsZeroQueryDLogForger_eq_pure_true`,
  `.not_bbsVectorEufCma_succWithin_of_zeroQueryDLog`,
  `.not_bbsVectorEufCma_of_zeroQueryDLog`: `0`-query DLog-solver win laws and refutations.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.bbsSD_hvzk_indistinguishableWithin`,
  `.bbsSD_unlinkable_indistinguishableWithin`,
  `.not_bbsSD_unlinkable_of_h0_eq_zero`,
  `.advantage_bbsSDZeroH0Distinguisher_hvzk_eq`: concrete interactive HVZK, unlinkability, and
  `h₀ = 0` separation bounds.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.bbsSD_nizk_zk_withinQueries`,
  `.bbsSD_nizk_zk_queryBounded`: query-bounded Fiat–Shamir ROM zero-knowledge bounds.
* `.SelectiveDisclosure.succProbability_bbsSD_soundGame_singleChallenge_eq_one`,
  `.not_bbsSD_soundGame_succWithin_of_fixed`: `|C| = 1` cheating soundness refutations.
-/

public section

namespace Cslib.Crypto.BBSPlusSig

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Concrete EUF-CMA bounds and finite-control recovery -/

/-- Explicit exponential slack term in the concrete fixed-arity vector BBS+ EUF-CMA reduction. -/
@[expose] noncomputable def bbsConcreteSlack (r qMax n : ℕ) : ℝ≥0 :=
  ((2 * qMax + r + 3 + (4 * qMax + 6) * (qMax + 2 * r + 4) : ℕ) : ℝ≥0) / 2 ^ n

/-- Concrete per-parameter `ℝ≥0` EUF-CMA advantage bound for fixed-arity vector BBS+ against any
forger making at most `qMax` signing-oracle queries on every supported descriptor and valid public
key: wins reduce to `(4 * qMax + 6)` times the `(qMax + 1)`-SDH game of
`bbsToQSDHAdversary`, plus the explicit `qsdhGuessGen` (`qMax * qMax + 6 * qMax + 2` multiplier,
which is `2` at `qMax = 0`) and `bbsConcreteSlack` terms. -/
theorem succProbability_bbsVectorEufCmaGame_le (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ d ∈ (setup n).support, ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
      (x : ZMod (P.G₀.order d)),
      (adversary n (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀,
        P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
        P.G₁.encode d (x • P.G₁.generator d)⟩))).IsQueryBounded qMax) :
    let red := bbsToQSDHAdversary P r adversary
    Game.succProbability (bbsVectorEufCmaGame P setup r adversary n) ≤
      ((4 * qMax + 6 : ℕ) : ℝ≥0) *
        Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily
          (fun _ => qMax + 1) setup red n) +
      ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ≥0) *
        Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
          (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) +
      bbsConcreteSlack r qMax n := by
  intro red
  have hcoe := bbsVectorEufCma_mass_le P setup r n qMax adversary hQ
  simp only [← Game.coe_succProbability_ennreal] at hcoe
  have hrhs :
      ((4 * qMax + 6 : ℕ) : ℝ≥0∞) *
          (Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily
            (fun _ => qMax + 1) setup red n) : ℝ≥0∞) +
        ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ≥0∞) *
          (Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
            (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) : ℝ≥0∞) +
        ((((2 * qMax + r + 3 + (4 * qMax + 6) * (qMax + 2 * r + 4) : ℕ) : ℝ≥0) /
          2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((((4 * qMax + 6 : ℕ) : ℝ≥0) *
          Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily
            (fun _ => qMax + 1) setup red n) +
        ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ≥0) *
          Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
            (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) +
        bbsConcreteSlack r qMax n : ℝ≥0) : ℝ≥0∞) := by
    simp only [bbsConcreteSlack, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast]
  exact ENNReal.coe_le_coe.mp (hcoe.trans_eq hrhs)

/-- Concrete `ℝ≥0` EUF-CMA advantage bound against any forger whose oracle query count on encoded
`(d, pk)` inputs of length at most `bbsPKUpper c₀ c₁ d₀ d₁ r L` is bounded by `q inp.length`,
instantiating the query cap via `Probability.ControlTime.stepEnvelope q`. -/
theorem succProbability_bbsVectorEufCmaGame_le_of_queryBounded
    (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (r n : ℕ)
    {c₀ c₁ d₀ d₁ : ℕ}
    (hbound₀ : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (hbound₁ : ∀ d : P.G₀.Desc, ∀ u : P.G₁.Carrier d,
      (P.G₁.encode d u).length ≤ c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁)
    {L : ℕ} (hdesc : ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ L)
    (q : ℕ → ℕ) (adversary : Forger)
    (hq : ∀ inp, inp.length ≤ bbsPKUpper c₀ c₁ d₀ d₁ r L →
      (adversary n inp).IsQueryBounded (q inp.length)) :
    let qMax := Probability.ControlTime.stepEnvelope q (bbsPKUpper c₀ c₁ d₀ d₁ r L)
    let red := bbsToQSDHAdversary P r adversary
    Game.succProbability (bbsVectorEufCmaGame P setup r adversary n) ≤
      ((4 * qMax + 6 : ℕ) : ℝ≥0) *
        Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily
          (fun _ => qMax + 1) setup red n) +
      ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ≥0) *
        Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
          (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) +
      bbsConcreteSlack r qMax n := by
  intro qMax
  refine succProbability_bbsVectorEufCmaGame_le P setup r n qMax adversary fun d hd g₀ h₀ h x => ?_
  have hlen₀ := bbsPKWord_length_le P.toPairingGroupFamily hbound₀ hbound₁ d r g₀ h₀ h
    (x • P.G₁.generator d)
  have hL := hdesc d hd
  have hup : bbsPKUpper c₀ c₁ d₀ d₁ r (P.G₀.encDesc d).length ≤
      bbsPKUpper c₀ c₁ d₀ d₁ r L := by
    dsimp only [bbsPKUpper]
    gcongr
  have hlen : (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀,
      P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
      P.G₁.encode d (x • P.G₁.generator d)⟩)).length ≤
      bbsPKUpper c₀ c₁ d₀ d₁ r L := hlen₀.trans hup
  exact (hq _ hlen).mono (Probability.ControlTime.le_stepEnvelope q hlen)

/-- Concrete query-cap `ℝ≥0` EUF-CMA reduction inequality against any halting oracle machine
satisfying `ComputesOracleInTime (encProd encBits encBits) t adversary`, instantiating the
signing-query cap via `hcomp.isQueryBounded` and
`Probability.ControlTime.stepEnvelope (t n) (bbsPKUpper c₀ c₁ d₀ d₁ r L)`. This does not bound the
running time of `bbsToQSDHAdversary`; oracle finite-control lifting remains tracked under `#5285`
/ `#4088`. -/
theorem succProbability_bbsVectorEufCmaGame_le_of_computesOracleInTime
    (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (r n : ℕ)
    {c₀ c₁ d₀ d₁ : ℕ}
    (hbound₀ : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (hbound₁ : ∀ d : P.G₀.Desc, ∀ u : P.G₁.Carrier d,
      (P.G₁.encode d u).length ≤ c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁)
    {L : ℕ} (hdesc : ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ L)
    {t : ℕ → ℕ → ℕ} {adversary : Forger}
    (hcomp : ComputesOracleInTime (encProd encBits encBits) t adversary) :
    let qMax := Probability.ControlTime.stepEnvelope (t n) (bbsPKUpper c₀ c₁ d₀ d₁ r L)
    let red := bbsToQSDHAdversary P r adversary
    Game.succProbability (bbsVectorEufCmaGame P setup r adversary n) ≤
      ((4 * qMax + 6 : ℕ) : ℝ≥0) *
        Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily
          (fun _ => qMax + 1) setup red n) +
      ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ≥0) *
        Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
          (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) +
      bbsConcreteSlack r qMax n :=
  succProbability_bbsVectorEufCmaGame_le_of_queryBounded P setup r n hbound₀ hbound₁ hdesc (t n)
    adversary fun inp _ => hcomp.isQueryBounded n inp

/-- Per-adversary finite-control extraction: any uniform oracle-PPT vector BBS+ forger yields an
adversary-dependent polynomially bounded `ControlProfile` `B` satisfied by
`bbsToQSDHAdversary P r adversary` across all security parameters `n`. -/
theorem exists_withinQSDHControl_bbsToQSDHAdversary (P : DecodablePairingGroupFamily)
    (r : ℕ) (adversary : Forger)
    (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ B : Probability.ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, BonehBoyenSig.WithinQSDHControl P.toPairingGroupFamily n B
        (bbsToQSDHAdversary P r adversary) :=
  Probability.ControlTime.exists_withinControlProfile_of_isPPTOn
    (isPPT_bbsToQSDHAdversary P r adversary hadv)

/-- Fixed-arity concrete-to-asymptotic EUF-CMA recovery: concrete `WithinQSDHControl` advantage
bounds `ε deg` whose per-profile schedules are negligible recover asymptotic `bbsVectorEufCmaGame`
security at fixed message-vector length `r` for all uniform oracle-PPT forgers, reducing to the
library-novel `BonehBoyenSig.QSDHHard` (`BonehBoyenSig.qsdhGame`) assumption
(`manual/programs-crypto-and-probability/assumptions.md`). -/
theorem bbsVectorEufCma_of_qsdhControlWithin (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ)
    (hdescBound : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n)
    (ε : (ℕ → ℕ) → ℕ → Probability.ControlTime.ControlProfile → ℝ≥0)
    (hQSDH : ∀ deg, PolynomiallyBounded deg →
      Game.SuccWithin (BonehBoyenSig.qsdhGame P.toPairingGroupFamily deg setup)
        (BonehBoyenSig.WithinQSDHControl P.toPairingGroupFamily) (ε deg))
    (hneg : ∀ deg, PolynomiallyBounded deg → ∀ B,
      PolynomiallyBounded B.profile → Negligible fun n => ε deg n B)
    (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible fun n => Game.succProbability (bbsVectorEufCmaGame P setup r adversary n) :=
  bbsVectorEufCma_of_qsdhHard P setup r hdescBound
    (BonehBoyenSig.qsdhHard_of_controlWithin hQSDH hneg) adversary hadv

/-! ### Zero-query tightness, DLog-backed forgery, and parameter refutations -/

/-- Zero-query forger guessing secret key `x = 0`: reads `g₀Word` from the framed `(d, pkWord)`
input and outputs `(encList encNat (List.replicate r 0), (g₀Word, 1, 0))`, succeeding whenever key
generation draws `x = 0`. -/
@[expose] def bbsZeroKeyGuessForger (r : ℕ) : Forger := fun _ inp =>
  let mW := encList encNat (List.replicate r 0)
  let sigW :=
    match pkPayloadDecoder.decode (dropDelimited inp) with
    | none => []
    | some pk => encSigPayloadWord ⟨pk.triple.g₀Word, 1, 0⟩
  pure (mW, sigW)

/-- `bbsZeroKeyGuessForger` makes zero signing-oracle queries on every input. -/
theorem isQueryBounded_bbsZeroKeyGuessForger (r n : ℕ) (inp : List Bool) :
    (bbsZeroKeyGuessForger r n inp).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `bbsZeroKeyGuessForger` is uniformly strict oracle PPT. -/
theorem isOraclePPT_bbsZeroKeyGuessForger (r : ℕ) :
    IsOraclePPT (encProd encBits encBits) (bbsZeroKeyGuessForger r) := by
  have hdrop : ComputableInPolyTime (fun p : ℕ × List Bool => dropDelimited p.2)
      (encProd encUnary encBits) encBits := by polytime
  have hdec : ComputableInPolyTime
      (fun p : ℕ × List Bool => pkPayloadDecoder.decode (dropDelimited p.2))
      (encProd encUnary encBits) (encSilentOption encPKPayloadWord) :=
    pkPayloadDecoder.computable.comp hdrop
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × PKPayloadWord =>
        encSigPayloadWord ⟨q.2.triple.g₀Word, 1, 0⟩)
      (encProd (encProd encUnary encBits) encPKPayloadWord) encBits := by
    realize_ppt [encSigPayloadWord]
  have hsig : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        match pkPayloadDecoder.decode (dropDelimited p.2) with
        | none => []
        | some pk => encSigPayloadWord ⟨pk.triple.g₀Word, 1, 0⟩)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.optionElimWithInput hdec (ComputableInPolyTime.const ([] : List Bool))
      (body := fun _ pk => encSigPayloadWord ⟨pk.triple.g₀Word, 1, 0⟩)
      hbody).of_enc_eq fun p =>
      congrArg encBits (by cases pkPayloadDecoder.decode (dropDelimited p.2) <;> rfl)
  exact ((ComputableInPolyTime.const _).prod hsig).isPPTOn.isOraclePPTOn

private theorem encodeMsgVector_zero (q r : ℕ) :
    encodeMsgVector (fun _ : Fin r => (0 : ZMod q)) = encList encNat (List.replicate r 0) := by
  unfold encodeMsgVector
  congr 1
  simp

private theorem isMsgVector_replicate_zero (q r : ℕ) (hq : 0 < q) :
    isMsgVector q r (encList encNat (List.replicate r 0)) = true := by
  dsimp only [isMsgVector]
  rw [natListDecoder.decode_enc]
  simp [hq]

private theorem verify_dlog_one_sub_x (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (x : ZMod (P.G₀.order d)) {xGuess : ℕ} (hx : (xGuess : ZMod (P.G₀.order d)) = x) :
    let q := P.G₀.order d
    let pkWord := encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d (x • P.G₁.generator d)⟩
    let eNat := (q + 1 - xGuess % q) % q
    bbsVectorVerify P d r pkWord (encList encNat (List.replicate r 0))
      (encSigPayloadWord ⟨P.G₀.encode d g₀, eNat, 0⟩) = true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < P.G₀.order d := hprime.elim.pos
  have : NeZero (P.G₀.order d) := ⟨hqPos.ne'⟩
  intro q pkWord eNat
  have heCast : (eNat : ZMod q) = 1 - x := by
    dsimp only [eNat]
    rw [Nat.add_comm q 1, ZMod.natCast_add_sub_mod_eq_sub q 1 xGuess, Nat.cast_one, hx]
  have heVal : ((1 - x : ZMod q)).val = eNat := by
    rw [← heCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hqPos)]
  rw [← encodeMsgVector_zero q r, ← heVal, ← ZMod.val_zero (n := q)]
  refine (bbsVectorVerify_encode_iff P d r g₀ h₀ h (x • P.G₁.generator d)
    (fun _ => 0) ⟨g₀, 1 - x, 0⟩).mpr ?_
  dsimp only [Verify, msgCommit, toBBSParams]
  simp only [zero_smul, Finset.sum_const_zero, add_zero]
  rw [← add_smul, add_sub_cancel, one_smul]

private theorem eval_bbsVectorEufCmaFixed_zeroKeyGuess_ge (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n : ℕ) :
    (P.G₀.order d : ℝ≥0∞)⁻¹ ≤
      (bbsVectorEufCmaFixed P d r (bbsZeroKeyGuessForger r) n) true +
        ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < P.G₀.order d := hprime.elim.pos
  have : NeZero (P.G₀.order d) := ⟨hqPos.ne'⟩
  let q := P.G₀.order d
  let mu := (P.G₀.sampleExp n d).eval
  let ev : PMF Bool := (PMF.piFin fun _ : Fin (r + 3) => mu).bind fun zs =>
    PMF.pure (decide ((zs 2 : ZMod q) = 0))
  have hev_le : ev true ≤ (bbsVectorEufCmaFixed P d r (bbsZeroKeyGuessForger r) n) true := by
    dsimp only [ev, bbsVectorEufCmaFixed, Function.comp_def]
    rw [bbsVectorKeyGen_eval_eq, PMF.bind_map]
    simp only [bbsZeroKeyGuessForger, dropDelimited_encProd_encBits, pkPayloadDecoder.decode_enc,
      ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind, Function.comp_def]
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun zs => ?_
    by_cases hz : (zs 2 : ZMod q) = 0
    · have hm := isMsgVector_replicate_zero (P.G₀.order d) r hqPos
      have hv := verify_dlog_one_sub_x P d r ((zs 0 : ZMod q) • P.G₀.generator d)
        ((zs 1 : ZMod q) • P.G₀.generator d)
        (fun i : Fin r => (zs ⟨i.val + 3, by omega⟩ : ZMod q) • P.G₀.generator d)
        (0 : ZMod q) (xGuess := 0) Nat.cast_zero
      dsimp only at hv
      rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hprime.elim.one_lt] at hv
      simp only [hz, decide_true, ↓reduceIte, hm, hv, List.contains_nil, Bool.not_false,
        Bool.and_self, PMF.pure_apply]
      rfl
    · simp [hz]
  have hev_eq :
      ev = (P.G₀.sampleExp n d).eval.bind fun z => PMF.pure (decide ((z : ZMod q) = 0)) :=
    ((PMF.bind_map (PMF.piFin fun _ : Fin (r + 3) => mu)
      (fun zs : Fin (r + 3) → ℕ => zs 2)
      (fun z => PMF.pure (decide ((z : ZMod q) = 0)))).symm).trans (by rw [PMF.piFin_map_eval])
  have hadv := (Game.apply_true_le_of_advantage_le (P.G₀.advantage_bind_sampleExp_le n d
    fun z : ZMod (P.G₀.order d) => PMF.pure (decide (z = 0)))).2
  have hunif : ((PMF.uniformOfFintype (ZMod q)).bind fun z =>
      PMF.pure (decide (z = 0))) true = (q : ℝ≥0∞)⁻¹ := by
    simpa only [eq_comm, ZMod.card] using
      Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod q)
  dsimp only [q] at hunif hev_eq
  rw [hunif] at hadv
  rw [hev_eq] at hev_le
  exact hadv.trans (add_le_add hev_le le_rfl)

/-- Concrete zero-query tightness lower bound for `bbsZeroKeyGuessForger`: for any setup family
`setup`, `bbsZeroKeyGuessForger r` succeeds with probability at least the `qsdhGuessGen` expectation
`E_{d ← setup n}[1 / order d]` minus `1 / 2 ^ n`, matching the guess-order term of
`succProbability_bbsVectorEufCmaGame_le` (whose multiplier `qMax * qMax + 6 * qMax + 2` is `2`
at `qMax = 0`). -/
theorem guess_sub_two_pow_le_succProbability_bbsVectorEufCmaGame_zeroKeyGuess
    (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (r n : ℕ) :
    Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
        (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) - (1 / 2 ^ n : ℝ≥0) ≤
      Game.succProbability (bbsVectorEufCmaGame P setup r (bbsZeroKeyGuessForger r) n) := by
  have henn :
      (Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
        (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) : ℝ≥0∞) ≤
      (Game.succProbability (bbsVectorEufCmaGame P setup r (bbsZeroKeyGuessForger r) n) : ℝ≥0∞) +
        ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal,
      BonehBoyenSig.qsdhGame_qsdhGuessGen_apply_true, bbsVectorEufCmaGame, PMF.bind_apply]
    have hconst : ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
        ∑' d : P.G₀.Desc, setup n d * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [hconst, ← tsum_add]
    refine tsum_le_tsum fun d => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (eval_bbsVectorEufCmaFixed_zeroKeyGuess_ge P d r n) zero_le
  exact tsub_le_iff_right.mpr (ENNReal.coe_le_coe.mp (henn.trans_eq (by simp)))

/-- Concrete parameter refutation via `bbsZeroKeyGuessForger`: for any resource predicate
`Within` admitting `bbsZeroKeyGuessForger r` at `(n₀, res₀)`, `bbsVectorEufCmaGame` cannot satisfy
a concrete error bound `ε n₀ res₀` with `ε n₀ res₀ + 2⁻ⁿ⁰` strictly below the guess-order
expectation `E_{d ← setup n₀}[1 / order d]`. -/
theorem not_bbsVectorEufCma_succWithin_of_zeroKeyGuess (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) {Resource : Type*}
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n₀ : ℕ} {res₀ : Resource}
    (hw : Within n₀ res₀ (bbsZeroKeyGuessForger r))
    (hlt : ε n₀ res₀ + (1 / 2 ^ n₀ : ℝ≥0) <
      Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
        (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n₀)) :
    ¬ Game.SuccWithin (bbsVectorEufCmaGame P setup r) Within ε :=
  Game.SuccWithin.not_of_lt n₀ res₀ (bbsZeroKeyGuessForger r) hw <|
    add_lt_add_iff_right _ |>.mp <| hlt.trans_le <|
      tsub_le_iff_right.mp
        (guess_sub_two_pow_le_succProbability_bbsVectorEufCmaGame_zeroKeyGuess P setup r n₀)

/-- Asymptotic fixed-group parameter refutation: on a constant group descriptor
`fun _ => PMF.pure d₀`, produces a uniform oracle-PPT forger whose win probability is
non-negligible (the `0`-query and `(order d₀)⁻¹ - 2⁻ⁿ` properties hold of the existential
witness `bbsZeroKeyGuessForger r`). -/
theorem not_bbsVectorEufCma_of_const_setup (P : DecodablePairingGroupFamily)
    (d₀ : P.G₀.Desc) (r : ℕ) :
    ∃ A : Forger, IsOraclePPT (encProd encBits encBits) A ∧
      ¬ Negligible fun n =>
        Game.succProbability (bbsVectorEufCmaGame P (fun _ => PMF.pure d₀) r A n) := by
  refine ⟨bbsZeroKeyGuessForger r, isOraclePPT_bbsZeroKeyGuessForger r, fun hneg => ?_⟩
  have hprime : Fact (P.G₀.order d₀).Prime := ⟨P.G₀.prime_order d₀⟩
  have hinvNe : (P.G₀.order d₀ : ℝ≥0)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hprime.elim.ne_zero)
  refine not_negligible_const hinvNe (negligible_of_le
    (hneg.add_fun negligible_one_div_two_pow) fun n => ?_)
  have hlow := guess_sub_two_pow_le_succProbability_bbsVectorEufCmaGame_zeroKeyGuess P
    (fun _ => PMF.pure d₀) r n
  have hguess :
      Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0)
        (fun _ => PMF.pure d₀) (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) =
        (P.G₀.order d₀ : ℝ≥0)⁻¹ := by
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal,
      BonehBoyenSig.qsdhGame_qsdhGuessGen_apply_true]
    simp [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hprime.elim.ne_zero)]
  rw [hguess] at hlow
  exact tsub_le_iff_right.mp hlow

/-- Zero-query forger backed by a `G₁` discrete-log solver `solveX` (without modular inversion):
recovers `d, pk` from `(d, pkWord)`, sets `e = (q + 1 - solveX d pk.xWord % q) % q`
(`1 - x` in `ZMod q`), `s = 0`, and `A = g₀`, winning whenever `solveX` is exact. -/
@[expose] def bbsZeroQueryDLogForger (P : PairingGroupFamily)
    (decDesc : PartialDecoder P.G₀.encDesc) (r : ℕ)
    (solveX : P.G₀.Desc → List Bool → ℕ) : Forger := fun _ inp =>
  let mW := encList encNat (List.replicate r 0)
  let sigW :=
    match (PartialDecoder.pair decDesc (PartialDecoder.ofDecoder Decoder.bits)).decode inp with
    | none => []
    | some (d, pkWord) =>
      match pkPayloadDecoder.decode pkWord with
      | none => []
      | some pk =>
        let q := P.G₀.order d
        let eNat := (q + 1 - solveX d pk.xWord % q) % q
        encSigPayloadWord ⟨pk.triple.g₀Word, eNat, 0⟩
  pure (mW, sigW)

/-- `bbsZeroQueryDLogForger` makes zero signing-oracle queries on every input. -/
theorem isQueryBounded_bbsZeroQueryDLogForger (P : PairingGroupFamily)
    (decDesc : PartialDecoder P.G₀.encDesc) (r : ℕ)
    (solveX : P.G₀.Desc → List Bool → ℕ) (n : ℕ) (inp : List Bool) :
    (bbsZeroQueryDLogForger P decDesc r solveX n inp).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- Whenever `solveX` is polynomial-time computable in `(d, pk₁Word)`, `bbsZeroQueryDLogForger`
is uniformly strict oracle PPT. -/
theorem isOraclePPT_bbsZeroQueryDLogForger (P : PairingGroupFamily)
    (decDesc : PartialDecoder P.G₀.encDesc) (r : ℕ)
    (solveX : P.G₀.Desc → List Bool → ℕ)
    (hsolve : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => solveX p.1 p.2)
      (encProd P.G₀.encDesc encBits) encNat) :
    IsOraclePPT (encProd encBits encBits) (bbsZeroQueryDLogForger P decDesc r solveX) := by
  let decPair := PartialDecoder.pair decDesc (PartialDecoder.ofDecoder Decoder.bits)
  have houterDec : ComputableInPolyTime (fun p : ℕ × List Bool => decPair.decode p.2)
      (encProd encUnary encBits) (encSilentOption (encProd P.G₀.encDesc encBits)) :=
    decPair.computable.comp (by polytime)
  have hpkDec : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (P.G₀.Desc × List Bool) => pkPayloadDecoder.decode q.2.2)
      (encProd (encProd encUnary encBits) (encProd P.G₀.encDesc encBits))
      (encSilentOption encPKPayloadWord) :=
    pkPayloadDecoder.computable.comp (by polytime)
  have hbody : ComputableInPolyTime
      (fun z : ((ℕ × List Bool) × (P.G₀.Desc × List Bool)) × PKPayloadWord =>
        let qOrd := P.G₀.order z.1.2.1
        encSigPayloadWord ⟨z.2.triple.g₀Word,
          (qOrd + 1 - solveX z.1.2.1 z.2.xWord % qOrd) % qOrd, 0⟩)
      (encProd (encProd (encProd encUnary encBits) (encProd P.G₀.encDesc encBits))
        encPKPayloadWord) encBits := by
    have _ := P.G₀.computableInPolyTime_order_comp (by polytime : ComputableInPolyTime
      (fun z : ((ℕ × List Bool) × (P.G₀.Desc × List Bool)) × PKPayloadWord => z.1.2.1)
      (encProd (encProd (encProd encUnary encBits) (encProd P.G₀.encDesc encBits))
        encPKPayloadWord) P.G₀.encDesc)
    have _ := hsolve.comp (by polytime : ComputableInPolyTime
      (fun z : ((ℕ × List Bool) × (P.G₀.Desc × List Bool)) × PKPayloadWord =>
        (z.1.2.1, z.2.xWord))
      (encProd (encProd (encProd encUnary encBits) (encProd P.G₀.encDesc encBits))
        encPKPayloadWord) (encProd P.G₀.encDesc encBits))
    realize_ppt [encSigPayloadWord]
  have hinner : ComputableInPolyTime (fun q : (ℕ × List Bool) × (P.G₀.Desc × List Bool) =>
        Option.elim (pkPayloadDecoder.decode q.2.2) [] fun pk => let qOrd := P.G₀.order q.2.1
          encSigPayloadWord ⟨pk.triple.g₀Word,
            (qOrd + 1 - solveX q.2.1 pk.xWord % qOrd) % qOrd, 0⟩)
      (encProd (encProd encUnary encBits) (encProd P.G₀.encDesc encBits)) encBits :=
    (ComputableInPolyTime.optionElimWithInput hpkDec (ComputableInPolyTime.const ([] : List Bool))
      (body := fun q pk => let qOrd := P.G₀.order q.2.1
        encSigPayloadWord ⟨pk.triple.g₀Word,
          (qOrd + 1 - solveX q.2.1 pk.xWord % qOrd) % qOrd, 0⟩) hbody).of_enc_eq fun q =>
            congrArg encBits (by cases pkPayloadDecoder.decode q.2.2 <;> rfl)
  have hsig : ComputableInPolyTime (fun p : ℕ × List Bool =>
        Option.elim (decPair.decode p.2) [] fun dp =>
          Option.elim (pkPayloadDecoder.decode dp.2) [] fun pk => let qOrd := P.G₀.order dp.1
            encSigPayloadWord ⟨pk.triple.g₀Word,
              (qOrd + 1 - solveX dp.1 pk.xWord % qOrd) % qOrd, 0⟩)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.optionElimWithInput houterDec
      (ComputableInPolyTime.const ([] : List Bool))
      (body := fun _ dp => Option.elim (pkPayloadDecoder.decode dp.2) [] fun pk =>
        let qOrd := P.G₀.order dp.1
        encSigPayloadWord ⟨pk.triple.g₀Word,
          (qOrd + 1 - solveX dp.1 pk.xWord % qOrd) % qOrd, 0⟩)
      hinner).of_enc_eq fun p => congrArg encBits (by cases decPair.decode p.2 <;> rfl)
  exact ((ComputableInPolyTime.const _).prod (hsig.of_enc_eq fun p => congrArg encBits (by
    dsimp only; cases decPair.decode p.2 with
    | none => rfl
    | some dp =>
      rcases dp with ⟨d, pw⟩; dsimp only [Option.elim]
      cases pkPayloadDecoder.decode pw <;> rfl))).isPPTOn.isOraclePPTOn

/-- Whenever `solveX` recovers `x` modulo `P.G₀.order d` on every descriptor in `(setup n).support`,
`bbsZeroQueryDLogForger` wins `bbsVectorEufCmaGame` with exact probability `1` (`= PMF.pure true`)
in `0` queries. -/
theorem bbsVectorEufCmaGame_bbsZeroQueryDLogForger_eq_pure_true
    (P : DecodablePairingGroupFamily) (decDesc : PartialDecoder P.G₀.encDesc)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) (solveX : P.G₀.Desc → List Bool → ℕ) (n : ℕ)
    (hsolve : ∀ d ∈ (setup n).support, ∀ x : ZMod (P.G₀.order d),
      (solveX d (P.G₁.encode d (x • P.G₁.generator d)) : ZMod (P.G₀.order d)) = x) :
    bbsVectorEufCmaGame P setup r
        (bbsZeroQueryDLogForger P.toPairingGroupFamily decDesc r solveX) n =
      PMF.pure true := by
  dsimp only [bbsVectorEufCmaGame]
  refine PMF.bind_eq_pure_of_forall_mem_support fun d hd => ?_
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < P.G₀.order d := hprime.elim.pos
  dsimp only [bbsVectorEufCmaFixed]
  rw [bbsVectorKeyGen_eval_eq, PMF.bind_map]
  refine PMF.bind_eq_pure_of_forall_mem_support fun zs _ => ?_
  dsimp only [bbsZeroQueryDLogForger, Function.comp_def]
  rw [PartialDecoder.decode_enc]
  dsimp only
  rw [pkPayloadDecoder.decode_enc]
  simp only [ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind, Function.comp_def]
  have hm := isMsgVector_replicate_zero (P.G₀.order d) r hqPos
  have hv := verify_dlog_one_sub_x P d r
    ((zs 0 : ZMod (P.G₀.order d)) • P.G₀.generator d)
    ((zs 1 : ZMod (P.G₀.order d)) • P.G₀.generator d)
    (fun i : Fin r => (zs ⟨i.val + 3, by omega⟩ : ZMod (P.G₀.order d)) • P.G₀.generator d)
    (zs 2 : ZMod (P.G₀.order d)) (hsolve d hd (zs 2 : ZMod (P.G₀.order d)))
  dsimp only at hv
  simp only [hm, hv, List.contains_nil, Bool.not_false, Bool.and_self]

/-- Concrete parameter refutation when `G₁` discrete logarithms are solvable: for any resource
predicate `Within` admitting `bbsZeroQueryDLogForger P.toPairingGroupFamily decDesc r solveX`
at `(n₀, res₀)` and exact deterministic solver `solveX` on `(setup n₀).support`,
`bbsZeroQueryDLogForger` wins in `0` queries with probability `1`, refuting
`Game.SuccWithin (bbsVectorEufCmaGame P setup r) Within ε` for any bound `ε n₀ res₀ < 1`. -/
theorem not_bbsVectorEufCma_succWithin_of_zeroQueryDLog
    (P : DecodablePairingGroupFamily) (decDesc : PartialDecoder P.G₀.encDesc)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) (solveX : P.G₀.Desc → List Bool → ℕ)
    {Resource : Type*} {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n₀ : ℕ} {res₀ : Resource}
    (hw : Within n₀ res₀ (bbsZeroQueryDLogForger P.toPairingGroupFamily decDesc r solveX))
    (hsolve : ∀ d ∈ (setup n₀).support, ∀ x : ZMod (P.G₀.order d),
      (solveX d (P.G₁.encode d (x • P.G₁.generator d)) : ZMod (P.G₀.order d)) = x)
    (hlt : ε n₀ res₀ < 1) :
    ¬ Game.SuccWithin (bbsVectorEufCmaGame P setup r) Within ε :=
  Game.SuccWithin.not_of_lt n₀ res₀
    (bbsZeroQueryDLogForger P.toPairingGroupFamily decDesc r solveX) hw <| by
    rw [bbsVectorEufCmaGame_bbsZeroQueryDLogForger_eq_pure_true P decDesc setup r solveX n₀
      hsolve]
    simpa [Game.succProbability] using hlt

/-- Asymptotic EUF-CMA refutation from an exact deterministic `ComputableInPolyTime` `G₁`
discrete-log solver `solveX` on `(setup n).support`: extends `solveX` via
`ComputableInPolyTime.exists_bits_extension` without requiring a descriptor decoder, producing a
uniform oracle-PPT forger whose EUF-CMA win probability is non-negligible (the `0`-query and
probability-`1` properties hold of the existential proof witness). -/
theorem not_bbsVectorEufCma_of_zeroQueryDLog
    (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) (solveX : P.G₀.Desc → List Bool → ℕ)
    (hpoly : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => solveX p.1 p.2)
      (encProd P.G₀.encDesc encBits) encNat)
    (hsolve : ∀ n, ∀ d ∈ (setup n).support, ∀ x : ZMod (P.G₀.order d),
      (solveX d (P.G₁.encode d (x • P.G₁.generator d)) : ZMod (P.G₀.order d)) = x) :
    ∃ A : Forger, IsOraclePPT (encProd encBits encBits) A ∧
      ¬ Negligible fun n => Game.succProbability (bbsVectorEufCmaGame P setup r A n) := by
  let f : P.G₀.Desc × PKPayloadWord → List Bool := fun dp =>
    let q := P.G₀.order dp.1
    encSigPayloadWord ⟨dp.2.triple.g₀Word, (q + 1 - solveX dp.1 dp.2.xWord % q) % q, 0⟩
  have hf : ComputableInPolyTime f (encProd P.G₀.encDesc encPKPayloadWord) encBits := by
    dsimp only [f]
    have _ := P.G₀.computableInPolyTime_order_comp (by polytime : ComputableInPolyTime
      (fun dp : P.G₀.Desc × PKPayloadWord => dp.1)
      (encProd P.G₀.encDesc encPKPayloadWord) P.G₀.encDesc)
    have _ := hpoly.comp (by polytime : ComputableInPolyTime
      (fun dp : P.G₀.Desc × PKPayloadWord => (dp.1, dp.2.xWord))
      (encProd P.G₀.encDesc encPKPayloadWord) (encProd P.G₀.encDesc encBits))
    realize_ppt [encSigPayloadWord]
  obtain ⟨g, hg, hagree⟩ := hf.exists_bits_extension
  let A : Forger := fun _ inp => pure (encList encNat (List.replicate r 0), g inp)
  have hA : IsOraclePPT (encProd encBits encBits) A :=
    ((ComputableInPolyTime.const (encList encNat (List.replicate r 0))).prod
      (hg.comp (ComputableInPolyTime.snd encUnary encBits))).isPPTOn.isOraclePPTOn
  refine ⟨A, hA, fun hneg => not_negligible_const (c := 1) one_ne_zero ?_⟩
  have hwin : ∀ n, bbsVectorEufCmaGame P setup r A n = PMF.pure true := fun n => by
    dsimp only [bbsVectorEufCmaGame]
    refine PMF.bind_eq_pure_of_forall_mem_support fun d hd => ?_
    have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    have hqPos : 0 < P.G₀.order d := hprime.elim.pos
    dsimp only [bbsVectorEufCmaFixed]
    rw [bbsVectorKeyGen_eval_eq, PMF.bind_map]
    refine PMF.bind_eq_pure_of_forall_mem_support fun zs _ => ?_
    dsimp only [A, Function.comp_def]
    let pk : PKPayloadWord := ⟨⟨P.G₀.encode d ((zs 0 : ZMod (P.G₀.order d)) • P.G₀.generator d),
      P.G₀.encode d ((zs 1 : ZMod (P.G₀.order d)) • P.G₀.generator d),
      List.ofFn fun i : Fin r =>
        P.G₀.encode d ((zs ⟨i.val + 3, by omega⟩ : ZMod (P.G₀.order d)) • P.G₀.generator d)⟩,
      P.G₁.encode d ((zs 2 : ZMod (P.G₀.order d)) • P.G₁.generator d)⟩
    have heq := hagree (d, pk)
    simp only [encProd_apply, encBits_apply] at heq ⊢
    rw [heq]
    dsimp only [f, pk]
    simp only [ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind, Function.comp_def]
    have hm := isMsgVector_replicate_zero (P.G₀.order d) r hqPos
    have hv := verify_dlog_one_sub_x P d r
      ((zs 0 : ZMod (P.G₀.order d)) • P.G₀.generator d)
      ((zs 1 : ZMod (P.G₀.order d)) • P.G₀.generator d)
      (fun i : Fin r => (zs ⟨i.val + 3, by omega⟩ : ZMod (P.G₀.order d)) • P.G₀.generator d)
      (zs 2 : ZMod (P.G₀.order d)) (hsolve n d hd (zs 2 : ZMod (P.G₀.order d)))
    dsimp only at hv
    simp only [hm, hv, List.contains_nil, Bool.not_false, Bool.and_self]
  simpa [hwin, Game.succProbability] using hneg

end Cslib.Crypto.BBSPlusSig

/-! ### Selective-disclosure interactive and Fiat–Shamir NIZK concrete bounds -/

namespace Cslib.Crypto.BBSPlusSig.SelectiveDisclosure

open Cslib.Crypto.BBSPlusSig Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability
open scoped ENNReal NNReal

section InteractiveBounds

variable {G₁ G₂ GT C : Type} {q r : ℕ}
  [AddCommGroup G₁] [Module (ZMod q) G₁] [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- `ProbComp` realization of the selective-disclosure prover's first-round commitment
and internal state `(blindedA, comm, r₂, ρ)`. -/
@[expose] noncomputable def bbsSDSampleCommit [NeZero q] (params : Params G₁ G₂ GT q r)
    (D : Finset (Fin r)) (w : Witness G₁ q r) (stmt : Statement G₂ q D) :
    ProbComp (Commitment G₁ GT × (ZMod q × Response q D)) :=
  (fun p : ZMod q × Response q D =>
    let blindedA := w.sig.A + p.1 • params.h₀
    (Commitment.mk blindedA (linearMap params stmt.pk D blindedA p.2), p)) <$>
    ProbComp.uniform (ZMod q × Response q D)

/-- `ProbComp` realization of `SelectiveDisclosure.simulate`, delegating the `GT` component to
`SigmaProtocol.linearSimComp`. -/
@[expose] noncomputable def bbsSDSimComp [NeZero q] [Fintype G₁] (params : Params G₁ G₂ GT q r)
    (D : Finset (Fin r)) (ι : C ↪ ZMod q) (stmt : Statement G₂ q D) (c : C) :
    ProbComp (Commitment G₁ GT × Response q D) := do
  let blindedA ← ProbComp.uniform G₁
  let ⟨t, z⟩ ← SigmaProtocol.linearSimComp
    (linearMap params stmt.pk D) (target params D stmt) ι blindedA c
  pure (⟨blindedA, t⟩, z)

private theorem commitRealizedBy_bbsSDSampleCommit [NeZero q] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q) :
    (sigmaProtocol params D ι).CommitRealizedBy (bbsSDSampleCommit params D) := by
  intro w stmt
  simp [bbsSDSampleCommit, sigmaProtocol, ProbComp.eval_uniform]

private theorem eval_bbsSDSimComp [NeZero q] [Fintype G₁] (params : Params G₁ G₂ GT q r)
    (D : Finset (Fin r)) (ι : C ↪ ZMod q) (stmt : Statement G₂ q D) (c : C) :
    (bbsSDSimComp params D ι stmt c).eval = simulate params D ι stmt c := by
  simp only [bbsSDSimComp, simulate, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, SigmaProtocol.eval_linearSimComp]
  refine congrArg ((PMF.uniformOfFintype G₁).bind ·) (funext fun blindedA => ?_)
  simp [PMF.map, Function.comp_def]

/-- Concrete `0`-advantage interactive honest-verifier zero knowledge for selective disclosure over
any resource predicate `Within`, assuming `|G₁| = q` and `params.h₀ ≠ 0`. Uses the exact-uniform
/`PMF`-level simulator `bbsSDSimComp` (`simulate`), with no PPT efficiency certificate (`#5293`). -/
theorem bbsSD_hvzk_indistinguishableWithin [Fintype C] [Nonempty C] [DecidableEq GT] [Fintype G₁]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    [Fact (Nat.Prime q)] (hcard : Fintype.card G₁ = q) (hh₀ : params.h₀ ≠ 0)
    {w : Witness G₁ q r} {stmt : Statement G₂ q D} (hw : Rel params D w stmt)
    {Resource : Type*}
    (Within : ℕ → Resource →
      ((sigmaProtocol params D ι).interactiveSpec.Transcript → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      ((sigmaProtocol params D ι).interactiveHVZKRealGame (bbsSDSampleCommit params D) stmt w)
      ((sigmaProtocol params D ι).interactiveHVZKSimGame (bbsSDSimComp params D ι) stmt)
      Within (fun _ _ => 0) :=
  indistinguishableWithin_interactiveHVZK_of_hvzk
    (SpecialHVZK.hvzk_zero (sigmaProtocol_specialHVZK params D ι hcard hh₀)
      (commitRealizedBy_bbsSDSampleCommit params D ι) (eval_bbsSDSimComp params D ι))
    hw Within

/-- Concrete `0`-advantage presentation unlinkability across any two valid witnesses `w₀, w₁`
satisfying `Rel params D w stmt` when `|G₁| = q` and `params.h₀ ≠ 0`. -/
theorem bbsSD_unlinkable_indistinguishableWithin [Fintype C] [Nonempty C] [DecidableEq GT]
    [Fintype G₁] (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    [Fact (Nat.Prime q)] (hcard : Fintype.card G₁ = q) (hh₀ : params.h₀ ≠ 0)
    {w₀ w₁ : Witness G₁ q r} {stmt : Statement G₂ q D}
    (hw₀ : Rel params D w₀ stmt) (hw₁ : Rel params D w₁ stmt)
    {Resource : Type*}
    (Within : ℕ → Resource →
      ((sigmaProtocol params D ι).interactiveSpec.Transcript → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      ((sigmaProtocol params D ι).interactiveHVZKRealGame (bbsSDSampleCommit params D) stmt w₀)
      ((sigmaProtocol params D ι).interactiveHVZKRealGame (bbsSDSampleCommit params D) stmt w₁)
      Within (fun _ _ => 0) := by
  intro n res dist hdist
  have h0 := bbsSD_hvzk_indistinguishableWithin params D ι hcard hh₀ hw₀ Within n res dist hdist
  have h1 := bbsSD_hvzk_indistinguishableWithin params D ι hcard hh₀ hw₁ Within n res dist hdist
  game_trans using [h0, h1]

/-- Deterministic transcript distinguisher checking whether `blindedA = targetA`, breaking
both presentation unlinkability and simulation HVZK when `params.h₀ = 0`. -/
@[expose] noncomputable def bbsSDZeroH0Distinguisher [NeZero q] [DecidableEq G₁] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (targetA : G₁) (τ : (sigmaProtocol params D ι).interactiveSpec.Transcript) :
    ProbComp Bool :=
  pure (decide (((sigmaProtocol params D ι).commitOfTranscript τ).blindedA = targetA))

private theorem interactiveHVZKRealGame_zeroH0_eq [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq G₁] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (hh₀ : params.h₀ = 0) (stmt : Statement G₂ q D) (w : Witness G₁ q r)
    (targetA : G₁) (n : ℕ) :
    (sigmaProtocol params D ι).interactiveHVZKRealGame (bbsSDSampleCommit params D) stmt w
      (bbsSDZeroH0Distinguisher params D ι targetA) n =
      PMF.pure (decide (w.sig.A = targetA)) := by
  dsimp only [SigmaProtocol.interactiveHVZKRealGame]
  have hmap := (sigmaProtocol params D ι).map_transcript_eval_toInteractiveReduction_run
    (commitRealizedBy_bbsSDSampleCommit params D ι) stmt w
  have hbm :
      ((Cslib.Interactive.World.plain.eval
          (((sigmaProtocol params D ι).toInteractiveReduction (bbsSDSampleCommit params D)).run
            stmt w)).bind
        fun exec => (bbsSDZeroH0Distinguisher params D ι targetA exec.transcript).eval) =
      ((Cslib.Interactive.World.plain.eval
          (((sigmaProtocol params D ι).toInteractiveReduction (bbsSDSampleCommit params D)).run
            stmt w)).map
          Cslib.Interactive.Execution.transcript).bind
        fun t => (bbsSDZeroH0Distinguisher params D ι targetA t).eval :=
    (PMF.bind_map _ Cslib.Interactive.Execution.transcript
      (fun t => (bbsSDZeroH0Distinguisher params D ι targetA t).eval)).symm
  rw [PMF.monad_bind_eq_bind, hbm, hmap, PMF.bind_map]
  refine PMF.bind_eq_pure_of_forall_mem_support fun tcz htcz => ?_
  rcases tcz with ⟨t, c, z⟩
  simp only [SigmaProtocol.conversation, PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at htcz
  rcases htcz with ⟨⟨t', st⟩, hcommit, c', _, hEq⟩
  rw [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hEq
  have hteq : t = t' := (Prod.mk.inj hEq).1
  have hcommit' : (t', (st : ZMod q × Response q D)) ∈
      ((PMF.uniformOfFintype (ZMod q × Response q D)).map fun ⟨r₂, ρ⟩ =>
        let blindedA := w.sig.A + r₂ • params.h₀
        (⟨blindedA, linearMap params stmt.pk D blindedA ρ⟩, (r₂, ρ))).support :=
    hcommit
  rw [PMF.mem_support_map_iff] at hcommit'
  rcases hcommit' with ⟨⟨r₂, ρ⟩, _, ht⟩
  have hblind : t.blindedA = w.sig.A := by
    have ht1 : t = Commitment.mk (w.sig.A + r₂ • params.h₀)
        ((linearMap params stmt.pk D (w.sig.A + r₂ • params.h₀)) ρ) := by
      rw [hteq]
      exact (Prod.mk.inj ht).1.symm
    rw [ht1, hh₀, smul_zero, add_zero]
  simp [bbsSDZeroH0Distinguisher, ProbComp.eval_pure, hblind, commitOfTranscript,
    transcriptOfConversation]

/-- Degenerate-`h₀` unlinkability refutation: when `params.h₀ = 0` and two witnesses have distinct
`sig.A`, `bbsSDZeroH0Distinguisher` achieves distinguishing advantage `1`, refuting
`Game.IndistinguishableWithin` for any bound `ε n₀ res₀ < 1`. -/
theorem not_bbsSD_unlinkable_of_h0_eq_zero [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq G₁] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (hh₀ : params.h₀ = 0) (stmt : Statement G₂ q D) (w₀ w₁ : Witness G₁ q r)
    (hne : w₀.sig.A ≠ w₁.sig.A) {Resource : Type*}
    {Within : ℕ → Resource →
      ((sigmaProtocol params D ι).interactiveSpec.Transcript → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {res₀ : Resource}
    (hw : Within n₀ res₀ (bbsSDZeroH0Distinguisher params D ι w₀.sig.A))
    (hlt : ε n₀ res₀ < 1) :
    ¬ Game.IndistinguishableWithin
      ((sigmaProtocol params D ι).interactiveHVZKRealGame (bbsSDSampleCommit params D) stmt w₀)
      ((sigmaProtocol params D ι).interactiveHVZKRealGame (bbsSDSampleCommit params D) stmt w₁)
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n₀ res₀
    (bbsSDZeroH0Distinguisher params D ι w₀.sig.A) hw <| by
    rw [interactiveHVZKRealGame_zeroH0_eq params D ι hh₀ stmt w₀ w₀.sig.A n₀,
      interactiveHVZKRealGame_zeroH0_eq params D ι hh₀ stmt w₁ w₀.sig.A n₀]
    simpa [Ne.symm hne, Game.succProbability, PMF.pure_apply] using hlt

/-- Degenerate-`h₀` HVZK gap: when `params.h₀ = 0`, `bbsSDZeroH0Distinguisher w.sig.A` separates
honest presentations from `bbsSDSimComp` with exact advantage `1 - |G₁|⁻¹`. -/
theorem advantage_bbsSDZeroH0Distinguisher_hvzk_eq [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq G₁] [DecidableEq GT] [Fintype G₁]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (hh₀ : params.h₀ = 0) (stmt : Statement G₂ q D) (w : Witness G₁ q r) (n : ℕ) :
    Game.advantage
        ((sigmaProtocol params D ι).interactiveHVZKRealGame (bbsSDSampleCommit params D) stmt w
          (bbsSDZeroH0Distinguisher params D ι w.sig.A) n)
        ((sigmaProtocol params D ι).interactiveHVZKSimGame (bbsSDSimComp params D ι) stmt
          (bbsSDZeroH0Distinguisher params D ι w.sig.A) n) =
      1 - (Fintype.card G₁ : ℝ≥0)⁻¹ := by
  have hsim :
      ((sigmaProtocol params D ι).interactiveHVZKSimGame (bbsSDSimComp params D ι) stmt
        (bbsSDZeroH0Distinguisher params D ι w.sig.A) n) true =
        (Fintype.card G₁ : ℝ≥0∞)⁻¹ := by
    have hdist : ∀ (a : G₁) (u : GT) (c : C) (z : Response q D),
        ((bbsSDZeroH0Distinguisher params D ι w.sig.A
          ((sigmaProtocol params D ι).interactiveTranscript ⟨a, u⟩ c z)).eval) true =
          if a = w.sig.A then (1 : ℝ≥0∞) else 0 := fun a u c z => by
      simp only [bbsSDZeroH0Distinguisher, ProbComp.eval_pure,
        commitOfTranscript_interactiveTranscript, PMF.pure_apply]
      split_ifs with h1 h2 <;> simp_all
    simp only [SigmaProtocol.interactiveHVZKSimGame, (sigmaProtocol params D ι).eval_interactiveSim,
      eval_bbsSDSimComp, simulate, linearSimulate, pmf_norm, Function.comp_def]
    simp_rw [PMF.bind_apply, hdist, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [tsum_eq_single w.sig.A]
    · simp [PMF.uniformOfFintype_apply]
    · intro a ha
      simp [ha]
  have hsim' :
      Game.succProbability
        ((sigmaProtocol params D ι).interactiveHVZKSimGame (bbsSDSimComp params D ι) stmt
          (bbsSDZeroH0Distinguisher params D ι w.sig.A) n) = (Fintype.card G₁ : ℝ≥0)⁻¹ := by
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, hsim,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
  rw [interactiveHVZKRealGame_zeroH0_eq params D ι hh₀ stmt w w.sig.A n, decide_eq_true rfl,
    Game.advantage_pure_true_left, Game.failProbability_eq, hsim']

/-- Deterministic cheating prover strategy for a known challenge `c₀`, sending
`comm := -ι c₀ • target params D stmt 0` and response `0` with `blindedA = 0`. -/
@[expose] noncomputable def bbsSDSingleChallengeProver [NeZero q]
    [DecidableEq GT] (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (stmt : Statement G₂ q D) (c₀ : C) :
    ℕ → ProbOracleComp OracleSpec.empty
      (Cslib.Interactive.ProverStrategy (ProbOracleComp OracleSpec.empty)
        (sigmaProtocol params D ι).interactiveSpec Unit) :=
  (sigmaProtocol params D ι).interactiveFixedProver ⟨0, -(ι c₀ • target params D stmt 0)⟩ 0

/-- When `|C| = 1`, `bbsSDSingleChallengeProver` convinces the interactive verifier with exact
probability `1` (`= 1`). -/
theorem succProbability_bbsSD_soundGame_singleChallenge_eq_one [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq GT] (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (stmt : Statement G₂ q D) (c₀ : C) (hcard : Fintype.card C = 1) (n : ℕ) :
    Game.succProbability
      ((sigmaProtocol params D ι).soundGame stmt
        (bbsSDSingleChallengeProver params D ι stmt c₀) n) = 1 := by
  have hsub : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hver : ∀ c : C, (sigmaProtocol params D ι).verify stmt
      ⟨0, -(ι c₀ • target params D stmt 0)⟩ c 0 = true := fun c => by
    have hc : c = c₀ := Subsingleton.elim c c₀
    subst hc
    dsimp only [sigmaProtocol]
    simp [map_zero]
  have hsamplers : (sigmaProtocol params D ι).toInteractiveVerifier.samplers =
      (ProbComp.uniform C, ()) := rfl
  rw [SigmaProtocol.soundGame, bbsSDSingleChallengeProver,
    Cslib.Interactive.World.plain_eval_execute, hsamplers]
  simp [Game.succProbability, pmf_norm, SigmaProtocol.interactiveFixedProver,
    Cslib.Interactive.runStrategy, Cslib.Interactive.plainLaw_sample, ProbComp.eval_uniform,
    SigmaProtocol.toInteractiveVerifier_outputOn, SigmaProtocol.commitOfTranscript,
    SigmaProtocol.challengeOfTranscript, SigmaProtocol.responseOfTranscript, hver, hcard]

/-- Fixed-challenge soundness refutation: when `|C| = 1`, selective disclosure cannot satisfy
`Game.SuccWithin` with any bound `ε n₀ r₀ < 1`. -/
theorem not_bbsSD_soundGame_succWithin_of_fixed [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq GT] (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (stmt : Statement G₂ q D) (c₀ : C) (hcard : Fintype.card C = 1)
    {Resource : Type*}
    {Within : ℕ → Resource →
      (ℕ → ProbOracleComp OracleSpec.empty
        (Cslib.Interactive.ProverStrategy (ProbOracleComp OracleSpec.empty)
          (sigmaProtocol params D ι).interactiveSpec Unit)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hw : Within n₀ r₀ (bbsSDSingleChallengeProver params D ι stmt c₀))
    (hlt : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin ((sigmaProtocol params D ι).soundGame stmt) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (bbsSDSingleChallengeProver params D ι stmt c₀) hw <| by
    simpa [succProbability_bbsSD_soundGame_singleChallenge_eq_one
      params D ι stmt c₀ hcard n₀] using hlt

end InteractiveBounds

section FiatShamirNIZKBounds

variable {G₁ G₂ GT C : ℕ → Type} {q r : ℕ → ℕ}
  [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
  [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
  [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)]
  [∀ n, Fact (Nat.Prime (q n))]
  [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)]

/-- Query-bounded concrete `(Qp, Qro)` adaptive multi-theorem Fiat–Shamir ROM zero knowledge for
selective disclosure, with distinguishing advantage `nizkZKError Qp Qro (q n)⁻¹` against the
exact-uniform / `PMF`-level simulator `simulate` (quantifying over computationally unbounded
query-bounded distinguishers, with no simulator PPT certificate; `#5293`). -/
theorem bbsSD_nizk_zk_withinQueries [∀ n, DecidableEq (G₁ n)] [∀ n, DecidableEq (G₂ n)]
    [∀ n, DecidableEq (GT n)] [∀ n, Fintype (G₁ n)]
    (params : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n) (r n))
    (D : ∀ n, Finset (Fin (r n))) (ι : ∀ n, C n ↪ ZMod (q n))
    (hcard : ∀ n, Fintype.card (G₁ n) = q n) (hh₀ : ∀ n, (params n).h₀ ≠ 0)
    (valid : ∀ n, Witness (G₁ n) (q n) (r n) → Statement (G₂ n) (q n) (D n) → Bool)
    (hvalid : ∀ n w stmt, valid n w stmt = true → Rel (params n) (D n) w stmt) :
    Game.IndistinguishableWithin
      (fun dist n => (sigmaProtocol (params n) (D n) (ι n)).fiatShamirNIZKRealGame (valid n)
        (dist n))
      (fun dist n => fiatShamirNIZKSimGame (simulate (params n) (D n) (ι n)) (valid n) (dist n))
      (WithinNIZKCalls (fun n => Witness (G₁ n) (q n) (r n)) (fun n => Statement (G₂ n) (q n) (D n))
        (fun n => Commitment (G₁ n) (GT n)) C (fun n => Response (q n) (D n)))
      (fun n res => nizkZKError res.1 res.2 (q n : ℝ≥0)⁻¹) :=
  fiatShamirNIZK_zk_withinQueries
    (fun n => sigmaProtocol (params n) (D n) (ι n))
    (fun n => Rel (params n) (D n))
    (fun n => simulate (params n) (D n) (ι n))
    valid (fun n => (q n : ℝ≥0)⁻¹) hvalid
    (fun n => sigmaProtocol_specialHVZK (params n) (D n) (ι n) (hcard n) (hh₀ n))
    (fun n => sigmaProtocol_unpredictableCommitments (params n) (D n) (ι n) (hh₀ n))

/-- Query-bounded asymptotic Fiat–Shamir ROM zero knowledge for selective disclosure whenever
`1 / q n` is negligible, against the exact-uniform / `PMF`-level simulator `simulate` (with no
simulator PPT efficiency certificate; `#5293`). -/
theorem bbsSD_nizk_zk_queryBounded [∀ n, DecidableEq (G₁ n)] [∀ n, DecidableEq (G₂ n)]
    [∀ n, DecidableEq (GT n)] [∀ n, Fintype (G₁ n)]
    (params : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n) (r n))
    (D : ∀ n, Finset (Fin (r n))) (ι : ∀ n, C n ↪ ZMod (q n))
    (hcard : ∀ n, Fintype.card (G₁ n) = q n) (hh₀ : ∀ n, (params n).h₀ ≠ 0)
    (valid : ∀ n, Witness (G₁ n) (q n) (r n) → Statement (G₂ n) (q n) (D n) → Bool)
    (hvalid : ∀ n w stmt, valid n w stmt = true → Rel (params n) (D n) w stmt)
    (hq : Negligible fun n => (q n : ℝ≥0)⁻¹) :
    Game.Indistinguishable
      (fun dist n => (sigmaProtocol (params n) (D n) (ι n)).fiatShamirNIZKRealGame (valid n)
        (dist n))
      (fun dist n => fiatShamirNIZKSimGame (simulate (params n) (D n) (ι n)) (valid n) (dist n))
      fun dist => ∃ Qp Qro : ℕ → ℕ, PolynomiallyBounded Qp ∧ PolynomiallyBounded Qro ∧
        ∀ n, WithinNIZKCalls (fun m => Witness (G₁ m) (q m) (r m))
          (fun m => Statement (G₂ m) (q m) (D m)) (fun m => Commitment (G₁ m) (GT m)) C
          (fun m => Response (q m) (D m)) n (Qp n, Qro n) dist :=
  fiatShamirNIZK_zk_queryBounded
    (fun n => sigmaProtocol (params n) (D n) (ι n))
    (fun n => Rel (params n) (D n))
    (fun n => simulate (params n) (D n) (ι n))
    valid (fun n => (q n : ℝ≥0)⁻¹) hvalid
    (fun n => sigmaProtocol_specialHVZK (params n) (D n) (ι n) (hcard n) (hh₀ n))
    (fun n => sigmaProtocol_unpredictableCommitments (params n) (D n) (ι n) (hh₀ n))
    hq

end FiatShamirNIZKBounds

end Cslib.Crypto.BBSPlusSig.SelectiveDisclosure
