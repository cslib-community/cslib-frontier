/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security Bounds and Refutations for Word-Level LSAG

This module lifts the non-asymptotic word-level LSAG reductions of
`CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability` (`lsagEufCmaGame_succProb_le`
and `lsagLinkabilityGame_succProb_le`) to concrete `(t, q, ε)` resource bounds, uniform
`PrimeOrderGroupFamily.WithinDiscreteLogControl` bounds, asymptotic security recovery from
concrete bounds, and explicit concrete and asymptotic counterexamples showing the necessity of
`DiscreteLog` and challenge-length assumptions.

## Scope and limitations

* Concrete `ControlProfile` transfers bound `DiscreteLog` against
  `PrimeOrderGroupFamily.WithinDiscreteLogControl`, so `controlProfile` bounds track the fixed
  saved-coin replay realization of uniform strict oracle-PPT adversaries rather than an explicit
  per-adversary polynomial step overhead formula in `(machine, c, dm)`.
* Refutation witnesses construct explicit `1`-query (`lsagSmallOrderForge` /
  `lsagSmallOrderLinkAdv`) and `0`-query (`lsagZeroQueryChallengeForge` /
  `lsagZeroQueryChallengeLinkAdv`) adversaries over singleton sub-rings drawn from `lsagKeysGen`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagConcreteError`: concrete `(t, q, εDL)` error
  surface combining exponent sampling error, ROM-simulation divergence, challenge collisions, and
  two-pass forking discrete-logarithm extraction.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagSmallOrderForge`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagSmallOrderLinkAdv`: `1`-`Hash`-query small-order
  EUF-CMA and `t`-linkability adversaries via bounded exponent search.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagZeroQueryChallengeForge`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagZeroQueryChallengeLinkAdv`: `0`-query
  adversaries guessing a zero challenge string of length `chalBits n`.

## Main results

* `DecodablePrimeOrderGroupFamily.lsagEufCmaGame_succProb_le_of_computesOracleInTimeOn`,
  `DecodablePrimeOrderGroupFamily.lsagLinkabilityGame_succProb_le_of_computesOracleInTimeOn`:
  pointwise `(t, q, ε)` reductions from concrete `ComputesOracleInTimeOn` adversaries to
  `discreteLogGame` via `lsagConcreteError`.
* `DecodablePrimeOrderGroupFamily.lsagEufCmaGame_succProb_le_of_controlWithin`,
  `DecodablePrimeOrderGroupFamily.lsagLinkabilityGame_succProb_le_of_controlWithin`:
  uniform `WithinDiscreteLogControl` bounds across all security parameters `n`.
* `DecodablePrimeOrderGroupFamily.lsagFixedBaseHonestRingEufCmaSecure_of_computesOracleInTime`,
  `DecodablePrimeOrderGroupFamily.lsagFixedBaseWitnessedLinkableSecure_of_computesOracleInTime`:
  asymptotic recovery of `LSAGFixedBaseHonestRingEufCmaSecure` and
  `LSAGFixedBaseWitnessedLinkableSecure` from concrete `(t, q, ε)` security.
* `DecodablePrimeOrderGroupFamily.not_lsagEufCma_succWithin_of_smallOrder`,
  `DecodablePrimeOrderGroupFamily.not_lsagLinkability_succWithin_of_smallOrder`,
  `DecodablePrimeOrderGroupFamily.not_lsagFixedBaseHonestRingEufCmaSecure_of_smallOrder`,
  `DecodablePrimeOrderGroupFamily.not_lsagFixedBaseWitnessedLinkableSecure_of_smallOrder`:
  concrete and asymptotic breaks without discrete-log hardness.
* `DecodablePrimeOrderGroupFamily.not_lsagEufCma_succWithin_of_zeroQueryChallenge`,
  `DecodablePrimeOrderGroupFamily.not_lsagLinkability_succWithin_of_zeroQueryChallenge`,
  `DecodablePrimeOrderGroupFamily.not_lsagFixedBaseHonestRingEufCmaSecure_of_zeroQueryChallenge`,
  `DecodablePrimeOrderGroupFamily.not_lsagFixedBaseWitnessedLinkableSecure_of_zeroQueryChallenge`:
  exact `0`-query `(2 ^ chalBits n)⁻¹` tightness and asymptotic breaks when `chalBits` does not
  keep `2 ^ (-chalBits n)` negligible.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability
open Cslib.Probability.ControlTime
open _root_.Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Concrete error surface and pointwise `(t, q, ε)` reductions -/

/-- Shared concrete error bound for word-level LSAG unforgeability and `t`-linkability under
two-pass forking discrete-logarithm extraction. -/
@[expose] noncomputable def lsagConcreteError
    (n ringSize chalBits Q_real ringMaxReal Q_adv ringMax : ℕ) (εDL : ℝ) : ℝ :=
  let Q_fork := Q_adv + Q_adv + 1
  ((1 + ringSize : ℕ) : ℝ) / 2 ^ n +
    (Q_real : ℝ) * (((ringMaxReal + 1 : ℕ) : ℝ) / 2 ^ n +
      ((ringMaxReal * (Q_real * max 1 ringMaxReal + ringMaxReal) : ℕ) : ℝ) / 2 ^ chalBits) +
    (dyadicSize Q_adv * dyadicSize Q_fork : ℝ) *
      ((Q_fork : ℝ) / 2 ^ chalBits +
        √((Q_fork : ℝ) * (dyadicSize ringSize : ℝ) *
          (εDL + ((1 + ringSize + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n)))

private theorem lsagConcreteError_mono_dl {n ringSize chalBits Q_real ringMaxReal Q_adv ringMax : ℕ}
    {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    lsagConcreteError n ringSize chalBits Q_real ringMaxReal Q_adv ringMax ε₁ ≤
      lsagConcreteError n ringSize chalBits Q_real ringMaxReal Q_adv ringMax ε₂ := by
  dsimp only [lsagConcreteError]
  gcongr

private theorem lsagRunOracle_eq_of_computesOracleInTimeOn_le
    {Out : Type} {encOut : Out ↪ List Bool}
    {t : ℕ → ℕ} {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (hcomp : ComputesOracleInTimeOn (encProd encUnary (encWordLSAGPublicInput F)) encOut
      (fun a => t (encProd encUnary (encWordLSAGPublicInput F) a).length) program)
    (n pubLen : ℕ) :
    let clock := stepEnvelope t pubLen
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : _root_.Turing.MultiTapePTM k Bool Control Bool),
      ∀ a : ℕ × WordLSAGPublicInput F,
        a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubLen * (a.1 + 1) ^ 0 →
        ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encOut <$> program a) s =
          ProbOracleComp.runWith oracle
            (_root_.Turing.MultiTapePTM.runOracle machine
              (clock * ((encProd encUnary (encWordLSAGPublicInput F) a).length + 1) ^ 0)
              (encProd encUnary (encWordLSAGPublicInput F) a)) s := by
  intro clock
  obtain ⟨_, k, Control, hfin, machine, hmach⟩ := hcomp
  refine ⟨k, Control, hfin, machine, fun a _ hlen Store oracle s => ?_⟩
  obtain ⟨hlaw, hhalt⟩ := hmach a Store oracle s
  simp only [Nat.pow_zero, Nat.mul_one] at hlen ⊢
  rw [hlaw, _root_.Turing.MultiTapePTM.runOracle_eq_map,
    _root_.Turing.MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
    _root_.Turing.MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted machine oracle _
      (le_stepEnvelope t hlen) s hhalt]

private theorem lsagGame_succProb_le_of_computesOracleInTimeOn
    {Out : Type} {encOut : Out ↪ List Bool} (isLink : Bool)
    (game : (ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out) → ℕ → Game)
    (setup : ℕ → PMF F.Desc) {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out} {t : ℕ → ℕ}
    (hcomp : ComputesOracleInTimeOn (encProd encUnary (encWordLSAGPublicInput F)) encOut
      (fun a => t (encProd encUnary (encWordLSAGPublicInput F) a).length) program)
    (n pubLen Q_real ringMaxReal : ℕ)
    (hgame : ∀ {k : ℕ} {Control : Type} [Finite Control]
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (dc dd : ℕ),
      (∀ a : ℕ × WordLSAGPublicInput F,
        a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubLen * (a.1 + 1) ^ 0 →
        ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encOut <$> program a) s =
          ProbOracleComp.runWith oracle
            (_root_.Turing.MultiTapePTM.runOracle machine
              (stepEnvelope t pubLen *
                ((encProd encUnary (encWordLSAGPublicInput F) a).length + 1) ^ 0)
              (encProd encUnary (encWordLSAGPublicInput F) a)) s) →
      (∀ w : List Bool,
        (decoderWordLSAGSignReq.decode w).ring.length ≤ dc * (w.length + 1) ^ dd) →
      (Game.succProbability (game program n) : ℝ) ≤
        lsagConcreteError n (ringSize n) (chalBits n) Q_real ringMaxReal
          (stepEnvelope t pubLen) (dc * (stepEnvelope t pubLen + 1) ^ dd)
          (Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup
            (F.lsagGenericDLAdversary isLink ringSize chalBits
              (fun _ => stepEnvelope t pubLen)
              (fun _ => dc * (stepEnvelope t pubLen + 1) ^ dd)
              (fun _ => stepEnvelope t pubLen)
              (fun _ => stepEnvelope t pubLen + stepEnvelope t pubLen + 1)
              (fun _ => stepEnvelope t pubLen) machine (stepEnvelope t pubLen) 0 pubLen 0)
            n) : ℝ)) :
    let clock := stepEnvelope t pubLen
    ∃ (dc dd : ℕ) (dlAdv : ℕ → F.Desc × List Bool → ProbComp (List Bool)),
      IsPPTOn F.toPrimeOrderGroupFamily.encDiscreteLogInput encBits
        (fun x => dlAdv x.1 x.2) ∧
      (Game.succProbability (game program n) : ℝ) ≤
        lsagConcreteError n (ringSize n) (chalBits n) Q_real ringMaxReal clock
          (dc * (clock + 1) ^ dd)
          (Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n) : ℝ) := by
  intro clock
  obtain ⟨dc, dd, hreqLen⟩ := length_decoderWordLSAGSignReq_ring_le
  obtain ⟨k, Control, _, machine, hrun⟩ :=
    F.lsagRunOracle_eq_of_computesOracleInTimeOn_le hcomp n pubLen
  let dlAdv := F.lsagGenericDLAdversary isLink ringSize chalBits
    (fun _ => clock) (fun _ => dc * (clock + 1) ^ dd) (fun _ => clock)
    (fun _ => clock + clock + 1) (fun _ => clock) machine clock 0 pubLen 0
  have hppt : IsPPTOn F.toPrimeOrderGroupFamily.encDiscreteLogInput encBits
      (fun x => dlAdv x.1 x.2) :=
    F.isPPTOn_lsagGenericDLAdversary isLink hring hchal (ComputableInPolyTime.const _)
      (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
      (ComputableInPolyTime.const _) (ComputableInPolyTime.const _) machine clock 0 pubLen 0
  exact ⟨dc, dd, dlAdv, hppt, hgame machine dc dd hrun hreqLen⟩

/-- **Pointwise `(t, q, ε)` concrete EUF-CMA reduction**: any concrete `ComputesOracleInTimeOn`
adversary making at most `Q_real` queries with signing ring lengths at most `ringMaxReal` on
public inputs of length `≤ pubLen` reduces at security parameter `n` to an explicit `IsPPTOn`
discrete-logarithm extractor bounded by `lsagConcreteError`. -/
theorem lsagEufCmaGame_succProb_le_of_computesOracleInTimeOn
    (setup : ℕ → PMF F.Desc) {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge}
    {t : ℕ → ℕ}
    (hcomp : ComputesOracleInTimeOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGForge
      (fun a => t (encProd encUnary (encWordLSAGPublicInput F) a).length) program)
    (n pubLen Q_real ringMaxReal : ℕ)
    (hq : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, hWord, pkList⟩)).length ≤ pubLen →
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded Q_real)
    (hrm : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, hWord, pkList⟩)).length ≤ pubLen →
      (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun req => req.1 = false →
          (decoderWordLSAGSignReq.decode req.2).ring.length ≤ ringMaxReal))
    (hord : ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hlenReal : ∀ d ∈ (setup n).support,
      ∀ hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support,
      ∀ kp ∈ (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).support,
        (encProd encUnary (encWordLSAGPublicInput F)
          (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubLen)
    (hlenIdeal : ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤ pubLen) :
    let clock := stepEnvelope t pubLen
    ∃ (dc dd : ℕ) (dlAdv : ℕ → F.Desc × List Bool → ProbComp (List Bool)),
      IsPPTOn F.toPrimeOrderGroupFamily.encDiscreteLogInput encBits
        (fun x => dlAdv x.1 x.2) ∧
      (Game.succProbability (F.lsagEufCmaGame setup ringSize chalBits program n) : ℝ) ≤
        lsagConcreteError n (ringSize n) (chalBits n) Q_real ringMaxReal clock
          (dc * (clock + 1) ^ dd)
          (Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n) : ℝ) :=
  F.lsagGame_succProb_le_of_computesOracleInTimeOn false
    (fun p m => F.lsagEufCmaGame setup ringSize chalBits p m) setup hring hchal hcomp n pubLen
    Q_real ringMaxReal fun machine dc dd hrun hreqLen => by
      have h := F.lsagEufCmaGame_succProb_le setup ringSize chalBits machine _ 0 pubLen 0 dc dd n
        hrun hreqLen (fun _ => Q_real) (fun _ => ringMaxReal)
        (fun d hd hWord pkList hlen => by
          simp only [Nat.pow_zero, Nat.mul_one] at hlen
          exact ⟨hq d hd hWord pkList hlen, hrm d hd hWord pkList hlen⟩)
        hord (fun d hd hWord hh kp hkp => by simpa using hlenReal d hd hWord hh kp hkp)
        (fun d hd beta sks => by simpa using hlenIdeal d hd beta sks)
      simpa only [lsagConcreteError, Nat.pow_zero, Nat.mul_one] using h

/-- **Pointwise `(t, q, ε)` concrete `t`-linkability reduction**: any concrete
`ComputesOracleInTimeOn` adversary making at most `Q_real` queries with signing ring lengths at
most `ringMaxReal` on public inputs of length `≤ pubLen` reduces at security parameter `n` to an
explicit `IsPPTOn` discrete-logarithm extractor bounded by `lsagConcreteError`. -/
theorem lsagLinkabilityGame_succProb_le_of_computesOracleInTimeOn
    (setup : ℕ → PMF F.Desc) {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut}
    {t : ℕ → ℕ}
    (hcomp : ComputesOracleInTimeOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGLinkOut
      (fun a => t (encProd encUnary (encWordLSAGPublicInput F) a).length) program)
    (n pubLen Q_real ringMaxReal : ℕ)
    (hq : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, hWord, pkList⟩)).length ≤ pubLen →
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded Q_real)
    (hrm : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, hWord, pkList⟩)).length ≤ pubLen →
      (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun req => req.1 = false →
          (decoderWordLSAGSignReq.decode req.2).ring.length ≤ ringMaxReal))
    (hord : ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hlenReal : ∀ d ∈ (setup n).support,
      ∀ hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support,
      ∀ kp ∈ (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).support,
        (encProd encUnary (encWordLSAGPublicInput F)
          (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubLen)
    (hlenIdeal : ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤ pubLen) :
    let clock := stepEnvelope t pubLen
    ∃ (dc dd : ℕ) (dlAdv : ℕ → F.Desc × List Bool → ProbComp (List Bool)),
      IsPPTOn F.toPrimeOrderGroupFamily.encDiscreteLogInput encBits
        (fun x => dlAdv x.1 x.2) ∧
      (Game.succProbability (F.lsagLinkabilityGame setup ringSize chalBits program n) : ℝ) ≤
        lsagConcreteError n (ringSize n) (chalBits n) Q_real ringMaxReal clock
          (dc * (clock + 1) ^ dd)
          (Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n) : ℝ) :=
  F.lsagGame_succProb_le_of_computesOracleInTimeOn true
    (fun p m => F.lsagLinkabilityGame setup ringSize chalBits p m) setup hring hchal hcomp n pubLen
    Q_real ringMaxReal fun machine dc dd hrun hreqLen => by
      have h := F.lsagLinkabilityGame_succProb_le setup ringSize chalBits machine _ 0 pubLen 0 dc dd
        n hrun hreqLen (fun _ => Q_real) (fun _ => ringMaxReal)
        (fun d hd hWord pkList hlen => by
          simp only [Nat.pow_zero, Nat.mul_one] at hlen
          exact ⟨hq d hd hWord pkList hlen, hrm d hd hWord pkList hlen⟩)
        hord (fun d hd hWord hh kp hkp => by simpa using hlenReal d hd hWord hh kp hkp)
        (fun d hd beta sks => by simpa using hlenIdeal d hd beta sks)
      simpa only [lsagConcreteError, Nat.pow_zero, Nat.mul_one] using h

/-! ### Uniform `WithinDiscreteLogControl` bounds and asymptotic recovery -/

private theorem lsagProgram_query_bounds_of_isOraclePPTOn
    {Out : Type} {encOut : Out ↪ List Bool}
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (hprog : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encOut program)
    (pubC pubD dc dd : ℕ)
    (hreqLen : ∀ w : List Bool,
      (decoderWordLSAGSignReq.decode w).ring.length ≤ dc * (w.length + 1) ^ dd) :
    let Q_real : ℕ → ℕ := fun n =>
      hprog.query_bounds.choose *
        (pubC * (n + 1) ^ pubD + 1) ^ hprog.query_bounds.choose_spec.choose
    let ringMaxReal : ℕ → ℕ := fun n => dc * (Q_real n + 1) ^ dd
    ∀ (n : ℕ) (d : F.Desc) (hWord : List Bool) (pkList : List (List Bool)),
      (encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, hWord, pkList⟩)).length ≤ pubC * (n + 1) ^ pubD →
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
      (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun q => q.1 = false →
          (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n) := by
  intro Q_real ringMaxReal n d hWord pkList hlen
  obtain ⟨h1, h2⟩ := hprog.query_bounds.choose_spec.choose_spec (n, ⟨d, hWord, pkList⟩)
  have hpow : hprog.query_bounds.choose * ((encProd encUnary (encWordLSAGPublicInput F)
      (n, ⟨d, hWord, pkList⟩)).length + 1) ^ hprog.query_bounds.choose_spec.choose ≤ Q_real n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  refine ⟨h1.mono hpow, h2.mono fun req hreq _ => ?_⟩
  exact (hreqLen req.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left
    (by omega : req.2.length + 1 ≤ Q_real n + 1) dd))

private theorem lsagGame_succProb_le_of_controlWithin
    {Out : Type} {encOut : Out ↪ List Bool} (isLink : Bool)
    (game : (ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out) → ℕ → Game)
    {setup : ℕ → PMF F.Desc} {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup)
      (PrimeOrderGroupFamily.WithinDiscreteLogControl F.toPrimeOrderGroupFamily) εDL)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hchal_ord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (hprog : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encOut program)
    (hgame : ∀ {k : ℕ} {Control : Type} [Finite Control]
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
      (c dm pubC pubD dc dd n : ℕ),
      (∀ a : ℕ × WordLSAGPublicInput F,
        a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubC * (a.1 + 1) ^ pubD →
        ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encOut <$> program a) s =
          ProbOracleComp.runWith oracle
            (_root_.Turing.MultiTapePTM.runOracle machine
              (c * ((encProd encUnary (encWordLSAGPublicInput F) a).length + 1) ^ dm)
              (encProd encUnary (encWordLSAGPublicInput F) a)) s) →
      (∀ w : List Bool,
        (decoderWordLSAGSignReq.decode w).ring.length ≤ dc * (w.length + 1) ^ dd) →
      ∀ (Q_real ringMaxReal : ℕ → ℕ),
      (∀ d ∈ (setup n).support, ∀ hWord pkList,
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, hWord, pkList⟩)).length ≤
          pubC * (n + 1) ^ pubD →
        (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
        (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
          (fun q => q.1 = false →
            (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n)) →
      (∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d) →
      (∀ d ∈ (setup n).support,
        ∀ hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support,
        ∀ kp ∈ (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).support,
          (encProd encUnary (encWordLSAGPublicInput F)
            (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubC * (n + 1) ^ pubD) →
      (∀ d ∈ (setup n).support,
        ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
          (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
            List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
            pubC * (n + 1) ^ pubD) →
      (Game.succProbability (game program n) : ℝ) ≤
        lsagConcreteError n (ringSize n) (chalBits n) (Q_real n) (ringMaxReal n)
          (c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
          (dc * (c * (pubC * (n + 1) ^ pubD + 1) ^ dm + 1) ^ dd)
          (Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup
            (F.lsagGenericDLAdversary isLink ringSize chalBits
              (fun n => c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
              (fun n => dc * (c * (pubC * (n + 1) ^ pubD + 1) ^ dm + 1) ^ dd)
              (fun n => c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
              (fun n => c * (pubC * (n + 1) ^ pubD + 1) ^ dm +
                c * (pubC * (n + 1) ^ pubD + 1) ^ dm + 1)
              (fun n => c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
              machine c dm pubC pubD) n) : ℝ)) :
    ∃ (B : ControlProfile) (Q_real ringMaxReal Q_adv ringMax : ℕ → ℕ),
      PolynomiallyBounded B.profile ∧
      ComputableInPolyTime Q_real encUnary encUnary ∧
      ComputableInPolyTime ringMaxReal encUnary encUnary ∧
      ComputableInPolyTime Q_adv encUnary encUnary ∧
      ComputableInPolyTime ringMax encUnary encUnary ∧
      ∀ n : ℕ, (Game.succProbability (game program n) : ℝ) ≤
        lsagConcreteError n (ringSize n) (chalBits n) (Q_real n) (ringMaxReal n)
          (Q_adv n) (ringMax n) (εDL n B : ℝ) := by
  obtain ⟨pubC, pubD, hlenReal, hlenIdeal⟩ :=
    F.exists_length_encWordLSAGPublicInput_both_le setup hdesc hring
  obtain ⟨t₀, ht₀, hcomp₀⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hprog
  obtain ⟨c, dm, htle⟩ := ht₀.exists_le
  obtain ⟨_, k, Control, _, machine, hmach⟩ := hcomp₀.mono htle
  obtain ⟨dc, dd, hreqLen⟩ := length_decoderWordLSAGSignReq_ring_le
  let qc := hprog.query_bounds.choose
  let qd := hprog.query_bounds.choose_spec.choose
  let Q_real : ℕ → ℕ := fun n => qc * (pubC * (n + 1) ^ pubD + 1) ^ qd
  let ringMaxReal : ℕ → ℕ := fun n => dc * (Q_real n + 1) ^ dd
  let Q_adv : ℕ → ℕ := fun n => c * (pubC * (n + 1) ^ pubD + 1) ^ dm
  let ringMax : ℕ → ℕ := fun n => dc * (Q_adv n + 1) ^ dd
  let Q_fork : ℕ → ℕ := fun n => Q_adv n + Q_adv n + 1
  let dlAdv := F.lsagGenericDLAdversary isLink ringSize chalBits Q_adv ringMax Q_adv Q_fork Q_adv
    machine c dm pubC pubD
  have hdl : IsPPTOn F.toPrimeOrderGroupFamily.encDiscreteLogInput encBits
      (fun x => dlAdv x.1 x.2) :=
    F.isPPTOn_lsagGenericDLAdversary isLink hring hchal (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) machine c dm pubC pubD
  obtain ⟨B, hB, hwith⟩ := exists_withinControlProfile_of_isPPTOn hdl
  refine ⟨B, Q_real, ringMaxReal, Q_adv, ringMax, hB, by fun_prop, by fun_prop, by fun_prop,
    by fun_prop, fun n => ?_⟩
  have hred := hgame machine c dm pubC pubD dc dd n
    (fun a _ _ Store oracle s => (hmach a Store oracle s).1) hreqLen Q_real ringMaxReal
    (fun d _ hWord pkList hlen =>
      F.lsagProgram_query_bounds_of_isOraclePPTOn hprog pubC pubD dc dd hreqLen n d hWord pkList
        hlen)
    (hchal_ord n) (hlenReal n) (hlenIdeal n)
  exact hred.trans (lsagConcreteError_mono_dl (NNReal.coe_le_coe.mpr (hdlog n B dlAdv (hwith n))))

/-- **Uniform concrete `WithinDiscreteLogControl` EUF-CMA bound**: any `Game.SuccWithin` bound `εDL`
under `WithinDiscreteLogControl F` transfers uniformly across all `n` (with one `ControlProfile`
`B` and polynomial schedules `(Q_real, ringMaxReal, Q_adv, ringMax)` independent of `n`) to
`lsagEufCmaGame`. -/
theorem lsagEufCmaGame_succProb_le_of_controlWithin
    {setup : ℕ → PMF F.Desc} {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup)
      (PrimeOrderGroupFamily.WithinDiscreteLogControl F.toPrimeOrderGroupFamily) εDL)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hchal_ord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge}
    (hprog : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGForge program) :
    ∃ (B : ControlProfile) (Q_real ringMaxReal Q_adv ringMax : ℕ → ℕ),
      PolynomiallyBounded B.profile ∧
      ComputableInPolyTime Q_real encUnary encUnary ∧
      ComputableInPolyTime ringMaxReal encUnary encUnary ∧
      ComputableInPolyTime Q_adv encUnary encUnary ∧
      ComputableInPolyTime ringMax encUnary encUnary ∧
      ∀ n : ℕ, (Game.succProbability (F.lsagEufCmaGame setup ringSize chalBits program n) : ℝ) ≤
        lsagConcreteError n (ringSize n) (chalBits n) (Q_real n) (ringMaxReal n)
          (Q_adv n) (ringMax n) (εDL n B : ℝ) :=
  F.lsagGame_succProb_le_of_controlWithin false
    (fun p m => F.lsagEufCmaGame setup ringSize chalBits p m) hdlog hring hchal hchal_ord hdesc
    hprog fun machine c dm pubC pubD dc dd n hrun hreqLen Q_real ringMaxReal =>
      F.lsagEufCmaGame_succProb_le setup ringSize chalBits machine c dm pubC pubD dc dd n hrun
        hreqLen Q_real ringMaxReal

/-- **Uniform concrete `WithinDiscreteLogControl` `t`-linkability bound**: any `Game.SuccWithin`
bound `εDL` under `WithinDiscreteLogControl F` transfers uniformly across all `n` (with one
`ControlProfile` `B` and polynomial schedules `(Q_real, ringMaxReal, Q_adv, ringMax)` independent
of `n`) to `lsagLinkabilityGame`. -/
theorem lsagLinkabilityGame_succProb_le_of_controlWithin
    {setup : ℕ → PMF F.Desc} {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup)
      (PrimeOrderGroupFamily.WithinDiscreteLogControl F.toPrimeOrderGroupFamily) εDL)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hchal_ord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut}
    (hprog : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGLinkOut
      program) :
    ∃ (B : ControlProfile) (Q_real ringMaxReal Q_adv ringMax : ℕ → ℕ),
      PolynomiallyBounded B.profile ∧
      ComputableInPolyTime Q_real encUnary encUnary ∧
      ComputableInPolyTime ringMaxReal encUnary encUnary ∧
      ComputableInPolyTime Q_adv encUnary encUnary ∧
      ComputableInPolyTime ringMax encUnary encUnary ∧
      ∀ n : ℕ,
        (Game.succProbability (F.lsagLinkabilityGame setup ringSize chalBits program n) : ℝ) ≤
        lsagConcreteError n (ringSize n) (chalBits n) (Q_real n) (ringMaxReal n)
          (Q_adv n) (ringMax n) (εDL n B : ℝ) :=
  F.lsagGame_succProb_le_of_controlWithin true
    (fun p m => F.lsagLinkabilityGame setup ringSize chalBits p m) hdlog hring hchal hchal_ord hdesc
    hprog fun machine c dm pubC pubD dc dd n hrun hreqLen Q_real ringMaxReal =>
      F.lsagLinkabilityGame_succProb_le setup ringSize chalBits machine c dm pubC pubD dc dd n hrun
        hreqLen Q_real ringMaxReal

private theorem lsagSecure_of_computesOracleInTime {Out : Type} {encOut : Out ↪ List Bool}
    {setup : ℕ → PMF F.Desc} {ringSize : ℕ → ℕ}
    (game : (ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out) → ℕ → Game)
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {ε : ℕ → ℕ → ℕ → ℝ≥0}
    (hconc : ∀ (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
      (t q : ℕ → ℕ) (n pubLen : ℕ),
      ComputesOracleInTimeOn (encProd encUnary (encWordLSAGPublicInput F)) encOut
        (fun a => t (encProd encUnary (encWordLSAGPublicInput F) a).length) program →
      (∀ a : ℕ × WordLSAGPublicInput F,
        a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubLen →
        (program a).IsQueryBounded
          (q (encProd encUnary (encWordLSAGPublicInput F) a).length)) →
      (∀ d ∈ (setup n).support,
        ∀ hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support,
        ∀ kp ∈ (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).support,
          (encProd encUnary (encWordLSAGPublicInput F)
            (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubLen) →
      Game.succProbability (game program n) ≤ ε n (stepEnvelope t pubLen) (stepEnvelope q pubLen))
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε n (T n) (Q n))
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (hprog : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encOut program) :
    Negligible fun n => Game.succProbability (game program n) := by
  obtain ⟨pubC, pubD, hlenReal, _⟩ :=
    F.exists_length_encWordLSAGPublicInput_both_le setup hdesc hring
  obtain ⟨t₀, ht₀, hcomp₀⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hprog
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  let t : ℕ → ℕ := fun m => c * (m + 1) ^ d
  have hcomp : ComputesOracleInTimeOn (encProd encUnary (encWordLSAGPublicInput F)) encOut
      (fun a => t (encProd encUnary (encWordLSAGPublicInput F) a).length) program :=
    hcomp₀.mono hle
  let pubLen : ℕ → ℕ := fun n => pubC * (n + 1) ^ pubD
  let T : ℕ → ℕ := fun n => stepEnvelope t (pubLen n)
  have htPB : PolynomiallyBounded t := polynomiallyBounded_gluePoly c d
  have hpubPB : PolynomiallyBounded pubLen := polynomiallyBounded_gluePoly pubC pubD
  have hTPB : PolynomiallyBounded T := (polynomiallyBounded_stepEnvelope htPB).comp hpubPB
  refine negligible_of_le (hneg T T hTPB hTPB) fun n => ?_
  exact hconc program t t n (pubLen n) hcomp (fun a _ _ => hcomp.isQueryBounded a) (hlenReal n)

/-- **Asymptotic EUF-CMA recovery from concrete `(t, q, ε)` bounds**: concrete
`ComputesOracleInTimeOn` bounds on `lsagEufCmaGame` whose error `ε n T Q` is negligible for all
polynomially bounded step and query schedules recover `LSAGFixedBaseHonestRingEufCmaSecure`. -/
theorem lsagFixedBaseHonestRingEufCmaSecure_of_computesOracleInTime
    {setup : ℕ → PMF F.Desc} {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {ε : ℕ → ℕ → ℕ → ℝ≥0}
    (hconc : ∀ (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge)
      (t q : ℕ → ℕ) (n pubLen : ℕ),
      ComputesOracleInTimeOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGForge
        (fun a => t (encProd encUnary (encWordLSAGPublicInput F) a).length) program →
      (∀ a : ℕ × WordLSAGPublicInput F,
        a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubLen →
        (program a).IsQueryBounded
          (q (encProd encUnary (encWordLSAGPublicInput F) a).length)) →
      (∀ d ∈ (setup n).support,
        ∀ hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support,
        ∀ kp ∈ (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).support,
          (encProd encUnary (encWordLSAGPublicInput F)
            (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubLen) →
      Game.succProbability (F.lsagEufCmaGame setup ringSize chalBits program n) ≤
        ε n (stepEnvelope t pubLen) (stepEnvelope q pubLen))
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε n (T n) (Q n)) :
    F.LSAGFixedBaseHonestRingEufCmaSecure setup ringSize chalBits := fun _ hprog =>
  F.lsagSecure_of_computesOracleInTime (fun p n => F.lsagEufCmaGame setup ringSize chalBits p n)
    hring hdesc hconc hneg hprog

/-- **Asymptotic `t`-linkability recovery from concrete `(t, q, ε)` bounds**: concrete
`ComputesOracleInTimeOn` bounds on `lsagLinkabilityGame` whose error `ε n T Q` is negligible for
all polynomially bounded step and query schedules recover `LSAGFixedBaseWitnessedLinkableSecure`.
-/
theorem lsagFixedBaseWitnessedLinkableSecure_of_computesOracleInTime
    {setup : ℕ → PMF F.Desc} {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {ε : ℕ → ℕ → ℕ → ℝ≥0}
    (hconc : ∀ (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut)
      (t q : ℕ → ℕ) (n pubLen : ℕ),
      ComputesOracleInTimeOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGLinkOut
        (fun a => t (encProd encUnary (encWordLSAGPublicInput F) a).length) program →
      (∀ a : ℕ × WordLSAGPublicInput F,
        a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubLen →
        (program a).IsQueryBounded
          (q (encProd encUnary (encWordLSAGPublicInput F) a).length)) →
      (∀ d ∈ (setup n).support,
        ∀ hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support,
        ∀ kp ∈ (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).support,
          (encProd encUnary (encWordLSAGPublicInput F)
            (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubLen) →
      Game.succProbability (F.lsagLinkabilityGame setup ringSize chalBits program n) ≤
        ε n (stepEnvelope t pubLen) (stepEnvelope q pubLen))
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε n (T n) (Q n)) :
    F.LSAGFixedBaseWitnessedLinkableSecure setup ringSize chalBits := fun _ hprog =>
  F.lsagSecure_of_computesOracleInTime
    (fun p n => F.lsagLinkabilityGame setup ringSize chalBits p n) hring hdesc hconc hneg hprog

/-! ### `1`-query small-order refutations (`DiscreteLog` necessity) -/

private def lsagFindExpAux (d : F.Desc) (pk : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 =>
    if F.smul (d, k + 1, F.encode d (F.generator d)) == pk then (k + 1).bits
    else lsagFindExpAux d pk k

@[fun_prop]
private theorem computableInPolyTime_lsagFindExpAux (M : ℕ) :
    ComputableInPolyTime (fun p : F.Desc × List Bool => F.lsagFindExpAux p.1 p.2 M)
      (encProd F.encDesc encBits) encBits := by
  induction M with
  | zero => dsimp only [lsagFindExpAux]; fun_prop
  | succ k ih => dsimp only [lsagFindExpAux]; fun_prop

private theorem ofBits_lsagFindExpAux_eq (d : F.Desc) (α : ZMod (F.order d)) :
    ∀ k : ℕ, α.val ≤ k →
      (ofBits (F.lsagFindExpAux d (F.encode d (α • F.generator d)) k) : ZMod (F.order d)) = α
  | 0, hle => by
    have hz : α.val = 0 := Nat.le_zero.mp hle
    rw [← ZMod.natCast_zmod_val α, hz]
    rfl
  | k + 1, hle => by
    dsimp only [lsagFindExpAux]
    split_ifs with heq
    · simp only [beq_iff_eq, F.smul_encode, (F.encode_injective d).eq_iff] at heq
      simpa only [ofBits_bits] using F.smul_generator_injective d heq
    · have hne : α.val ≠ k + 1 := fun h => heq (by
        simp only [beq_iff_eq, F.smul_encode, ← h, ZMod.natCast_zmod_val])
      exact ofBits_lsagFindExpAux_eq d α k (Nat.lt_succ_iff.mp (lt_of_le_of_ne hle hne))

/-- Bounded-order `1`-`Hash`-query (`0`-`Sign`-query) EUF-CMA forger: searches exponents `≤ M`
for the first ring key `pk₀`, opens a commitment at nonce `0`, queries the random oracle once at
`(pk₀, I, [], 0_G, 0_G)`, and closes the `1`-key ring signature. -/
noncomputable def lsagSmallOrderForge (chalBits : ℕ → ℕ) (M : ℕ)
    (input : ℕ × WordLSAGPublicInput F) : FunctionOracleComp Bool WordLSAGForge := do
  let (n, pub) := input
  let pk₀ := pub.ringKeys.headD []
  let skWord := F.lsagFindExpAux pub.desc pk₀ M
  let I := F.lsagKeyImage pub.desc pub.tagBase skWord
  let zeroPt := F.smul (pub.desc, 0, F.encode pub.desc (F.generator pub.desc))
  let c₀ ← List.take (chalBits n) <$>
    ProbOracleComp.query (true, lsagHashPointWord [pk₀] I [] zeroPt zeroPt)
  let q := F.order pub.desc
  let s₀ := ((q - (ofBits c₀ * ofBits skWord) % q) % q).bits
  return ⟨[pk₀], [], ⟨I, c₀, [s₀]⟩⟩

/-- Bounded-order `1`-`Hash`-query (`0`-corruptions, `0`-`Sign`-query) `t`-linkability adversary
returning `[fg]` from `lsagSmallOrderForge`. -/
noncomputable def lsagSmallOrderLinkAdv (chalBits : ℕ → ℕ) (M : ℕ)
    (input : ℕ × WordLSAGPublicInput F) : FunctionOracleComp Bool WordLSAGLinkOut :=
  (fun fg => ⟨[], [fg]⟩) <$> F.lsagSmallOrderForge chalBits M input

/-- `lsagSmallOrderForge` is uniform strict oracle-PPT whenever `chalBits` is polynomial-time
computable. -/
theorem isOraclePPTOn_lsagSmallOrderForge {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary) (M : ℕ) :
    IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGForge
      (F.lsagSmallOrderForge chalBits M) := by
  have _ := F.computableInPolyTime_lsagFindExpAux M
  have hmk : ComputableInPolyTime
      (fun a : ℕ × WordLSAGPublicInput F =>
        ({ ring := [a.2.ringKeys.headD []]
           keyImage := F.lsagKeyImage a.2.desc a.2.tagBase
             (F.lsagFindExpAux a.2.desc (a.2.ringKeys.headD []) M)
           msg := []
           lhs := F.smul (a.2.desc, 0, F.encode a.2.desc (F.generator a.2.desc))
           rhs := F.smul (a.2.desc, 0, F.encode a.2.desc (F.generator a.2.desc)) } :
          WordLSAGHashQuery))
      (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGHashQuery := by
    fun_prop
  have _ : ComputableInPolyTime
      (fun a : ℕ × WordLSAGPublicInput F =>
        lsagHashPointWord [a.2.ringKeys.headD []]
          (F.lsagKeyImage a.2.desc a.2.tagBase
            (F.lsagFindExpAux a.2.desc (a.2.ringKeys.headD []) M))
          []
          (F.smul (a.2.desc, 0, F.encode a.2.desc (F.generator a.2.desc)))
          (F.smul (a.2.desc, 0, F.encode a.2.desc (F.generator a.2.desc))))
      (encProd encUnary (encWordLSAGPublicInput F)) encBits :=
    computableInPolyTime_lsagHashPointWord.comp hmk
  realize_ppt [lsagSmallOrderForge]

/-- `lsagSmallOrderLinkAdv` is uniform strict oracle-PPT whenever `chalBits` is polynomial-time
computable. -/
theorem isOraclePPTOn_lsagSmallOrderLinkAdv {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary) (M : ℕ) :
    IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGLinkOut
      (F.lsagSmallOrderLinkAdv chalBits M) := by
  have _ := F.isOraclePPTOn_lsagSmallOrderForge hchal M
  realize_ppt [lsagSmallOrderLinkAdv]

private theorem lsagTagBaseGen_support_elem {n : ℕ} {d : F.Desc} {hWord : List Bool}
    (hh : hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support) :
    ∃ h : F.Carrier d, hWord = F.encode d h := by
  rw [lsagTagBaseGen, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hh
  rcases hh with ⟨β, _, h⟩
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
  exact ⟨(β : ZMod (F.order d)) • F.generator d, by rw [h, F.smul_encode]⟩

private theorem lsagKeysGen_support_head {ringLen n : ℕ} (hring : 1 ≤ ringLen) {d : F.Desc}
    {keyPairs : List (List Bool × List Bool)}
    (hkp : keyPairs ∈ (ProbComp.eval (F.lsagKeysGen ringLen n d)).support) :
    ∃ (α : ZMod (F.order d)) (tl : List (List Bool × List Bool)),
      keyPairs =
        (F.encode d (α • F.generator d), F.toPrimeOrderGroupFamily.encScalar d α) :: tl := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' hring
  rw [lsagKeysGen, OracleComp.replicate_succ, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hkp
  rcases hkp with ⟨hd, hhd, htl⟩
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at htl
  rcases htl with ⟨tl, -, rfl⟩
  rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen] at hhd
  simp only [PMF.mem_support_map_iff] at hhd
  rcases hhd with ⟨α, _, rfl⟩
  exact ⟨α, tl, rfl⟩

private theorem lsagSmallOrderForge_commit_eq {M : ℕ} {d : F.Desc} (hd : F.order d ≤ M)
    (h : F.Carrier d) (α : ZMod (F.order d)) (cWord : List Bool) :
    let pk₀ := F.encode d (α • F.generator d)
    let skWord := F.lsagFindExpAux d pk₀ M
    let I := F.lsagKeyImage d (F.encode d h) skWord
    let zeroPt := F.smul (d, 0, F.encode d (F.generator d))
    let s₀ := ((F.order d - (ofBits cWord * ofBits skWord) % F.order d) % F.order d).bits
    I = F.encode d (α • h) ∧
      F.lsagStepCommitWord d (F.encode d h) I pk₀ s₀ cWord = (zeroPt, zeroPt) := by
  intro pk₀ skWord I zeroPt s₀
  have hsk : (ofBits skWord : ZMod (F.order d)) = α :=
    F.ofBits_lsagFindExpAux_eq d α M (Nat.le_trans (Nat.le_of_lt (ZMod.val_lt α)) hd)
  have hzero : zeroPt = F.encode d (0 : F.Carrier d) := by
    simp only [zeroPt, F.smul_encode, Nat.cast_zero, zero_smul]
  have hI : I = F.encode d (α • h) := by simp only [I, lsagKeyImage, F.smul_encode, hsk]
  have hlt : (ofBits cWord * ofBits skWord) % F.order d < F.order d :=
    Nat.mod_lt _ (F.prime_order d).pos
  have hs_mod : (ofBits s₀ : ZMod (F.order d)) = -(ofBits cWord * α) := by
    have hq : ((F.order d - (ofBits cWord * ofBits skWord) % F.order d : ℕ) : ZMod (F.order d)) =
        ((F.order d : ℕ) : ZMod (F.order d)) -
          (((ofBits cWord * ofBits skWord) % F.order d : ℕ) : ZMod (F.order d)) :=
      Nat.cast_sub hlt.le
    simp only [s₀, ofBits_bits, ZMod.natCast_mod]
    rw [hq, ZMod.natCast_self, zero_sub, ZMod.natCast_mod, Nat.cast_mul, hsk]
  refine ⟨hI, ?_⟩
  dsimp only [lsagStepCommitWord]
  rw [hzero, hI]
  simp only [pk₀, F.smul_encode, F.add_encode, hs_mod]
  congr 1 <;> apply congrArg (F.encode d) <;> simp only [neg_smul, ← mul_smul, neg_add_cancel]

private theorem lsagSmallOrderForge_run_accept {M n m : ℕ} {d : F.Desc} (hd : F.order d ≤ M)
    {hWord : List Bool} (h : F.Carrier d) (hh : hWord = F.encode d h)
    (keyPairs : List (List Bool × List Bool)) (α : ZMod (F.order d))
    (tl : List (List Bool × List Bool))
    (hkp : keyPairs = (F.encode d (α • F.generator d), F.toPrimeOrderGroupFamily.encScalar d α) ::
      tl) :
    let pkList := keyPairs.map Prod.fst
    ((ProbOracleComp.runWith (F.lsagWordROHandler n d m hWord keyPairs)
      (F.lsagSmallOrderForge (fun _ => m) M (n, ⟨d, hWord, pkList⟩)) {}).bind fun res =>
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (F.lsagVerifyWord d m hWord res.1.ring res.1.msg res.1.sig) res.2.table).bind fun ver =>
        PMF.pure (ver.1, res.1, res.2)) =
      (PMF.uniformOfFintype (BitString m)).map fun c =>
        let pk₀ := F.encode d (α • F.generator d)
        let skWord := F.lsagFindExpAux d pk₀ M
        let I := F.lsagKeyImage d hWord skWord
        let s₀ := ((F.order d - (ofBits (List.ofFn c) * ofBits skWord) % F.order d) %
          F.order d).bits
        (true, ⟨[pk₀], [], ⟨I, List.ofFn c, [s₀]⟩⟩,
          { table := [(lsagHashPointWord [pk₀] I []
              (F.smul (d, 0, F.encode d (F.generator d)))
              (F.smul (d, 0, F.encode d (F.generator d))), List.ofFn c)]
            signedPairs := []
            signedHonestKeys := [] }) := by
  subst hh hkp
  dsimp only [lsagSmallOrderForge]
  simp only [List.map_cons, List.headD_cons]
  set pk₀ := F.encode d (α • F.generator d)
  set skWord := F.lsagFindExpAux d pk₀ M
  set I := F.lsagKeyImage d (F.encode d h) skWord
  set zeroPt := F.smul (d, 0, F.encode d (F.generator d))
  set pt := lsagHashPointWord [pk₀] I [] zeroPt zeroPt
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, lsagWordROHandler, lsagHashStep, List.lookup,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
    ← PMF.bind_pure_comp, Function.comp_def, Prod.map_apply, id_eq]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString m))) (funext fun c => ?_)
  have htake : (List.ofFn c).take m = List.ofFn c := List.take_of_length_le (by simp)
  rw [htake]
  set s₀ := ((F.order d - (ofBits (List.ofFn c) * ofBits skWord) % F.order d) % F.order d).bits
  obtain ⟨hI, hstep⟩ := F.lsagSmallOrderForge_commit_eq hd h α (List.ofFn c)
  have hIelem : F.isElem (d, I) = true := by
    dsimp only [I, skWord, pk₀]
    rw [hI, F.isElem_encode]
  have hfmt : F.lsagVerifyFormat d m (F.encode d h) [pk₀] ⟨I, List.ofFn c, [s₀]⟩ = true := by
    have hsc : F.lsagIsScalarWord d s₀ = true := by simp [s₀, lsagIsScalarWord]
    simp [lsagVerifyFormat, pk₀, F.isElem_encode, hIelem, hsc]
  have hpt : lsagHashPointWord [pk₀] I []
      (F.lsagStepCommitWord d (F.encode d h) I pk₀ s₀ (List.ofFn c)).1
      (F.lsagStepCommitWord d (F.encode d h) I pk₀ s₀ (List.ofFn c)).2 = pt := by
    dsimp only [pt, zeroPt, I, pk₀, skWord, s₀]
    rw [hstep]
  have hlu : List.lookup pt [(pt, List.ofFn c)] = some (List.ofFn c) := by
    simp [List.lookup]
  rw [lsagVerifyWord, ite_eq_left hfmt, ProbOracleComp.runWith_map, List.length_singleton,
    OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind]
  dsimp only [lsagVerifyStep, lsagHashStep]
  simp only [List.getD_cons_zero, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hpt, hlu, OracleComp.iterate_zero,
    PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq, htake, beq_self_eq_true]

/-- **Exact `q = 1` small-order EUF-CMA break**: whenever `1 ≤ ringSize n` and
`∀ d ∈ (setup n).support, F.order d ≤ M`, `lsagSmallOrderForge chalBits M` succeeds with exact
probability `1`. -/
theorem succProbability_lsagEufCmaGame_smallOrder_eq_one (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) {M n : ℕ} (hring : 1 ≤ ringSize n)
    (hord : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    Game.succProbability
      (F.lsagEufCmaGame setup ringSize chalBits (F.lsagSmallOrderForge chalBits M) n) = 1 := by
  refine Game.succProbability_eq_one_iff.mpr ((PMF.map_id _).symm.trans
    (Probability.PMF.map_eq_pure_iff.mpr fun b hb => ?_))
  dsimp only [lsagEufCmaGame] at hb
  supp_cases hb with ⟨d, hd, hWord, hh, kp, hkp, res, hres, ver, hver, rfl⟩
  obtain ⟨h, rfl⟩ := F.lsagTagBaseGen_support_elem hh
  obtain ⟨α, tl, rfl⟩ := F.lsagKeysGen_support_head hring hkp
  have hrun := F.lsagSmallOrderForge_run_accept (M := M) (n := n) (m := chalBits n) (hord d hd) h
    rfl _ α tl rfl
  have hforge : ∀ pub, F.lsagSmallOrderForge chalBits M (n, pub) =
      F.lsagSmallOrderForge (fun _ => chalBits n) M (n, pub) := fun _ => rfl
  have hmem : (ver.1, res.1, res.2) ∈ ((ProbOracleComp.runWith
      (F.lsagWordROHandler n d (chalBits n) (F.encode d h) _) _ {}).bind fun r =>
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
        (F.lsagVerifyWord d (chalBits n) (F.encode d h) r.1.ring r.1.msg r.1.sig)
        r.2.table).bind fun v => PMF.pure (v.1, r.1, r.2)).support :=
    (PMF.mem_support_bind_iff _ _ _).mpr ⟨res, hres,
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨ver, hver, (PMF.mem_support_pure_iff _ _).mpr rfl⟩⟩
  rw [hforge] at hmem
  rw [hrun, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨c, -, hc⟩
  rcases Prod.mk.inj hc with ⟨hver1, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hfg, hst⟩
  simp [← hver1, ← hfg, ← hst, lsagEufCmaAccept]

/-- **Exact `q = 1` small-order `t`-linkability break**: whenever `1 ≤ ringSize n` and
`∀ d ∈ (setup n).support, F.order d ≤ M`, `lsagSmallOrderLinkAdv chalBits M` succeeds with exact
probability `1`. -/
theorem succProbability_lsagLinkabilityGame_smallOrder_eq_one (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) {M n : ℕ} (hring : 1 ≤ ringSize n)
    (hord : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    Game.succProbability
      (F.lsagLinkabilityGame setup ringSize chalBits (F.lsagSmallOrderLinkAdv chalBits M) n) =
      1 := by
  refine Game.succProbability_eq_one_iff.mpr ((PMF.map_id _).symm.trans
    (Probability.PMF.map_eq_pure_iff.mpr fun b hb => ?_))
  dsimp only [lsagLinkabilityGame, lsagSmallOrderLinkAdv] at hb
  supp_cases hb with ⟨d, hd, hWord, hh, kp, hkp, res, hres, ver, hver, rfl⟩
  obtain ⟨h, rfl⟩ := F.lsagTagBaseGen_support_elem hh
  obtain ⟨α, tl, rfl⟩ := F.lsagKeysGen_support_head hring hkp
  rw [ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hres
  rcases hres with ⟨⟨fg, st'⟩, hfg, hresEq⟩
  rcases Prod.mk.inj hresEq with ⟨hres1, hres2⟩
  dsimp only [Prod.map, id_eq] at hres1 hres2
  have hver' : ver ∈ (ProbOracleComp.runWith (fun (q : Bool × List Bool) s =>
      lsagHashStep (chalBits n) q.2 s)
      (List.mapM (fun fg => F.lsagVerifyWord d (chalBits n) (F.encode d h) fg.ring fg.msg fg.sig)
        [fg]) st'.table).support := by
    simpa only [← hres1, ← hres2] using hver
  simp only [List.mapM_cons, List.mapM_nil, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hver'
  rcases hver' with ⟨⟨ver1, tbl1⟩, hv1, rfl⟩
  have hrun := F.lsagSmallOrderForge_run_accept (M := M) (n := n) (m := chalBits n) (hord d hd) h
    rfl _ α tl rfl
  have hforge : ∀ pub, F.lsagSmallOrderForge chalBits M (n, pub) =
      F.lsagSmallOrderForge (fun _ => chalBits n) M (n, pub) := fun _ => rfl
  have hmem : (ver1, fg, st') ∈ ((ProbOracleComp.runWith
      (F.lsagWordROHandler n d (chalBits n) (F.encode d h) _) _ {}).bind fun r =>
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
        (F.lsagVerifyWord d (chalBits n) (F.encode d h) r.1.ring r.1.msg r.1.sig)
        r.2.table).bind fun v => PMF.pure (v.1, r.1, r.2)).support :=
    (PMF.mem_support_bind_iff _ _ _).mpr ⟨(fg, st'), hfg,
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨(ver1, tbl1), hv1,
        (PMF.mem_support_pure_iff _ _).mpr rfl⟩⟩
  rw [hforge] at hmem
  rw [hrun, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨c, -, hc⟩
  rcases Prod.mk.inj hc with ⟨hver1, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hfgEq, hstEq⟩
  simp [← hres1, ← hres2, ← hver1, ← hfgEq, ← hstEq, lsagLinkabilityAccept,
    lsagValidCorruptPairs, lsagAllUnlinked]

/-- **Concrete EUF-CMA small-order refutation**: no `Game.SuccWithin` bound `ε n r < 1` can hold
against any resource class admitting `lsagSmallOrderForge chalBits M` when `1 ≤ ringSize n` and
`∀ d ∈ (setup n).support, F.order d ≤ M`. -/
theorem not_lsagEufCma_succWithin_of_smallOrder {Resource : Type*}
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    {Within : ℕ → Resource →
      (ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {M n : ℕ} {r : Resource}
    (hwithin : Within n r (F.lsagSmallOrderForge chalBits M))
    (hring : 1 ≤ ringSize n) (hord : ∀ d ∈ (setup n).support, F.order d ≤ M)
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fun prog m => F.lsagEufCmaGame setup ringSize chalBits prog m)
        Within ε :=
  Game.SuccWithin.not_of_lt n r (F.lsagSmallOrderForge chalBits M) hwithin
    (by rwa [F.succProbability_lsagEufCmaGame_smallOrder_eq_one setup ringSize chalBits hring hord])

/-- **Concrete `t`-linkability small-order refutation**: no `Game.SuccWithin` bound `ε n r < 1`
can hold against any resource class admitting `lsagSmallOrderLinkAdv chalBits M` when
`1 ≤ ringSize n` and `∀ d ∈ (setup n).support, F.order d ≤ M`. -/
theorem not_lsagLinkability_succWithin_of_smallOrder {Resource : Type*}
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    {Within : ℕ → Resource →
      (ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {M n : ℕ} {r : Resource}
    (hwithin : Within n r (F.lsagSmallOrderLinkAdv chalBits M))
    (hring : 1 ≤ ringSize n) (hord : ∀ d ∈ (setup n).support, F.order d ≤ M)
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fun prog m => F.lsagLinkabilityGame setup ringSize chalBits prog m)
        Within ε :=
  Game.SuccWithin.not_of_lt n r (F.lsagSmallOrderLinkAdv chalBits M) hwithin
    (by
      rwa [F.succProbability_lsagLinkabilityGame_smallOrder_eq_one setup ringSize chalBits
        hring hord])

/-- **Asymptotic EUF-CMA necessity of `DiscreteLog`**: whenever `chalBits` is polynomial-time
computable and infinitely often `1 ≤ ringSize n` with `∀ d ∈ (setup n).support, F.order d ≤ M`,
`LSAGFixedBaseHonestRingEufCmaSecure` fails. -/
theorem not_lsagFixedBaseHonestRingEufCmaSecure_of_smallOrder
    (setup : ℕ → PMF F.Desc) {ringSize chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary) {M : ℕ}
    (hfreq : ∃ᶠ n in Filter.atTop,
      1 ≤ ringSize n ∧ ∀ d ∈ (setup n).support, F.order d ≤ M) :
    ¬ F.LSAGFixedBaseHonestRingEufCmaSecure setup ringSize chalBits := by
  intro hsec
  refine not_negligible_of_frequently_ge (c := 1) one_ne_zero ?_
    (hsec _ (F.isOraclePPTOn_lsagSmallOrderForge hchal M))
  exact hfreq.mono fun n ⟨hring, hord⟩ =>
    (F.succProbability_lsagEufCmaGame_smallOrder_eq_one setup ringSize chalBits hring hord).ge

/-- **Asymptotic `t`-linkability necessity of `DiscreteLog`**: whenever `chalBits` is
polynomial-time computable and infinitely often `1 ≤ ringSize n` with
`∀ d ∈ (setup n).support, F.order d ≤ M`, `LSAGFixedBaseWitnessedLinkableSecure` fails. -/
theorem not_lsagFixedBaseWitnessedLinkableSecure_of_smallOrder
    (setup : ℕ → PMF F.Desc) {ringSize chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary) {M : ℕ}
    (hfreq : ∃ᶠ n in Filter.atTop,
      1 ≤ ringSize n ∧ ∀ d ∈ (setup n).support, F.order d ≤ M) :
    ¬ F.LSAGFixedBaseWitnessedLinkableSecure setup ringSize chalBits := by
  intro hsec
  refine not_negligible_of_frequently_ge (c := 1) one_ne_zero ?_
    (hsec _ (F.isOraclePPTOn_lsagSmallOrderLinkAdv hchal M))
  exact hfreq.mono fun n ⟨hring, hord⟩ =>
    (F.succProbability_lsagLinkabilityGame_smallOrder_eq_one setup ringSize chalBits hring hord).ge

/-! ### `0`-query challenge-guessing refutations (`hchal_neg` necessity) -/

/-- Zero-query challenge-guessing EUF-CMA forger: guesses `c₀ = 0^m`, `s₀ = []` (`0`), and
`I = pk₀` on the singleton ring `[pk₀]`, succeeding with exact probability `2 ^ (-chalBits n)`. -/
@[expose] def lsagZeroQueryChallengeForge (chalBits : ℕ → ℕ)
    (input : ℕ × WordLSAGPublicInput F) : FunctionOracleComp Bool WordLSAGForge :=
  let (n, pub) := input
  let pk₀ := pub.ringKeys.headD []
  return ⟨[pk₀], [], ⟨pk₀, List.replicate (chalBits n) false, [[]]⟩⟩

/-- Zero-query challenge-guessing `t`-linkability adversary returning `[fg]` from
`lsagZeroQueryChallengeForge`. -/
@[expose] def lsagZeroQueryChallengeLinkAdv (chalBits : ℕ → ℕ)
    (input : ℕ × WordLSAGPublicInput F) : FunctionOracleComp Bool WordLSAGLinkOut :=
  (fun fg => ⟨[], [fg]⟩) <$> F.lsagZeroQueryChallengeForge chalBits input

/-- `lsagZeroQueryChallengeForge` is uniform strict oracle-PPT whenever `chalBits` is
polynomial-time computable. -/
theorem isOraclePPTOn_lsagZeroQueryChallengeForge {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary) :
    IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGForge
      (F.lsagZeroQueryChallengeForge chalBits) := by
  realize_ppt [lsagZeroQueryChallengeForge]

/-- `lsagZeroQueryChallengeLinkAdv` is uniform strict oracle-PPT whenever `chalBits` is
polynomial-time computable. -/
theorem isOraclePPTOn_lsagZeroQueryChallengeLinkAdv {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary) :
    IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGLinkOut
      (F.lsagZeroQueryChallengeLinkAdv chalBits) := by
  have _ := F.isOraclePPTOn_lsagZeroQueryChallengeForge hchal
  realize_ppt [lsagZeroQueryChallengeLinkAdv]

private theorem lsagZeroQueryChallenge_verify_prob {m : ℕ} {d : F.Desc}
    {hWord pk₀ : List Bool} (hh : F.isElem (d, hWord) = true) (hpk : F.isElem (d, pk₀) = true) :
    ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (F.lsagVerifyWord d m hWord [pk₀] []
        ⟨pk₀, List.replicate m false, [[]]⟩) []).map Prod.fst) true =
      ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
  have hsc : F.lsagIsScalarWord d [] = true := by
    simp [lsagIsScalarWord, ofBits]
  have hfmt : F.lsagVerifyFormat d m hWord [pk₀] ⟨pk₀, List.replicate m false, [[]]⟩ = true := by
    simp [lsagVerifyFormat, hh, hpk, hsc]
  have heq : ∀ c : BitString m,
      (List.take m (List.ofFn c) == List.replicate m false) = decide (c = fun _ => false) := by
    intro c
    have htake : (List.ofFn c).take m = List.ofFn c := List.take_of_length_le (by simp)
    rw [htake, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro hc
      funext i
      simpa using congrArg (fun l : List Bool => l[(i : ℕ)]?) hc
    · rintro rfl
      ext i b
      simp
  have hdist :
      PMF.map Prod.fst (PMF.map (Prod.map (fun final => final.2 == List.replicate m false) id)
        (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
          (F.lsagVerifyStep d m hWord [pk₀] [] ⟨pk₀, List.replicate m false, [[]]⟩
            (0, List.replicate m false) >>=
            OracleComp.iterate 0
              (F.lsagVerifyStep d m hWord [pk₀] [] ⟨pk₀, List.replicate m false, [[]]⟩))
          [])) =
        (PMF.uniformOfFintype (BitString m)).map fun c => decide (c = fun _ => false) := by
    dsimp only [lsagVerifyStep]
    simp only [List.getD_cons_zero, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, lsagHashStep, List.lookup,
      OracleComp.iterate_zero, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString m))) (funext fun c => ?_)
    simp only [PMF.pure_bind, Prod.map_apply, id_eq, heq]
  have hsum : ((PMF.uniformOfFintype (BitString m)).map fun c =>
      decide (c = fun _ => false)) true = ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [tsum_eq_single (fun _ : Fin m => false)]
    · simp
    · intro c hc
      simp [hc]
  rw [lsagVerifyWord, ite_eq_left hfmt, ProbOracleComp.runWith_map, List.length_singleton,
    OracleComp.iterate_succ_bind, hdist]
  exact hsum

private theorem pmf_bind_apply_eq_on_support {α β : Type*} (μ : PMF α) {f : α → PMF β}
    {b : β} {c : ℝ≥0∞} (h : ∀ a ∈ μ.support, f a b = c) : μ.bind f b = c :=
  le_antisymm (Probability.PMF.bind_apply_le_on_support μ fun a ha => (h a ha).le)
    (Probability.PMF.le_bind_apply_on_support μ fun a ha => (h a ha).ge)

/-- **Exact `0`-query EUF-CMA challenge-guessing probability**: whenever `1 ≤ ringSize n`,
`lsagZeroQueryChallengeForge chalBits` wins `lsagEufCmaGame` with probability
`(1 / 2 ^ chalBits n : ℝ≥0)` (`= 1` when `chalBits n = 0`). -/
theorem succProbability_lsagEufCmaGame_zeroQueryChallenge_eq (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) {n : ℕ} (hring : 1 ≤ ringSize n) :
    Game.succProbability (F.lsagEufCmaGame setup ringSize chalBits
      (F.lsagZeroQueryChallengeForge chalBits) n) = (1 / 2 ^ chalBits n : ℝ≥0) := by
  have hval : (F.lsagEufCmaGame setup ringSize chalBits
      (F.lsagZeroQueryChallengeForge chalBits) n) true = ((2 ^ chalBits n : ℕ) : ℝ≥0∞)⁻¹ := by
    dsimp only [lsagEufCmaGame, lsagZeroQueryChallengeForge]
    refine pmf_bind_apply_eq_on_support (setup n) fun d _ => ?_
    refine pmf_bind_apply_eq_on_support (ProbComp.eval (F.lsagTagBaseGen n d)) fun hWord hh => ?_
    refine pmf_bind_apply_eq_on_support (ProbComp.eval (F.lsagKeysGen (ringSize n) n d))
      fun kp hkp => ?_
    obtain ⟨h, rfl⟩ := F.lsagTagBaseGen_support_elem hh
    obtain ⟨α, tl, rfl⟩ := F.lsagKeysGen_support_head hring hkp
    simp only [List.map_cons, List.headD_cons, ProbOracleComp.runWith_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    have hacc : ∀ ok : Bool, lsagEufCmaAccept
        (F.encode d (α • F.generator d) :: tl.map Prod.fst)
        ⟨[F.encode d (α • F.generator d)], [],
          ⟨F.encode d (α • F.generator d), List.replicate (chalBits n) false, [[]]⟩⟩
        {} ok = ok := fun ok => by simp [lsagEufCmaAccept]
    have hbind :
        ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
          (F.lsagVerifyWord d (chalBits n) (F.encode d h) [F.encode d (α • F.generator d)] []
            ⟨F.encode d (α • F.generator d), List.replicate (chalBits n) false, [[]]⟩)
          []).bind fun ver =>
          PMF.pure (lsagEufCmaAccept (F.encode d (α • F.generator d) :: tl.map Prod.fst)
            ⟨[F.encode d (α • F.generator d)], [],
              ⟨F.encode d (α • F.generator d), List.replicate (chalBits n) false, [[]]⟩⟩
            {} ver.1)) =
          (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
            (F.lsagVerifyWord d (chalBits n) (F.encode d h) [F.encode d (α • F.generator d)] []
              ⟨F.encode d (α • F.generator d), List.replicate (chalBits n) false, [[]]⟩)
            []).map Prod.fst := by
      rw [← PMF.bind_pure_comp]
      refine congrArg (PMF.bind _) (funext fun ver => ?_)
      exact congrArg PMF.pure (hacc ver.1)
    rw [hbind]
    exact F.lsagZeroQueryChallenge_verify_prob (m := chalBits n)
      (F.isElem_encode d h) (F.isElem_encode d (α • F.generator d))
  exact ENNReal.coe_injective (by
    rw [Game.coe_succProbability_ennreal, hval]
    simp [ENNReal.coe_inv])

/-- **Exact `0`-query `t`-linkability challenge-guessing probability**: whenever `1 ≤ ringSize n`,
`lsagZeroQueryChallengeLinkAdv chalBits` wins `lsagLinkabilityGame` with probability
`(1 / 2 ^ chalBits n : ℝ≥0)` (`= 1` when `chalBits n = 0`). -/
theorem succProbability_lsagLinkabilityGame_zeroQueryChallenge_eq (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) {n : ℕ} (hring : 1 ≤ ringSize n) :
    Game.succProbability (F.lsagLinkabilityGame setup ringSize chalBits
      (F.lsagZeroQueryChallengeLinkAdv chalBits) n) = (1 / 2 ^ chalBits n : ℝ≥0) := by
  have hval : (F.lsagLinkabilityGame setup ringSize chalBits
      (F.lsagZeroQueryChallengeLinkAdv chalBits) n) true = ((2 ^ chalBits n : ℕ) : ℝ≥0∞)⁻¹ := by
    dsimp only [lsagLinkabilityGame, lsagZeroQueryChallengeLinkAdv, lsagZeroQueryChallengeForge]
    refine pmf_bind_apply_eq_on_support (setup n) fun d _ => ?_
    refine pmf_bind_apply_eq_on_support (ProbComp.eval (F.lsagTagBaseGen n d)) fun hWord hh => ?_
    refine pmf_bind_apply_eq_on_support (ProbComp.eval (F.lsagKeysGen (ringSize n) n d))
      fun kp hkp => ?_
    obtain ⟨h, rfl⟩ := F.lsagTagBaseGen_support_elem hh
    obtain ⟨α, tl, rfl⟩ := F.lsagKeysGen_support_head hring hkp
    simp only [List.map_cons, List.headD_cons, map_pure, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind, List.mapM_cons, List.mapM_nil]
    have hacc : ∀ ok : Bool, F.lsagLinkabilityAccept d
        (F.encode d (α • F.generator d) :: tl.map Prod.fst)
        ⟨[], [⟨[F.encode d (α • F.generator d)], [],
          ⟨F.encode d (α • F.generator d), List.replicate (chalBits n) false, [[]]⟩⟩]⟩
        {} [ok] = ok := fun ok => by
      simp [lsagLinkabilityAccept, lsagValidCorruptPairs, lsagAllUnlinked]
    have hbind :
        ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
          (F.lsagVerifyWord d (chalBits n) (F.encode d h) [F.encode d (α • F.generator d)] []
            ⟨F.encode d (α • F.generator d), List.replicate (chalBits n) false, [[]]⟩)
          []).bind fun ver =>
          PMF.pure (F.lsagLinkabilityAccept d
            (F.encode d (α • F.generator d) :: tl.map Prod.fst)
            ⟨[], [⟨[F.encode d (α • F.generator d)], [],
              ⟨F.encode d (α • F.generator d), List.replicate (chalBits n) false, [[]]⟩⟩]⟩
            {} [ver.1])) =
          (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
            (F.lsagVerifyWord d (chalBits n) (F.encode d h) [F.encode d (α • F.generator d)] []
              ⟨F.encode d (α • F.generator d), List.replicate (chalBits n) false, [[]]⟩)
            []).map Prod.fst := by
      rw [← PMF.bind_pure_comp]
      refine congrArg (PMF.bind _) (funext fun ver => ?_)
      exact congrArg PMF.pure (hacc ver.1)
    rw [hbind]
    exact F.lsagZeroQueryChallenge_verify_prob (m := chalBits n)
      (F.isElem_encode d h) (F.isElem_encode d (α • F.generator d))
  exact ENNReal.coe_injective (by
    rw [Game.coe_succProbability_ennreal, hval]
    simp [ENNReal.coe_inv])

/-- **Concrete EUF-CMA challenge-guessing refutation**: no `Game.SuccWithin` bound
`ε n r < 1 / 2 ^ chalBits n` can hold against any resource class admitting the `0`-query forger
`lsagZeroQueryChallengeForge chalBits` when `1 ≤ ringSize n`. -/
theorem not_lsagEufCma_succWithin_of_zeroQueryChallenge {Resource : Type*}
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    {Within : ℕ → Resource →
      (ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (F.lsagZeroQueryChallengeForge chalBits))
    (hring : 1 ≤ ringSize n) (hlt : ε n r < (1 / 2 ^ chalBits n : ℝ≥0)) :
    ¬ Game.SuccWithin (fun prog m => F.lsagEufCmaGame setup ringSize chalBits prog m)
        Within ε :=
  Game.SuccWithin.not_of_lt n r (F.lsagZeroQueryChallengeForge chalBits) hwithin
    (by rwa [F.succProbability_lsagEufCmaGame_zeroQueryChallenge_eq setup ringSize chalBits hring])

/-- **Concrete `t`-linkability challenge-guessing refutation**: no `Game.SuccWithin` bound
`ε n r < 1 / 2 ^ chalBits n` can hold against any resource class admitting the `0`-query
adversary `lsagZeroQueryChallengeLinkAdv chalBits` when `1 ≤ ringSize n`. -/
theorem not_lsagLinkability_succWithin_of_zeroQueryChallenge {Resource : Type*}
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    {Within : ℕ → Resource →
      (ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (F.lsagZeroQueryChallengeLinkAdv chalBits))
    (hring : 1 ≤ ringSize n) (hlt : ε n r < (1 / 2 ^ chalBits n : ℝ≥0)) :
    ¬ Game.SuccWithin (fun prog m => F.lsagLinkabilityGame setup ringSize chalBits prog m)
        Within ε :=
  Game.SuccWithin.not_of_lt n r (F.lsagZeroQueryChallengeLinkAdv chalBits) hwithin
    (by
      rwa [F.succProbability_lsagLinkabilityGame_zeroQueryChallenge_eq setup ringSize chalBits
        hring])

/-- **Asymptotic EUF-CMA necessity of super-logarithmic `chalBits`**: whenever `chalBits` is
polynomial-time computable and infinitely often `1 ≤ ringSize n` with `chalBits n ≤ C`,
`LSAGFixedBaseHonestRingEufCmaSecure` fails even against `0`-query adversaries. -/
theorem not_lsagFixedBaseHonestRingEufCmaSecure_of_zeroQueryChallenge
    (setup : ℕ → PMF F.Desc) {ringSize chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary) {C : ℕ}
    (hfreq : ∃ᶠ n in Filter.atTop, 1 ≤ ringSize n ∧ chalBits n ≤ C) :
    ¬ F.LSAGFixedBaseHonestRingEufCmaSecure setup ringSize chalBits := by
  intro hsec
  refine not_negligible_of_frequently_ge (c := (1 / 2 ^ C : ℝ≥0)) (by positivity) ?_
    (hsec _ (F.isOraclePPTOn_lsagZeroQueryChallengeForge hchal))
  refine hfreq.mono fun n ⟨hring, hle⟩ => ?_
  rw [F.succProbability_lsagEufCmaGame_zeroQueryChallenge_eq setup ringSize chalBits hring]
  gcongr
  norm_num

/-- **Asymptotic `t`-linkability necessity of super-logarithmic `chalBits`**: whenever `chalBits` is
polynomial-time computable and infinitely often `1 ≤ ringSize n` with `chalBits n ≤ C`,
`LSAGFixedBaseWitnessedLinkableSecure` fails even against `0`-query adversaries. -/
theorem not_lsagFixedBaseWitnessedLinkableSecure_of_zeroQueryChallenge
    (setup : ℕ → PMF F.Desc) {ringSize chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary) {C : ℕ}
    (hfreq : ∃ᶠ n in Filter.atTop, 1 ≤ ringSize n ∧ chalBits n ≤ C) :
    ¬ F.LSAGFixedBaseWitnessedLinkableSecure setup ringSize chalBits := by
  intro hsec
  refine not_negligible_of_frequently_ge (c := (1 / 2 ^ C : ℝ≥0)) (by positivity) ?_
    (hsec _ (F.isOraclePPTOn_lsagZeroQueryChallengeLinkAdv hchal))
  refine hfreq.mono fun n ⟨hring, hle⟩ => ?_
  rw [F.succProbability_lsagLinkabilityGame_zeroQueryChallenge_eq setup ringSize chalBits hring]
  gcongr
  norm_num

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
