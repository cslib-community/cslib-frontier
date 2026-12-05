/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.MessageRecovery
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT

/-!
# Concrete security and runtime reductions for message recovery

This module supplies resource-indexed (`Game.IndistinguishableWithin`, `Game.SuccWithin`,
`Game.WithinTimeUpTo`, `Cslib.Probability.ComputesInTimeOn`) security statements, concrete
step-schedule transfers, concrete-to-asymptotic bridges, and explicit tightness/impossibility
counterexamples complementing `CslibFrontier.Crypto.Computational.Encryption.MessageRecovery`.

## Main results

* `Cslib.Crypto.Encryption.succProbability_messageRecoveryExperiment_le`,
  `Cslib.Crypto.Encryption.succProbability_messageRecoveryWordExperiment_le`: relate Attack
  Game 2.2 success probability directly to `messageRecoveryAdvantage` and
  `messageRecoveryWordAdvantage`.
* `Cslib.Crypto.Encryption.messageRecoveryAdvantage_le_of_reduction_le`,
  `Cslib.Crypto.Encryption.messageRecovery_succWithin_of_reduction_le`,
  `Cslib.Crypto.Encryption.messageRecoveryWordAdvantage_le_of_reduction_le`,
  `Cslib.Crypto.Encryption.messageRecoveryWord_succWithin_of_reduction_le`: conditional
  step helpers lifting concrete semantic-security bounds via `messageRecoveryReduction` and
  `messageRecoveryWordToDEMAdversary`.
* `Cslib.Crypto.Encryption.exists_withinTime_messageRecoveryWordToDEMAdversary`,
  `Cslib.Crypto.Encryption.negligible_messageRecoveryWordAdvantage_of_withinTimeUpTo`:
  concrete halting-schedule witnesses for `messageRecoveryWordToDEMAdversary` and
  concrete-to-asymptotic lift from `Game.WithinTimeUpTo` to strict uniform PPT security.
* `Cslib.Crypto.Encryption.detRecoveryAdversary`,
  `Cslib.Crypto.Encryption.plaintextRecoveryAdversary`,
  `Cslib.Crypto.Encryption.not_succWithin_messageRecoveryWord_of_recovery`,
  `Cslib.Crypto.Encryption.not_demKeyIndistinguishableWithin_of_recovery`: explicit recovery
  attacks attaining success probability `1` and advantage `1 - 2 ^ (-msgLen n)` on ciphers whose
  ciphertexts allow deterministic message recovery, refuting concrete `Game.SuccWithin` and
  `Game.IndistinguishableWithin` bounds over arbitrary `Within` predicates.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 2.2.3 (Attack Game 2.2, Definition 2.3, Theorem 2.7,
  pp. 18–19).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal

section AdvantageAndStepHelpers

private theorem succProbability_le_nndist_add {p : Game} (baseline : ℝ≥0) :
    Game.succProbability p ≤ nndist (Game.succProbability p) baseline + baseline := by
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_add, coe_nndist, NNReal.dist_eq]
  linarith [le_abs_self ((Game.succProbability p : ℝ) - baseline)]

/-- On any finite nonempty message type `M`, message-recovery winning probability is at most
`messageRecoveryAdvantage E sampleKey A + |M|⁻¹`. -/
theorem succProbability_messageRecoveryExperiment_le {K M C : Type} (E : Cipher K M C)
    [Fintype M] [Nonempty M] [DecidableEq M]
    (sampleKey : ProbComp K) (A : C → ProbComp M) :
    Game.succProbability (ProbComp.eval (messageRecoveryExperiment E sampleKey A)) ≤
      messageRecoveryAdvantage E sampleKey A + (Fintype.card M : ℝ≥0)⁻¹ :=
  succProbability_le_nndist_add _

/-- On `{0, 1}^{msgLen n}`, word-level message-recovery winning probability is at most
`messageRecoveryWordAdvantage msgLen keyLen encryptSym A n + (2 ^ msgLen n)⁻¹`. -/
theorem succProbability_messageRecoveryWordExperiment_le (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (A : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval (messageRecoveryWordExperiment msgLen keyLen encryptSym A n)) ≤
      messageRecoveryWordAdvantage msgLen keyLen encryptSym A n +
        (2 ^ msgLen n : ℝ≥0)⁻¹ :=
  succProbability_le_nndist_add _

/-- Step helper: transfer a concrete `Game.IndistinguishableWithin` bound on typed one-time
semantic security `E.oneTimeExperiment sampleKey valid` to `messageRecoveryAdvantage E sampleKey A`
via `messageRecoveryReduction` when `valid` admits every pair of `M`. -/
theorem messageRecoveryAdvantage_le_of_reduction_le {K M C : Type}
    {SourceResource TargetResource : Type*}
    (E : Cipher K M C) [Fintype M] [Nonempty M] [DecidableEq M]
    (sampleKey : ProbComp K) {valid : M → M → Bool}
    (hvalid : ∀ m₀ m₁ : M, valid m₀ m₁ = true)
    {SourceWithin : ℕ → SourceResource → TwoStage Unit (MessagePair M) C Bool M → Prop}
    {TargetWithin : ℕ → TargetResource → (C → ProbComp M) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (fun B _ => ProbComp.eval (E.oneTimeExperiment sampleKey valid B false))
      (fun B _ => ProbComp.eval (E.oneTimeExperiment sampleKey valid B true))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (messageRecoveryReduction (ProbComp.uniform M) A))
    {n : ℕ} {r : TargetResource} {A : C → ProbComp M} (hA : TargetWithin n r A) :
    messageRecoveryAdvantage E sampleKey A ≤ ε n (mapRes n r) := by
  rw [messageRecoveryAdvantage_eq_advantage_messageRecoveryReduction E sampleKey hvalid A]
  exact hsec n (mapRes n r) _ (hwithin n r A hA)

/-- Step helper: transfer concrete typed one-time semantic security to a concrete
`Game.SuccWithin` bound on `messageRecoveryExperiment`. -/
theorem messageRecovery_succWithin_of_reduction_le {K M C : Type}
    {SourceResource TargetResource : Type*}
    (E : Cipher K M C) [Fintype M] [Nonempty M] [DecidableEq M]
    (sampleKey : ProbComp K) {valid : M → M → Bool}
    (hvalid : ∀ m₀ m₁ : M, valid m₀ m₁ = true)
    {SourceWithin : ℕ → SourceResource → TwoStage Unit (MessagePair M) C Bool M → Prop}
    {TargetWithin : ℕ → TargetResource → (C → ProbComp M) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (fun B _ => ProbComp.eval (E.oneTimeExperiment sampleKey valid B false))
      (fun B _ => ProbComp.eval (E.oneTimeExperiment sampleKey valid B true))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (messageRecoveryReduction (ProbComp.uniform M) A)) :
    Game.SuccWithin
      (fun A _ => ProbComp.eval (messageRecoveryExperiment E sampleKey A))
      TargetWithin (fun n r => ε n (mapRes n r) + (Fintype.card M : ℝ≥0)⁻¹) :=
  fun _ _ _ hA => (succProbability_messageRecoveryExperiment_le E sampleKey _).trans
    (add_le_add
      (messageRecoveryAdvantage_le_of_reduction_le E sampleKey hvalid hsec mapRes hwithin hA)
      le_rfl)

/-- Step helper: transfer a concrete `Game.IndistinguishableWithin` bound on `demKeyGameOn`
(for `msgLen n`-bit message pairs) to `messageRecoveryWordAdvantage` via
`messageRecoveryWordToDEMAdversary`. -/
theorem messageRecoveryWordAdvantage_le_of_reduction_le
    {SourceResource TargetResource : Type*} (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    {SourceWithin : ℕ → SourceResource → WordAdversary → Prop}
    {TargetWithin : ℕ → TargetResource → (ℕ → List Bool → ProbComp (List Bool)) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym B false n))
      (fun B n => ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym B true n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (messageRecoveryWordToDEMAdversary msgLen A))
    (hlen : ∀ n r A, TargetWithin n r A →
      ∀ m ct mHat, mHat ∈ (ProbComp.eval (A m ct)).support → mHat.length = msgLen m)
    {n : ℕ} {r : TargetResource} {A : ℕ → List Bool → ProbComp (List Bool)}
    (hA : TargetWithin n r A) :
    messageRecoveryWordAdvantage msgLen keyLen encryptSym A n ≤ ε n (mapRes n r) := by
  rw [messageRecoveryWordAdvantage_eq_demKeyGameOn msgLen keyLen encryptSym A (hlen n r A hA) n]
  exact hsec n (mapRes n r) _ (hwithin n r A hA)

/-- Step helper: transfer concrete semantic security on `demKeyGameOn` to a concrete
`Game.SuccWithin` bound on `messageRecoveryWordExperiment`. -/
theorem messageRecoveryWord_succWithin_of_reduction_le
    {SourceResource TargetResource : Type*} (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    {SourceWithin : ℕ → SourceResource → WordAdversary → Prop}
    {TargetWithin : ℕ → TargetResource → (ℕ → List Bool → ProbComp (List Bool)) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym B false n))
      (fun B n => ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym B true n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (messageRecoveryWordToDEMAdversary msgLen A))
    (hlen : ∀ n r A, TargetWithin n r A →
      ∀ m ct mHat, mHat ∈ (ProbComp.eval (A m ct)).support → mHat.length = msgLen m) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (messageRecoveryWordExperiment msgLen keyLen encryptSym A n))
      TargetWithin (fun n r => ε n (mapRes n r) + (2 ^ msgLen n : ℝ≥0)⁻¹) :=
  fun _ _ _ hA =>
    (succProbability_messageRecoveryWordExperiment_le msgLen keyLen encryptSym _ _).trans
      (add_le_add (messageRecoveryWordAdvantage_le_of_reduction_le msgLen keyLen encryptSym
        hsec mapRes hwithin hlen hA) le_rfl)

end AdvantageAndStepHelpers

section RuntimeAndAsymptoticBridges

/-- When `msgLen` is polynomial-time computable in unary, any uniform strict PPT recovery
adversary `A` yields polynomially bounded halting schedules `(B₁, B₂)` realizing both stages of
`messageRecoveryWordToDEMAdversary msgLen A` (`Game.WithinTime` on stage 1, and uniform
`ComputesInTimeOn encGuessInput encBool` bounded on `(encGuessInput (n, st, ct)).length ≤
guessLen n` for stage 2), provided `guessLen` is polynomially bounded. -/
theorem exists_withinTime_messageRecoveryWordToDEMAdversary {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (guessLen : ℕ → ℕ) (hguessLen : PolynomiallyBounded guessLen)
    {A : ℕ → List Bool → ProbComp (List Bool)}
    (hA : IsPPTOn (encProd encUnary encBits) encBits (fun ⟨n, ct⟩ => A n ct)) :
    ∃ B₁ B₂ : ℕ → ℕ, PolynomiallyBounded B₁ ∧ PolynomiallyBounded B₂ ∧
      ∀ n,
        Game.WithinTime (encChoiceOut encBits) n (B₁ n)
          (messageRecoveryWordToDEMAdversary msgLen A).choose ∧
        ∃ T₂ : ℕ × List Bool × List Bool → ℕ,
          (∀ st ct, (encGuessInput (n, st, ct)).length ≤ guessLen n → T₂ (n, st, ct) ≤ B₂ n) ∧
          ComputesInTimeOn encGuessInput encBool T₂
            (fun ⟨n, st, ct⟩ => (messageRecoveryWordToDEMAdversary msgLen A).guess n st ct) := by
  have hdem := isPPT_messageRecoveryWordToDEMAdversary hmsgLen hA
  obtain ⟨T₁, hT₁Poly, hT₁⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hdem.choose
  obtain ⟨c₁, d₁, hc₁⟩ := hT₁Poly.exists_le
  obtain ⟨T₂, hT₂Poly, hT₂⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hdem.guess
  obtain ⟨c₂, d₂, hc₂⟩ := hT₂Poly.exists_le
  refine ⟨fun n => c₁ * (n + 1) ^ d₁, fun n => c₂ * (guessLen n + 1) ^ d₂,
    (PolynomiallyBounded.const c₁).mul ((PolynomiallyBounded.id.add (.const 1)).pow d₁),
    (PolynomiallyBounded.const c₂).mul ((hguessLen.add (.const 1)).pow d₂), fun n =>
      ⟨Game.withinTime_iff.mpr ⟨T₁, by simpa using hc₁ (n, 0), hT₁⟩, T₂, fun st ct hlen =>
        (hc₂ (n, st, ct)).trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) d₂)),
        hT₂⟩⟩

/-- Concrete `(t, ε)` message-recovery security against `Game.WithinTimeUpTo encBits ctLen`
adversaries (with polynomially bounded `ctLen` and negligible `n ↦ ε n (T n)` for every polynomial
schedule `T`) implies asymptotic security against all uniform strict PPT message-recovery
adversaries. -/
theorem negligible_messageRecoveryWordAdvantage_of_withinTimeUpTo (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (ctLen : ℕ → ℕ) (hctLen : PolynomiallyBounded ctLen) (ε : ℕ → ℕ → ℝ≥0)
    (hconc : ∀ n t A,
      Game.WithinTimeUpTo encBits ctLen n t A →
      (∀ m ct mHat, mHat ∈ (ProbComp.eval (A m ct)).support → mHat.length = msgLen m) →
      messageRecoveryWordAdvantage msgLen keyLen encryptSym A n ≤ ε n t)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n)))
    {A : ℕ → List Bool → ProbComp (List Bool)}
    (hA : IsPPTOn (encProd encUnary encBits) encBits (fun ⟨n, ct⟩ => A n ct))
    (hA_len : ∀ n ct mHat, mHat ∈ (ProbComp.eval (A n ct)).support → mHat.length = msgLen n) :
    Negligible (messageRecoveryWordAdvantage msgLen keyLen encryptSym A) := by
  obtain ⟨T₀, hT₀, hcomp⟩ :=
    isPPT_iff_exists_polyBounded_computesInTime.mp (IsPPTOn.isPPT hA)
  obtain ⟨c, d, hle⟩ := hT₀.exists_le
  let B : ℕ → ℕ := fun n => c * (n + ctLen n + 1) ^ d
  have hB : PolynomiallyBounded B :=
    (PolynomiallyBounded.const c).mul (((PolynomiallyBounded.id.add hctLen).add (.const 1)).pow d)
  refine negligible_of_le (hneg B hB) fun n => hconc n (B n) A ?_ hA_len
  refine ⟨T₀, fun m hm => ?_, hcomp⟩
  exact (hle (n, m)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))

/-- Concrete `Game.SuccWithin` message-recovery security against `Game.WithinTimeUpTo encBits ctLen`
adversaries implies asymptotic negligible winning probability in `messageRecoveryWordExperiment`
for every uniform strict PPT adversary. -/
theorem negligible_succProbability_messageRecoveryWordExperiment_of_withinTimeUpTo
    (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (ctLen : ℕ → ℕ) (hctLen : PolynomiallyBounded ctLen) (ε : ℕ → ℕ → ℝ≥0)
    (hconc : Game.SuccWithin
      (fun A n => ProbComp.eval (messageRecoveryWordExperiment msgLen keyLen encryptSym A n))
      (Game.WithinTimeUpTo encBits ctLen) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n)))
    {A : ℕ → List Bool → ProbComp (List Bool)}
    (hA : IsPPTOn (encProd encUnary encBits) encBits (fun ⟨n, ct⟩ => A n ct)) :
    Negligible (fun n => Game.succProbability
      (ProbComp.eval (messageRecoveryWordExperiment msgLen keyLen encryptSym A n))) := by
  refine (Game.SuccWithin.indistinguishable_pure_false PolynomiallyBounded hconc
    (fun adv hadv => ?_) hneg A (IsPPTOn.isPPT hA)).congr fun n => by simp
  obtain ⟨T₀, hT₀, hcomp⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hadv
  obtain ⟨c, d, hle⟩ := hT₀.exists_le
  let B : ℕ → ℕ := fun n => c * (n + ctLen n + 1) ^ d
  have hB : PolynomiallyBounded B :=
    (PolynomiallyBounded.const c).mul (((PolynomiallyBounded.id.add hctLen).add (.const 1)).pow d)
  exact ⟨B, hB, fun n => ⟨T₀, fun m hm =>
    (hle (n, m)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)), hcomp⟩⟩

end RuntimeAndAsymptoticBridges

section AttacksAndRefutations

/-- Deterministic message-recovery adversary given a decoding function `dec : ℕ → List Bool →
List Bool`. -/
@[expose] def detRecoveryAdversary (dec : ℕ → List Bool → List Bool) :
    ℕ → List Bool → ProbComp (List Bool) :=
  fun n ct => pure (dec n ct)

/-- Identity message-recovery adversary that simply echoes the ciphertext as its recovered
plaintext. -/
@[expose] def plaintextRecoveryAdversary : ℕ → List Bool → ProbComp (List Bool) :=
  detRecoveryAdversary (fun _ ct => ct)

/-- Any polynomial-time decoder yields a uniform strict PPT `detRecoveryAdversary`. -/
theorem isPPTOn_detRecoveryAdversary {dec : ℕ → List Bool → List Bool}
    (hdec : ComputableInPolyTime (fun p : ℕ × List Bool => dec p.1 p.2)
      (encProd encUnary encBits) encBits) :
    IsPPTOn (encProd encUnary encBits) encBits (fun p => detRecoveryAdversary dec p.1 p.2) :=
  hdec.isPPTOn

/-- `plaintextRecoveryAdversary` is uniform strict PPT. -/
theorem isPPTOn_plaintextRecoveryAdversary :
    IsPPTOn (encProd encUnary encBits) encBits
      (fun p => plaintextRecoveryAdversary p.1 p.2) :=
  isPPTOn_detRecoveryAdversary (ComputableInPolyTime.snd encUnary encBits)

/-- Explicit halting runtime and `Game.WithinTimeUpTo` realization of `plaintextRecoveryAdversary`:
some polynomial schedule `(B₁ n)` bounds `plaintextRecoveryAdversary` uniformly on all ciphertexts
of length at most `ctLen n`. -/
theorem exists_withinTimeUpTo_plaintextRecoveryAdversary (ctLen : ℕ → ℕ)
    (hctLen : PolynomiallyBounded ctLen) :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      ∀ n, Game.WithinTimeUpTo encBits ctLen n (B n) plaintextRecoveryAdversary := by
  obtain ⟨T, hTPoly, hcomp⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp
    (IsPPTOn.isPPT isPPTOn_plaintextRecoveryAdversary)
  obtain ⟨c, d, hle⟩ := hTPoly.exists_le
  let B : ℕ → ℕ := fun n => c * (n + ctLen n + 1) ^ d
  have hB : PolynomiallyBounded B :=
    (PolynomiallyBounded.const c).mul (((PolynomiallyBounded.id.add hctLen).add (.const 1)).pow d)
  exact ⟨B, hB, fun n => ⟨T, fun m hm =>
    (hle (n, m)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)), hcomp⟩⟩

private theorem eval_messageRecoveryWordExperiment_detRecoveryAdversary
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (dec : ℕ → List Bool → List Bool) {n : ℕ}
    (hrec : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        dec n ct = m) :
    ProbComp.eval (messageRecoveryWordExperiment msgLen keyLen encryptSym
      (detRecoveryAdversary dec) n) = PMF.pure true := by
  simp only [messageRecoveryWordExperiment, detRecoveryAdversary, ProbComp.eval_bind,
    ProbComp.eval_pure]
  refine PMF.bind_eq_pure_of_forall_mem_support fun m hm => ?_
  have hmLen : m.length = msgLen n :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList (msgLen n) ▸ hm)
  refine PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  simp [hrec k hk m hmLen ct hct]

/-- Exact success probability `1` for `detRecoveryAdversary dec` whenever `dec n` recovers every
`msgLen n`-bit message from supported ciphertexts. -/
theorem succProbability_messageRecoveryWordExperiment_detRecoveryAdversary
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (dec : ℕ → List Bool → List Bool) {n : ℕ}
    (hrec : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        dec n ct = m) :
    Game.succProbability (ProbComp.eval (messageRecoveryWordExperiment msgLen keyLen encryptSym
      (detRecoveryAdversary dec) n)) = 1 := by
  rw [eval_messageRecoveryWordExperiment_detRecoveryAdversary msgLen keyLen encryptSym dec hrec]
  simp [Game.succProbability]

/-- Exact message-recovery advantage `1 - 2 ^ (-msgLen n)` for `detRecoveryAdversary dec` when
`dec n` recovers every `msgLen n`-bit message from supported ciphertexts. -/
theorem messageRecoveryWordAdvantage_detRecoveryAdversary
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (dec : ℕ → List Bool → List Bool) {n : ℕ}
    (hrec : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        dec n ct = m) :
    messageRecoveryWordAdvantage msgLen keyLen encryptSym (detRecoveryAdversary dec) n =
      1 - (2 ^ msgLen n : ℝ≥0)⁻¹ := by
  rw [messageRecoveryWordAdvantage,
    succProbability_messageRecoveryWordExperiment_detRecoveryAdversary msgLen keyLen encryptSym
      dec hrec]
  apply NNReal.eq
  have hle : ((2 ^ msgLen n : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ msgLen n := one_le_pow₀ (by norm_num)
    simpa using inv_le_one_of_one_le₀ hpow
  push_cast at hle
  rw [NNReal.coe_sub hle, coe_nndist, NNReal.dist_eq, NNReal.coe_one]
  exact abs_of_nonneg (sub_nonneg.mpr hle)

/-- Specialized to a plaintext-exposing cipher (`encryptSym n k m = pure m`),
`plaintextRecoveryAdversary` wins with probability `1`. -/
theorem succProbability_messageRecoveryWordExperiment_plaintextRecoveryAdversary
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    {n : ℕ}
    (hleak : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ProbComp.eval (encryptSym n k m) = PMF.pure m) :
    Game.succProbability (ProbComp.eval (messageRecoveryWordExperiment msgLen keyLen encryptSym
      plaintextRecoveryAdversary n)) = 1 :=
  succProbability_messageRecoveryWordExperiment_detRecoveryAdversary msgLen keyLen encryptSym
    (fun _ ct => ct) fun k hk m hm ct hct => by
      have hct' : ct ∈ (ProbComp.eval (encryptSym n k m)).support := hct
      rw [hleak k hk m hm, PMF.mem_support_pure_iff] at hct'
      exact hct'

/-- **Concrete `Game.SuccWithin` refutation**: for ANY resource predicate `Within` admitting
`detRecoveryAdversary dec` at `(n, r)` with `ε n r < 1`, any cipher whose ciphertexts admit
deterministic recovery at `n` violates `Game.SuccWithin` in `messageRecoveryWordExperiment`. -/
theorem not_succWithin_messageRecoveryWord_of_recovery
    {Resource : Type*} (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (dec : ℕ → List Bool → List Bool)
    (Within : ℕ → Resource → (ℕ → List Bool → ProbComp (List Bool)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} (r : Resource)
    (hrec : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        dec n ct = m)
    (hA : Within n r (detRecoveryAdversary dec)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (messageRecoveryWordExperiment msgLen keyLen encryptSym A m))
      Within ε := by
  intro hsucc
  have hle := hsucc n r _ hA
  rw [succProbability_messageRecoveryWordExperiment_detRecoveryAdversary msgLen keyLen encryptSym
    dec hrec] at hle
  exact not_lt_of_ge hle hlt

/-- **Concrete semantic-security refutation from message recovery**: if `dec` deterministically
recovers every `msgLen m`-bit message across all parameters `m` with output length `msgLen m`, and
`Within n r` admits `messageRecoveryWordToDEMAdversary msgLen (detRecoveryAdversary dec)` with
`ε n r < 1 - (2 ^ msgLen n)⁻¹`, then `demKeyGameOn` violates `Game.IndistinguishableWithin`. -/
theorem not_demKeyIndistinguishableWithin_of_recovery
    {Resource : Type*} (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (dec : ℕ → List Bool → List Bool)
    (Within : ℕ → Resource → WordAdversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} (r : Resource)
    (hrec : ∀ m, ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen m))).support,
      ∀ msg, msg.length = msgLen m → ∀ ct ∈ (ProbComp.eval (encryptSym m k msg)).support,
        dec m ct = msg)
    (hdecLen : ∀ m ct, (dec m ct).length = msgLen m)
    (hB : Within n r (messageRecoveryWordToDEMAdversary msgLen (detRecoveryAdversary dec)))
    (hlt : ε n r < 1 - (2 ^ msgLen n : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (demKeyGameOn
        (fun m _ m₀ m₁ => m₀.length == msgLen m && m₁.length == msgLen m)
        keyLen encryptSym B false m))
      (fun B m => ProbComp.eval (demKeyGameOn
        (fun m _ m₀ m₁ => m₀.length == msgLen m && m₁.length == msgLen m)
        keyLen encryptSym B true m))
      Within ε := by
  intro hind
  have hadv : messageRecoveryWordAdvantage msgLen keyLen encryptSym
      (detRecoveryAdversary dec) n = 1 - (2 ^ msgLen n : ℝ≥0)⁻¹ :=
    messageRecoveryWordAdvantage_detRecoveryAdversary msgLen keyLen encryptSym dec (hrec n)
  have hle : messageRecoveryWordAdvantage msgLen keyLen encryptSym
      (detRecoveryAdversary dec) n ≤ ε n r := by
    rw [messageRecoveryWordAdvantage_eq_demKeyGameOn msgLen keyLen encryptSym
      (detRecoveryAdversary dec) (fun m ct mHat hmHat => by
        simp only [detRecoveryAdversary, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmHat
        exact hmHat ▸ hdecLen m ct) n]
    exact hind n r _ hB
  rw [hadv] at hle
  exact not_lt_of_ge hle hlt

end AttacksAndRefutations

end Cslib.Crypto.Encryption
