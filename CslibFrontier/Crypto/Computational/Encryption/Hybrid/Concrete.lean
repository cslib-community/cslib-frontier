/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid.CompositionCCA
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete resource transfers for KEM–DEM hybrid encryption

This module provides explicit polynomial-overhead concrete runtime transformers and finite
conditional `(t, q, ε)` resource transfers over `Cslib.Crypto.Game.IndistinguishableWithin` for
KEM–DEM hybrid encryption (`INDCPA` and `INDCCA2On`), using the retained-input composition
combinators of `CslibFrontier.Computability.Probabilistic.Time` and the multi-tape normal-form glue
of `CslibFrontier.Crypto.Computational.Encryption.Hybrid` and `Hybrid.CompositionCCA`.

**Finite-transfer scope (`#5285`, `#11120`):** The theorems in this module are finite conditional
resource transfers, not standalone concrete computational security guarantees. Under transition-only
step bounds (`Game.WithinTimeUpTo encBool kemInLen`) without description budgets, unbounded finite
control lets an adversary brute-force keys, so any correct KEM has distinguishing error at least
`1 - 2 ^ (-keyLen n)` at `2 * n + L n + 5` transitions; similarly, under query-only budgets
(`Game.WithinQueries`) with unbounded runtime, a correct CCA KEM is broken by brute-force
decapsulation. Meaningful negligible-error concrete computational instantiations wait on the shared
description-budget infrastructure (`#5285`). Today, only information-theoretic components (such as
the one-time-pad DEM `otpKeyWordEncrypt` with `εDem = 0`) yield genuinely unconditional concrete
instantiations.

As in `CslibFrontier/Crypto/Computational/Encryption/Hybrid.lean` and
`CslibFrontier/Crypto/Computational/Encryption/Hybrid/CompositionCCA.lean` (cf. [BonehShoup2023],
Exercise 11.9, pp. 460–461; Section 12.1, p. 476; Exercise 12.5(a), p. 513), the KEM distinguisher
receives the public key `pk` alongside `(k, ctKem)` in both real and ideal KEM games
(`kemRealGame` / `kemIdealGame`, and `kemCCARealGame` / `kemCCAIdealGame`), and the concrete
theorems explicitly require `kemInLen` and `demCtLen` to cover actual supported game inputs.

For uniform asymptotic `INDCPA`, `INDCPAOn`, and `INDCCA2On` security, use the uniform PPT
theorems in `CslibFrontier.Crypto.Computational.Encryption.Hybrid` and
`CslibFrontier.Crypto.Computational.Encryption.Hybrid.CompositionCCA`. Conditional reduction
steps whose resource predicates bound the constructed reductions
(`hybrid_indistinguishableWithin_restrict_of_reduction_le`,
`hybridCCA_indistinguishableWithin_of_reduction_le`) are named `…_of_reduction_le` and documented
explicitly as helper steps rather than standalone security theorems.

## Main definitions

* `Cslib.Crypto.Encryption.AdversaryWithinTimeUpTo`: concrete two-stage halting runtime predicate
  for `Encryption.AdversaryOf Msg` with explicit input length bounds `pkLen` and `ctLen`.
* `Cslib.Crypto.Encryption.HybridWithin`: concrete `ComputesInTimeOn` scheme schedules for
  `(keyGen, encaps, encryptSym)`, exposing canonical support-covering bounds (`kemChallengeLen`,
  `demCiphertextLen`, `hybridPkLen`, `hybridCtLen`) and explicit monotone reduction transformers
  (`kemHiddenBitTime`, `kemDistTime`, `demChooseTime`, `demTime`).
* `Cslib.Crypto.Encryption.CCA2QueryBudget`, `Cslib.Crypto.Encryption.CCA2WithinQueries`,
  `Cslib.Crypto.Encryption.CCA2ReductionBudget`, `Cslib.Crypto.Encryption.CCA2WithinReduction`:
  named concrete CCA2 query budgets and reduction-side time-and-query resource predicates.

## Main results

* `Cslib.Crypto.Encryption.AdversaryOf.IsPPT.exists_adversaryWithinTimeUpTo`: extract a concrete
  polynomial `AdversaryWithinTimeUpTo` schedule from `AdversaryOf.IsPPT`.
* `Cslib.Crypto.Encryption.nonempty_hybridWithin_of_isPPT`: construct `HybridWithin` from
  `IsPPTOn` witnesses on `keyGen`, `encaps`, and `encryptSym`.
* `Cslib.Crypto.Encryption.withinTimeUpTo_hybridToKEMHiddenBitDistinguisher`,
  `Cslib.Crypto.Encryption.withinTimeUpTo_hybridToKEMDistinguisher`,
  `Cslib.Crypto.Encryption.adversaryWithinTimeUpTo_hybridToDEMAdversary`: concrete halting
  runtime transformers for the three IND-CPA hybrid reductions.
* `Cslib.Crypto.Encryption.hybrid_indistinguishableWithin_two_mul`,
  `Cslib.Crypto.Encryption.hybrid_otpWord_indistinguishableWithin`: finite conditional IND-CPA
  KEM–DEM resource transfers over `Game.IndistinguishableWithin` with support-length coherence
  guards.
* `Cslib.Crypto.Encryption.hybrid_indistinguishableWithin_restrict_of_reduction_le`: conditional
  restriction helper step.
* `Cslib.Crypto.Encryption.isQueryBounded_hybridToKEMCCAHiddenBit`,
  `Cslib.Crypto.Encryption.isQueryBounded_hybridToOneTimeCCAAdversary`,
  `Cslib.Crypto.Encryption.hybridCCA_indistinguishableWithin_queries`: exact query-bounded
  concrete IND-CCA2 composition (`q.chooseQueries + q.guessQueries` and
  `q.chooseQueries + q.guessQueries + 1`).
* `Cslib.Crypto.Encryption.hybridCCA_indistinguishableWithin_of_reduction_le`: conditional
  reduction-side IND-CCA2 time-and-query helper step.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Exercise 11.9 (pp. 460–461), Section 12.1 (p. 476), and Exercise 12.5(a) (p. 513).
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2.
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Section 1: Two-stage IND-CPA concrete resource predicates -/

/-- Encoded `(state, ciphertext)` pair passed to the second stage (`guess`) of
`Encryption.AdversaryOf Msg`. -/
@[expose] def guessPair {Msg : Type} (adversary : AdversaryOf Msg) :
    ℕ → List Bool → ProbComp Bool :=
  fun n input => adversary.guess n (undelimit input) (dropDelimited input)

/-- Concrete two-stage halting runtime predicate for `Encryption.AdversaryOf Msg` at security
parameter `n` and time budget `t = (t₁, t₂)`: `adversary.choose` halts in `t₁` steps on public
keys of length at most `pkLen n`, and `adversary.guess` halts in `t₂` steps on `(state, ct)` pairs
of length at most `2 * t₁ + ctLen n t₁ + 2`. -/
@[expose] def AdversaryWithinTimeUpTo {Msg : Type} (encMsg : Msg ↪ List Bool)
    (pkLen : ℕ → ℕ) (ctLen : ℕ → ℕ → ℕ) (n : ℕ) (t : ℕ × ℕ)
    (adversary : AdversaryOf Msg) : Prop :=
  Game.WithinTimeUpTo (encChoiceOut encMsg) pkLen n t.1 adversary.choose ∧
    Game.WithinTimeUpTo encBool (fun k => 2 * t.1 + ctLen k t.1 + 2) n t.2 (guessPair adversary)

private theorem length_encUnary (n : ℕ) : (encUnary n).length = n :=
  List.length_replicate

private theorem length_encProd_bits (a b : List Bool) :
    (encProd encBits encBits (a, b)).length = 2 * a.length + 1 + b.length := by
  change (delimit (encBits a) ++ encBits b).length = 2 * a.length + 1 + b.length
  rw [List.length_append, Encoding.length_delimit]
  rfl

/-- Extract polynomial halting schedules `t₁ n` and `t₂ n` witnessing
`AdversaryWithinTimeUpTo` across all `n` from `AdversaryOf.IsPPT`. -/
theorem AdversaryOf.IsPPT.exists_adversaryWithinTimeUpTo {Msg : Type} {encMsg : Msg ↪ List Bool}
    {adversary : AdversaryOf Msg} (hAdv : adversary.IsPPT encMsg)
    {pkLen : ℕ → ℕ} {ctLen : ℕ → ℕ → ℕ}
    (hpk : PolynomiallyBounded pkLen)
    (hct : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded (fun n => ctLen n (f n))) :
    ∃ t₁ t₂ : ℕ → ℕ, PolynomiallyBounded t₁ ∧ PolynomiallyBounded t₂ ∧
      ∀ n, AdversaryWithinTimeUpTo encMsg pkLen ctLen n (t₁ n, t₂ n) adversary := by
  have hGuessPPT : Probability.IsPPT encBool (guessPair adversary) := by
    have h2 := hAdv.guess.preprocess (input := encProd encUnary encBits)
      (prepare := fun p : ℕ × List Bool => (p.1, undelimit p.2, dropDelimited p.2))
      (by fun_prop)
    exact IsPPTOn.isPPT h2
  obtain ⟨T₁, hT₁pb, hT₁⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hAdv.choose
  obtain ⟨c₁, d₁, hle₁⟩ := hT₁pb.exists_le
  obtain ⟨T₂, hT₂pb, hT₂⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hGuessPPT
  obtain ⟨c₂, d₂, hle₂⟩ := hT₂pb.exists_le
  let t₁ : ℕ → ℕ := fun n => c₁ * (n + pkLen n + 1) ^ d₁
  let t₂ : ℕ → ℕ := fun n => c₂ * (n + (2 * t₁ n + ctLen n (t₁ n) + 2) + 1) ^ d₂
  have ht₁ : PolynomiallyBounded t₁ := by dsimp only [t₁]; growth_poly
  have ht₁ct : PolynomiallyBounded (fun n => ctLen n (t₁ n)) := hct ht₁
  have hArg₂ : PolynomiallyBounded (fun n => 2 * t₁ n + ctLen n (t₁ n) + 2) :=
    (((PolynomiallyBounded.const 2).mul ht₁).add ht₁ct).add (PolynomiallyBounded.const 2)
  have ht₂ : PolynomiallyBounded t₂ :=
    (PolynomiallyBounded.const c₂).mul
      (((PolynomiallyBounded.id.add hArg₂).add (PolynomiallyBounded.const 1)).pow d₂)
  refine ⟨t₁, t₂, ht₁, ht₂, fun n => ⟨⟨T₁, fun m hm => ?_, hT₁⟩, ⟨T₂, fun m hm => ?_, hT₂⟩⟩⟩
  · exact (hle₁ (n, m)).trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) d₁))
  · dsimp only at hm
    exact (hle₂ (n, m)).trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) d₂))

/-! ### Section 2: Private multi-tape TM normal-form stage plumbing and glue bounds -/

private abbrev kemUnwrapPk : ℕ × List Bool → ℕ × List Bool := fun p => (p.1, undelimit p.2)

private abbrev kemSelectKeyMsg {Msg : Type} :
    ((ℕ × List Bool) × ChoiceOut Msg) × Bool → ℕ × List Bool × Msg :=
  fun (((n, challenge), ((m₀, m₁), _)), bit) =>
    (n, undelimit (dropDelimited challenge), if bit then m₁ else m₀)

private abbrev kemPrepareGuess {Msg : Type} :
    (((ℕ × List Bool) × ChoiceOut Msg) × Bool) × List Bool → ℕ × List Bool :=
  fun ((((n, challenge), (_, st)), _), ctDem) =>
    (n, encProd encBits encBits (st, encProd encBits encBits
      (dropDelimited (dropDelimited challenge), ctDem)))

private abbrev demPrepAdv : (ℕ × List Bool) × (List Bool × List Bool) → ℕ × List Bool :=
  fun ((n, _), (pk, _)) => (n, pk)

private abbrev demPrepEncaps {Msg : Type} :
    ((ℕ × List Bool) × (List Bool × List Bool)) × ChoiceOut Msg → ℕ × List Bool :=
  fun (((n, _), (pk, _)), _) => (n, pk)

private abbrev demPackChoice {Msg : Type} :
    (((ℕ × List Bool) × (List Bool × List Bool)) × ChoiceOut Msg) × (List Bool × List Bool) →
      ChoiceOut Msg :=
  fun ((_, (msgs, st)), (_, ctKem)) => (msgs, encProd encBits encBits (ctKem, st))

private abbrev demGuessPrep : ℕ × List Bool → ℕ × List Bool :=
  fun p => (p.1, encProd encBits encBits
    (dropDelimited (undelimit p.2),
      encProd encBits encBits (undelimit (undelimit p.2), dropDelimited p.2)))

private theorem kemSelectKeyMsg_eq {Msg : Type}
    (p : ((ℕ × List Bool) × ChoiceOut Msg) × Bool) :
    kemSelectKeyMsg p =
      (p.1.1.1, undelimit (dropDelimited p.1.1.2), if p.2 then p.1.2.1.2 else p.1.2.1.1) := by
  rcases p with ⟨⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩, _⟩; rfl

private theorem kemPrepareGuess_eq {Msg : Type}
    (p : (((ℕ × List Bool) × ChoiceOut Msg) × Bool) × List Bool) :
    kemPrepareGuess p = (p.1.1.1.1, encProd encBits encBits
      (p.1.1.2.2, encProd encBits encBits (dropDelimited (dropDelimited p.1.1.1.2), p.2))) := by
  rcases p with ⟨⟨⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩, _⟩, _⟩; rfl

private theorem demPrepAdv_eq (p : (ℕ × List Bool) × (List Bool × List Bool)) :
    demPrepAdv p = (p.1.1, p.2.1) := by
  rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

private theorem demPrepEncaps_eq {Msg : Type}
    (p : ((ℕ × List Bool) × (List Bool × List Bool)) × ChoiceOut Msg) :
    demPrepEncaps p = (p.1.1.1, p.1.2.1) := by
  rcases p with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩; rfl

private theorem demPackChoice_eq {Msg : Type}
    (p : (((ℕ × List Bool) × (List Bool × List Bool)) × ChoiceOut Msg) ×
      (List Bool × List Bool)) :
    demPackChoice p = (p.1.2.1, encProd encBits encBits (p.2.2, p.1.2.2)) := by
  rcases p with ⟨⟨_, ⟨_, _⟩⟩, ⟨_, _⟩⟩; rfl

private theorem computableInPolyTime_kemSelectKeyMsg {Msg : Type} {encMsg : Msg ↪ List Bool} :
    ComputableInPolyTime (kemSelectKeyMsg (Msg := Msg))
      (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool)
      (encKeyedInput encMsg) := by
  rw [show (kemSelectKeyMsg (Msg := Msg)) = fun p =>
      (p.1.1.1, undelimit (dropDelimited p.1.1.2), if p.2 then p.1.2.1.2 else p.1.2.1.1)
    from funext kemSelectKeyMsg_eq]
  have hc : ComputableInPolyTime (fun p : ((ℕ × List Bool) × ChoiceOut Msg) × Bool => p.2)
      (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool) encBool := by
    fun_prop
  have hpair : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ChoiceOut Msg) × Bool => p.1.2.1)
      (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool)
      (encProd encMsg encMsg) := by
    fun_prop
  have h1 : ComputableInPolyTime (fun p : ((ℕ × List Bool) × ChoiceOut Msg) × Bool => p.1.1.1)
      (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool) encUnary := by
    fun_prop
  have h2 : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ChoiceOut Msg) × Bool => undelimit (dropDelimited p.1.1.2))
      (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool) encBits := by
    fun_prop
  exact h1.prod (h2.prod (ComputableInPolyTime.ite hc hpair.snd' hpair.fst'))

private theorem computableInPolyTime_kemPrepareGuess {Msg : Type} {encMsg : Msg ↪ List Bool} :
    ComputableInPolyTime (kemPrepareGuess (Msg := Msg))
      (encProd (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool)
        encBits)
      (encProd encUnary encBits) := by
  rw [show (kemPrepareGuess (Msg := Msg)) = fun p => (p.1.1.1.1, encProd encBits encBits
      (p.1.1.2.2, encProd encBits encBits (dropDelimited (dropDelimited p.1.1.1.2), p.2)))
    from funext kemPrepareGuess_eq]
  fun_prop

private theorem computableInPolyTime_demPackChoice {Msg : Type} {encMsg : Msg ↪ List Bool} :
    ComputableInPolyTime (demPackChoice (Msg := Msg))
      (encProd (encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
        (encChoiceOut encMsg)) (encProd encBits encBits))
      (encChoiceOut encMsg) := by
  rw [show (demPackChoice (Msg := Msg)) = fun p =>
      (p.1.2.1, encProd encBits encBits (p.2.2, p.1.2.2)) from funext demPackChoice_eq]
  fun_prop

private theorem computableInPolyTime_demGuessPrep :
    ComputableInPolyTime demGuessPrep
      (encProd encUnary encBits) (encProd encUnary encBits) := by
  unfold demGuessPrep; fun_prop

private theorem computesTidily_mono_pow {k : ℕ} {State : Type}
    {tm : Turing.MultiTapeTM k Bool State}
    {x y : List Bool} {c₁ d₁ c₂ d₂ : ℕ} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂)
    (h : tm.ComputesTidilyInTimeAndSpace x y (c₁ * (x.length + 1) ^ d₁)
      (c₁ * (x.length + 1) ^ d₁)) :
    tm.ComputesTidilyInTimeAndSpace x y (c₂ * (x.length + 1) ^ d₂)
      (c₂ * (x.length + 1) ^ d₂) :=
  TransformsTapes.mono h (Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos _) hd))
    (Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos _) hd))

private theorem computableInTimeAndSpace_mono_foldl {α β : Type} {f : α → β}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (c₁ d₁ : ℕ) {k : ℕ} (cs ds : List ℕ)
    {State : Type} (hfin : Finite State) (tm : Turing.MultiTapeTM k Bool State)
    (htm : ∀ a : α, tm.ComputesTidilyInTimeAndSpace (encA a) (encB (f a))
      (c₁ * ((encA a).length + 1) ^ d₁) (c₁ * ((encA a).length + 1) ^ d₁))
    (hc : c₁ ∈ cs) (hd : d₁ ∈ ds) :
    Turing.MultiTapeTM.ComputableInTimeAndSpace f encA encB
      (fun a => cs.foldl max 0 * ((encA a).length + 1) ^ (ds.foldl max 0))
      (fun a => cs.foldl max 0 * ((encA a).length + 1) ^ (ds.foldl max 0)) :=
  ⟨k, State, hfin, tm, fun a => (computesTidily_mono_pow
    (List.mem_le_foldl_max hc) (List.mem_le_foldl_max hd) (htm a)).computesInTimeAndSpace⟩

private abbrev encKemStageInput {Msg : Type} (encMsg : Msg ↪ List Bool) :
    (ℕ × List Bool) × ChoiceOut Msg ↪ List Bool :=
  encProd (encProd encUnary encBits) (encChoiceOut encMsg)

private abbrev encKemStageBitInput {Msg : Type} (encMsg : Msg ↪ List Bool) :
    ((ℕ × List Bool) × ChoiceOut Msg) × Bool ↪ List Bool :=
  encProd (encKemStageInput encMsg) encBool

private abbrev encDemStageInput : (ℕ × List Bool) × (List Bool × List Bool) ↪ List Bool :=
  encProd (encProd encUnary encBits) (encProd encBits encBits)

private structure HybridGlueBounds {Msg : Type} (encMsg : Msg ↪ List Bool) where
  c : ℕ
  d : ℕ
  kemUnwrapPk_spec : ComputableInTimeAndSpace kemUnwrapPk
    (encProd encUnary encBits) (encProd encUnary encBits)
    (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d)
    (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d)
  kemSelectKeyMsg_spec : ComputableInTimeAndSpace (kemSelectKeyMsg (Msg := Msg))
    (encKemStageBitInput encMsg) (encKeyedInput encMsg)
    (fun p => c * ((encKemStageBitInput encMsg p).length + 1) ^ d)
    (fun p => c * ((encKemStageBitInput encMsg p).length + 1) ^ d)
  kemPrepareGuess_spec : ComputableInTimeAndSpace (kemPrepareGuess (Msg := Msg))
    (encProd (encKemStageBitInput encMsg) encBits) (encProd encUnary encBits)
    (fun p => c * ((encProd (encKemStageBitInput encMsg) encBits p).length + 1) ^ d)
    (fun p => c * ((encProd (encKemStageBitInput encMsg) encBits p).length + 1) ^ d)
  kemXorBit_spec : ComputableInTimeAndSpace
    (fun p : ((((ℕ × List Bool) × ChoiceOut Msg) × Bool) × List Bool) × Bool => p.2 ^^ p.1.1.2)
    (encProd (encProd (encKemStageBitInput encMsg) encBits) encBool) encBool
    (fun p => c * ((encProd (encProd (encKemStageBitInput encMsg) encBits) encBool p).length +
      1) ^ d)
    (fun p => c * ((encProd (encProd (encKemStageBitInput encMsg) encBits) encBool p).length +
      1) ^ d)
  demPrepFst_spec : ComputableInTimeAndSpace (Prod.fst : ℕ × List Bool → ℕ)
    (encProd encUnary encBits) encUnary
    (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d)
    (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d)
  demPrepAdv_spec : ComputableInTimeAndSpace demPrepAdv
    encDemStageInput (encProd encUnary encBits)
    (fun p => c * ((encDemStageInput p).length + 1) ^ d)
    (fun p => c * ((encDemStageInput p).length + 1) ^ d)
  demPrepEncaps_spec : ComputableInTimeAndSpace (demPrepEncaps (Msg := Msg))
    (encProd encDemStageInput (encChoiceOut encMsg)) (encProd encUnary encBits)
    (fun p => c * ((encProd encDemStageInput (encChoiceOut encMsg) p).length + 1) ^ d)
    (fun p => c * ((encProd encDemStageInput (encChoiceOut encMsg) p).length + 1) ^ d)
  demPackChoicePure_spec : ComputesInTimeOn
    (encProd (encProd encDemStageInput (encChoiceOut encMsg)) (encProd encBits encBits))
    (encChoiceOut encMsg)
    (fun p => c * ((encProd (encProd encDemStageInput (encChoiceOut encMsg))
      (encProd encBits encBits) p).length + 1) ^ d)
    (fun p => pure (demPackChoice p))
  demGuessPrep_spec : ComputableInTimeAndSpace demGuessPrep
    (encProd encUnary encBits) (encProd encUnary encBits)
    (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d)
    (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d)
  kemSelectKeyMsgFixed_spec : ∀ bit : Bool, ComputableInTimeAndSpace
    (fun p : (ℕ × List Bool) × ChoiceOut Msg => kemSelectKeyMsg (p, bit))
    (encKemStageInput encMsg) (encKeyedInput encMsg)
    (fun p => c * ((encKemStageInput encMsg p).length + 1) ^ d)
    (fun p => c * ((encKemStageInput encMsg p).length + 1) ^ d)
  kemPrepareGuessFixed_spec : ComputableInTimeAndSpace
    (fun p : ((ℕ × List Bool) × ChoiceOut Msg) × List Bool =>
      kemPrepareGuess ((p.1, true), p.2))
    (encProd (encKemStageInput encMsg) encBits) (encProd encUnary encBits)
    (fun p => c * ((encProd (encKemStageInput encMsg) encBits p).length + 1) ^ d)
    (fun p => c * ((encProd (encKemStageInput encMsg) encBits p).length + 1) ^ d)

private theorem computableInTimeAndSpace_mono_poly {α β : Type} {f : α → β}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {c₁ d₁ c₂ d₂ : ℕ}
    (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂)
    (h : ComputableInTimeAndSpace f encA encB
      (fun a => c₁ * ((encA a).length + 1) ^ d₁)
      (fun a => c₁ * ((encA a).length + 1) ^ d₁)) :
    ComputableInTimeAndSpace f encA encB
      (fun a => c₂ * ((encA a).length + 1) ^ d₂)
      (fun a => c₂ * ((encA a).length + 1) ^ d₂) := by
  obtain ⟨k, S, hfin, tm, htm⟩ := h
  refine ⟨k, S, hfin, tm, fun a => ?_⟩
  have hpow : c₁ * ((encA a).length + 1) ^ d₁ ≤ c₂ * ((encA a).length + 1) ^ d₂ :=
    Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
  obtain ⟨htout, hrun, hspace⟩ := htm a
  exact ⟨htout, hrun.mono hpow, hspace.mono hpow⟩

private theorem computableInPolyTime_kemSelectKeyMsgFixed {Msg : Type} {encMsg : Msg ↪ List Bool}
    (bit : Bool) :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × ChoiceOut Msg => kemSelectKeyMsg (p, bit))
      (encKemStageInput encMsg) (encKeyedInput encMsg) := by
  have hc : ComputableInPolyTime (fun p : (ℕ × List Bool) × ChoiceOut Msg => (p, bit))
      (encKemStageInput encMsg) (encKemStageBitInput encMsg) := by
    cases bit <;> fun_prop
  exact (computableInPolyTime_kemSelectKeyMsg (encMsg := encMsg)).comp hc

private theorem exists_kem_glue_bounds {Msg : Type} (encMsg : Msg ↪ List Bool) :
    ∃ c d,
      ComputableInTimeAndSpace kemUnwrapPk
        (encProd encUnary encBits) (encProd encUnary encBits)
        (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d)
        (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d) ∧
      ComputableInTimeAndSpace (kemSelectKeyMsg (Msg := Msg))
        (encKemStageBitInput encMsg) (encKeyedInput encMsg)
        (fun p => c * ((encKemStageBitInput encMsg p).length + 1) ^ d)
        (fun p => c * ((encKemStageBitInput encMsg p).length + 1) ^ d) ∧
      ComputableInTimeAndSpace (kemPrepareGuess (Msg := Msg))
        (encProd (encKemStageBitInput encMsg) encBits) (encProd encUnary encBits)
        (fun p => c * ((encProd (encKemStageBitInput encMsg) encBits p).length + 1) ^ d)
        (fun p => c * ((encProd (encKemStageBitInput encMsg) encBits p).length + 1) ^ d) ∧
      ComputableInTimeAndSpace
        (fun p : ((((ℕ × List Bool) × ChoiceOut Msg) × Bool) × List Bool) × Bool => p.2 ^^ p.1.1.2)
        (encProd (encProd (encKemStageBitInput encMsg) encBits) encBool) encBool
        (fun p => c * ((encProd (encProd (encKemStageBitInput encMsg) encBits) encBool p).length +
          1) ^ d)
        (fun p => c * ((encProd (encProd (encKemStageBitInput encMsg) encBits) encBool p).length +
          1) ^ d) := by
  obtain ⟨c1, d1, k1, S1, h1, tm1, htm1⟩ :=
    Internal.NormalForm.polyTime (by unfold kemUnwrapPk; fun_prop :
      ComputableInPolyTime kemUnwrapPk (encProd encUnary encBits) (encProd encUnary encBits))
  obtain ⟨c2, d2, k2, S2, h2, tm2, htm2⟩ :=
    Internal.NormalForm.polyTime (computableInPolyTime_kemSelectKeyMsg (encMsg := encMsg))
  obtain ⟨c3, d3, k3, S3, h3, tm3, htm3⟩ :=
    Internal.NormalForm.polyTime (computableInPolyTime_kemPrepareGuess (encMsg := encMsg))
  obtain ⟨c4, d4, k4, S4, h4, tm4, htm4⟩ := Internal.NormalForm.polyTime
    (by fun_prop : ComputableInPolyTime
      (fun p : ((((ℕ × List Bool) × ChoiceOut Msg) × Bool) × List Bool) × Bool => p.2 ^^ p.1.1.2)
      (encProd (encProd (encKemStageBitInput encMsg) encBits) encBool) encBool)
  let cs := [c1, c2, c3, c4]; let ds := [d1, d2, d3, d4]
  exact ⟨cs.foldl max 0, ds.foldl max 0,
    computableInTimeAndSpace_mono_foldl c1 d1 cs ds h1 tm1 htm1 (by simp [cs]) (by simp [ds]),
    computableInTimeAndSpace_mono_foldl c2 d2 cs ds h2 tm2 htm2 (by simp [cs]) (by simp [ds]),
    computableInTimeAndSpace_mono_foldl c3 d3 cs ds h3 tm3 htm3 (by simp [cs]) (by simp [ds]),
    computableInTimeAndSpace_mono_foldl c4 d4 cs ds h4 tm4 htm4 (by simp [cs]) (by simp [ds])⟩

private theorem exists_dem_glue_bounds {Msg : Type} (encMsg : Msg ↪ List Bool) :
    ∃ c d,
      ComputableInTimeAndSpace (Prod.fst : ℕ × List Bool → ℕ)
        (encProd encUnary encBits) encUnary
        (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d)
        (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d) ∧
      ComputableInTimeAndSpace demPrepAdv encDemStageInput (encProd encUnary encBits)
        (fun p => c * ((encDemStageInput p).length + 1) ^ d)
        (fun p => c * ((encDemStageInput p).length + 1) ^ d) ∧
      ComputableInTimeAndSpace (demPrepEncaps (Msg := Msg))
        (encProd encDemStageInput (encChoiceOut encMsg)) (encProd encUnary encBits)
        (fun p => c * ((encProd encDemStageInput (encChoiceOut encMsg) p).length + 1) ^ d)
        (fun p => c * ((encProd encDemStageInput (encChoiceOut encMsg) p).length + 1) ^ d) ∧
      ComputableInTimeAndSpace (demPackChoice (Msg := Msg))
        (encProd (encProd encDemStageInput (encChoiceOut encMsg)) (encProd encBits encBits))
        (encChoiceOut encMsg)
        (fun p => c * ((encProd (encProd encDemStageInput (encChoiceOut encMsg))
          (encProd encBits encBits) p).length + 1) ^ d)
        (fun p => c * ((encProd (encProd encDemStageInput (encChoiceOut encMsg))
          (encProd encBits encBits) p).length + 1) ^ d) ∧
      ComputableInTimeAndSpace demGuessPrep (encProd encUnary encBits) (encProd encUnary encBits)
        (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d)
        (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d) := by
  obtain ⟨c5, d5, k5, S5, h5, tm5, htm5⟩ := Internal.NormalForm.polyTime
    (ComputableInPolyTime.fst encUnary encBits)
  obtain ⟨c6, d6, k6, S6, h6, tm6, htm6⟩ := Internal.NormalForm.polyTime
    (by rw [show demPrepAdv = fun p => (p.1.1, p.2.1) from funext demPrepAdv_eq]; fun_prop :
      ComputableInPolyTime demPrepAdv encDemStageInput (encProd encUnary encBits))
  obtain ⟨c7, d7, k7, S7, h7, tm7, htm7⟩ := Internal.NormalForm.polyTime
    (by rw [show (demPrepEncaps (Msg := Msg)) = fun p => (p.1.1.1, p.1.2.1) from
          funext demPrepEncaps_eq]
        fun_prop :
      ComputableInPolyTime (demPrepEncaps (Msg := Msg))
        (encProd encDemStageInput (encChoiceOut encMsg)) (encProd encUnary encBits))
  obtain ⟨c8, d8, k8, S8, h8, tm8, htm8⟩ := Internal.NormalForm.polyTime
    (computableInPolyTime_demPackChoice (encMsg := encMsg))
  obtain ⟨c9, d9, k9, S9, h9, tm9, htm9⟩ :=
    Internal.NormalForm.polyTime computableInPolyTime_demGuessPrep
  let cs := [c5, c6, c7, c8, c9]; let ds := [d5, d6, d7, d8, d9]
  exact ⟨cs.foldl max 0, ds.foldl max 0,
    computableInTimeAndSpace_mono_foldl c5 d5 cs ds h5 tm5 htm5 (by simp [cs]) (by simp [ds]),
    computableInTimeAndSpace_mono_foldl c6 d6 cs ds h6 tm6 htm6 (by simp [cs]) (by simp [ds]),
    computableInTimeAndSpace_mono_foldl c7 d7 cs ds h7 tm7 htm7 (by simp [cs]) (by simp [ds]),
    computableInTimeAndSpace_mono_foldl c8 d8 cs ds h8 tm8 htm8 (by simp [cs]) (by simp [ds]),
    computableInTimeAndSpace_mono_foldl c9 d9 cs ds h9 tm9 htm9 (by simp [cs]) (by simp [ds])⟩

private theorem exists_extra_kem_glue {Msg : Type} (encMsg : Msg ↪ List Bool) :
    ∃ c d,
      ComputableInTimeAndSpace
        (fun p : (ℕ × List Bool) × ChoiceOut Msg => kemSelectKeyMsg (p, false))
        (encKemStageInput encMsg) (encKeyedInput encMsg)
        (fun p => c * ((encKemStageInput encMsg p).length + 1) ^ d)
        (fun p => c * ((encKemStageInput encMsg p).length + 1) ^ d) ∧
      ComputableInTimeAndSpace
        (fun p : (ℕ × List Bool) × ChoiceOut Msg => kemSelectKeyMsg (p, true))
        (encKemStageInput encMsg) (encKeyedInput encMsg)
        (fun p => c * ((encKemStageInput encMsg p).length + 1) ^ d)
        (fun p => c * ((encKemStageInput encMsg p).length + 1) ^ d) ∧
      ComputableInTimeAndSpace
        (fun p : ((ℕ × List Bool) × ChoiceOut Msg) × List Bool =>
          kemPrepareGuess ((p.1, true), p.2))
        (encProd (encKemStageInput encMsg) encBits) (encProd encUnary encBits)
        (fun p => c * ((encProd (encKemStageInput encMsg) encBits p).length + 1) ^ d)
        (fun p => c * ((encProd (encKemStageInput encMsg) encBits p).length + 1) ^ d) := by
  obtain ⟨ca, da, k11, S11, h11, tm11, htm11⟩ := Internal.NormalForm.polyTime
    (computableInPolyTime_kemSelectKeyMsgFixed (encMsg := encMsg) false)
  obtain ⟨cb, db, k12, S12, h12, tm12, htm12⟩ := Internal.NormalForm.polyTime
    (computableInPolyTime_kemSelectKeyMsgFixed (encMsg := encMsg) true)
  obtain ⟨cc, dc, k13, S13, h13, tm13, htm13⟩ := Internal.NormalForm.polyTime
    (by unfold kemPrepareGuess; fun_prop :
      ComputableInPolyTime (fun p : ((ℕ × List Bool) × ChoiceOut Msg) × List Bool =>
        kemPrepareGuess ((p.1, true), p.2))
        (encProd (encKemStageInput encMsg) encBits) (encProd encUnary encBits))
  let cs := [ca, cb, cc]; let ds := [da, db, dc]
  exact ⟨cs.foldl max 0, ds.foldl max 0,
    computableInTimeAndSpace_mono_foldl ca da cs ds h11 tm11 htm11 (by simp [cs]) (by simp [ds]),
    computableInTimeAndSpace_mono_foldl cb db cs ds h12 tm12 htm12 (by simp [cs]) (by simp [ds]),
    computableInTimeAndSpace_mono_foldl cc dc cs ds h13 tm13 htm13 (by simp [cs]) (by simp [ds])⟩

private theorem nonempty_hybridGlueBounds {Msg : Type} (encMsg : Msg ↪ List Bool) :
    Nonempty (HybridGlueBounds encMsg) := by
  obtain ⟨ck, dk, h1, h2, h3, h4⟩ := exists_kem_glue_bounds encMsg
  obtain ⟨cd, dd, h5, h6, h7, h8, h9⟩ := exists_dem_glue_bounds encMsg
  obtain ⟨cf, df, h11, h12, h13⟩ := exists_extra_kem_glue encMsg
  let C := max (max ck cd) cf
  let D := max (max dk dd) df
  have hck : ck ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hcd : cd ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcf : cf ≤ C := le_max_right _ _
  have hdk : dk ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hdd : dd ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hdf : df ≤ D := le_max_right _ _
  exact ⟨{
    c := C, d := D
    kemUnwrapPk_spec := computableInTimeAndSpace_mono_poly hck hdk h1
    kemSelectKeyMsg_spec := computableInTimeAndSpace_mono_poly hck hdk h2
    kemPrepareGuess_spec := computableInTimeAndSpace_mono_poly hck hdk h3
    kemXorBit_spec := computableInTimeAndSpace_mono_poly hck hdk h4
    demPrepFst_spec := computableInTimeAndSpace_mono_poly hcd hdd h5
    demPrepAdv_spec := computableInTimeAndSpace_mono_poly hcd hdd h6
    demPrepEncaps_spec := computableInTimeAndSpace_mono_poly hcd hdd h7
    demPackChoicePure_spec := (computableInTimeAndSpace_mono_poly hcd hdd h8).computesInTimeOn
    demGuessPrep_spec := computableInTimeAndSpace_mono_poly hcd hdd h9
    kemSelectKeyMsgFixed_spec := fun
      | false => computableInTimeAndSpace_mono_poly hcf hdf h11
      | true => computableInTimeAndSpace_mono_poly hcf hdf h12
    kemPrepareGuessFixed_spec := computableInTimeAndSpace_mono_poly hcf hdf h13
  }⟩

private noncomputable def glueOf {Msg : Type} (encMsg : Msg ↪ List Bool) :
    HybridGlueBounds encMsg :=
  Classical.choice (nonempty_hybridGlueBounds encMsg)

/-! ### Section 3: Scheme concrete specification, support bounds, and reduction runtimes -/

/-- Concrete `(t, ε)` resource specification for a KEM–DEM hybrid encryption scheme
`(keyGen, encaps, encryptSym)` relative to message encoding `encMsg`. It packages uniform
halting `ComputesInTimeOn` witnesses for `keyGen`, `encaps`, and `encryptSym`. -/
structure HybridWithin {Msg : Type} (encMsg : Msg ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)) where
  /-- Concrete running-time bound for `keyGen n`. -/
  tKg : ℕ → ℕ
  keyGen_time : ComputesInTimeOn encUnary (encProd encBits encBits) tKg keyGen
  /-- Concrete running-time bound `tEncaps n pk.length` for `encaps n pk`. -/
  tEncaps : ℕ → ℕ → ℕ
  encaps_time : ComputesInTimeOn (encProd encUnary encBits) (encProd encBits encBits)
    (fun p => tEncaps p.1 p.2.length) (fun p => encaps p.1 p.2)
  /-- Concrete running-time bound `tEnc n k.length (encMsg m).length` for `encryptSym n k m`. -/
  tEnc : ℕ → ℕ → ℕ → ℕ
  encryptSym_time : ComputesInTimeOn (encKeyedInput encMsg) encBits
    (fun (n, (k, m)) => tEnc n k.length (encMsg m).length)
    (fun (n, (k, m)) => encryptSym n k m)

private theorem length_encChoiceOut_components {Msg : Type} {encMsg : Msg ↪ List Bool}
    (c : ChoiceOut Msg) :
    (encMsg c.1.1).length ≤ (encChoiceOut encMsg c).length ∧
      (encMsg c.1.2).length ≤ (encChoiceOut encMsg c).length ∧
      c.2.length ≤ (encChoiceOut encMsg c).length := by
  rcases c with ⟨⟨m₀, m₁⟩, s⟩
  have h0 : (encChoiceOut encMsg ((m₀, m₁), s)).length =
      2 * (2 * (encMsg m₀).length + 1 + (encMsg m₁).length) + 1 + s.length := by
    change (delimit (delimit (encMsg m₀) ++ encMsg m₁) ++ s).length = _
    rw [List.length_append, Encoding.length_delimit, List.length_append, Encoding.length_delimit]
  dsimp only
  omega

private theorem length_demGuessPrep_snd_le (n : ℕ) (p : List Bool) :
    (demGuessPrep (n, p)).2.length ≤ p.length + 2 := by
  have h1 := length_undelimit_add_dropDelimited_le p
  have h2 := length_undelimit_add_dropDelimited_le (undelimit p)
  dsimp only [demGuessPrep]
  rw [length_encProd_bits, length_encProd_bits]
  omega

private def kemHiddenBitTimeFormula (c d n mx tChoose tEnc tGuess : ℕ) : ℕ :=
  let l₀ := 2 * n + 1 + mx
  let l₁ := 2 * l₀ + 1 + tChoose
  let l₂ := 2 * l₁ + 2
  let l₃ := 2 * l₂ + 1 + tEnc
  let l₄ := 2 * l₃ + 2
  let τ₁ := 2 * (c * (l₀ + 1) ^ d) + tChoose + 4
  let τ₂ := 1
  let τ₃ := 2 * (c * (l₂ + 1) ^ d) + tEnc + 4
  let τ₄ := 2 * (4 * l₃ + 8 + (2 * (c * (l₃ + 1) ^ d) + tGuess + 4)) + c * (l₄ + 1) ^ d + 4
  let τ₃₄ := 2 * (4 * l₂ + 8 + τ₃) + τ₄ + 4
  let τ₂₃₄ := 2 * (4 * l₁ + 8 + τ₂) + τ₃₄ + 4
  2 * (4 * l₀ + 8 + τ₁) + τ₂₃₄ + 4

private theorem kemHiddenBitTimeFormula_mono {c d n : ℕ}
    {mx₁ mx₂ tc₁ tc₂ te₁ te₂ tg₁ tg₂ : ℕ}
    (hmx : mx₁ ≤ mx₂) (htc : tc₁ ≤ tc₂) (hte : te₁ ≤ te₂) (htg : tg₁ ≤ tg₂) :
    kemHiddenBitTimeFormula c d n mx₁ tc₁ te₁ tg₁ ≤
      kemHiddenBitTimeFormula c d n mx₂ tc₂ te₂ tg₂ := by
  dsimp only [kemHiddenBitTimeFormula]
  gcongr

private def kemDistTimeFormula (c d n mx tChoose tEnc tGuess : ℕ) : ℕ :=
  let l₀ := 2 * n + 1 + mx
  let l₁ := 2 * l₀ + 1 + tChoose
  let l₂ := 2 * l₁ + 1 + tEnc
  let τ₁ := 2 * (c * (l₀ + 1) ^ d) + tChoose + 4
  let τ₂ := 2 * (c * (l₁ + 1) ^ d) + tEnc + 4
  let τ₃ := 2 * (c * (l₂ + 1) ^ d) + tGuess + 4
  let τ₂₃ := 2 * (4 * l₁ + 8 + τ₂) + τ₃ + 4
  2 * (4 * l₀ + 8 + τ₁) + τ₂₃ + 4

private theorem kemDistTimeFormula_mono {c d n mx₁ mx₂ tc₁ tc₂ te₁ te₂ tg₁ tg₂ : ℕ}
    (hmx : mx₁ ≤ mx₂) (htc : tc₁ ≤ tc₂) (hte : te₁ ≤ te₂) (htg : tg₁ ≤ tg₂) :
    kemDistTimeFormula c d n mx₁ tc₁ te₁ tg₁ ≤ kemDistTimeFormula c d n mx₂ tc₂ te₂ tg₂ := by
  dsimp only [kemDistTimeFormula]
  gcongr

private def demChooseTimeFormula (c d n mx tKg tChoose tEncaps : ℕ) : ℕ :=
  let l₀ := 2 * n + 1 + mx
  let l₁ := 2 * l₀ + 1 + tKg
  let l₂ := 2 * l₁ + 1 + tChoose
  let l₃ := 2 * l₂ + 1 + tEncaps
  let τ₁ := 2 * (c * (l₀ + 1) ^ d) + tKg + 4
  let τ₂ := 2 * (c * (l₁ + 1) ^ d) + tChoose + 4
  let τ₃ := 2 * (c * (l₂ + 1) ^ d) + tEncaps + 4
  let τ₃₄ := 2 * (4 * l₂ + 8 + τ₃) + c * (l₃ + 1) ^ d + 4
  let τ₂₃₄ := 2 * (4 * l₁ + 8 + τ₂) + τ₃₄ + 4
  2 * (4 * l₀ + 8 + τ₁) + τ₂₃₄ + 4

private theorem demChooseTimeFormula_mono {c d n mx₁ mx₂ kg₁ kg₂ tc₁ tc₂ te₁ te₂ : ℕ}
    (hmx : mx₁ ≤ mx₂) (hkg : kg₁ ≤ kg₂) (htc : tc₁ ≤ tc₂) (hte : te₁ ≤ te₂) :
    demChooseTimeFormula c d n mx₁ kg₁ tc₁ te₁ ≤
      demChooseTimeFormula c d n mx₂ kg₂ tc₂ te₂ := by
  dsimp only [demChooseTimeFormula]
  gcongr

private def demGuessTimeFormula (c d n t₁Dem demCt t₂ : ℕ) : ℕ :=
  2 * (c * (2 * n + 1 + (2 * t₁Dem + demCt + 2) + 1) ^ d) + t₂ + 4

private theorem length_encProd_bits_le {α : Type} (encA : α ↪ List Bool)
    (x : α) {c : List Bool} {t : ℕ} (hc : c.length ≤ t) :
    (encProd encA encBits (x, c)).length ≤ 2 * (encA x).length + 1 + t := by
  change (delimit (encA x) ++ c).length ≤ _
  rw [List.length_append, Encoding.length_delimit]; omega

private theorem kemPrepareGuess_snd_length_le {Msg : Type} (encMsg : Msg ↪ List Bool)
    (p : ((ℕ × List Bool) × ChoiceOut Msg) × Bool) {c₂ : List Bool} {te : ℕ}
    (hc₂le : c₂.length ≤ te) :
    (kemPrepareGuess (p, c₂)).2.length ≤
      2 * (encChoiceOut encMsg p.1.2).length + (2 * p.1.1.2.length + te) + 2 := by
  have hc₁le : (dropDelimited (dropDelimited p.1.1.2)).length ≤ p.1.1.2.length := by
    have h1 := length_undelimit_add_dropDelimited_le p.1.1.2
    have h2 := length_undelimit_add_dropDelimited_le (dropDelimited p.1.1.2); omega
  have hsle : p.1.2.2.length ≤ (encChoiceOut encMsg p.1.2).length :=
    (length_encChoiceOut_components (encMsg := encMsg) p.1.2).2.2
  rw [kemPrepareGuess_eq, length_encProd_bits, length_encProd_bits]
  dsimp only
  omega

private theorem kemEncInput_bounds_le {Msg : Type} (encMsg : Msg ↪ List Bool)
    (ctK : List Bool) (choice : ChoiceOut Msg) (b : Bool) :
    (undelimit (dropDelimited ctK)).length ≤ ctK.length / 2 ∧
      (encMsg (if b then choice.1.2 else choice.1.1)).length ≤
        (encChoiceOut encMsg choice).length := by
  have h1 := length_undelimit_add_dropDelimited_le ctK
  have h2 := length_undelimit_add_dropDelimited_le (dropDelimited ctK)
  have hc := length_encChoiceOut_components (encMsg := encMsg) choice
  refine ⟨by omega, ?_⟩
  cases b <;> [exact hc.1; exact hc.2.1]

private theorem kemEnc_support_length_le {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (p₂ : ((ℕ × List Bool) × ChoiceOut Msg) × Bool) {c₂ : List Bool}
    (hc₂ : c₂ ∈ (ProbComp.eval (encryptSym p₂.1.1.1 (undelimit (dropDelimited p₂.1.1.2))
      (if p₂.2 then p₂.1.2.1.2 else p₂.1.2.1.1))).support) :
    c₂.length ≤ natMaxPrefix2 (hw.tEnc p₂.1.1.1) (p₂.1.1.2.length / 2)
      (encChoiceOut encMsg p₂.1.2).length := by
  have hlen := Probability.ComputesInTimeOn.length_le hw.encryptSym_time
    (a := (p₂.1.1.1, undelimit (dropDelimited p₂.1.1.2),
      if p₂.2 then p₂.1.2.1.2 else p₂.1.2.1.1)) hc₂
  have ⟨hk, hm⟩ := kemEncInput_bounds_le encMsg p₂.1.1.2 p₂.1.2 p₂.2
  exact hlen.trans ((le_natMaxPrefix2 (hw.tEnc p₂.1.1.1) _ _).trans (natMaxPrefix2_mono hk hm))

private theorem kemStage1_bounds {Msg : Type} {encMsg : Msg ↪ List Bool}
    {T₁ : ℕ → ℕ → ℕ} {adversary : AdversaryOf Msg}
    (hT₁ : ComputesInTime (encChoiceOut encMsg) T₁ adversary.choose)
    (a : ℕ × List Bool) {choice : ChoiceOut Msg}
    (hc : choice ∈ (ProbComp.eval (adversary.choose a.1 (undelimit a.2))).support) :
    (encChoiceOut encMsg choice).length ≤ natMaxPrefix (T₁ a.1) a.2.length ∧
      (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
  have hlen := Probability.ComputesInTimeOn.length_le hT₁ (a := (a.1, undelimit a.2)) hc
  have hu : (undelimit a.2).length ≤ a.2.length := by
    have := length_undelimit_add_dropDelimited_le a.2; omega
  have hl₀ : (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
    change (delimit (encUnary a.1) ++ a.2).length = _
    rw [List.length_append, Encoding.length_delimit, length_encUnary]
  exact ⟨hlen.trans ((le_natMaxPrefix (T₁ a.1) _).trans (natMaxPrefix_mono hu)), hl₀⟩

private theorem kemStage1_computesInTimeOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    (gb : HybridGlueBounds encMsg) {adversary : AdversaryOf Msg} {T₁ : ℕ → ℕ → ℕ}
    (hT₁ : ComputesInTime (encChoiceOut encMsg) T₁ adversary.choose) :
    ComputesInTimeOn (encProd encUnary encBits) (encChoiceOut encMsg)
      (fun a => 2 * (gb.c * ((2 * a.1 + 1 + a.2.length) + 1) ^ gb.d) +
        natMaxPrefix (T₁ a.1) a.2.length + 4)
      (fun a => adversary.choose a.1 (undelimit a.2)) := by
  have hT₁m : ComputesInTime (encChoiceOut encMsg) (fun n m => natMaxPrefix (T₁ n) m)
      adversary.choose :=
    hT₁.mono fun n m => le_natMaxPrefix (T₁ n) m
  refine (hT₁m.preprocess gb.kemUnwrapPk_spec).mono fun a => ?_
  have hl : (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
    change (delimit (encUnary a.1) ++ a.2).length = _
    rw [List.length_append, Encoding.length_delimit, length_encUnary]
  have hu : (undelimit a.2).length ≤ a.2.length := by
    have := length_undelimit_add_dropDelimited_le a.2; omega
  rw [hl]
  have hm := natMaxPrefix_mono (f := T₁ a.1) hu
  dsimp only [kemUnwrapPk]; omega

private theorem kemStage4_computesInTimeOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    (gb : HybridGlueBounds encMsg) {adversary : AdversaryOf Msg} {T₂ : ℕ → ℕ → ℕ}
    (hT₂ : ComputesInTime encBool T₂ (guessPair adversary)) :
    let encP₃ := encProd (encKemStageBitInput encMsg) encBits
    let T₂M := fun n m => natMaxPrefix (T₂ n) m
    ComputesInTimeOn encP₃ encBool
      (fun a =>
        let l₃ := (encP₃ a).length
        let tg := T₂M (kemPrepareGuess a).1 (kemPrepareGuess a).2.length
        2 * (4 * l₃ + 8 + (2 * (gb.c * (l₃ + 1) ^ gb.d) + tg + 4)) +
          gb.c * (2 * l₃ + 2 + 1) ^ gb.d + 4)
      (fun a => do
        let g ← adversary.guess a.1.1.1.1 a.1.1.2.2
          (encProd encBits encBits (dropDelimited (dropDelimited a.1.1.1.2), a.2))
        pure (g ^^ a.1.2)) := by
  intro encP₃ T₂M
  have hT₂M : ComputesInTime encBool (fun n m => T₂M n m) (guessPair adversary) :=
    hT₂.mono fun n m => le_natMaxPrefix (T₂ n) m
  have hGuessRaw := hT₂M.preprocess gb.kemPrepareGuess_spec
  have hPost := hGuessRaw.map_with
    (f := fun (a : (((ℕ × List Bool) × ChoiceOut Msg) × Bool) × List Bool) (g : Bool) =>
      g ^^ a.1.2)
    (tf := fun p => gb.c * ((encProd encP₃ encBool p).length + 1) ^ gb.d)
    (tf' := fun a => gb.c * (2 * (encP₃ a).length + 2 + 1) ^ gb.d)
    gb.kemXorBit_spec
    fun a g _ => by
      have hblen : (encProd encP₃ encBool (a, g)).length = 2 * (encP₃ a).length + 2 := by
        change (delimit (encP₃ a) ++ encBool g).length = _
        have hgl : (encBool g).length = 1 := by cases g <;> rfl
        rw [List.length_append, Encoding.length_delimit, hgl]
      rw [hblen]
  have heq : (fun a : (((ℕ × List Bool) × ChoiceOut Msg) × Bool) × List Bool =>
      (fun g : Bool => g ^^ a.1.2) <$> guessPair adversary (kemPrepareGuess a).1
        (kemPrepareGuess a).2) =
      (fun a => do
        let g ← adversary.guess a.1.1.1.1 a.1.1.2.2
          (encProd encBits encBits (dropDelimited (dropDelimited a.1.1.1.2), a.2))
        pure (g ^^ a.1.2)) := by
    funext a; rw [kemPrepareGuess_eq]; simp [bind_pure_comp, guessPair]
  rw [← heq]
  exact hPost

private theorem kemStage34_computesInTimeOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    (gb : HybridGlueBounds encMsg)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {adversary : AdversaryOf Msg} {T₂ : ℕ → ℕ → ℕ}
    (hT₂ : ComputesInTime encBool T₂ (guessPair adversary)) :
    let encP₂ := encKemStageBitInput encMsg
    let TEncM := fun n k m => natMaxPrefix2 (hw.tEnc n) k m
    let T₂M := fun n m => natMaxPrefix (T₂ n) m
    ComputesInTimeOn encP₂ encBool
      (fun p₂ =>
        let a := p₂.1.1; let mc := (encChoiceOut encMsg p₂.1.2).length; let l₂ := (encP₂ p₂).length
        let te := TEncM a.1 (a.2.length / 2) mc; let l₃ := 2 * l₂ + 1 + te
        let tg := T₂M a.1 (2 * mc + (2 * a.2.length + te) + 2)
        let l₄ := 2 * l₃ + 2
        let τ₃ := 2 * (gb.c * (l₂ + 1) ^ gb.d) + te + 4
        let τ₄ := 2 * (4 * l₃ + 8 + (2 * (gb.c * (l₃ + 1) ^ gb.d) + tg + 4)) +
          gb.c * (l₄ + 1) ^ gb.d + 4
        2 * (4 * l₂ + 8 + τ₃) + τ₄ + 4)
      (fun p₂ => do
        let c₂ ← encryptSym p₂.1.1.1 (undelimit (dropDelimited p₂.1.1.2))
          (if p₂.2 then p₂.1.2.1.2 else p₂.1.2.1.1)
        let g ← adversary.guess p₂.1.1.1 p₂.1.2.2
          (encProd encBits encBits (dropDelimited (dropDelimited p₂.1.1.2), c₂))
        pure (g ^^ p₂.2)) := by
  intro encP₂ TEncM T₂M
  have hEncM : ComputesInTimeOn (encKeyedInput encMsg) encBits
      (fun (n, (k, m)) => TEncM n k.length (encMsg m).length)
      (fun (n, (k, m)) => encryptSym n k m) :=
    hw.encryptSym_time.mono fun ⟨n, k, m⟩ => le_natMaxPrefix2 (hw.tEnc n) _ _
  have hEncPrep : ComputesInTimeOn encP₂ encBits
      (fun p₂ => 2 * (gb.c * ((encP₂ p₂).length + 1) ^ gb.d) +
        TEncM p₂.1.1.1 (undelimit (dropDelimited p₂.1.1.2)).length
          (encMsg (if p₂.2 then p₂.1.2.1.2 else p₂.1.2.1.1)).length + 4)
      (fun p₂ => encryptSym p₂.1.1.1 (undelimit (dropDelimited p₂.1.1.2))
        (if p₂.2 then p₂.1.2.1.2 else p₂.1.2.1.1)) := by
    convert hEncM.preprocess gb.kemSelectKeyMsg_spec using 2
  let second : (((ℕ × List Bool) × ChoiceOut Msg) × Bool) → List Bool → ProbComp Bool :=
    fun p₂ c₂ => do
      let g ← adversary.guess p₂.1.1.1 p₂.1.2.2
        (encProd encBits encBits (dropDelimited (dropDelimited p₂.1.1.2), c₂))
      pure (g ^^ p₂.2)
  have hBind := hEncPrep.bind_with (second := second) (kemStage4_computesInTimeOn gb hT₂)
    (t₂' := fun p₂ =>
      let a := p₂.1.1; let mc := (encChoiceOut encMsg p₂.1.2).length
      let l₃ := 2 * (encP₂ p₂).length + 1 + TEncM a.1 (a.2.length / 2) mc
      let tg := T₂M a.1 (2 * mc + (2 * a.2.length + TEncM a.1 (a.2.length / 2) mc) + 2)
      let l₄ := 2 * l₃ + 2
      2 * (4 * l₃ + 8 + (2 * (gb.c * (l₃ + 1) ^ gb.d) + tg + 4)) + gb.c * (l₄ + 1) ^ gb.d + 4)
    (fun p₂ c₂ hc₂ => by
      have hc₂le := kemEnc_support_length_le hw p₂ hc₂
      have hl₃ := length_encProd_bits_le encP₂ p₂ hc₂le
      have hprep := kemPrepareGuess_snd_length_le encMsg p₂ hc₂le
      have hT₂le := natMaxPrefix_mono (f := T₂ p₂.1.1.1) hprep
      rw [kemPrepareGuess_eq] at hT₂le ⊢
      dsimp only [T₂M, TEncM] at hl₃ hT₂le ⊢; gcongr)
  refine hBind.mono fun p₂ => ?_
  have ⟨hk, hm⟩ := kemEncInput_bounds_le encMsg p₂.1.1.2 p₂.1.2 p₂.2
  have hte := natMaxPrefix2_mono (f := hw.tEnc p₂.1.1.1) hk hm
  dsimp only [TEncM]; gcongr

private theorem kemStage234_computesInTimeOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    (gb : HybridGlueBounds encMsg)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {adversary : AdversaryOf Msg} {T₂ : ℕ → ℕ → ℕ}
    (hT₂ : ComputesInTime encBool T₂ (guessPair adversary)) :
    let encP₁ := encKemStageInput encMsg
    let TEncM := fun n k m => natMaxPrefix2 (hw.tEnc n) k m
    let T₂M := fun n m => natMaxPrefix (T₂ n) m
    ComputesInTimeOn encP₁ encBool
      (fun p₁ =>
        let a := p₁.1; let mc := (encChoiceOut encMsg p₁.2).length
        let l₁ := (encP₁ p₁).length; let l₂ := 2 * l₁ + 2
        let te := TEncM a.1 (a.2.length / 2) mc
        let l₃ := 2 * l₂ + 1 + te
        let tg := T₂M a.1 (2 * mc + (2 * a.2.length + te) + 2)
        let l₄ := 2 * l₃ + 2
        let τ₃ := 2 * (gb.c * (l₂ + 1) ^ gb.d) + te + 4
        let τ₄ := 2 * (4 * l₃ + 8 + (2 * (gb.c * (l₃ + 1) ^ gb.d) + tg + 4)) +
          gb.c * (l₄ + 1) ^ gb.d + 4
        let τ₃₄ := 2 * (4 * l₂ + 8 + τ₃) + τ₄ + 4
        2 * (4 * l₁ + 8 + 1) + τ₃₄ + 4)
      (fun p₁ => do
        let b' ← ProbComp.uniform Bool
        let c₂ ← encryptSym p₁.1.1 (undelimit (dropDelimited p₁.1.2))
          (if b' then p₁.2.1.2 else p₁.2.1.1)
        let g ← adversary.guess p₁.1.1 p₁.2.2
          (encProd encBits encBits (dropDelimited (dropDelimited p₁.1.2), c₂))
        pure (g ^^ b')) := by
  intro encP₁ TEncM T₂M
  let encP₂ := encProd encP₁ encBool
  let second : ((ℕ × List Bool) × ChoiceOut Msg) → Bool → ProbComp Bool := fun p₁ b' => do
    let c₂ ← encryptSym p₁.1.1 (undelimit (dropDelimited p₁.1.2))
      (if b' then p₁.2.1.2 else p₁.2.1.1)
    let g ← adversary.guess p₁.1.1 p₁.2.2
      (encProd encBits encBits (dropDelimited (dropDelimited p₁.1.2), c₂))
    pure (g ^^ b')
  have hBind := (ComputesInTimeOn.uniform_bool encP₁).bind_with (second := second)
    (kemStage34_computesInTimeOn gb hw hT₂)
    (t₂' := fun p₁ =>
      let a := p₁.1; let mc := (encChoiceOut encMsg p₁.2).length
      let l₂ := 2 * (encP₁ p₁).length + 2
      let te := TEncM a.1 (a.2.length / 2) mc
      let l₃ := 2 * l₂ + 1 + te
      let tg := T₂M a.1 (2 * mc + (2 * a.2.length + te) + 2)
      let l₄ := 2 * l₃ + 2
      let τ₃ := 2 * (gb.c * (l₂ + 1) ^ gb.d) + te + 4
      let τ₄ := 2 * (4 * l₃ + 8 + (2 * (gb.c * (l₃ + 1) ^ gb.d) + tg + 4)) +
        gb.c * (l₄ + 1) ^ gb.d + 4
      2 * (4 * l₂ + 8 + τ₃) + τ₄ + 4)
    (fun p₁ b' _ => by
      have hl₂ : (encP₂ (p₁, b')).length = 2 * (encP₁ p₁).length + 2 := by
        change (delimit (encP₁ p₁) ++ encBool b').length = _
        have hb : (encBool b').length = 1 := by cases b' <;> rfl
        rw [List.length_append, Encoding.length_delimit, hb]
      rw [hl₂])
  exact hBind.mono fun _ => le_rfl

private theorem kemStage1_choice_bounds {Msg : Type} {encMsg : Msg ↪ List Bool}
    {tEnc : ℕ → ℕ → ℕ → ℕ} {T₁ T₂ : ℕ → ℕ → ℕ} {adversary : AdversaryOf Msg}
    (hT₁ : ComputesInTime (encChoiceOut encMsg) T₁ adversary.choose)
    (a : ℕ × List Bool) {choice : ChoiceOut Msg}
    (hc : choice ∈ (ProbComp.eval (adversary.choose a.1 (undelimit a.2))).support) :
    (encKemStageInput encMsg (a, choice)).length ≤
        2 * (2 * a.1 + 1 + a.2.length) + 1 + natMaxPrefix (T₁ a.1) a.2.length ∧
      natMaxPrefix2 (tEnc a.1) (a.2.length / 2) (encChoiceOut encMsg choice).length ≤
        natMaxPrefix2 (tEnc a.1) (a.2.length / 2) (natMaxPrefix (T₁ a.1) a.2.length) ∧
      natMaxPrefix (T₂ a.1) (2 * (encChoiceOut encMsg choice).length + (2 * a.2.length +
        natMaxPrefix2 (tEnc a.1) (a.2.length / 2) (encChoiceOut encMsg choice).length) + 2) ≤
        natMaxPrefix (T₂ a.1) (2 * natMaxPrefix (T₁ a.1) a.2.length + (2 * a.2.length +
          natMaxPrefix2 (tEnc a.1) (a.2.length / 2) (natMaxPrefix (T₁ a.1) a.2.length)) + 2) := by
  obtain ⟨hmc, hl₀⟩ := kemStage1_bounds hT₁ a hc
  have hl₁ : (encKemStageInput encMsg (a, choice)).length ≤
      2 * (2 * a.1 + 1 + a.2.length) + 1 + natMaxPrefix (T₁ a.1) a.2.length := by
    change (delimit (encProd encUnary encBits a) ++ encChoiceOut encMsg choice).length ≤ _
    rw [List.length_append, Encoding.length_delimit, hl₀]; omega
  have hte := natMaxPrefix2_mono (f := tEnc a.1) (le_rfl : a.2.length / 2 ≤ _) hmc
  exact ⟨hl₁, hte, natMaxPrefix_mono (by omega)⟩

private theorem computesInTime_hybridToKEMHiddenBitDistinguisher {Msg : Type}
    {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {adversary : AdversaryOf Msg} {T₁ T₂ : ℕ → ℕ → ℕ}
    (hT₁ : ComputesInTime (encChoiceOut encMsg) T₁ adversary.choose)
    (hT₂ : ComputesInTime encBool T₂ (guessPair adversary)) :
    let gb := glueOf encMsg
    ComputesInTime encBool (fun n mx => kemHiddenBitTimeFormula gb.c gb.d
      n mx (natMaxPrefix (T₁ n) mx) (natMaxPrefix2 (hw.tEnc n) (mx / 2) (natMaxPrefix (T₁ n) mx))
      (natMaxPrefix (T₂ n) (2 * natMaxPrefix (T₁ n) mx + (2 * mx +
        natMaxPrefix2 (hw.tEnc n) (mx / 2) (natMaxPrefix (T₁ n) mx)) + 2)))
      (hybridToKEMHiddenBitDistinguisher encryptSym adversary) := by
  intro gb
  let T₁M := fun n m => natMaxPrefix (T₁ n) m
  let TEncM := fun n k m => natMaxPrefix2 (hw.tEnc n) k m
  let T₂M := fun n m => natMaxPrefix (T₂ n) m
  have hBind := (kemStage1_computesInTimeOn gb hT₁).bind_with
    (second := fun (a : ℕ × List Bool) (choice : ChoiceOut Msg) => do
      let b' ← ProbComp.uniform Bool
      let c₂ ← encryptSym a.1 (undelimit (dropDelimited a.2))
        (if b' then choice.1.2 else choice.1.1)
      let g ← adversary.guess a.1 choice.2
        (encProd encBits encBits (dropDelimited (dropDelimited a.2), c₂))
      pure (g ^^ b'))
    (kemStage234_computesInTimeOn gb hw hT₂)
    (t₂' := fun a =>
      let l₀ := 2 * a.1 + 1 + a.2.length; let mc := T₁M a.1 a.2.length
      let l₁ := 2 * l₀ + 1 + mc; let l₂ := 2 * l₁ + 2
      let te := TEncM a.1 (a.2.length / 2) mc; let l₃ := 2 * l₂ + 1 + te
      let tg := T₂M a.1 (2 * mc + (2 * a.2.length + te) + 2)
      let l₄ := 2 * l₃ + 2
      let τ₃ := 2 * (gb.c * (l₂ + 1) ^ gb.d) + te + 4
      let τ₄ := 2 * (4 * l₃ + 8 + (2 * (gb.c * (l₃ + 1) ^ gb.d) + tg + 4)) +
        gb.c * (l₄ + 1) ^ gb.d + 4
      let τ₃₄ := 2 * (4 * l₂ + 8 + τ₃) + τ₄ + 4
      2 * (4 * l₁ + 8 + 1) + τ₃₄ + 4)
    (fun a choice hc => by
      obtain ⟨hl₁, hte, htg⟩ := kemStage1_choice_bounds hT₁ a hc
      dsimp only [T₁M, TEncM, T₂M] at hl₁ hte htg ⊢; gcongr)
  refine hBind.mono fun a => ?_
  have hl₀ : (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
    change (delimit (encUnary a.1) ++ a.2).length = _
    rw [List.length_append, Encoding.length_delimit, length_encUnary]
  dsimp only [kemHiddenBitTimeFormula]; rw [hl₀]

private theorem kemDistStage3_computesInTimeOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    (gb : HybridGlueBounds encMsg) {adversary : AdversaryOf Msg} {T₂ : ℕ → ℕ → ℕ}
    (hT₂ : ComputesInTime encBool T₂ (guessPair adversary)) :
    let encP₁ := encKemStageInput encMsg
    let T₂M := fun n m => natMaxPrefix (T₂ n) m
    ComputesInTimeOn (encProd encP₁ encBits) encBool
      (fun a => 2 * (gb.c * ((encProd encP₁ encBits a).length + 1) ^ gb.d) +
        T₂M (kemPrepareGuess ((a.1, true), a.2)).1 (kemPrepareGuess ((a.1, true), a.2)).2.length +
        4)
      (fun a => adversary.guess a.1.1.1 a.1.2.2
        (encProd encBits encBits (dropDelimited (dropDelimited a.1.1.2), a.2))) := by
  intro encP₁ T₂M
  have hT₂M : ComputesInTime encBool (fun n m => T₂M n m) (guessPair adversary) :=
    hT₂.mono fun n m => le_natMaxPrefix (T₂ n) m
  have hS3raw := hT₂M.preprocess gb.kemPrepareGuessFixed_spec
  have heq : (fun a : ((ℕ × List Bool) × ChoiceOut Msg) × List Bool =>
      guessPair adversary (kemPrepareGuess ((a.1, true), a.2)).1
        (kemPrepareGuess ((a.1, true), a.2)).2) =
      (fun a => adversary.guess a.1.1.1 a.1.2.2
        (encProd encBits encBits (dropDelimited (dropDelimited a.1.1.2), a.2))) := by
    funext a
    rw [kemPrepareGuess_eq]
    dsimp only [guessPair]
    change adversary.guess _ (undelimit (delimit _ ++ _)) (dropDelimited (delimit _ ++ _)) = _
    rw [Encoding.undelimit_delimit_append, Encoding.dropDelimited_delimit_append]
    rfl
  rw [← heq]
  exact hS3raw

private theorem kemDistStage23_computesInTimeOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    (gb : HybridGlueBounds encMsg)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {adversary : AdversaryOf Msg} {T₂ : ℕ → ℕ → ℕ}
    (hT₂ : ComputesInTime encBool T₂ (guessPair adversary)) (bit : Bool) :
    let encP₁ := encKemStageInput encMsg
    let TEncM := fun n k m => natMaxPrefix2 (hw.tEnc n) k m
    let T₂M := fun n m => natMaxPrefix (T₂ n) m
    ComputesInTimeOn encP₁ encBool
      (fun p₁ =>
        let a := p₁.1
        let mc := (encChoiceOut encMsg p₁.2).length
        let l₁ := (encP₁ p₁).length
        let te := TEncM a.1 (a.2.length / 2) mc
        let l₂ := 2 * l₁ + 1 + te
        let tg := T₂M a.1 (2 * mc + (2 * a.2.length + te) + 2)
        let τ₂ := 2 * (gb.c * (l₁ + 1) ^ gb.d) + te + 4
        let τ₃ := 2 * (gb.c * (l₂ + 1) ^ gb.d) + tg + 4
        2 * (4 * l₁ + 8 + τ₂) + τ₃ + 4)
      (fun p₁ => do
        let c₂ ← encryptSym p₁.1.1 (undelimit (dropDelimited p₁.1.2))
          (if bit then p₁.2.1.2 else p₁.2.1.1)
        adversary.guess p₁.1.1 p₁.2.2
          (encProd encBits encBits (dropDelimited (dropDelimited p₁.1.2), c₂))) := by
  intro encP₁ TEncM T₂M
  have hEncM : ComputesInTimeOn (encKeyedInput encMsg) encBits
      (fun (n, (k, m)) => TEncM n k.length (encMsg m).length)
      (fun (n, (k, m)) => encryptSym n k m) :=
    hw.encryptSym_time.mono fun ⟨n, k, m⟩ => le_natMaxPrefix2 (hw.tEnc n) _ _
  have hEncPrep : ComputesInTimeOn encP₁ encBits
      (fun p₁ => 2 * (gb.c * ((encP₁ p₁).length + 1) ^ gb.d) +
        TEncM p₁.1.1 (undelimit (dropDelimited p₁.1.2)).length
          (encMsg (if bit then p₁.2.1.2 else p₁.2.1.1)).length + 4)
      (fun p₁ => encryptSym p₁.1.1 (undelimit (dropDelimited p₁.1.2))
        (if bit then p₁.2.1.2 else p₁.2.1.1)) := by
    convert hEncM.preprocess (gb.kemSelectKeyMsgFixed_spec bit) using 2
  have hBind := hEncPrep.bind_with
    (second := fun (p₁ : (ℕ × List Bool) × ChoiceOut Msg) c₂ =>
      adversary.guess p₁.1.1 p₁.2.2
        (encProd encBits encBits (dropDelimited (dropDelimited p₁.1.2), c₂)))
    (kemDistStage3_computesInTimeOn gb hT₂)
    (t₂' := fun p₁ =>
      let a := p₁.1
      let mc := (encChoiceOut encMsg p₁.2).length
      let l₁ := (encP₁ p₁).length
      let te := TEncM a.1 (a.2.length / 2) mc
      let l₂ := 2 * l₁ + 1 + te
      let tg := T₂M a.1 (2 * mc + (2 * a.2.length + te) + 2)
      2 * (gb.c * (l₂ + 1) ^ gb.d) + tg + 4)
    (fun p₁ c₂ hc₂ => by
      have hc₂le := kemEnc_support_length_le hw (p₁, bit) hc₂
      have hl₂ := length_encProd_bits_le encP₁ p₁ hc₂le
      have hprep := kemPrepareGuess_snd_length_le encMsg (p₁, true) hc₂le
      have hT₂le := natMaxPrefix_mono (f := T₂ p₁.1.1) hprep
      rw [kemPrepareGuess_eq] at hT₂le ⊢
      dsimp only [T₂M, TEncM] at hl₂ hT₂le ⊢
      gcongr)
  refine hBind.mono fun p₁ => ?_
  have ⟨hk, hm⟩ := kemEncInput_bounds_le encMsg p₁.1.2 p₁.2 bit
  have hte := natMaxPrefix2_mono (f := hw.tEnc p₁.1.1) hk hm
  dsimp only [TEncM]
  gcongr

private theorem computesInTime_hybridToKEMDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {adversary : AdversaryOf Msg} {T₁ T₂ : ℕ → ℕ → ℕ}
    (hT₁ : ComputesInTime (encChoiceOut encMsg) T₁ adversary.choose)
    (hT₂ : ComputesInTime encBool T₂ (guessPair adversary)) (bit : Bool) :
    let gb := glueOf encMsg
    ComputesInTime encBool (fun n mx => kemDistTimeFormula gb.c gb.d
      n mx (natMaxPrefix (T₁ n) mx) (natMaxPrefix2 (hw.tEnc n) (mx / 2) (natMaxPrefix (T₁ n) mx))
      (natMaxPrefix (T₂ n) (2 * natMaxPrefix (T₁ n) mx + (2 * mx +
        natMaxPrefix2 (hw.tEnc n) (mx / 2) (natMaxPrefix (T₁ n) mx)) + 2)))
      (hybridToKEMDistinguisher encryptSym adversary bit) := by
  intro gb
  let T₁M := fun n m => natMaxPrefix (T₁ n) m
  let TEncM := fun n k m => natMaxPrefix2 (hw.tEnc n) k m
  let T₂M := fun n m => natMaxPrefix (T₂ n) m
  have hBind := (kemStage1_computesInTimeOn gb hT₁).bind_with
    (second := fun (a : ℕ × List Bool) (choice : ChoiceOut Msg) => do
      let c₂ ← encryptSym a.1 (undelimit (dropDelimited a.2))
        (if bit then choice.1.2 else choice.1.1)
      adversary.guess a.1 choice.2
        (encProd encBits encBits (dropDelimited (dropDelimited a.2), c₂)))
    (kemDistStage23_computesInTimeOn gb hw hT₂ bit)
    (t₂' := fun a =>
      let l₀ := 2 * a.1 + 1 + a.2.length; let mc := T₁M a.1 a.2.length
      let l₁ := 2 * l₀ + 1 + mc
      let te := TEncM a.1 (a.2.length / 2) mc; let l₂ := 2 * l₁ + 1 + te
      let tg := T₂M a.1 (2 * mc + (2 * a.2.length + te) + 2)
      let τ₂ := 2 * (gb.c * (l₁ + 1) ^ gb.d) + te + 4
      let τ₃ := 2 * (gb.c * (l₂ + 1) ^ gb.d) + tg + 4
      2 * (4 * l₁ + 8 + τ₂) + τ₃ + 4)
    (fun a choice hc => by
      obtain ⟨hl₁, hte, htg⟩ := kemStage1_choice_bounds hT₁ a hc
      dsimp only [T₁M, TEncM, T₂M] at hl₁ hte htg ⊢; gcongr)
  refine hBind.mono fun a => ?_
  have hl₀ : (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
    change (delimit (encUnary a.1) ++ a.2).length = _
    rw [List.length_append, Encoding.length_delimit, length_encUnary]
  dsimp only [kemDistTimeFormula]; rw [hl₀]

private theorem demStage34_computesInTimeOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    (gb : HybridGlueBounds encMsg)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym) :
    let encP₁ := encDemStageInput
    let encP₂ := encProd encP₁ (encChoiceOut encMsg)
    let TEncapsM := fun n m => natMaxPrefix (hw.tEncaps n) m
    ComputesInTimeOn encP₂ (encChoiceOut encMsg)
      (fun p₂ =>
        let a := p₂.1.1; let keys := p₂.1.2; let l₂ := (encP₂ p₂).length
        let te := TEncapsM a.1 keys.1.length; let l₃ := 2 * l₂ + 1 + te
        let τ₃ := 2 * (gb.c * (l₂ + 1) ^ gb.d) + te + 4
        2 * (4 * l₂ + 8 + τ₃) + gb.c * (l₃ + 1) ^ gb.d + 4)
      (fun p₂ => do
        let enc ← encaps p₂.1.1.1 p₂.1.2.1
        pure (p₂.2.1, encProd encBits encBits (enc.2, p₂.2.2))) := by
  intro encP₁ encP₂ TEncapsM
  have hEncM : ComputesInTimeOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => TEncapsM p.1 p.2.length) (fun p => encaps p.1 p.2) :=
    hw.encaps_time.mono fun p => le_natMaxPrefix (hw.tEncaps p.1) p.2.length
  let second : (((ℕ × List Bool) × (List Bool × List Bool)) × ChoiceOut Msg) →
      (List Bool × List Bool) → ProbComp (ChoiceOut Msg) :=
    fun p₂ enc => pure (demPackChoice (p₂, enc))
  have hEncPrep : ComputesInTimeOn encP₂ (encProd encBits encBits)
      (fun p₂ => 2 * (gb.c * ((encP₂ p₂).length + 1) ^ gb.d) +
        TEncapsM p₂.1.1.1 p₂.1.2.1.length + 4)
      (fun p₂ => encaps p₂.1.1.1 p₂.1.2.1) := by
    convert hEncM.preprocess gb.demPrepEncaps_spec using 1
  have hBind := hEncPrep.bind_with (second := second) gb.demPackChoicePure_spec
    (t₂' := fun p₂ => gb.c * ((2 * (encP₂ p₂).length + 1 +
      TEncapsM p₂.1.1.1 p₂.1.2.1.length) + 1) ^ gb.d)
    (fun p₂ enc henc => by
      have hlen := Probability.ComputesInTimeOn.length_le hw.encaps_time
        (a := (p₂.1.1.1, p₂.1.2.1)) henc
      have hle : (encProd encBits encBits enc).length ≤ TEncapsM p₂.1.1.1 p₂.1.2.1.length :=
        hlen.trans (le_natMaxPrefix (hw.tEncaps p₂.1.1.1) _)
      have hl₃ : (encProd encP₂ (encProd encBits encBits) (p₂, enc)).length ≤
          2 * (encP₂ p₂).length + 1 + TEncapsM p₂.1.1.1 p₂.1.2.1.length := by
        change (delimit (encP₂ p₂) ++ encProd encBits encBits enc).length ≤ _
        rw [List.length_append, Encoding.length_delimit]
        dsimp only [TEncapsM] at hle ⊢; omega
      dsimp only [encP₁, encP₂, encDemStageInput, TEncapsM] at hl₃ ⊢
      exact Nat.mul_le_mul_left gb.c (Nat.pow_le_pow_left (by omega) gb.d))
  exact hBind.mono fun _ => le_rfl

private theorem demStage234_computesInTimeOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    (gb : HybridGlueBounds encMsg)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {adversary : AdversaryOf Msg} {T₁ : ℕ → ℕ → ℕ}
    (hT₁ : ComputesInTime (encChoiceOut encMsg) T₁ adversary.choose) :
    let encP₁ := encDemStageInput
    let T₁M := fun n m => natMaxPrefix (T₁ n) m
    let TEncapsM := fun n m => natMaxPrefix (hw.tEncaps n) m
    ComputesInTimeOn encP₁ (encChoiceOut encMsg)
      (fun p₁ =>
        let a := p₁.1; let keys := p₁.2; let l₁ := (encP₁ p₁).length
        let tc := T₁M a.1 keys.1.length; let l₂ := 2 * l₁ + 1 + tc
        let te := TEncapsM a.1 keys.1.length; let l₃ := 2 * l₂ + 1 + te
        let τ₂ := 2 * (gb.c * (l₁ + 1) ^ gb.d) + tc + 4
        let τ₃ := 2 * (gb.c * (l₂ + 1) ^ gb.d) + te + 4
        let τ₃₄ := 2 * (4 * l₂ + 8 + τ₃) + gb.c * (l₃ + 1) ^ gb.d + 4
        2 * (4 * l₁ + 8 + τ₂) + τ₃₄ + 4)
      (fun p₁ => do
        let choice ← adversary.choose p₁.1.1 p₁.2.1
        let enc ← encaps p₁.1.1 p₁.2.1
        pure (choice.1, encProd encBits encBits (enc.2, choice.2))) := by
  intro encP₁ T₁M TEncapsM
  have hT₁M : ComputesInTime (encChoiceOut encMsg) (fun n m => T₁M n m) adversary.choose :=
    hT₁.mono fun n m => le_natMaxPrefix (T₁ n) m
  have hChoose : ComputesInTimeOn encP₁ (encChoiceOut encMsg)
      (fun p₁ => 2 * (gb.c * ((encP₁ p₁).length + 1) ^ gb.d) +
        T₁M p₁.1.1 p₁.2.1.length + 4)
      (fun p₁ => adversary.choose p₁.1.1 p₁.2.1) := by
    convert hT₁M.preprocess gb.demPrepAdv_spec using 1
  let second : (ℕ × List Bool) × (List Bool × List Bool) → ChoiceOut Msg →
      ProbComp (ChoiceOut Msg) := fun p₁ choice => do
    let enc ← encaps p₁.1.1 p₁.2.1
    pure (choice.1, encProd encBits encBits (enc.2, choice.2))
  have hBind := hChoose.bind_with (second := second) (demStage34_computesInTimeOn gb hw)
    (t₂' := fun p₁ =>
      let a := p₁.1; let keys := p₁.2; let l₁ := (encP₁ p₁).length
      let l₂ := 2 * l₁ + 1 + T₁M a.1 keys.1.length
      let te := TEncapsM a.1 keys.1.length; let l₃ := 2 * l₂ + 1 + te
      let τ₃ := 2 * (gb.c * (l₂ + 1) ^ gb.d) + te + 4
      2 * (4 * l₂ + 8 + τ₃) + gb.c * (l₃ + 1) ^ gb.d + 4)
    (fun p₁ choice hc => by
      have hlen := Probability.ComputesInTimeOn.length_le hT₁ (a := (p₁.1.1, p₁.2.1)) hc
      have hmc : (encChoiceOut encMsg choice).length ≤ T₁M p₁.1.1 p₁.2.1.length :=
        hlen.trans (le_natMaxPrefix (T₁ p₁.1.1) _)
      have hl₂ : (encProd encP₁ (encChoiceOut encMsg) (p₁, choice)).length ≤
          2 * (encP₁ p₁).length + 1 + T₁M p₁.1.1 p₁.2.1.length := by
        change (delimit (encP₁ p₁) ++ encChoiceOut encMsg choice).length ≤ _
        rw [List.length_append, Encoding.length_delimit]; omega
      dsimp only [T₁M, TEncapsM] at hmc hl₂ ⊢; gcongr)
  exact hBind.mono fun _ => le_rfl

private theorem computesInTime_hybridToDEMChoose {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {adversary : AdversaryOf Msg} {T₁ : ℕ → ℕ → ℕ}
    (hT₁ : ComputesInTime (encChoiceOut encMsg) T₁ adversary.choose) :
    let gb := glueOf encMsg
    ComputesInTime (encChoiceOut encMsg) (fun n mx => demChooseTimeFormula gb.c gb.d
      n mx (hw.tKg n) (natMaxPrefix (T₁ n) (hw.tKg n / 2))
      (natMaxPrefix (hw.tEncaps n) (hw.tKg n / 2)))
      (hybridToDEMAdversary keyGen encaps adversary).choose := by
  intro gb
  let T₁M := fun n m => natMaxPrefix (T₁ n) m
  let TEncapsM := fun n m => natMaxPrefix (hw.tEncaps n) m
  have hBind := (hw.keyGen_time.preprocess gb.demPrepFst_spec).bind_with
    (second := fun (a : ℕ × List Bool) (keys : List Bool × List Bool) => do
      let choice ← adversary.choose a.1 keys.1
      let enc ← encaps a.1 keys.1
      pure (choice.1, encProd encBits encBits (enc.2, choice.2)))
    (demStage234_computesInTimeOn gb hw hT₁)
    (t₂' := fun a =>
      let l₀ := 2 * a.1 + 1 + a.2.length; let l₁ := 2 * l₀ + 1 + hw.tKg a.1
      let tc := T₁M a.1 (hw.tKg a.1 / 2); let l₂ := 2 * l₁ + 1 + tc
      let te := TEncapsM a.1 (hw.tKg a.1 / 2); let l₃ := 2 * l₂ + 1 + te
      let τ₂ := 2 * (gb.c * (l₁ + 1) ^ gb.d) + tc + 4
      let τ₃ := 2 * (gb.c * (l₂ + 1) ^ gb.d) + te + 4
      let τ₃₄ := 2 * (4 * l₂ + 8 + τ₃) + gb.c * (l₃ + 1) ^ gb.d + 4
      2 * (4 * l₁ + 8 + τ₂) + τ₃₄ + 4)
    (fun a keys hkeys => by
      have hlen := Probability.ComputesInTimeOn.length_le hw.keyGen_time (a := a.1) hkeys
      have hk : keys.1.length ≤ hw.tKg a.1 / 2 := by
        rw [length_encProd_bits] at hlen; omega
      have hl₀ : (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
        change (delimit (encUnary a.1) ++ a.2).length = _
        rw [List.length_append, Encoding.length_delimit, length_encUnary]
      have hl₁ : (encDemStageInput (a, keys)).length ≤
          2 * (2 * a.1 + 1 + a.2.length) + 1 + hw.tKg a.1 := by
        change (delimit (encProd encUnary encBits a) ++ encProd encBits encBits keys).length ≤ _
        rw [List.length_append, Encoding.length_delimit, hl₀]; omega
      have htc : T₁M a.1 keys.1.length ≤ T₁M a.1 (hw.tKg a.1 / 2) := natMaxPrefix_mono hk
      have hte : TEncapsM a.1 keys.1.length ≤ TEncapsM a.1 (hw.tKg a.1 / 2) :=
        natMaxPrefix_mono hk
      dsimp only [T₁M, TEncapsM] at htc hte ⊢; gcongr)
  refine hBind.mono fun a => ?_
  have hl₀ : (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
    change (delimit (encUnary a.1) ++ a.2).length = _
    rw [List.length_append, Encoding.length_delimit, length_encUnary]
  dsimp only [demChooseTimeFormula]; rw [hl₀]

/-- Synthesize a `HybridWithin` certificate with explicit monotone polynomial time schedules from
uniform strict `IsPPTOn` hypotheses on `keyGen`, `encaps`, and `encryptSym`. -/
theorem nonempty_hybridWithin_of_isPPT {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hKg : Probability.IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hEncaps : Probability.IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hEnc : Probability.IsPPTOn (encKeyedInput encMsg) encBits
      (fun p => encryptSym p.1 p.2.1 p.2.2)) :
    ∃ hw : HybridWithin encMsg keyGen encaps encryptSym,
      PolynomiallyBounded hw.tKg ∧
      (∀ {f : ℕ → ℕ}, PolynomiallyBounded f →
        PolynomiallyBounded (fun n => hw.tEncaps n (f n))) ∧
      (∀ {f g : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded g →
        PolynomiallyBounded (fun n => hw.tEnc n (f n) (g n))) ∧
      (∀ n, Monotone (hw.tEncaps n)) ∧
      (∀ n k₁ k₂ m₁ m₂, k₁ ≤ k₂ → m₁ ≤ m₂ → hw.tEnc n k₁ m₁ ≤ hw.tEnc n k₂ m₂) := by
  obtain ⟨Tkg, hTkgPb, hTkg⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hKg
  obtain ⟨ck, dk, hck⟩ := hTkgPb.exists_le
  obtain ⟨Tea, hTeaPb, hTea⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hEncaps
  obtain ⟨ce, de, hce⟩ := hTeaPb.exists_le
  obtain ⟨Ten, hTenPb, hTen⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hEnc
  obtain ⟨cs, ds, hcs⟩ := hTenPb.exists_le
  let tKg : ℕ → ℕ := fun n => ck * (n + 1) ^ dk
  let tEncaps : ℕ → ℕ → ℕ := fun n m => ce * (2 * n + 1 + m + 1) ^ de
  let tEnc : ℕ → ℕ → ℕ → ℕ := fun n kl ml => cs * (2 * n + 1 + (2 * kl + 1 + ml) + 1) ^ ds
  have hKgM : ComputesInTimeOn encUnary (encProd encBits encBits) tKg keyGen :=
    hTkg.mono fun n => by simpa only [tKg, length_encUnary] using hck n
  have hEaM : ComputesInTimeOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => tEncaps p.1 p.2.length) (fun p => encaps p.1 p.2) :=
    hTea.mono fun p => by
      have hl : (encProd encUnary encBits p).length = 2 * p.1 + 1 + p.2.length := by
        change (delimit (encUnary p.1) ++ p.2).length = _
        rw [List.length_append, Encoding.length_delimit, length_encUnary]
      simpa only [tEncaps, hl] using hce p
  have hEnM : ComputesInTimeOn (encKeyedInput encMsg) encBits
      (fun (n, (k, m)) => tEnc n k.length (encMsg m).length)
      (fun (n, (k, m)) => encryptSym n k m) :=
    hTen.mono fun ⟨n, k, m⟩ => by
      have hl : (encKeyedInput encMsg (n, k, m)).length =
          2 * n + 1 + (2 * k.length + 1 + (encMsg m).length) := by
        change (delimit (encUnary n) ++ (delimit k ++ encMsg m)).length = _
        rw [List.length_append, List.length_append, Encoding.length_delimit,
          Encoding.length_delimit, length_encUnary]
      simpa only [tEnc, hl] using hcs (n, k, m)
  refine ⟨⟨tKg, hKgM, tEncaps, hEaM, tEnc, hEnM⟩, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [tKg]; growth_poly
  · intro f hf
    have hb : PolynomiallyBounded (fun n => 2 * n + 1 + f n + 1) := by growth_poly
    exact (PolynomiallyBounded.const ce).mul (hb.pow de)
  · intro f g hf hg
    have hb : PolynomiallyBounded (fun n => 2 * n + 1 + (2 * f n + 1 + g n) + 1) := by
      growth_poly
    exact (PolynomiallyBounded.const cs).mul (hb.pow ds)
  · intro n a b hab; dsimp only [tEncaps]; gcongr
  · intro n k₁ k₂ m₁ m₂ hk hm; dsimp only [tEnc]; gcongr

namespace HybridWithin

variable {Msg : Type} {encMsg : Msg ↪ List Bool}
variable {keyGen : ℕ → ProbComp (List Bool × List Bool)}
variable {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
variable {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}

/-- Reduction runtime transformer for `hybridToKEMHiddenBitDistinguisher`. -/
noncomputable def kemHiddenBitTime (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (kemInLen : ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ) : ℕ :=
  let gb := glueOf encMsg
  kemHiddenBitTimeFormula gb.c gb.d n (kemInLen n) r.1
    (natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) r.1) r.2

/-- Reduction runtime transformer for `hybridToKEMDistinguisher`. -/
noncomputable def kemDistTime (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (kemInLen : ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ) : ℕ :=
  let gb := glueOf encMsg
  kemDistTimeFormula gb.c gb.d n (kemInLen n) r.1
    (natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) r.1) r.2

/-- Stage-1 reduction runtime transformer for `hybridToDEMAdversary`. -/
noncomputable def demChooseTime (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (n t₁ : ℕ) : ℕ :=
  let gb := glueOf encMsg
  demChooseTimeFormula gb.c gb.d n 0 (hw.tKg n) t₁ (natMaxPrefix (hw.tEncaps n) (hw.tKg n / 2))

/-- Combined two-stage reduction runtime transformer `(tDem₁, tDem₂)` for
`hybridToDEMAdversary`. -/
noncomputable def demTime (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (demCtLen : ℕ → ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ) : ℕ × ℕ :=
  let gb := glueOf encMsg
  let tDem₁ := hw.demChooseTime n r.1
  (tDem₁, demGuessTimeFormula gb.c gb.d n tDem₁ (demCtLen n tDem₁) r.2)

/-- Canonical encoded KEM challenge length bound covering every `(pk, (k, ctKem))` in both
`kemRealGame` and `kemIdealGame keyLen`. -/
@[expose] def kemChallengeLen (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (keyLen : ℕ → ℕ) (n : ℕ) : ℕ :=
  let encMax := natMaxPrefix (hw.tEncaps n) (hw.tKg n / 2)
  2 * (hw.tKg n / 2) + 1 + max encMax (2 * keyLen n + 1 + encMax)

/-- Every supported KEM challenge `(pk, (k, ctKem))` in `kemRealGame` or `kemIdealGame keyLen`
has encoded length at most `hw.kemChallengeLen keyLen n`. -/
theorem length_encKEMChallenge_le_kemChallengeLen
    (hw : HybridWithin encMsg keyGen encaps encryptSym) (keyLen : ℕ → ℕ) (n : ℕ)
    {keys kc : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen n)).support)
    (hkc : kc ∈ (ProbComp.eval (encaps n keys.1)).support) :
    (encKEMChallenge (keys.1, kc)).length ≤ hw.kemChallengeLen keyLen n ∧
      ∀ k' : List Bool, k'.length = keyLen n →
        (encKEMChallenge (keys.1, (k', kc.2))).length ≤ hw.kemChallengeLen keyLen n := by
  have hkgLen := Probability.ComputesInTimeOn.length_le hw.keyGen_time n hkeys
  have hpk : keys.1.length ≤ hw.tKg n / 2 := by rw [length_encProd_bits] at hkgLen; omega
  have hencLen := Probability.ComputesInTimeOn.length_le hw.encaps_time (n, keys.1) hkc
  have hencMax : (encProd encBits encBits kc).length ≤
      natMaxPrefix (hw.tEncaps n) (hw.tKg n / 2) :=
    hencLen.trans ((le_natMaxPrefix (hw.tEncaps n) _).trans (natMaxPrefix_mono hpk))
  have hct : kc.2.length ≤ natMaxPrefix (hw.tEncaps n) (hw.tKg n / 2) := by
    rw [length_encProd_bits] at hencMax; omega
  have hfmt : ∀ (a : List Bool × List Bool),
      (encKEMChallenge (keys.1, a)).length =
        2 * keys.1.length + 1 + (encProd encBits encBits a).length := fun a => by
    change (delimit keys.1 ++ encProd encBits encBits a).length = _
    rw [List.length_append, Encoding.length_delimit]
  refine ⟨?_, fun k' hk' => ?_⟩
  · rw [hfmt kc]; dsimp only [kemChallengeLen]; omega
  · rw [hfmt (k', kc.2), length_encProd_bits, hk']; dsimp only [kemChallengeLen]; omega

/-- Canonical encoded DEM ciphertext length bound `natMaxPrefix2 (hw.tEnc n) (keyLen n) t₁`
covering every `encryptSym n k m` output for `k.length = keyLen n` and `(encMsg m).length ≤ t₁`. -/
@[expose] def demCiphertextLen (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (keyLen : ℕ → ℕ) (n t₁ : ℕ) : ℕ :=
  natMaxPrefix2 (hw.tEnc n) (keyLen n) t₁

/-- Every supported DEM ciphertext under `k.length = keyLen n` and `(encMsg m).length ≤ t₁` has
length at most `hw.demCiphertextLen keyLen n t₁`. -/
theorem length_encryptSym_le_demCiphertextLen
    (hw : HybridWithin encMsg keyGen encaps encryptSym) (keyLen : ℕ → ℕ) {n t₁ : ℕ}
    {k : List Bool} {m : Msg} {ct : List Bool}
    (hk : k.length = keyLen n) (hm : (encMsg m).length ≤ t₁)
    (hct : ct ∈ (ProbComp.eval (encryptSym n k m)).support) :
    ct.length ≤ hw.demCiphertextLen keyLen n t₁ := by
  have hlen := Probability.ComputesInTimeOn.length_le hw.encryptSym_time (n, k, m) hct
  dsimp only [demCiphertextLen]
  exact hlen.trans ((le_natMaxPrefix2 (hw.tEnc n) _ _).trans (natMaxPrefix2_mono (by omega) hm))

/-- `hw.demChooseTime n t₁` dominates the caller's first-stage time bound `t₁`. -/
theorem le_demChooseTime (hw : HybridWithin encMsg keyGen encaps encryptSym) (n t₁ : ℕ) :
    t₁ ≤ hw.demChooseTime n t₁ := by
  dsimp only [demChooseTime, demChooseTimeFormula]
  omega

/-- Monotonicity of `hw.demCiphertextLen` from `t₁` to `hw.demChooseTime n t₁`. -/
theorem demCiphertextLen_le_at_demChooseTime
    (hw : HybridWithin encMsg keyGen encaps encryptSym) (keyLen : ℕ → ℕ) (n t₁ : ℕ) :
    hw.demCiphertextLen keyLen n t₁ ≤ hw.demCiphertextLen keyLen n (hw.demChooseTime n t₁) :=
  natMaxPrefix2_mono le_rfl (hw.le_demChooseTime n t₁)

/-- Canonical public-key length bound covering both `kemInLen n` and `keyGen` output widths. -/
@[expose] def hybridPkLen (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (kemInLen : ℕ → ℕ) (n : ℕ) : ℕ :=
  max (kemInLen n) (hw.tKg n / 2)

/-- Canonical challenge-ciphertext length bound covering both KEM and DEM hybrid reductions. -/
@[expose] noncomputable def hybridCtLen (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (kemInLen : ℕ → ℕ) (demCtLen : ℕ → ℕ → ℕ) (n t₁ : ℕ) : ℕ :=
  max (2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁)
    (2 * hw.demChooseTime n t₁ + demCtLen n (hw.demChooseTime n t₁) + 2)

private theorem polynomiallyBounded_natMaxPrefix {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ}
    (hMono : ∀ n, Monotone (f n)) (hfg : PolynomiallyBounded (fun n => f n (g n))) :
    PolynomiallyBounded (fun n => natMaxPrefix (f n) (g n)) :=
  hfg.mono (Filter.Eventually.of_forall fun n =>
    natMaxPrefix_le_of_forall (fun _ hm => hMono n hm) le_rfl)

private theorem polynomiallyBounded_natMaxPrefix2 {f : ℕ → ℕ → ℕ → ℕ} {g₁ g₂ : ℕ → ℕ}
    (hMono : ∀ n k₁ k₂ m₁ m₂, k₁ ≤ k₂ → m₁ ≤ m₂ → f n k₁ m₁ ≤ f n k₂ m₂)
    (hf : PolynomiallyBounded (fun n => f n (g₁ n) (g₂ n))) :
    PolynomiallyBounded (fun n => natMaxPrefix2 (f n) (g₁ n) (g₂ n)) :=
  hf.mono (Filter.Eventually.of_forall fun n =>
    natMaxPrefix2_le_of_forall (fun k hk m hm => hMono n k (g₁ n) m (g₂ n) hk hm) le_rfl le_rfl)

private theorem polynomiallyBounded_encStep {a b : ℕ → ℕ}
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => 2 * a n + 1 + b n) := by
  growth_poly

private theorem polynomiallyBounded_kemInLen_tEnc
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {kemInLen t₁ : ℕ → ℕ} (hkem : PolynomiallyBounded kemInLen) (ht₁ : PolynomiallyBounded t₁)
    (hEnMono : ∀ n k₁ k₂ m₁ m₂, k₁ ≤ k₂ → m₁ ≤ m₂ → hw.tEnc n k₁ m₁ ≤ hw.tEnc n k₂ m₂)
    (hEn : ∀ {f g : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded g →
      PolynomiallyBounded (fun n => hw.tEnc n (f n) (g n))) :
    PolynomiallyBounded (fun n => natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) (t₁ n)) :=
  polynomiallyBounded_natMaxPrefix2 hEnMono
    (hEn (hkem.mono (Filter.Eventually.of_forall fun _ => Nat.div_le_self _ _)) ht₁)

theorem polynomiallyBounded_demChooseTime (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (hKg : PolynomiallyBounded hw.tKg) (hEaMono : ∀ n, Monotone (hw.tEncaps n))
    (hEa : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded (fun n => hw.tEncaps n (f n)))
    {t₁ : ℕ → ℕ} (ht₁ : PolynomiallyBounded t₁) :
    PolynomiallyBounded (fun n => hw.demChooseTime n (t₁ n)) := by
  have hdiv : PolynomiallyBounded (fun n => hw.tKg n / 2) :=
    hKg.mono (Filter.Eventually.of_forall fun n => Nat.div_le_self _ _)
  have hEncapsMax := polynomiallyBounded_natMaxPrefix hEaMono (hEa hdiv)
  have hl₀ : PolynomiallyBounded (fun n => 2 * n + 1 + 0) := by growth_poly
  have hl₁ := polynomiallyBounded_encStep hl₀ hKg
  have hl₂ := polynomiallyBounded_encStep hl₁ ht₁
  have hl₃ := polynomiallyBounded_encStep hl₂ hEncapsMax
  dsimp only [demChooseTime, demChooseTimeFormula]; growth_poly

theorem polynomiallyBounded_demTime (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {demCtLen : ℕ → ℕ → ℕ}
    (hdemCt : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f →
      PolynomiallyBounded (fun n => demCtLen n (f n)))
    (hKg : PolynomiallyBounded hw.tKg) (hEaMono : ∀ n, Monotone (hw.tEncaps n))
    (hEa : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded (fun n => hw.tEncaps n (f n)))
    {t₁ t₂ : ℕ → ℕ} (ht₁ : PolynomiallyBounded t₁) (ht₂ : PolynomiallyBounded t₂) :
    PolynomiallyBounded (fun n => (hw.demTime demCtLen n (t₁ n, t₂ n)).1) ∧
      PolynomiallyBounded (fun n => (hw.demTime demCtLen n (t₁ n, t₂ n)).2) := by
  have hc := hw.polynomiallyBounded_demChooseTime hKg hEaMono hEa ht₁
  refine ⟨hc, ?_⟩
  have hct := hdemCt hc
  have hArg := (((PolynomiallyBounded.const 2).mul hc).add hct).add (PolynomiallyBounded.const 2)
  have hBase := (polynomiallyBounded_encStep PolynomiallyBounded.id hArg).add
    (PolynomiallyBounded.const 1)
  dsimp only [demTime, demGuessTimeFormula]
  exact (((PolynomiallyBounded.const 2).mul
    ((PolynomiallyBounded.const (glueOf encMsg).c).mul
      (hBase.pow (glueOf encMsg).d))).add ht₂).add (PolynomiallyBounded.const 4)

theorem polynomiallyBounded_kemHiddenBitTime (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {kemInLen : ℕ → ℕ} (hkem : PolynomiallyBounded kemInLen)
    (hEnMono : ∀ n k₁ k₂ m₁ m₂, k₁ ≤ k₂ → m₁ ≤ m₂ → hw.tEnc n k₁ m₁ ≤ hw.tEnc n k₂ m₂)
    (hEn : ∀ {f g : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded g →
      PolynomiallyBounded (fun n => hw.tEnc n (f n) (g n)))
    {t₁ t₂ : ℕ → ℕ} (ht₁ : PolynomiallyBounded t₁) (ht₂ : PolynomiallyBounded t₂) :
    PolynomiallyBounded (fun n => hw.kemHiddenBitTime kemInLen n (t₁ n, t₂ n)) := by
  have hte := hw.polynomiallyBounded_kemInLen_tEnc hkem ht₁ hEnMono hEn
  have hl₀ := polynomiallyBounded_encStep PolynomiallyBounded.id hkem
  have hl₁ := polynomiallyBounded_encStep hl₀ ht₁
  have hl₂ : PolynomiallyBounded (fun n => 2 * (2 * (2 * n + 1 + kemInLen n) + 1 + t₁ n) + 2) := by
    growth_poly
  have hl₃ := polynomiallyBounded_encStep hl₂ hte
  have hl₄ := polynomiallyBounded_encStep hl₃ ht₂
  dsimp only [kemHiddenBitTime, kemHiddenBitTimeFormula]; growth_poly

theorem polynomiallyBounded_kemDistTime (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {kemInLen : ℕ → ℕ} (hkem : PolynomiallyBounded kemInLen)
    (hEnMono : ∀ n k₁ k₂ m₁ m₂, k₁ ≤ k₂ → m₁ ≤ m₂ → hw.tEnc n k₁ m₁ ≤ hw.tEnc n k₂ m₂)
    (hEn : ∀ {f g : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded g →
      PolynomiallyBounded (fun n => hw.tEnc n (f n) (g n)))
    {t₁ t₂ : ℕ → ℕ} (ht₁ : PolynomiallyBounded t₁) (ht₂ : PolynomiallyBounded t₂) :
    PolynomiallyBounded (fun n => hw.kemDistTime kemInLen n (t₁ n, t₂ n)) := by
  have hte := hw.polynomiallyBounded_kemInLen_tEnc hkem ht₁ hEnMono hEn
  have hl₀ := polynomiallyBounded_encStep PolynomiallyBounded.id hkem
  have hl₁ := polynomiallyBounded_encStep hl₀ ht₁
  have hl₂ := polynomiallyBounded_encStep hl₁ hte
  dsimp only [kemDistTime, kemDistTimeFormula]; growth_poly

theorem polynomiallyBounded_hybridPkLen (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {kemInLen : ℕ → ℕ} (hkem : PolynomiallyBounded kemInLen) (hKg : PolynomiallyBounded hw.tKg) :
    PolynomiallyBounded (hw.hybridPkLen kemInLen) :=
  hkem.max (hKg.mono (Filter.Eventually.of_forall fun _ => Nat.div_le_self _ _))

theorem polynomiallyBounded_hybridCtLen (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {kemInLen : ℕ → ℕ} {demCtLen : ℕ → ℕ → ℕ}
    (hkem : PolynomiallyBounded kemInLen)
    (hEnMono : ∀ n k₁ k₂ m₁ m₂, k₁ ≤ k₂ → m₁ ≤ m₂ → hw.tEnc n k₁ m₁ ≤ hw.tEnc n k₂ m₂)
    (hEn : ∀ {f g : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded g →
      PolynomiallyBounded (fun n => hw.tEnc n (f n) (g n)))
    (hKg : PolynomiallyBounded hw.tKg) (hEaMono : ∀ n, Monotone (hw.tEncaps n))
    (hEa : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded (fun n => hw.tEncaps n (f n)))
    (hdemCt : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f →
      PolynomiallyBounded (fun n => demCtLen n (f n)))
    {t₁ : ℕ → ℕ} (ht₁ : PolynomiallyBounded t₁) :
    PolynomiallyBounded (fun n => hw.hybridCtLen kemInLen demCtLen n (t₁ n)) := by
  have hte := hw.polynomiallyBounded_kemInLen_tEnc hkem ht₁ hEnMono hEn
  have hdc := hw.polynomiallyBounded_demChooseTime hKg hEaMono hEa ht₁
  have hdct := hdemCt hdc
  dsimp only [hybridCtLen]
  exact ((PolynomiallyBounded.const 2 |>.mul hkem).add hte).max
    (((PolynomiallyBounded.const 2 |>.mul hdc).add hdct).add (PolynomiallyBounded.const 2))

end HybridWithin

/-! ### Section 4: Concrete runtime transfer lemmas -/

private theorem kem_prefix_bounds_of_adv {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {advPkLen kemInLen : ℕ → ℕ} {advCtLen : ℕ → ℕ → ℕ} {n t₁ t₂ : ℕ}
    {T₁ T₂ : ℕ → ℕ → ℕ}
    (hT₁le : ∀ m ≤ advPkLen n, T₁ n m ≤ t₁)
    (hT₂le : ∀ m ≤ 2 * t₁ + advCtLen n t₁ + 2, T₂ n m ≤ t₂)
    (hpk : kemInLen n ≤ advPkLen n)
    (hct : 2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ ≤ advCtLen n t₁)
    {m : ℕ} (hm : m ≤ kemInLen n) :
    natMaxPrefix (T₁ n) m ≤ t₁ ∧
      natMaxPrefix2 (hw.tEnc n) (m / 2) (natMaxPrefix (T₁ n) m) ≤
        natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ ∧
      natMaxPrefix (T₂ n) (2 * natMaxPrefix (T₁ n) m + (2 * m +
        natMaxPrefix2 (hw.tEnc n) (m / 2) (natMaxPrefix (T₁ n) m)) + 2) ≤ t₂ := by
  have hm₁ : natMaxPrefix (T₁ n) m ≤ t₁ := natMaxPrefix_le_of_forall hT₁le (hm.trans hpk)
  have hte : natMaxPrefix2 (hw.tEnc n) (m / 2) (natMaxPrefix (T₁ n) m) ≤
      natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ :=
    natMaxPrefix2_mono (Nat.div_le_div_right hm) hm₁
  have hm₂ : natMaxPrefix (T₂ n) (2 * natMaxPrefix (T₁ n) m + (2 * m +
      natMaxPrefix2 (hw.tEnc n) (m / 2) (natMaxPrefix (T₁ n) m)) + 2) ≤ t₂ :=
    natMaxPrefix_le_of_forall hT₂le (by omega)
  exact ⟨hm₁, hte, hm₂⟩

/-- Concrete KEM hidden-bit reduction runtime for `hybridToKEMHiddenBitDistinguisher`. -/
theorem withinTimeUpTo_hybridToKEMHiddenBitDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {advPkLen kemInLen : ℕ → ℕ} {advCtLen : ℕ → ℕ → ℕ} {n t₁ t₂ : ℕ}
    {adversary : AdversaryOf Msg}
    (hAdv : AdversaryWithinTimeUpTo encMsg advPkLen advCtLen n (t₁, t₂) adversary)
    (hpk : kemInLen n ≤ advPkLen n)
    (hct : 2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ ≤ advCtLen n t₁) :
    Game.WithinTimeUpTo encBool kemInLen n (hw.kemHiddenBitTime kemInLen n (t₁, t₂))
      (hybridToKEMHiddenBitDistinguisher encryptSym adversary) := by
  obtain ⟨⟨T₁, hT₁le, hT₁⟩, T₂, hT₂le, hT₂⟩ := hAdv
  refine ⟨_, fun m hm => ?_, computesInTime_hybridToKEMHiddenBitDistinguisher hw hT₁ hT₂⟩
  obtain ⟨hm₁, hte, hm₂⟩ := kem_prefix_bounds_of_adv hw hT₁le hT₂le hpk hct hm
  exact kemHiddenBitTimeFormula_mono hm hm₁ hte hm₂

/-- Concrete KEM distinguisher runtime for `hybridToKEMDistinguisher encryptSym adversary bit`. -/
theorem withinTimeUpTo_hybridToKEMDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {advPkLen kemInLen : ℕ → ℕ} {advCtLen : ℕ → ℕ → ℕ} {n t₁ t₂ : ℕ}
    {adversary : AdversaryOf Msg}
    (hAdv : AdversaryWithinTimeUpTo encMsg advPkLen advCtLen n (t₁, t₂) adversary)
    (hpk : kemInLen n ≤ advPkLen n)
    (hct : 2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ ≤ advCtLen n t₁)
    (bit : Bool) :
    Game.WithinTimeUpTo encBool kemInLen n (hw.kemDistTime kemInLen n (t₁, t₂))
      (hybridToKEMDistinguisher encryptSym adversary bit) := by
  obtain ⟨⟨T₁, hT₁le, hT₁⟩, T₂, hT₂le, hT₂⟩ := hAdv
  refine ⟨_, fun m hm => ?_, computesInTime_hybridToKEMDistinguisher hw hT₁ hT₂ bit⟩
  obtain ⟨hm₁, hte, hm₂⟩ := kem_prefix_bounds_of_adv hw hT₁le hT₂le hpk hct hm
  exact kemDistTimeFormula_mono hm hm₁ hte hm₂

/-- Concrete DEM adversary runtime for `hybridToDEMAdversary keyGen encaps adversary`. -/
theorem adversaryWithinTimeUpTo_hybridToDEMAdversary {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {advPkLen : ℕ → ℕ} {advCtLen demCtLen : ℕ → ℕ → ℕ} {n t₁ t₂ : ℕ}
    {adversary : AdversaryOf Msg}
    (hAdv : AdversaryWithinTimeUpTo encMsg advPkLen advCtLen n (t₁, t₂) adversary)
    (hkg : hw.tKg n / 2 ≤ advPkLen n)
    (hct : 2 * hw.demChooseTime n t₁ + demCtLen n (hw.demChooseTime n t₁) + 2 ≤ advCtLen n t₁) :
    AdversaryWithinTimeUpTo encMsg (fun _ => 0) demCtLen n (hw.demTime demCtLen n (t₁, t₂))
      (hybridToDEMAdversary keyGen encaps adversary) := by
  obtain ⟨⟨T₁, hT₁le, hT₁⟩, T₂, hT₂le, hT₂⟩ := hAdv
  have hm₁ : natMaxPrefix (T₁ n) (hw.tKg n / 2) ≤ t₁ := natMaxPrefix_le_of_forall hT₁le hkg
  refine ⟨⟨_, fun m hm => ?_, computesInTime_hybridToDEMChoose hw hT₁⟩, ?_⟩
  · have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    exact demChooseTimeFormula_mono le_rfl le_rfl hm₁ le_rfl
  · have hT₂M : ComputesInTime encBool (fun k m => natMaxPrefix (T₂ k) m) (guessPair adversary) :=
      hT₂.mono fun k m => le_natMaxPrefix (T₂ k) m
    have hPre := hT₂M.preprocess (glueOf encMsg).demGuessPrep_spec
    refine ⟨fun k m => 2 * ((glueOf encMsg).c * (2 * k + 1 + m + 1) ^ (glueOf encMsg).d) +
        natMaxPrefix (T₂ k) (m + 2) + 4, fun m hm => ?_, ?_⟩
    · dsimp only [HybridWithin.demTime] at hm hT₂le ⊢
      have hbd : m + 2 ≤ 2 * t₁ + advCtLen n t₁ + 2 := by omega
      have hgm := natMaxPrefix_le_of_forall hT₂le hbd
      dsimp only [HybridWithin.demTime, demGuessTimeFormula]; gcongr
    · have hGuessEq : (fun a : ℕ × List Bool =>
          guessPair adversary (demGuessPrep a).1 (demGuessPrep a).2) =
          (fun a => guessPair (hybridToDEMAdversary keyGen encaps adversary) a.1 a.2) := by
        funext a
        dsimp only [guessPair, demGuessPrep, hybridToDEMAdversary]
        change adversary.guess a.1 (undelimit (delimit (dropDelimited (undelimit a.2)) ++ _))
          (dropDelimited (delimit (dropDelimited (undelimit a.2)) ++ _)) = _
        rw [Encoding.undelimit_delimit_append, Encoding.dropDelimited_delimit_append]
        rfl
      dsimp only [ComputesInTime]
      rw [← hGuessEq]
      refine hPre.mono fun a => ?_
      have hl : (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
        change (delimit (encUnary a.1) ++ a.2).length = _
        rw [List.length_append, Encoding.length_delimit, length_encUnary]
      have hm₂ := natMaxPrefix_mono (f := T₂ a.1) (length_demGuessPrep_snd_le a.1 a.2)
      dsimp only [demGuessPrep] at hm₂ ⊢
      rw [hl]; gcongr

/-! ### Section 5: Concrete IND-CPA KEM–DEM composition -/

/-- Shared premise check establishing KEM and DEM concrete runtime reductions for both IND-CPA
composition variants. -/
private theorem hybrid_indcpa_concrete_within {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {advPkLen : ℕ → ℕ} {advCtLen demCtLen : ℕ → ℕ → ℕ} {n : ℕ} {r : ℕ × ℕ}
    {adversary : AdversaryOf Msg}
    (hkg : hw.tKg n / 2 ≤ advPkLen n)
    (hctDem : 2 * hw.demChooseTime n r.1 + demCtLen n (hw.demChooseTime n r.1) + 2 ≤
      advCtLen n r.1)
    (hAdv : AdversaryWithinTimeUpTo encMsg advPkLen advCtLen n r adversary) :
    AdversaryWithinTimeUpTo encMsg (fun _ => 0) demCtLen n (hw.demTime demCtLen n r)
      (hybridToDEMAdversary keyGen encaps adversary) :=
  adversaryWithinTimeUpTo_hybridToDEMAdversary hw hAdv hkg hctDem

/-- **Finite conditional IND-CPA KEM–DEM resource transfer (`2 * εKem + εDem`)**, concrete form of
[BonehShoup2023], Exercise 11.9(b) (pp. 460–461) with `pk` given in both KEM games. Here `_hkemSupp`
and `_hdemSupp` act as coherence guards ensuring `kemInLen` and `demCtLen` cover actual supported
game inputs (neither appears in the algebraic step itself). Note that `hKem` is bounded only by
transitions (`Game.WithinTimeUpTo encBool kemInLen`) without a description budget (`#5285`,
`#11120`), so a correct KEM can only satisfy `hKem` with non-negligible `εKem`; this is a finite
conditional transfer until `#5285` lands. For uniform asymptotic `INDCPA`, use
`KEMINDCPA.hybrid_indcpa` in `CslibFrontier/Crypto/Computational/Encryption/Hybrid.lean`. -/
theorem hybrid_indistinguishableWithin_two_mul {Msg : Type} {encMsg : Msg ↪ List Bool}
    (keyLen : ℕ → ℕ)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {advPkLen kemInLen : ℕ → ℕ} {advCtLen demCtLen : ℕ → ℕ → ℕ}
    (hpk : ∀ n, kemInLen n ≤ advPkLen n)
    (hkg : ∀ n, hw.tKg n / 2 ≤ advPkLen n)
    (hctKem : ∀ n t₁,
      2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ ≤ advCtLen n t₁)
    (hctDem : ∀ n t₁,
      2 * hw.demChooseTime n t₁ + demCtLen n (hw.demChooseTime n t₁) + 2 ≤ advCtLen n t₁)
    (_hkemSupp : ∀ n, hw.kemChallengeLen keyLen n ≤ kemInLen n)
    (_hdemSupp : ∀ n t₁, hw.demCiphertextLen keyLen n t₁ ≤ demCtLen n (hw.demChooseTime n t₁))
    {εKem : ℕ → ℕ → ℝ≥0} {εDem : ℕ → ℕ × ℕ → ℝ≥0}
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemRealGame keyGen encaps D n).eval)
      (fun D n => (kemIdealGame keyLen keyGen encaps D n).eval)
      (Game.WithinTimeUpTo encBool kemInLen) εKem)
    (hDem : Game.IndistinguishableWithin
      (fun B n => (demKeyGame keyLen encryptSym B false n).eval)
      (fun B n => (demKeyGame keyLen encryptSym B true n).eval)
      (AdversaryWithinTimeUpTo encMsg (fun _ => 0) demCtLen) εDem) :
    Game.IndistinguishableWithin
      (fun adversary n => (game keyGen (hybridEncrypt encaps encryptSym) adversary false n).eval)
      (fun adversary n => (game keyGen (hybridEncrypt encaps encryptSym) adversary true n).eval)
      (AdversaryWithinTimeUpTo encMsg advPkLen advCtLen)
      (fun n r => 2 * εKem n (hw.kemHiddenBitTime kemInLen n r) +
        εDem n (hw.demTime demCtLen n r)) := by
  intro n r adversary hAdv
  have hKemBd := hKem n (hw.kemHiddenBitTime kemInLen n r) _
    (withinTimeUpTo_hybridToKEMHiddenBitDistinguisher hw hAdv (hpk n) (hctKem n r.1))
  have hDemBd := hDem n (hw.demTime demCtLen n r) _
    (hybrid_indcpa_concrete_within hw (hkg n) (hctDem n r.1) hAdv)
  exact (advantage_hybridGame_le_two_mul keyLen keyGen encaps encryptSym adversary n).trans
    (by dsimp only at hKemBd hDemBd ⊢; gcongr)

/-- Conditional reduction step (helper, not a security theorem): transfers an unrestricted
concrete `game` IND-CPA bound on `adversary.restrict valid` to `gameOn valid` on `adversary`.
This helper takes an `AdversaryWithinTimeUpTo` witness directly on `adversary.restrict valid`;
for uniform asymptotic `INDCPAOn` security, use `KEMINDCPA.hybrid_indcpaOn` in
`CslibFrontier/Crypto/Computational/Encryption/Hybrid.lean`. -/
theorem hybrid_indistinguishableWithin_restrict_of_reduction_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    {Resource : Type*} {Within : ℕ → Resource → AdversaryOf Msg → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hUnrest : Game.IndistinguishableWithin
      (fun adversary n => (game keyGen encrypt adversary false n).eval)
      (fun adversary n => (game keyGen encrypt adversary true n).eval)
      Within ε) :
    Game.IndistinguishableWithin
      (fun adversary n => (gameOn valid keyGen encrypt adversary false n).eval)
      (fun adversary n => (gameOn valid keyGen encrypt adversary true n).eval)
      (fun n r adversary => Within n r (adversary.restrict valid)) ε := by
  intro n r adversary hW
  have hRed := hUnrest n r (adversary.restrict valid) hW
  simpa only [← eval_game_restrict valid keyGen encrypt adversary _ n] using hRed

/-- Information-theoretic OTP DEM concrete specialization (`demError = 0` unconditionally for
`otpKeyWordEncrypt keyLen`), paired with the finite conditional KEM resource transfer
`hybrid_indistinguishableWithin_two_mul`. Here `hkemSupp` and `hdemSupp` serve as input-length
coherence guards, and `hKem` carries the same transition-only `#5285` / `#11120` caveat: `εKem`
cannot be negligible under `Game.WithinTimeUpTo encBool kemInLen` until description budgets land.
-/
theorem hybrid_otpWord_indistinguishableWithin (keyLen : ℕ → ℕ)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hw : HybridWithin encBits keyGen encaps (otpKeyWordEncrypt keyLen))
    {advPkLen kemInLen : ℕ → ℕ} {demCtLen advCtLen : ℕ → ℕ → ℕ}
    (hpk : ∀ n, kemInLen n ≤ advPkLen n)
    (hkg : ∀ n, hw.tKg n / 2 ≤ advPkLen n)
    (hctKem : ∀ n t₁,
      2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ ≤ advCtLen n t₁)
    (hctDem : ∀ n t₁,
      2 * hw.demChooseTime n t₁ + demCtLen n (hw.demChooseTime n t₁) + 2 ≤ advCtLen n t₁)
    (hkemSupp : ∀ n, hw.kemChallengeLen keyLen n ≤ kemInLen n)
    (hdemSupp : ∀ n t₁, hw.demCiphertextLen keyLen n t₁ ≤ demCtLen n (hw.demChooseTime n t₁))
    {εKem : ℕ → ℕ → ℝ≥0}
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemRealGame keyGen encaps D n).eval)
      (fun D n => (kemIdealGame keyLen keyGen encaps D n).eval)
      (Game.WithinTimeUpTo encBool kemInLen) εKem) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        (game keyGen (hybridEncrypt encaps (otpKeyWordEncrypt keyLen)) adversary false n).eval)
      (fun adversary n =>
        (game keyGen (hybridEncrypt encaps (otpKeyWordEncrypt keyLen)) adversary true n).eval)
      (AdversaryWithinTimeUpTo encBits advPkLen advCtLen)
      (fun n r => 2 * εKem n (hw.kemHiddenBitTime kemInLen n r)) := by
  have hDem : Game.IndistinguishableWithin
      (fun B n => (demKeyGame keyLen (otpKeyWordEncrypt keyLen) B false n).eval)
      (fun B n => (demKeyGame keyLen (otpKeyWordEncrypt keyLen) B true n).eval)
      (AdversaryWithinTimeUpTo encBits (fun _ => 0) demCtLen) (fun _ _ => 0) := by
    intro n _ adversary _
    dsimp only
    rw [eval_demKeyGame_otpKeyWordEncrypt_false_eq_true keyLen n adversary,
      Game.advantage_self]
  simpa only [add_zero] using
    hybrid_indistinguishableWithin_two_mul keyLen hw hpk hkg hctKem hctDem hkemSupp hdemSupp
      hKem hDem

/-! ### Section 6: Concrete IND-CCA2 query bounds and conditional reduction helper -/

/-- Named two-stage decryption-query budget for `WordCCA2Adversary`. -/
structure CCA2QueryBudget where
  /-- Phase-1 decryption-query budget (`adversary.choose n pk`). -/
  chooseQueries : ℕ
  /-- Phase-2 decryption-query budget (`adversary.guess n state ct`). -/
  guessQueries : ℕ

/-- Named CCA2 reduction-side resource budget pairing constructed KEM/DEM reduction oracle
runtimes with the outer `WordCCA2Adversary`'s phase-1 and phase-2 decryption-query limits. -/
structure CCA2ReductionBudget where
  /-- Oracle halting step bound on `hybridToKEMCCAHiddenBit`. -/
  kemTime : ℕ
  /-- Oracle halting step bound on `hybridToOneTimeCCAAdversary`. -/
  demTime : ℕ
  /-- Phase-1 decryption-query limit on the outer `WordCCA2Adversary`. -/
  chooseQueries : ℕ
  /-- Phase-2 decryption-query limit on the outer `WordCCA2Adversary`. -/
  guessQueries : ℕ

/-- Concrete two-stage decryption-query budget for `WordCCA2Adversary` at security parameter `n`. -/
@[expose] def CCA2WithinQueries (n : ℕ) (q : CCA2QueryBudget)
    (adversary : WordCCA2Adversary) : Prop :=
  (∀ pk, (adversary.choose n pk).IsQueryBounded q.chooseQueries) ∧
    ∀ state ct, (adversary.guess n state ct).IsQueryBounded q.guessQueries

/-- Reduction-side CCA2 resource predicate combining `Game.WithinOracleTimeUpTo` on
`hybridToKEMCCAHiddenBit` (with `kemInLen`), `Game.WithinOracleTime` on
`hybridToOneTimeCCAAdversary`, and `CCA2WithinQueries` on the outer `WordCCA2Adversary`. -/
@[expose] def CCA2WithinReduction (E : SymmetricCipher) (ctSpace : ℕ → List Bool → Bool)
    (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ) (kemInLen : ℕ → ℕ)
    (n : ℕ) (r : CCA2ReductionBudget) (adversary : WordCCA2Adversary) : Prop :=
  Game.WithinOracleTimeUpTo encBool kemInLen n r.kemTime
      (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) ∧
    Game.WithinOracleTime encBool n r.demTime
      (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps decaps ctBound decBound adversary) ∧
    CCA2WithinQueries n ⟨r.chooseQueries, r.guessQueries⟩ adversary

private theorem isQueryBounded_hybridKEMCCAHandler (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool) (decBound : ℕ → List Bool → ℕ)
    (n : ℕ) (key ctK : List Bool) (req : Unit × List Bool) :
    (hybridKEMCCAHandler E ctSpace F decBound n key ctK req).IsQueryBounded 1 := by
  dsimp only [hybridKEMCCAHandler]
  split_ifs
  · exact .pure _ 1
  · have hQ : (List.take (decBound n (undelimit req.2)) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), undelimit req.2)).IsQueryBounded 1 := by
      dsimp only [ProbOracleComp.IsQueryBounded]
      rw [OracleComp.isCostBounded_map_iff]
      exact ProbOracleComp.IsQueryBounded.query ((), undelimit req.2)
    exact OracleComp.IsCostBounded.bind hQ (fun _ => .pure _ 0)
  · exact .pure _ 1

private theorem isQueryBounded_hybridDEMHandler (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decBound : ℕ → List Bool → ℕ) (n : ℕ) (sk ctK : List Bool) (req : Unit × List Bool) :
    (hybridDEMHandler E ctSpace decaps decBound n sk ctK req).IsQueryBounded 1 := by
  dsimp only [hybridDEMHandler]
  split_ifs
  · dsimp only [ProbOracleComp.IsQueryBounded]
    rw [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query (true, dropDelimited req.2)
  · exact .pure _ 1
  · exact .pure _ 1

/-- `hybridToKEMCCAHiddenBit` forwards at most `q.chooseQueries + q.guessQueries` KEM
decapsulation queries on every challenge input when `CCA2WithinQueries n q adversary` holds. -/
theorem isQueryBounded_hybridToKEMCCAHiddenBit (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool) (decBound : ℕ → List Bool → ℕ)
    {adversary : WordCCA2Adversary} {n : ℕ} {q : CCA2QueryBudget}
    (hQ : CCA2WithinQueries n q adversary) (inp : List Bool) :
    (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary n inp).IsQueryBounded
      (q.chooseQueries + q.guessQueries) := by
  have hH := isQueryBounded_hybridKEMCCAHandler E ctSpace F decBound n
    (F n (undelimit (dropDelimited inp))) (dropDelimited (dropDelimited inp))
  dsimp only [hybridToKEMCCAHiddenBit, hybridToKEMCCA, hybridKEMCCAContinuation]
  have h1 := ProbOracleComp.IsQueryBounded.simulate hH (hQ.1 (undelimit inp))
  have hCont : ∀ (bit : Bool) (choice : ChoiceOut (List Bool)),
      (if ((ChoiceOut.msg₀ choice).length == n && (ChoiceOut.msg₁ choice).length == n) = true then
        do
        let ctD ← ProbOracleComp.sample (E.encrypt n (F n (undelimit (dropDelimited inp)))
          (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice))
        let ct := encProd encBits encBits (dropDelimited (dropDelimited inp), ctD)
        ProbOracleComp.simulate (fun req : Unit × List Bool => if (req.2 == ct) = true then pure []
          else hybridKEMCCAHandler E ctSpace F decBound n
            (F n (undelimit (dropDelimited inp))) (dropDelimited (dropDelimited inp)) req)
          (adversary.guess n (ChoiceOut.state choice) ct)
      else pure false).IsQueryBounded q.guessQueries := by
    intro bit choice
    by_cases hc :
        ((ChoiceOut.msg₀ choice).length == n && (ChoiceOut.msg₁ choice).length == n) = true
    · simp only [hc, ↓reduceIte]
      have hS := ProbOracleComp.IsQueryBounded.sample
        (spec := fun _ : Unit × List Bool => List Bool)
        (E.encrypt n (F n (undelimit (dropDelimited inp)))
          (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice))
      have hG : ∀ ctD : List Bool, (ProbOracleComp.simulate
          (fun req : Unit × List Bool => if (req.2 == encProd encBits encBits
              (dropDelimited (dropDelimited inp), ctD)) = true then pure []
            else hybridKEMCCAHandler E ctSpace F decBound n
              (F n (undelimit (dropDelimited inp))) (dropDelimited (dropDelimited inp)) req)
          (adversary.guess n (ChoiceOut.state choice)
            (encProd encBits encBits (dropDelimited (dropDelimited inp), ctD)))).IsQueryBounded
          q.guessQueries := fun ctD =>
        ProbOracleComp.IsQueryBounded.simulate
          (fun req => by split_ifs <;> [exact .pure _ 1; exact hH req]) (hQ.2 _ _)
      rw [← Nat.zero_add q.guessQueries]
      exact OracleComp.IsCostBounded.bind hS hG
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact .pure false q.guessQueries
  have hSamp := ProbOracleComp.IsQueryBounded.sample
    (spec := fun _ : Unit × List Bool => List Bool) ($ᵗ Bool)
  rw [← Nat.zero_add (q.chooseQueries + q.guessQueries)]
  refine OracleComp.IsCostBounded.bind hSamp fun bit => ?_
  rw [← Nat.add_zero (q.chooseQueries + q.guessQueries)]
  exact OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.bind h1 (hCont bit))
    (fun _ => .pure _ 0)

/-- `hybridToOneTimeCCAAdversary` makes at most `q.chooseQueries + q.guessQueries + 1` oracle
queries (`+ 1` for the encryption challenge query) under `CCA2WithinQueries n q adversary`. -/
theorem isQueryBounded_hybridToOneTimeCCAAdversary (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    {adversary : WordCCA2Adversary} {n : ℕ} {q : CCA2QueryBudget}
    (hQ : CCA2WithinQueries n q adversary) (inp : List Bool) :
    (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps decaps ctBound decBound
      adversary n inp).IsQueryBounded (q.chooseQueries + q.guessQueries + 1) := by
  dsimp only [hybridToOneTimeCCAAdversary, hybridDEMContinuation]
  rw [← Nat.zero_add (q.chooseQueries + q.guessQueries + 1)]
  refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample (keyGen n))
    fun keys => ?_
  rw [← Nat.zero_add (q.chooseQueries + q.guessQueries + 1)]
  refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample (encaps n keys.1))
    fun encapsulated => ?_
  have h1 := ProbOracleComp.IsQueryBounded.simulate
    (isQueryBounded_hybridDEMHandler E ctSpace decaps decBound n keys.2 encapsulated.2)
    (hQ.1 keys.1)
  have hRest : ∀ choice : ChoiceOut (List Bool),
      (if ((ChoiceOut.msg₀ choice).length == n && (ChoiceOut.msg₁ choice).length == n) = true then
        do
        let ct ← List.take (ctBound n) <$> ProbOracleComp.query
          (false, encProd encBits encBits (ChoiceOut.msg₀ choice, ChoiceOut.msg₁ choice))
        ProbOracleComp.simulate
          (hybridDEMHandler E ctSpace decaps decBound n keys.2 encapsulated.2)
          (adversary.guess n (ChoiceOut.state choice)
            (encProd encBits encBits (encapsulated.2, ct)))
      else pure false).IsQueryBounded (q.guessQueries + 1) := by
    intro choice
    split_ifs
    · have hChal : (List.take (ctBound n) <$> ProbOracleComp.query
          (spec := fun _ : Bool × List Bool => List Bool) (false, encProd encBits encBits
            (ChoiceOut.msg₀ choice, ChoiceOut.msg₁ choice))).IsQueryBounded 1 := by
        dsimp only [ProbOracleComp.IsQueryBounded]
        rw [OracleComp.isCostBounded_map_iff]
        exact ProbOracleComp.IsQueryBounded.query _
      have h2 := fun ct : List Bool => ProbOracleComp.IsQueryBounded.simulate
        (isQueryBounded_hybridDEMHandler E ctSpace decaps decBound n keys.2 encapsulated.2)
        (hQ.2 (ChoiceOut.state choice) (encProd encBits encBits (encapsulated.2, ct)))
      rw [Nat.add_comm q.guessQueries 1]
      exact OracleComp.IsCostBounded.bind hChal h2
    · exact .pure false (q.guessQueries + 1)
  rw [show q.chooseQueries + q.guessQueries + 1 = q.chooseQueries + (q.guessQueries + 1) by omega]
  exact OracleComp.IsCostBounded.bind h1 hRest

private theorem advantage_hybridCCA_le_kem_dem (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    (adversary : WordCCA2Adversary) (n : ℕ) {bKem bDem : ℝ≥0}
    (hlaw : PMF.map (F n) (BitString.uniformList (keyLen n)) = (E.keyGen n).eval)
    (hcorrect : ∀ keys ∈ (keyGen n).eval.support,
      ∀ kc ∈ (encaps n keys.1).eval.support, decaps n keys.2 kc.2 = some kc.1)
    (hbound : ∀ keys ∈ (keyGen n).eval.support, ∀ ct,
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits
        (decaps n keys.2 ct)).length ≤ decBound n ct)
    (hct : E.CiphertextLengthLE n (ctBound n))
    (hdec : ∀ k ∈ (E.keyGen n).eval.support, ∀ ct,
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits
        (E.decrypt n k ct)).length ≤ decBound n ct)
    (hKemBd : Game.advantage
      (kemCCARealGame ctSpace keyGen encaps decaps
        (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n).eval
      (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps
        (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n).eval ≤ bKem)
    (hDemBd : Game.advantage
      (E.ccaOneTimeGame
        (hybridToOneTimeCCAAdversary E ctSpace keyGen
          (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk)
          (fun n sk ct => Option.map (F n) (decaps n sk ct)) ctBound decBound adversary)
        false n).eval
      (E.ccaOneTimeGame
        (hybridToOneTimeCCAAdversary E ctSpace keyGen
          (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk)
          (fun n sk ct => Option.map (F n) (decaps n sk ct)) ctBound decBound adversary)
        true n).eval ≤ bDem) :
    let encaps' := fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk
    let decaps' := fun n sk ct => Option.map (F n) (decaps n sk ct)
    Game.advantage (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n) encBits keyGen
      (hybridEncrypt encaps' E.encrypt) (hybridDecrypt ctSpace decaps' E.decrypt)
      adversary false n).eval
      (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n) encBits keyGen
      (hybridEncrypt encaps' E.encrypt) (hybridDecrypt ctSpace decaps' E.decrypt)
      adversary true n).eval ≤ 2 * bKem + bDem := by
  intro encaps' decaps'
  have hDem0 := eval_hybridDEMGame E ctSpace keyGen encaps' decaps' ctBound decBound adversary
    false n hct hdec
  have hDem1 := eval_hybridDEMGame E ctSpace keyGen encaps' decaps' ctBound decBound adversary
    true n hct hdec
  have h2mul := advantage_hybridCCA_le_two_mul E ctSpace keyLen F keyGen encaps decaps decBound
    adversary n hlaw hcorrect hbound
  dsimp only [encaps', decaps'] at hDem0 hDem1 h2mul ⊢
  rw [hDem0, hDem1] at h2mul
  exact h2mul.trans (by gcongr)

/-- Finite conditional IND-CCA2 query-budget transfer ([BonehShoup2023], Section 12.1, p. 476;
Exercise 12.5(a), p. 513): under `CCA2WithinQueries`, maps query budgets to
`q.chooseQueries + q.guessQueries` KEM decapsulation queries and `q.chooseQueries + q.guessQueries
+ 1` DEM queries (the KEM CCA games pass `pk` in both worlds). Because query-only premises allow
unbounded runtime, `hKem` is satisfiable only with non-negligible `εKem` for any correct CCA KEM
(`#5285`, `#11120`); this is a finite query-budget transfer rather than a standalone concrete
computational security theorem. -/
theorem hybridCCA_indistinguishableWithin_queries (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    (hlaw : ∀ n, PMF.map (F n) (BitString.uniformList (keyLen n)) = (E.keyGen n).eval)
    (hcorrect : ∀ n, ∀ keys ∈ (keyGen n).eval.support,
      ∀ kc ∈ (encaps n keys.1).eval.support, decaps n keys.2 kc.2 = some kc.1)
    (hbound : ∀ n, ∀ keys ∈ (keyGen n).eval.support, ∀ ct,
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits
        (decaps n keys.2 ct)).length ≤ decBound n ct)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (hdec : ∀ n, ∀ k ∈ (E.keyGen n).eval.support, ∀ ct,
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits
        (E.decrypt n k ct)).length ≤ decBound n ct)
    {εKem εDem : ℕ → ℕ → ℝ≥0}
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemCCARealGame ctSpace keyGen encaps decaps D n).eval)
      (fun D n => (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps D n).eval)
      (fun n q D => ∀ inp, (D n inp).IsQueryBounded q) εKem)
    (hDem : Game.IndistinguishableWithin
      (fun D n => (E.ccaOneTimeGame D false n).eval)
      (fun D n => (E.ccaOneTimeGame D true n).eval)
      (fun n q D => (D n []).IsQueryBounded q) εDem) :
    let encaps' := fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk
    let decaps' := fun n sk ct => Option.map (F n) (decaps n sk ct)
    Game.IndistinguishableWithin
      (fun adversary n => (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n)
        encBits keyGen (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary false n).eval)
      (fun adversary n => (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n)
        encBits keyGen (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary true n).eval)
      CCA2WithinQueries
      (fun n q => 2 * εKem n (q.chooseQueries + q.guessQueries) +
        εDem n (q.chooseQueries + q.guessQueries + 1)) := by
  intro encaps' decaps' n q adversary hQ
  exact advantage_hybridCCA_le_kem_dem E ctSpace keyLen F keyGen encaps decaps ctBound decBound
    adversary n (hlaw n) (hcorrect n) (hbound n) (hct n) (hdec n)
    (hKem n (q.chooseQueries + q.guessQueries) _
      (isQueryBounded_hybridToKEMCCAHiddenBit E ctSpace F decBound hQ))
    (hDem n (q.chooseQueries + q.guessQueries + 1) _
      (isQueryBounded_hybridToOneTimeCCAAdversary E ctSpace keyGen encaps' decaps'
        ctBound decBound hQ []))

/-- Conditional reduction step (helper, not a security theorem): given `CCA2WithinReduction`
(bounding `hybridToKEMCCAHiddenBit` and `hybridToOneTimeCCAAdversary` oracle runtimes together
with the outer `WordCCA2Adversary`'s query counts), transfers concrete `(kemTime, q_k)` KEM CCA
and `(demTime, q_d)` DEM CCA bounds to the hybrid CCA2 game. For uniform asymptotic `INDCCA2On`
security, use `hybrid_indcca2On` in
`CslibFrontier/Crypto/Computational/Encryption/Hybrid/CompositionCCA.lean`. -/
theorem hybridCCA_indistinguishableWithin_of_reduction_le (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ) (kemInLen : ℕ → ℕ)
    (hlaw : ∀ n, PMF.map (F n) (BitString.uniformList (keyLen n)) = (E.keyGen n).eval)
    (hcorrect : ∀ n, ∀ keys ∈ (keyGen n).eval.support,
      ∀ kc ∈ (encaps n keys.1).eval.support, decaps n keys.2 kc.2 = some kc.1)
    (hbound : ∀ n, ∀ keys ∈ (keyGen n).eval.support, ∀ ct,
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits
        (decaps n keys.2 ct)).length ≤ decBound n ct)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (hdec : ∀ n, ∀ k ∈ (E.keyGen n).eval.support, ∀ ct,
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits
        (E.decrypt n k ct)).length ≤ decBound n ct)
    {εKem εDem : ℕ → ℕ × ℕ → ℝ≥0}
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemCCARealGame ctSpace keyGen encaps decaps D n).eval)
      (fun D n => (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps D n).eval)
      (fun n r D => Game.WithinOracleTimeUpTo encBool kemInLen n r.1 D ∧
        ∀ inp, (D n inp).IsQueryBounded r.2) εKem)
    (hDem : Game.IndistinguishableWithin
      (fun D n => (E.ccaOneTimeGame D false n).eval)
      (fun D n => (E.ccaOneTimeGame D true n).eval)
      (Game.WithinTimeAndQueries encBool) εDem) :
    let encaps' := fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk
    let decaps' := fun n sk ct => Option.map (F n) (decaps n sk ct)
    Game.IndistinguishableWithin
      (fun adversary n => (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n)
        encBits keyGen (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary false n).eval)
      (fun adversary n => (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n)
        encBits keyGen (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary true n).eval)
      (fun n r adversary =>
        CCA2WithinReduction E ctSpace F keyGen
          (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk)
          (fun n sk ct => Option.map (F n) (decaps n sk ct)) ctBound decBound kemInLen
          n r adversary)
      (fun n r => 2 * εKem n (r.kemTime, r.chooseQueries + r.guessQueries) +
        εDem n (r.demTime, r.chooseQueries + r.guessQueries + 1)) := by
  intro encaps' decaps' n r adversary ⟨hKemT, hDemT, hQ⟩
  exact advantage_hybridCCA_le_kem_dem E ctSpace keyLen F keyGen encaps decaps ctBound decBound
    adversary n (hlaw n) (hcorrect n) (hbound n) (hct n) (hdec n)
    (hKem n (r.kemTime, r.chooseQueries + r.guessQueries) _
      ⟨hKemT, isQueryBounded_hybridToKEMCCAHiddenBit E ctSpace F decBound hQ⟩)
    (hDem n (r.demTime, r.chooseQueries + r.guessQueries + 1) _
      ⟨hDemT, isQueryBounded_hybridToOneTimeCCAAdversary E ctSpace keyGen encaps' decaps'
        ctBound decBound hQ []⟩)

end Cslib.Crypto.Encryption
