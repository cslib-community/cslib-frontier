/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunLog
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-!
# Accountable and Private Threshold Signatures

This module formalizes **Accountable Threshold Signatures (`ATS`)** and **Private Threshold
Signatures (`PTS`)** from [BonehShoup2023], Section 22.2.5 ("Accountability versus privacy";
see `## Scope` for issue `#5684` locators):

* **Threshold signature schemes (`ThresholdScheme`)**: non-interactive threshold signing over
  `Fin n` parties and a monotone `AccessStructure (Fin n)` (specializing to `(t, n)` threshold via
  `AccessStructure.threshold (Fin n) t`), with probabilistic `keyGen`, `shareSign`, `combine`,
  deterministic `verify`, coalition execution `signCoalition`, `Correct`, and static-corruption
  threshold unforgeability (`unforgeExperiment`, `unforgeFreshExperiment`).
* **Accountable threshold signatures (`AccountableScheme`, Definition 22.8)**: extends
  `ThresholdScheme` with a deterministic tracing algorithm `trace : PK → M → Sig →
  Option (Finset (Fin n))`, together with `TraceSound` (every valid signature traces to an
  authorized coalition), `TraceCorrect` (signing by authorized `S` traces to `some S`), and
  `TraceSubsetCorrect` (signing by authorized `S` traces to an authorized subset `S' ⊆ S`).
* **Victim-framing security (Attack Game 22.3 and Definition 22.9)**: `victimFramingExperiment`
  (single statically chosen victim `v`, corrupting `Finset.univ.erase v` and giving the adversary a
  partial-signing oracle for `v`) and `multiVictimFramingExperiment` (arbitrary static corrupt
  coalition `corrupt`, winning if `trace` blames an uncorrupted party `v ∉ corrupt` who never
  signed `m`), with asymptotic `AccountableFamily.Accountable`.
* **Private threshold signatures (Attack Game 22.4 and Definition 22.10)**: `privacyExperiment`
  (static corruption of an unauthorized coalition `corrupt`, adaptive partial-signing queries for
  `i ∉ corrupt`, and adaptive challenge coalition-signing queries `(m, S₀, S₁)` answered under `S_b`
  when both coalitions are authorized), single-challenge specialization
  `singlePrivacyExperiment`, and asymptotic `ThresholdFamily.Private`.

## Scope

This module models the typed program-level syntax, attack games, and asymptotic family
definitions for Accountable and Private Threshold Signatures from [BonehShoup2023], Section 22.2.5
(Definitions 22.8–22.10 and Attack Games 22.3–22.4; locators printed pp. 939–942 / PDF pp. 953–956
per issue `#5684`, not independently checked verbatim against a local PDF), together with generic
structural implications and separations. Interactive threshold signing protocols, the concrete BLS
accountable threshold signature scheme of Section 22.2.6, and uniform Turing-machine
`IsPPT`/`IsOraclePPT` efficiency certificates are left open under issue `#5684`.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.ThresholdScheme`, `ThresholdScheme.signCoalition`,
  `ThresholdScheme.Correct`, `ThresholdScheme.unforgeExperiment`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdScheme.unforgeFreshExperiment`: threshold signature
  schemes and unforgeability.
* `Cslib.Crypto.Protocols.Threshold.AccountableScheme`, `AccountableScheme.TraceSound`,
  `AccountableScheme.TraceCorrect`, `AccountableScheme.TraceSubsetCorrect`: accountable threshold
  signature schemes ([BonehShoup2023], Definition 22.8).
* `Cslib.Crypto.Protocols.Threshold.AccountableScheme.VictimFramingAdversary`,
  `AccountableScheme.victimFramingExperiment`,
  `AccountableScheme.multiVictimFramingExperiment`: Attack Game 22.3 in both single-victim and
  general-coalition forms.
* `Cslib.Crypto.Protocols.Threshold.PrivacyAdversary`,
  `ThresholdScheme.privacyExperiment`,
  `Cslib.Crypto.Protocols.Threshold.SinglePrivacyAdversary`,
  `ThresholdScheme.singlePrivacyExperiment`: Attack Game 22.4.
* `Cslib.Crypto.Protocols.Threshold.AccountableScheme.tagCoalition`: coalition-tagging ATS wrapper.
* `Cslib.Crypto.Protocols.Threshold.ThresholdFamily`,
  `Cslib.Crypto.Protocols.Threshold.AccountableFamily`,
  `AccountableFamily.Accountable`,
  `ThresholdFamily.Private`: asymptotic security definitions ([BonehShoup2023], Definitions 22.9
  and 22.10).

## Main results

* `Cslib.Crypto.Protocols.Threshold.AccountableScheme.traceCorrect_implies_correct`,
  `AccountableScheme.traceCorrect_implies_traceSubsetCorrect`: basic implications from
  `TraceCorrect`.
* `Cslib.Crypto.Protocols.Threshold.AccountableScheme.eval_multiVictimFraming_toCorrupt`,
  `AccountableScheme.exists_succProbability_multiVictimFraming_le`: equivalence (up to factor `n`)
  between single-victim and multi-victim framing games.
* `Cslib.Crypto.Protocols.Threshold.AccountableScheme.succProbability_unforge_le_multiVictim`,
  `AccountableScheme.exists_succProbability_unforge_le_card_mul`,
  `Cslib.Crypto.Protocols.Threshold.AccountableFamily.unforgeable_of_victimFraming_unbounded`:
  trace soundness plus victim-framing security implies threshold unforgeability.
* `Cslib.Crypto.Protocols.Threshold.ThresholdScheme.privacyAdvantage_eq_zero_of_coalitionIndep`,
  `ThresholdScheme.privacyAdvantage_eq_zero_of_all`: coalition-independent signing distributions
  and `n`-out-of-`n` schemes achieve advantage `0` in Attack Game 22.4.
* `Cslib.Crypto.Protocols.Threshold.AccountableScheme.privacyAdvantage_traceSubsetAdversary_eq_one`,
  `AccountableScheme.exists_privacyAdvantage_eq_one_of_threshold`,
  `Cslib.Crypto.Protocols.Threshold.AccountableFamily.not_subsetPrivate_of_threshold`:
  **accountability vs. privacy separation**: any nontrivial subset-trace-correct `(t, n)` ATS with
  `1 ≤ t < n` yields a distinguisher with advantage `1` in Attack Game 22.4, refuting `PTS`.
* `Cslib.Crypto.Protocols.Threshold.AccountableScheme.succProbability_victimFraming_eq_one_of`,
  `AccountableScheme.succProbability_victimFraming_eq_zero_of`: boundary refutation and necessity
  of `TraceSound`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 22.2.5 (Definitions 22.8–22.10, Attack Games 22.3–22.4; printed pp. 939–942 /
  PDF pp. 953–956 per issue `#5684`, not independently checked against a local PDF).
-/

public section

namespace Cslib.Crypto.Protocols.Threshold

open Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Cslib.Probability
open scoped ENNReal NNReal

section BaseScheme

/-- A non-interactive threshold signature scheme over `n` parties (`Fin n`) with monotone
`access : AccessStructure (Fin n)`, public keys `PK`, per-party secret shares `SK`, messages `M`,
partial signatures `PartSig`, and combined signatures `Sig` ([BonehShoup2023], Sections 22.2.1
and 22.2.5). -/
structure ThresholdScheme (n : ℕ) (PK SK M PartSig Sig : Type) where
  /-- Monotone access structure specifying authorized signing coalitions (e.g.
  `AccessStructure.threshold (Fin n) t`). -/
  access : AccessStructure (Fin n)
  /-- Key generation sampling `(pk, sk)` where `sk i` is party `i`'s secret share. -/
  keyGen : ProbComp (PK × (Fin n → SK))
  /-- Partial signing algorithm invoked by a single party on its secret share and message. -/
  shareSign : SK → M → ProbComp PartSig
  /-- Combiner taking `pk`, `m`, coalition `S`, and its partial signatures to `some σ` or
  `none`. -/
  combine : PK → M → (S : Finset (Fin n)) → ((i : S) → PartSig) → ProbComp (Option Sig)
  /-- Deterministic verification predicate on `(pk, m, σ)`. -/
  verify : PK → M → Sig → Bool

namespace ThresholdScheme

variable {n : ℕ} {PK SK M PartSig Sig : Type}

/-- Honest coalition signing: every party in `S` generates a partial signature on `m` with fresh
coins, and `combine` produces the resulting signature (or `none`). -/
@[expose] def signCoalition (T : ThresholdScheme n PK SK M PartSig Sig)
    (pk : PK) (sk : Fin n → SK) (S : Finset (Fin n)) (m : M) : ProbComp (Option Sig) := do
  let shares ← OracleComp.piRestrict (α := fun _ => PartSig) S
    (fun i => T.shareSign (sk i.val) m)
  T.combine pk m S shares

/-- Threshold correctness: for every supported `(pk, sk)`, authorized coalition `S`, and message
`m`, every output of `signCoalition` succeeds (`some σ`) and is accepted by `verify`. -/
@[expose] def Correct (T : ThresholdScheme n PK SK M PartSig Sig) : Prop :=
  ∀ pk sk, (pk, sk) ∈ (ProbComp.eval T.keyGen).support →
    ∀ S, T.access.authorized S → ∀ m,
      ∀ optSig ∈ (ProbComp.eval (T.signCoalition pk sk S m)).support,
        ∃ σ, optSig = some σ ∧ T.verify pk m σ = true

/-- A static-corruption adversary choosing a corrupted subset `corrupt` of parties and interacting
with a partial-signing oracle for `(i, m)` before outputting a candidate forgery `(m, σ)`. -/
structure CorruptAdversary (n : ℕ) (PK SK M PartSig Sig : Type) where
  /-- Statically corrupted coalition of parties. -/
  corrupt : Finset (Fin n)
  /-- Adversarial program receiving `pk`, the corrupted parties' shares, and oracle access to
  partial signing, outputting `(m, σ)`. -/
  run : PK → ((i : corrupt) → SK) →
    ProbOracleComp (fun _ : Fin n × M => Option PartSig) (M × Sig)

/-- Partial-signing oracle for static corruption `corrupt`: refuses queries inside `corrupt` with
`none` and returns `some <$> T.shareSign (sk i) m` for uncorrupted `i ∉ corrupt`. -/
@[expose] def corruptSigningOracle (T : ThresholdScheme n PK SK M PartSig Sig)
    (sk : Fin n → SK) (corrupt : Finset (Fin n)) (q : Fin n × M) : ProbComp (Option PartSig) :=
  if q.fst ∈ corrupt then pure none else some <$> T.shareSign (sk q.fst) q.snd

/-- Uncorrupted parties that were queried for a partial signature on `m` in `log`. -/
@[expose] def queriedHonestParties [DecidableEq M] (corrupt : Finset (Fin n)) (m : M)
    (log : List ((Fin n × M) × Option PartSig)) : Finset (Fin n) :=
  Finset.univ.filter fun i => i ∉ corrupt ∧ (i, m) ∈ log.map Prod.fst

/-- Winning condition for static-corruption threshold unforgeability: `σ` verifies on `m`, and
`corrupt ∪ queriedHonestParties corrupt m log` is still unauthorized. -/
@[expose] def unforgeWin (T : ThresholdScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] [DecidableEq M]
    (corrupt : Finset (Fin n)) (pk : PK) (m : M) (σ : Sig)
    (log : List ((Fin n × M) × Option PartSig)) : Bool :=
  T.verify pk m σ &&
    decide (¬ T.access.authorized (corrupt ∪ queriedHonestParties corrupt m log))

/-- Fresh-message winning condition for static-corruption threshold unforgeability: `σ` verifies
on `m`, and no uncorrupted party was ever queried on `m`. -/
@[expose] def unforgeFreshWin (T : ThresholdScheme n PK SK M PartSig Sig)
    [DecidableEq M] (corrupt : Finset (Fin n)) (pk : PK) (m : M) (σ : Sig)
    (log : List ((Fin n × M) × Option PartSig)) : Bool :=
  T.verify pk m σ &&
    decide (∀ i : Fin n, i ∉ corrupt → (i, m) ∉ log.map Prod.fst)

/-- Static-corruption threshold unforgeability experiment ([BonehShoup2023], Attack Game 22.1):
returns `false` immediately if `corrupt` is already authorized; otherwise samples keys, runs `A`
against `corruptSigningOracle`, and evaluates `unforgeWin`. -/
@[expose] def unforgeExperiment (T : ThresholdScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] [DecidableEq M]
    (A : CorruptAdversary n PK SK M PartSig Sig) : Experiment :=
  if T.access.authorized A.corrupt then
    pure false
  else do
    let (pk, sk) ← T.keyGen
    let ((m, σ), log) ←
      (A.run pk (fun i => sk i.val)).runLog (corruptSigningOracle T sk A.corrupt)
    return unforgeWin T A.corrupt pk m σ log

/-- Fresh-message threshold unforgeability experiment: identical to `unforgeExperiment` except
requiring `unforgeFreshWin`. -/
@[expose] def unforgeFreshExperiment (T : ThresholdScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] [DecidableEq M]
    (A : CorruptAdversary n PK SK M PartSig Sig) : Experiment :=
  if T.access.authorized A.corrupt then
    pure false
  else do
    let (pk, sk) ← T.keyGen
    let ((m, σ), log) ←
      (A.run pk (fun i => sk i.val)).runLog (corruptSigningOracle T sk A.corrupt)
    return unforgeFreshWin T A.corrupt pk m σ log

/-- Fresh-message unforgeability is at least as hard to break as threshold-quorum unforgeability. -/
theorem succProbability_unforgeFreshExperiment_le (T : ThresholdScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] [DecidableEq M]
    (A : CorruptAdversary n PK SK M PartSig Sig) :
    Experiment.succProbability (T.unforgeFreshExperiment A) ≤
      Experiment.succProbability (T.unforgeExperiment A) := by
  by_cases hcorrupt : T.access.authorized A.corrupt
  · simp [unforgeFreshExperiment, unforgeExperiment, hcorrupt]
  · apply Game.succProbability_mono
    simp only [unforgeFreshExperiment, unforgeExperiment, ite_eq_right hcorrupt, ProbComp.eval_bind,
      ProbComp.eval_pure]
    refine PMF.bind_apply_mono_on_support _ _ fun ⟨pk, sk⟩ _ => ?_
    refine PMF.bind_apply_mono_on_support _ _ fun ⟨⟨m, σ⟩, log⟩ _ => ?_
    simp only [unforgeFreshWin, unforgeWin, PMF.pure_apply, eq_comm (a := true)]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exfalso
      apply h₂
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨h₁.left, fun hauth => hcorrupt ?_⟩
      have hsub : A.corrupt ∪ queriedHonestParties A.corrupt m log ⊆ A.corrupt := by
        intro i hi
        rcases Finset.mem_union.mp hi with hic | hiq
        · exact hic
        · simp only [queriedHonestParties, Finset.mem_filter] at hiq
          exact absurd hiq.right.right (h₁.right i hiq.right.left)
      exact T.access.mono hsub hauth
    · exact zero_le_one
    · exact le_rfl

end ThresholdScheme

end BaseScheme

section Accountable

/-- An **Accountable Threshold Signature (`ATS`)** scheme ([BonehShoup2023], Definition 22.8):
a threshold signature scheme equipped with a deterministic
algorithm `trace pk m σ` returning an identified signing coalition or `none`. -/
structure AccountableScheme (n : ℕ) (PK SK M PartSig Sig : Type)
    extends ThresholdScheme n PK SK M PartSig Sig where
  /-- Deterministic tracing algorithm identifying the signing coalition for `(pk, m, σ)`. -/
  trace : PK → M → Sig → Option (Finset (Fin n))

namespace AccountableScheme

variable {n : ℕ} {PK SK M PartSig Sig : Type}

/-- Trace soundness ([BonehShoup2023], Definition 22.8): under every supported `pk`, every
verifying signature traces to `some S` for an authorized coalition `S`. -/
@[expose] def TraceSound (T : AccountableScheme n PK SK M PartSig Sig) : Prop :=
  ∀ pk sk, (pk, sk) ∈ (ProbComp.eval T.keyGen).support →
    ∀ m σ, T.verify pk m σ = true →
      ∃ S, T.trace pk m σ = some S ∧ T.access.authorized S

/-- Exact trace correctness ([BonehShoup2023], Definition 22.8): honestly signing a message `m`
with any authorized coalition `S` produces `some σ` that verifies and traces to `some S`. -/
@[expose] def TraceCorrect (T : AccountableScheme n PK SK M PartSig Sig) : Prop :=
  ∀ pk sk, (pk, sk) ∈ (ProbComp.eval T.keyGen).support →
    ∀ S, T.access.authorized S → ∀ m,
      ∀ optSig ∈ (ProbComp.eval (T.signCoalition pk sk S m)).support,
        ∃ σ, optSig = some σ ∧ T.verify pk m σ = true ∧ T.trace pk m σ = some S

/-- Subset trace correctness: honestly signing `m` with authorized `S` produces `some σ` that
verifies and traces to an authorized sub-coalition `S' ⊆ S`. -/
@[expose] def TraceSubsetCorrect (T : AccountableScheme n PK SK M PartSig Sig) : Prop :=
  ∀ pk sk, (pk, sk) ∈ (ProbComp.eval T.keyGen).support →
    ∀ S, T.access.authorized S → ∀ m,
      ∀ optSig ∈ (ProbComp.eval (T.signCoalition pk sk S m)).support,
        ∃ σ S', optSig = some σ ∧ T.verify pk m σ = true ∧
          T.trace pk m σ = some S' ∧ T.access.authorized S' ∧ S' ⊆ S

/-- Exact trace correctness implies threshold signature correctness. -/
theorem traceCorrect_implies_correct {T : AccountableScheme n PK SK M PartSig Sig}
    (h : T.TraceCorrect) : T.toThresholdScheme.Correct := by
  intro pk sk hkeys S hS m optSig hopt
  obtain ⟨σ, hsome, hver, _⟩ := h pk sk hkeys S hS m optSig hopt
  exact ⟨σ, hsome, hver⟩

/-- Exact trace correctness implies subset trace correctness. -/
theorem traceCorrect_implies_traceSubsetCorrect {T : AccountableScheme n PK SK M PartSig Sig}
    (h : T.TraceCorrect) : T.TraceSubsetCorrect := by
  intro pk sk hkeys S hS m optSig hopt
  obtain ⟨σ, hsome, hver, htr⟩ := h pk sk hkeys S hS m optSig hopt
  exact ⟨σ, S, hsome, hver, htr, hS, Finset.Subset.rfl⟩

/-- Subset trace correctness implies threshold signature correctness. -/
theorem traceSubsetCorrect_implies_correct {T : AccountableScheme n PK SK M PartSig Sig}
    (h : T.TraceSubsetCorrect) : T.toThresholdScheme.Correct := by
  intro pk sk hkeys S hS m optSig hopt
  obtain ⟨σ, _, hsome, hver, _⟩ := h pk sk hkeys S hS m optSig hopt
  exact ⟨σ, hsome, hver⟩

/-- An adversary for the single-victim framing game ([BonehShoup2023], Attack Game 22.3): it
chooses a static target `victim : Fin n`, corrupts all other parties `{i // i ≠ victim}`, queries a
partial-signing oracle for `victim`, and outputs `(m, σ)`. -/
structure VictimFramingAdversary (n : ℕ) (PK SK M PartSig Sig : Type) where
  /-- Honest party targeted for framing. -/
  victim : Fin n
  /-- Adversarial program given `pk`, all keys outside `victim`, and `victim`'s partial-signing
  oracle. -/
  run : PK → ({i : Fin n // i ≠ victim} → SK) →
    ProbOracleComp (fun _ : M => PartSig) (M × Sig)

/-- Winning condition of Attack Game 22.3 (single victim): `σ` verifies on `m`, `victim` lies in
the traced coalition `S`, and `m` was never queried to `victim`'s partial-signing oracle. -/
@[expose] def victimFramingWin (T : AccountableScheme n PK SK M PartSig Sig) [DecidableEq M]
    (victim : Fin n) (pk : PK) (m : M) (σ : Sig) (log : List (M × PartSig)) : Bool :=
  T.verify pk m σ &&
    (match T.trace pk m σ with
    | some S => decide (victim ∈ S)
    | none => false) &&
    decide (m ∉ log.map Prod.fst)

/-- **Attack Game 22.3 (Victim-framing game)** ([BonehShoup2023], Section 22.2.5): sample keys,
give the adversary `pk` and all secret shares except `sk A.victim`, allow
adaptive partial-signing queries for `A.victim`, and accept when `(m, σ)` verifies, traces to a
coalition containing `A.victim`, and `m` was never queried. -/
@[expose] def victimFramingExperiment (T : AccountableScheme n PK SK M PartSig Sig)
    [DecidableEq M] (A : VictimFramingAdversary n PK SK M PartSig Sig) : Experiment := do
  let (pk, sk) ← T.keyGen
  let ((m, σ), log) ←
    (A.run pk (fun i => sk i.val)).runLog (fun m => T.shareSign (sk A.victim) m)
  return victimFramingWin T A.victim pk m σ log

/-- Winning condition of the general corrupt-coalition framing game: `σ` verifies on `m` and
`trace pk m σ` returns `some S` containing some uncorrupted `v ∉ corrupt` who never signed `m`. -/
@[expose] def multiVictimFramingWin (T : AccountableScheme n PK SK M PartSig Sig) [DecidableEq M]
    (corrupt : Finset (Fin n)) (pk : PK) (m : M) (σ : Sig)
    (log : List ((Fin n × M) × Option PartSig)) : Bool :=
  T.verify pk m σ &&
    match T.trace pk m σ with
    | some S => decide (∃ v ∈ S, v ∉ corrupt ∧ (v, m) ∉ log.map Prod.fst)
    | none => false

/-- General corrupt-coalition framing experiment: unlike `unforgeExperiment`, `A.corrupt` is
unrestricted (may even be authorized, e.g. `n - 1` parties framing a single honest party). -/
@[expose] def multiVictimFramingExperiment (T : AccountableScheme n PK SK M PartSig Sig)
    [DecidableEq M] (A : ThresholdScheme.CorruptAdversary n PK SK M PartSig Sig) : Experiment := do
  let (pk, sk) ← T.keyGen
  let ((m, σ), log) ←
    (A.run pk (fun i => sk i.val)).runLog
      (ThresholdScheme.corruptSigningOracle T.toThresholdScheme sk A.corrupt)
  return multiVictimFramingWin T A.corrupt pk m σ log

/-- Embed a single-victim framing adversary into `CorruptAdversary` by corrupting
`Finset.univ.erase A.victim` and forwarding queries for `A.victim`. -/
@[expose] def VictimFramingAdversary.toCorrupt [Inhabited PartSig]
    (A : VictimFramingAdversary n PK SK M PartSig Sig) :
    ThresholdScheme.CorruptAdversary n PK SK M PartSig Sig where
  corrupt := Finset.univ.erase A.victim
  run pk corruptKeys :=
    ProbOracleComp.simulate
      (fun m => (fun opt => opt.getD default) <$> ProbOracleComp.query (A.victim, m))
      (A.run pk fun i =>
        corruptKeys ⟨i.val, Finset.mem_erase.mpr ⟨i.property, Finset.mem_univ _⟩⟩)

/-- Reduce a general corrupt-coalition adversary `A` to a single-victim framing adversary targeting
an uncorrupted party `v ∉ A.corrupt`, simulating queries to `i ∉ A.corrupt ∪ {v}` locally. -/
private def toVictimFraming (T : ThresholdScheme n PK SK M PartSig Sig)
    (A : ThresholdScheme.CorruptAdversary n PK SK M PartSig Sig)
    (v : Fin n) (hv : v ∉ A.corrupt) :
    VictimFramingAdversary n PK SK M PartSig Sig where
  victim := v
  run pk otherKeys :=
    ProbOracleComp.simulate
      (fun q : Fin n × M =>
        if q.fst ∈ A.corrupt then pure none
        else if h : q.fst = v then
          some <$> ProbOracleComp.query q.snd
        else
          some <$> ProbOracleComp.sample (T.shareSign (otherKeys ⟨q.fst, h⟩) q.snd))
      (A.run pk fun i => otherKeys ⟨i.val, fun heq => hv (heq ▸ i.property)⟩)

private theorem runState_simulate_toCorrupt [Inhabited PartSig] (victim : Fin n)
    (T_victim : M → ProbComp PartSig)
    (oracle : Fin n × M → ProbComp (Option PartSig))
    (horacle : ∀ m, ProbComp.eval (oracle (victim, m)) = ProbComp.eval (some <$> T_victim m))
    {α : Type} (prog : ProbOracleComp (fun _ : M => PartSig) α)
    (vseen : List (M × PartSig)) :
    ProbComp.eval
      (((ProbOracleComp.simulate
        (fun m => (fun opt => opt.getD default) <$> ProbOracleComp.query (victim, m))
        prog).runState
          (fun q s => (fun reply => (reply, s ++ [(q, reply)])) <$> oracle q)).run
            (vseen.map fun e => ((victim, e.fst), some e.snd))) =
    (ProbComp.eval
      ((prog.runState
        (fun m s => (fun reply => (reply, s ++ [(m, reply)])) <$> T_victim m)).run vseen)).map
      (fun res => (res.fst, res.snd.map fun e => ((victim, e.fst), some e.snd))) := by
  induction prog using ProbOracleComp.induction generalizing vseen with
  | pure a =>
    simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_pure, PMF.pure_map]
  | sample_bind k cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
      StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, PMF.map_bind,
      Function.comp_def, bind_pure_comp]
    refine congrArg _ (funext fun x => ih x vseen)
  | query_bind m cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_map, ProbOracleComp.runState_query,
      StateT.run_bind, StateT.run_map]
    dsimp only [StateT.run]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, PMF.map_bind,
      Function.comp_def]
    rw [horacle m]
    simp only [ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun psig => ?_)
    have heq : (vseen.map fun e => ((victim, e.fst), some e.snd)) ++
        [((victim, m), some psig)] =
        (vseen ++ [(m, psig)]).map fun e => ((victim, e.fst), some e.snd) := by
      simp
    rw [heq]
    exact ih psig (vseen ++ [(m, psig)])

/-- Embedding `A : VictimFramingAdversary` into `CorruptAdversary` preserves the exact distribution
of Attack Game 22.3. -/
theorem eval_multiVictimFraming_toCorrupt [Inhabited PartSig]
    (T : AccountableScheme n PK SK M PartSig Sig) [DecidableEq M]
    (A : VictimFramingAdversary n PK SK M PartSig Sig) :
    ProbComp.eval (multiVictimFramingExperiment T A.toCorrupt) =
      ProbComp.eval (victimFramingExperiment T A) := by
  simp only [multiVictimFramingExperiment, victimFramingExperiment,
    VictimFramingAdversary.toCorrupt, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨pk, sk⟩ => ?_)
  have hrun := runState_simulate_toCorrupt A.victim
    (fun m => T.shareSign (sk A.victim) m)
    (ThresholdScheme.corruptSigningOracle T.toThresholdScheme sk (Finset.univ.erase A.victim))
    (fun m => by
      simp [ThresholdScheme.corruptSigningOracle, Finset.mem_erase])
    (A.run pk fun i =>
      (fun j : Finset.univ.erase A.victim => sk j.val)
        ⟨i.val, Finset.mem_erase.mpr ⟨i.property, Finset.mem_univ _⟩⟩) []
  simp only [List.map_nil] at hrun
  change (ProbComp.eval _ >>= fun res => ProbComp.eval (pure _)) =
    (ProbComp.eval _ >>= fun res => ProbComp.eval (pure _))
  simp only [ProbOracleComp.runLog, Probability.PMF.monad_bind_eq_bind] at hrun ⊢
  rw [hrun, PMF.bind_map]
  refine congrArg _ (funext fun ⟨⟨m, σ⟩, log⟩ => ?_)
  simp only [Function.comp_def, ProbComp.eval_pure]
  congr 1
  simp only [multiVictimFramingWin, victimFramingWin]
  cases hv : T.verify pk m σ
  · simp
  · cases htr : T.trace pk m σ
    · simp
    · rename_i S
      simp only [Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨v, hvS, hvnot, hvm⟩
        have hveq : v = A.victim := by
          by_contra hne
          exact hvnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        subst hveq
        refine ⟨hvS, fun hmem => hvm ?_⟩
        obtain ⟨⟨m', psig⟩, hmem', hm⟩ := List.mem_map.mp hmem
        refine List.mem_map.mpr
          ⟨((A.victim, m), some psig), List.mem_map.mpr ⟨(m', psig), hmem', ?_⟩, rfl⟩
        dsimp only at hm
        rw [hm]
      · rintro ⟨hvS, hm⟩
        refine ⟨A.victim, hvS, by simp, fun hmem => hm ?_⟩
        obtain ⟨⟨⟨i, m'⟩, opt⟩, hmem', heq⟩ := List.mem_map.mp hmem
        obtain ⟨⟨m'', psig⟩, hmem'', hpair⟩ := List.mem_map.mp hmem'
        dsimp only at hpair heq
        refine List.mem_map.mpr ⟨(m'', psig), hmem'', ?_⟩
        rw [← (Prod.mk.inj heq).right, ← (Prod.mk.inj (Prod.mk.inj hpair).left).right]

/-- Project a multi-party signing log onto the queries directed at `v` that returned `some`. -/
private def filterVictimLog (v : Fin n)
    (log : List ((Fin n × M) × Option PartSig)) : List (M × PartSig) :=
  log.filterMap fun entry =>
    if entry.fst.fst = v then
      entry.snd.map fun psig => (entry.fst.snd, psig)
    else none

private theorem mem_map_filterVictimLog_of_notMem
    (v : Fin n) (corrupt : Finset (Fin n)) (hv : v ∉ corrupt)
    (T : ThresholdScheme n PK SK M PartSig Sig) (sk : Fin n → SK)
    {α : Type} (prog : ProbOracleComp (fun _ : Fin n × M => Option PartSig) α)
    (res : α × List ((Fin n × M) × Option PartSig))
    (hres : res ∈ (ProbComp.eval (prog.runLog (T.corruptSigningOracle sk corrupt))).support)
    (m : M) :
    m ∈ (filterVictimLog v res.snd).map Prod.fst ↔ (v, m) ∈ res.snd.map Prod.fst := by
  rcases res with ⟨out, log⟩
  have hlog : ∀ entry ∈ log, entry.fst.fst = v → entry.snd.isSome = true := by
    intro entry hentry heqv
    rw [← ProbOracleComp.runLogWith_some] at hres
    have hsupp := ProbOracleComp.forall_mem_runLogWith
      (O := fun _ q => some (T.corruptSigningOracle sk corrupt q))
      (P := fun p : (Fin n × M) × Option PartSig => p.fst.fst = v → p.snd.isSome = true)
      (fun _ q prog' h r hr => by
        simp only [Option.some.injEq] at h
        subst h
        intro hqv
        dsimp only [ThresholdScheme.corruptSigningOracle] at hr
        rw [hqv, ite_eq_right hv] at hr
        rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hr
        obtain ⟨_, _, rfl⟩ := hr
        rfl)
      prog hres entry hentry
    exact hsupp heqv
  clear hres
  dsimp only
  induction log with
  | nil => simp [filterVictimLog]
  | cons entry rest ih =>
    have ih' := ih (fun e he => hlog e (List.mem_cons_of_mem _ he))
    rcases entry with ⟨⟨i, m'⟩, opt⟩
    dsimp only [filterVictimLog]
    by_cases hiv : i = v
    · subst hiv
      have hopt := hlog ((i, m'), opt) List.mem_cons_self rfl
      cases opt with
      | none => simp at hopt
      | some psig =>
        simp only [ite_true, Option.map_some, List.filterMap_cons, List.map_cons,
          List.mem_cons, Prod.mk.injEq, true_and]
        exact or_congr Iff.rfl ih'
    · simp only [hiv, ite_false, List.filterMap_cons, List.map_cons, List.mem_cons,
        Prod.mk.injEq, Ne.symm hiv, false_and, false_or]
      exact ih'

private theorem runState_simulate_toVictimFraming (T : ThresholdScheme n PK SK M PartSig Sig)
    (corrupt : Finset (Fin n)) (sk : Fin n → SK) (v : Fin n) (hv : v ∉ corrupt)
    {α : Type} (prog : ProbOracleComp (fun _ : Fin n × M => Option PartSig) α)
    (seen : List ((Fin n × M) × Option PartSig)) :
    (ProbComp.eval
      ((prog.runState
        (fun q s => (fun reply => (reply, s ++ [(q, reply)])) <$>
          T.corruptSigningOracle sk corrupt q)).run seen)).map
      (fun res => (res.fst, filterVictimLog v res.snd)) =
    ProbComp.eval
      (((ProbOracleComp.simulate
        (fun q : Fin n × M =>
          if q.fst ∈ corrupt then pure none
          else if _ : q.fst = v then
            some <$> ProbOracleComp.query q.snd
          else
            some <$> ProbOracleComp.sample (T.shareSign (sk q.fst) q.snd))
        prog).runState
          (fun m s => (fun reply => (reply, s ++ [(m, reply)])) <$>
            T.shareSign (sk v) m)).run (filterVictimLog v seen)) := by
  induction prog using ProbOracleComp.induction generalizing seen with
  | pure a =>
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_map,
      ProbOracleComp.simulate_pure]
  | sample_bind k cont ih =>
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
      StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, PMF.map_bind,
      bind_pure_comp, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    refine congrArg _ (funext fun x => ih x seen)
  | query_bind q cont ih =>
    rcases q with ⟨i, m⟩
    by_cases hic : i ∈ corrupt
    · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
        ThresholdScheme.corruptSigningOracle, hic, ite_true, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.runState_pure, StateT.run_pure]
      dsimp only [StateT.run]
      simp only [map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      have hine : i ≠ v := fun heq => hv (heq ▸ hic)
      have hfilt : filterVictimLog v (seen ++ [((i, m), none)]) = filterVictimLog v seen := by
        simp [filterVictimLog, List.filterMap_append, hine]
      have ihp := ih none (seen ++ [((i, m), none)])
      rwa [hfilt] at ihp
    · by_cases hiv : i = v
      · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
          ThresholdScheme.corruptSigningOracle, hic, ite_false, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, dite_eq_left hiv, ProbOracleComp.runState_map,
          StateT.run_map]
        dsimp only [StateT.run]
        subst hiv
        simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, PMF.map_bind,
          Function.comp_def]
        refine congrArg _ (funext fun psig => ?_)
        have hfilt : filterVictimLog i (seen ++ [((i, m), some psig)]) =
            filterVictimLog i seen ++ [(m, psig)] := by
          simp [filterVictimLog, List.filterMap_append]
        have ihp := ih (some psig) (seen ++ [((i, m), some psig)])
        rwa [hfilt] at ihp
      · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
          ThresholdScheme.corruptSigningOracle, hic, ite_false, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, dite_eq_right hiv, ProbOracleComp.runState_map,
          ProbOracleComp.runState_sample, StateT.run_map, StateT.run_lift]
        dsimp only [StateT.run]
        simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, PMF.map_bind,
          Function.comp_def, bind_pure_comp]
        refine congrArg _ (funext fun psig => ?_)
        have hfilt : filterVictimLog v (seen ++ [((i, m), some psig)]) =
            filterVictimLog v seen := by
          simp [filterVictimLog, List.filterMap_append, hiv]
        have ihp := ih (some psig) (seen ++ [((i, m), some psig)])
        rwa [hfilt] at ihp

private theorem sum_tsum_ennreal {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih, tsum_add]

/-- The success probability in `multiVictimFramingExperiment` is bounded by the sum over all
uncorrupted parties `v ∉ A.corrupt` of `victimFramingExperiment` for `toVictimFraming`. -/
private theorem succProbability_multiVictimFraming_le_sum
    (T : AccountableScheme n PK SK M PartSig Sig)
    [DecidableEq M] (A : ThresholdScheme.CorruptAdversary n PK SK M PartSig Sig) :
    Experiment.succProbability (multiVictimFramingExperiment T A) ≤
      ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ A.corrupt),
        if hv : v ∉ A.corrupt then
          Experiment.succProbability
            (victimFramingExperiment T (toVictimFraming T.toThresholdScheme A v hv))
        else 0 := by
  classical
  have hunion :
      (ProbComp.eval (multiVictimFramingExperiment T A)) true ≤
        ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ A.corrupt),
          if hv : v ∉ A.corrupt then
            (ProbComp.eval
              (victimFramingExperiment T (toVictimFraming T.toThresholdScheme A v hv))) true
          else 0 := by
    simp only [multiVictimFramingExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
    have hbind :
        ((ProbComp.eval T.keyGen).bind fun ⟨pk, sk⟩ =>
          (ProbComp.eval ((A.run pk (fun i => sk i.val)).runLog
            (T.toThresholdScheme.corruptSigningOracle sk A.corrupt))).bind fun ⟨⟨m, σ⟩, log⟩ =>
              PMF.pure (multiVictimFramingWin T A.corrupt pk m σ log)) true ≤
        ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ A.corrupt),
          ((ProbComp.eval T.keyGen).bind fun ⟨pk, sk⟩ =>
            (ProbComp.eval ((A.run pk (fun i => sk i.val)).runLog
              (T.toThresholdScheme.corruptSigningOracle sk A.corrupt))).bind
                fun ⟨⟨m, σ⟩, log⟩ =>
                  PMF.pure (T.verify pk m σ &&
                    (match T.trace pk m σ with
                    | some S => decide (v ∈ S)
                    | none => false) &&
                    decide (v ∉ A.corrupt ∧ (v, m) ∉ log.map Prod.fst))) true := by
      have hrhs :
          (∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ A.corrupt),
            ((ProbComp.eval T.keyGen).bind fun ⟨pk, sk⟩ =>
              (ProbComp.eval ((A.run pk (fun i => sk i.val)).runLog
                (T.toThresholdScheme.corruptSigningOracle sk A.corrupt))).bind
                  fun ⟨⟨m, σ⟩, log⟩ =>
                    PMF.pure (T.verify pk m σ &&
                      (match T.trace pk m σ with
                      | some S => decide (v ∈ S)
                      | none => false) &&
                      decide (v ∉ A.corrupt ∧ (v, m) ∉ log.map Prod.fst))) true) =
          ∑' (a : PK × (Fin n → SK)),
            (ProbComp.eval T.keyGen) a *
              ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ A.corrupt),
                ((ProbComp.eval ((A.run a.fst (fun i => a.snd i.val)).runLog
                  (T.toThresholdScheme.corruptSigningOracle a.snd A.corrupt))).bind
                    fun ⟨⟨m, σ⟩, log⟩ =>
                      PMF.pure (T.verify a.fst m σ &&
                        (match T.trace a.fst m σ with
                        | some S => decide (v ∈ S)
                        | none => false) &&
                        decide (v ∉ A.corrupt ∧ (v, m) ∉ log.map Prod.fst))) true := by
        simp only [PMF.bind_apply]
        rw [sum_tsum_ennreal]
        refine tsum_congr fun a => ?_
        rw [Finset.mul_sum]
      rw [hrhs, PMF.bind_apply]
      refine tsum_le_tsum fun ⟨pk, sk⟩ => ?_
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      have hmap := Cslib.Probability.PMF.map_true_le_sum
        (ProbComp.eval ((A.run pk (fun i => sk i.val)).runLog
          (T.toThresholdScheme.corruptSigningOracle sk A.corrupt)))
        (Finset.univ.filter (fun v : Fin n => v ∉ A.corrupt))
        (E := fun x => multiVictimFramingWin T A.corrupt pk x.fst.fst x.fst.snd x.snd)
        (F := fun v x => T.verify pk x.fst.fst x.fst.snd &&
          (match T.trace pk x.fst.fst x.fst.snd with
          | some S => decide (v ∈ S)
          | none => false) &&
          decide (v ∉ A.corrupt ∧ (v, x.fst.fst) ∉ x.snd.map Prod.fst))
        (fun x _ hx => by
          simp only [multiVictimFramingWin, Bool.and_eq_true] at hx
          rcases hx with ⟨hver, htr⟩
          cases htr_eq : T.trace pk x.fst.fst x.fst.snd with
          | none => simp [htr_eq] at htr
          | some S =>
            simp only [htr_eq, decide_eq_true_eq] at htr
            obtain ⟨v, hvS, hvnot, hvm⟩ := htr
            refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvnot⟩, ?_⟩
            simp [hver, hvS, hvnot, hvm])
      dsimp only [PMF.map, Function.comp_def] at hmap
      exact hmap
    refine hbind.trans (Finset.sum_le_sum fun v hv => ?_)
    have hvnot : v ∉ A.corrupt := (Finset.mem_filter.mp hv).right
    rw [dite_eq_left hvnot]
    simp only [victimFramingExperiment, toVictimFraming, ProbComp.eval_bind,
      ProbComp.eval_pure]
    rw [PMF.bind_apply]
    conv_rhs => rw [PMF.bind_apply]
    refine le_of_eq (tsum_congr fun keys => ?_)
    rcases keys with ⟨pk, sk⟩
    dsimp only
    congr 1
    have hsim := runState_simulate_toVictimFraming T.toThresholdScheme A.corrupt sk v hvnot
      (A.run pk fun i => sk i.val) []
    simp only [filterVictimLog, List.filterMap_nil] at hsim
    have hrun_eq :
        (ProbComp.eval ((A.run pk fun i => sk i.val).runLog
          (T.toThresholdScheme.corruptSigningOracle sk A.corrupt))).bind
          (fun x => PMF.pure (T.verify pk x.fst.fst x.fst.snd &&
            (match T.trace pk x.fst.fst x.fst.snd with
            | some S => decide (v ∈ S)
            | none => false) &&
            decide (v ∉ A.corrupt ∧ (v, x.fst.fst) ∉ x.snd.map Prod.fst))) true =
        ((ProbComp.eval ((A.run pk fun i => sk i.val).runLog
          (T.toThresholdScheme.corruptSigningOracle sk A.corrupt))).map
            (fun res => (res.fst, filterVictimLog v res.snd))).bind
          (fun x => PMF.pure (victimFramingWin T v pk x.fst.fst x.fst.snd x.snd)) true := by
      rw [PMF.bind_map]
      simp only [Function.comp_def, PMF.bind_apply, PMF.pure_apply, eq_comm (a := true)]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ (ProbComp.eval ((A.run pk fun i => sk i.val).runLog
          (T.toThresholdScheme.corruptSigningOracle sk A.corrupt))).support
      · congr 1
        have hmem := mem_map_filterVictimLog_of_notMem v A.corrupt hvnot
          T.toThresholdScheme sk (A.run pk fun i => sk i.val) x hx x.fst.fst
        simp only [victimFramingWin, hvnot, not_false_eq_true, true_and, hmem]
      · simp [(PMF.apply_eq_zero_iff _ x).mpr hx]
    rw [hrun_eq, show (A.run pk fun i => sk i.val).runLog
        (T.toThresholdScheme.corruptSigningOracle sk A.corrupt) =
        ((A.run pk fun i => sk i.val).runState fun q s =>
          (fun reply => (reply, s ++ [(q, reply)])) <$>
            T.toThresholdScheme.corruptSigningOracle sk A.corrupt q).run [] from rfl]
    dsimp only [filterVictimLog]
    rw [hsim]
    rfl
  have hne : ∀ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ A.corrupt),
      (if hv : v ∉ A.corrupt then
        (ProbComp.eval
          (victimFramingExperiment T (toVictimFraming T.toThresholdScheme A v hv))) true
      else 0) ≠ ∞ := by
    intro v hv
    have hvnot : v ∉ A.corrupt := (Finset.mem_filter.mp hv).right
    rw [dite_eq_left hvnot]
    exact PMF.apply_ne_top _ _
  have hto := ENNReal.toNNReal_mono (ENNReal.sum_ne_top.mpr hne) hunion
  rw [ENNReal.toNNReal_sum hne] at hto
  refine hto.trans_eq (Finset.sum_congr rfl fun v hv => ?_)
  have hvnot : v ∉ A.corrupt := (Finset.mem_filter.mp hv).right
  rw [dite_eq_left hvnot, dite_eq_left hvnot]

/-- Some single-victim adversary targeting an uncorrupted `B.victim ∉ A.corrupt` achieves at least
`1 / n` of the multi-victim framing probability (or the probability is `0` when
`A.corrupt = Finset.univ`). -/
theorem exists_succProbability_multiVictimFraming_le
    (T : AccountableScheme n PK SK M PartSig Sig) [DecidableEq M]
    (A : ThresholdScheme.CorruptAdversary n PK SK M PartSig Sig) :
    Experiment.succProbability (multiVictimFramingExperiment T A) = 0 ∨
    ∃ B : VictimFramingAdversary n PK SK M PartSig Sig, B.victim ∉ A.corrupt ∧
      Experiment.succProbability (multiVictimFramingExperiment T A) ≤
        (n : ℝ≥0) * Experiment.succProbability (victimFramingExperiment T B) := by
  by_cases hall : ∃ v : Fin n, v ∉ A.corrupt
  · right
    let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => v ∉ A.corrupt)
    have hSne : S.Nonempty := by
      obtain ⟨v, hv⟩ := hall
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    let f : Fin n → ℝ≥0 := fun v =>
      if hv : v ∉ A.corrupt then
        Experiment.succProbability
          (victimFramingExperiment T (toVictimFraming T.toThresholdScheme A v hv))
      else 0
    obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S f hSne
    have hvnot : v ∉ A.corrupt := (Finset.mem_filter.mp hvS).right
    refine ⟨toVictimFraming T.toThresholdScheme A v hvnot, hvnot, ?_⟩
    calc Experiment.succProbability (multiVictimFramingExperiment T A)
        ≤ ∑ u ∈ S, f u := succProbability_multiVictimFraming_le_sum T A
      _ ≤ ∑ _ ∈ S, f v := Finset.sum_le_sum fun u hu => hvmax u hu
      _ = (S.card : ℝ≥0) * f v := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ≥0) * f v := by
          gcongr
          exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
      _ = (n : ℝ≥0) * Experiment.succProbability
          (victimFramingExperiment T (toVictimFraming T.toThresholdScheme A v hvnot)) := by
          simp [f, hvnot]
  · left
    push Not at hall
    have hzero : multiVictimFramingExperiment T A = do
        let (pk, sk) ← T.keyGen
        let _ ←
          (A.run pk (fun i => sk i.val)).runLog
            (T.toThresholdScheme.corruptSigningOracle sk A.corrupt)
        return false := by
      simp only [multiVictimFramingExperiment]
      congr 1; funext ⟨pk, sk⟩
      congr 1; funext ⟨⟨m, σ⟩, log⟩
      simp only [multiVictimFramingWin]
      cases T.verify pk m σ <;> cases T.trace pk m σ <;> simp [hall]
    have hev : ProbComp.eval (multiVictimFramingExperiment T A) = PMF.pure false := by
      rw [hzero]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
    simp [Experiment.succProbability, Game.succProbability, hev]

/-- Under `TraceSound`, static-corruption threshold unforgeability (`Attack Game 22.1`) reduces
with factor `1` to the general corrupt-coalition framing game (`Attack Game 22.3`). -/
theorem succProbability_unforge_le_multiVictim (T : AccountableScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] [DecidableEq M] (hsound : T.TraceSound)
    (A : ThresholdScheme.CorruptAdversary n PK SK M PartSig Sig) :
    Experiment.succProbability (T.toThresholdScheme.unforgeExperiment A) ≤
      Experiment.succProbability (multiVictimFramingExperiment T A) := by
  by_cases hcorrupt : T.access.authorized A.corrupt
  · rw [ThresholdScheme.unforgeExperiment, ite_eq_left hcorrupt]
    simp [Experiment.succProbability, Game.succProbability, ProbComp.eval_pure]
  · apply Game.succProbability_mono
    simp only [ThresholdScheme.unforgeExperiment, ite_eq_right hcorrupt,
      multiVictimFramingExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
    refine PMF.bind_apply_mono_on_support _ _ fun ⟨pk, sk⟩ hkeys => ?_
    refine PMF.bind_apply_mono_on_support _ _ fun ⟨⟨m, σ⟩, log⟩ _ => ?_
    simp only [ThresholdScheme.unforgeWin, multiVictimFramingWin, PMF.pure_apply,
      eq_comm (a := true)]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exfalso
      apply h₂
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁
      rw [Bool.and_eq_true]
      refine ⟨h₁.left, ?_⟩
      obtain ⟨S, htr, hS⟩ := hsound pk sk hkeys m σ h₁.left
      rw [htr]
      simp only [decide_eq_true_eq]
      by_contra hnone
      push Not at hnone
      apply h₁.right
      have hsub : S ⊆ A.corrupt ∪ ThresholdScheme.queriedHonestParties A.corrupt m log := by
        intro v hvS
        by_cases hvc : v ∈ A.corrupt
        · exact Finset.mem_union_left _ hvc
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvc, ?_⟩)
          exact hnone v hvS hvc
      exact T.access.mono hsub hS
    · exact zero_le_one
    · exact le_rfl

/-- Under `TraceSound`, any threshold unforgeability adversary `A` yields a single-victim
framing witness `B` with `B.victim ∉ A.corrupt` whose framing probability bounds `1 / n` of `A`'s
unforgeability success probability. -/
theorem exists_succProbability_unforge_le_card_mul (T : AccountableScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] [DecidableEq M] (hsound : T.TraceSound)
    (A : ThresholdScheme.CorruptAdversary n PK SK M PartSig Sig) :
    Experiment.succProbability (T.toThresholdScheme.unforgeExperiment A) = 0 ∨
    ∃ B : VictimFramingAdversary n PK SK M PartSig Sig, B.victim ∉ A.corrupt ∧
      Experiment.succProbability (T.toThresholdScheme.unforgeExperiment A) ≤
        (n : ℝ≥0) * Experiment.succProbability (victimFramingExperiment T B) := by
  have h1 := succProbability_unforge_le_multiVictim T hsound A
  rcases exists_succProbability_multiVictimFraming_le T A with hzero | ⟨B, hv, hbound⟩
  · exact Or.inl (le_antisymm (h1.trans_eq hzero) bot_le)
  · exact Or.inr ⟨B, hv, h1.trans hbound⟩

/-- Trivial-verifier refutation: if `verify pk m σ = true` and `trace pk m σ = some S` with
`A.victim ∈ S` unconditionally on some fixed `(m₀, σ₀)`, the zero-query victim-framing adversary
wins with probability `1`. -/
theorem succProbability_victimFraming_eq_one_of (T : AccountableScheme n PK SK M PartSig Sig)
    [DecidableEq M] (victim : Fin n) (m₀ : M) (σ₀ : Sig)
    (hver : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval T.keyGen).support →
      T.verify pk m₀ σ₀ = true ∧ ∃ S, T.trace pk m₀ σ₀ = some S ∧ victim ∈ S) :
    let A : VictimFramingAdversary n PK SK M PartSig Sig := ⟨victim, fun _ _ => pure (m₀, σ₀)⟩
    Experiment.succProbability (victimFramingExperiment T A) = 1 := by
  intro A
  have heq : ProbComp.eval (victimFramingExperiment T A) = PMF.pure true := by
    simp only [victimFramingExperiment, A, ProbComp.eval_bind, ProbOracleComp.runLog_pure,
      ProbComp.eval_pure, PMF.pure_bind]
    rw [← PMF.bind_const (ProbComp.eval T.keyGen) (PMF.pure true)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
    obtain ⟨hv, S, htr, hmem⟩ := hver pk sk hkeys
    simp [victimFramingWin, hv, htr, hmem]
  simp [Experiment.succProbability, Game.succProbability, heq]

/-- Necessity of `TraceSound`: if `trace` always returns `none`, then `victimFramingExperiment` has
success probability `0` for every adversary (even if `verify` accepts every forgery). -/
theorem succProbability_victimFraming_eq_zero_of (T : AccountableScheme n PK SK M PartSig Sig)
    [DecidableEq M] (htr : ∀ pk m σ, T.trace pk m σ = none)
    (A : VictimFramingAdversary n PK SK M PartSig Sig) :
    Experiment.succProbability (victimFramingExperiment T A) = 0 := by
  have heq : ProbComp.eval (victimFramingExperiment T A) = PMF.pure false := by
    simp only [victimFramingExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [← PMF.bind_const (ProbComp.eval T.keyGen) (PMF.pure false)]
    refine congrArg _ (funext fun ⟨pk, sk⟩ => ?_)
    rw [← PMF.bind_const _ (PMF.pure false)]
    refine congrArg _ (funext fun ⟨⟨m, σ⟩, log⟩ => ?_)
    simp [victimFramingWin, htr]
  simp [Experiment.succProbability, Game.succProbability, heq]

end AccountableScheme

end Accountable

section Private

/-- Queries issued by an adversary in Attack Game 22.4 ([BonehShoup2023], Section 22.2.5): either a
partial-signing query `.inl (i, m)` or a challenge coalition-signing query
`.inr (m, S₀, S₁)`. -/
abbrev PrivacyQuery (n : ℕ) (M : Type) : Type :=
  (Fin n × M) ⊕ (M × Finset (Fin n) × Finset (Fin n))

/-- Dependent answer type for `PrivacyQuery`. -/
abbrev PrivacySpec (n : ℕ) (M PartSig Sig : Type) : PrivacyQuery n M → Type
  | .inl _ => Option PartSig
  | .inr _ => Option Sig

/-- Oracle of Attack Game 22.4 for challenge bit `b`: answers partial-signing queries for
`i ∉ corrupt`, and answers challenge coalition-signing queries `(m, S₀, S₁)` using `if b then S₁
else S₀` whenever both `S₀` and `S₁` are authorized. -/
@[expose] def privacyOracle {n : ℕ} {PK SK M PartSig Sig : Type}
    (T : ThresholdScheme n PK SK M PartSig Sig) [DecidablePred T.access.authorized]
    (pk : PK) (sk : Fin n → SK) (corrupt : Finset (Fin n)) (b : Bool) :
    (q : PrivacyQuery n M) → ProbComp (PrivacySpec n M PartSig Sig q)
  | .inl (i, m) =>
      if i ∈ corrupt then pure none else some <$> T.shareSign (sk i) m
  | .inr (m, S₀, S₁) =>
      if T.access.authorized S₀ ∧ T.access.authorized S₁ then
        T.signCoalition pk sk (if b then S₁ else S₀) m
      else
        pure none

/-- An adversary for Attack Game 22.4 ([BonehShoup2023], Private Threshold Signatures): chooses
`corrupt`, interacts with `privacyOracle`, and outputs a guessing bit. -/
structure PrivacyAdversary (n : ℕ) (PK SK M PartSig Sig : Type) where
  /-- Statically corrupted coalition (must be unauthorized in `privacyExperiment`). -/
  corrupt : Finset (Fin n)
  /-- Adversarial program returning its guess bit. -/
  run : PK → ((i : corrupt) → SK) → ProbOracleComp (PrivacySpec n M PartSig Sig) Bool

/-- Single-challenge specialization of Attack Game 22.4: chooses `(m, S₀, S₁, state)` in stage 1
and outputs a guess bit upon receiving the challenge signature in stage 2. -/
structure SinglePrivacyAdversary (n : ℕ) (PK SK M PartSig Sig State : Type) where
  /-- Statically corrupted coalition. -/
  corrupt : Finset (Fin n)
  /-- Stage 1: choose challenge message, two coalitions `(S₀, S₁)`, and saved state. -/
  choose : PK → ((i : corrupt) → SK) →
    ProbOracleComp (fun _ : Fin n × M => Option PartSig)
      (M × Finset (Fin n) × Finset (Fin n) × State)
  /-- Stage 2: given saved state and challenge signature, output guess bit. -/
  guess : State → Option Sig →
    ProbOracleComp (fun _ : Fin n × M => Option PartSig) Bool

namespace ThresholdScheme

variable {n : ℕ} {PK SK M PartSig Sig : Type}

/-- **Attack Game 22.4 (Signer-subset privacy)** ([BonehShoup2023], Section 22.2.5): if `A.corrupt`
is authorized, return `false`; otherwise sample keys and run `A`
against `privacyOracle T pk sk A.corrupt b`. -/
@[expose] def privacyExperiment (T : ThresholdScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized]
    (A : PrivacyAdversary n PK SK M PartSig Sig) (b : Bool) : Experiment :=
  if T.access.authorized A.corrupt then
    pure false
  else do
    let (pk, sk) ← T.keyGen
    (A.run pk (fun i => sk i.val)).run (privacyOracle T pk sk A.corrupt b)

/-- Distinguishing advantage `|Pr[W₀] - Pr[W₁]|` of `A` in Attack Game 22.4. -/
@[expose] noncomputable def privacyAdvantage (T : ThresholdScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized]
    (A : PrivacyAdversary n PK SK M PartSig Sig) : ℝ≥0 :=
  Experiment.advantage (T.privacyExperiment A false) (T.privacyExperiment A true)

/-- Embed a single-challenge adversary into `PrivacyAdversary`. -/
@[expose] def toPrivacy {State : Type}
    (A : SinglePrivacyAdversary n PK SK M PartSig Sig State) :
    PrivacyAdversary n PK SK M PartSig Sig where
  corrupt := A.corrupt
  run pk corruptKeys := do
    let (m, S₀, S₁, st) ←
      ProbOracleComp.simulate
        (fun q => ProbOracleComp.query (spec := PrivacySpec n M PartSig Sig) (.inl q))
        (A.choose pk corruptKeys)
    let sigOpt ← ProbOracleComp.query (spec := PrivacySpec n M PartSig Sig) (.inr (m, S₀, S₁))
    ProbOracleComp.simulate
      (fun q => ProbOracleComp.query (spec := PrivacySpec n M PartSig Sig) (.inl q))
      (A.guess st sigOpt)

/-- Single-challenge version of Attack Game 22.4. -/
@[expose] def singlePrivacyExperiment {State : Type}
    (T : ThresholdScheme n PK SK M PartSig Sig) [DecidablePred T.access.authorized]
    (A : SinglePrivacyAdversary n PK SK M PartSig Sig State) (b : Bool) : Experiment :=
  if T.access.authorized A.corrupt then
    pure false
  else do
    let (pk, sk) ← T.keyGen
    let (m, S₀, S₁, st) ←
      (A.choose pk (fun i => sk i.val)).run (T.corruptSigningOracle sk A.corrupt)
    let sigOpt ←
      if T.access.authorized S₀ ∧ T.access.authorized S₁ then
        T.signCoalition pk sk (if b then S₁ else S₀) m
      else
        pure none
    (A.guess st sigOpt).run (T.corruptSigningOracle sk A.corrupt)

private theorem run_simulate_inl {n : ℕ} {PK SK M PartSig Sig α : Type}
    (T : ThresholdScheme n PK SK M PartSig Sig) [DecidablePred T.access.authorized]
    (pk : PK) (sk : Fin n → SK) (corrupt : Finset (Fin n)) (b : Bool)
    (prog : ProbOracleComp (fun _ : Fin n × M => Option PartSig) α) :
    (ProbOracleComp.simulate
      (fun q => ProbOracleComp.query (spec := PrivacySpec n M PartSig Sig) (.inl q))
      prog).run (privacyOracle T pk sk corrupt b) =
    prog.run (T.corruptSigningOracle sk corrupt) := by
  induction prog using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind k cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample]
    exact congrArg _ (funext ih)
  | query_bind q cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.run_bind, ProbOracleComp.run_query]
    have hq : privacyOracle T pk sk corrupt b (.inl q) =
        T.corruptSigningOracle sk corrupt q := by
      rcases q with ⟨i, m⟩; rfl
    rw [hq]
    exact congrArg _ (funext ih)

/-- Embedding a single-challenge adversary into `PrivacyAdversary` preserves `privacyExperiment`. -/
theorem eval_privacyExperiment_toPrivacy {State : Type}
    (T : ThresholdScheme n PK SK M PartSig Sig) [DecidablePred T.access.authorized]
    (A : SinglePrivacyAdversary n PK SK M PartSig Sig State) (b : Bool) :
    ProbComp.eval (T.privacyExperiment (toPrivacy A) b) =
      ProbComp.eval (T.singlePrivacyExperiment A b) := by
  by_cases hc : T.access.authorized A.corrupt
  · simp [privacyExperiment, singlePrivacyExperiment, toPrivacy, hc]
  · simp only [privacyExperiment, singlePrivacyExperiment, toPrivacy, ite_eq_right hc,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, privacyOracle, ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨pk, sk⟩ => ?_)
    simp only [run_simulate_inl]
    refine congrArg _ (funext fun ⟨m, S₀, S₁, st⟩ => ?_)
    by_cases hauth : T.access.authorized S₀ ∧ T.access.authorized S₁
    · simp [hauth]
    · simp [hauth, ProbComp.eval_pure, PMF.pure_bind]

/-- **Coalition-independent signing implies perfect PTS privacy**: if `T.signCoalition pk sk S m`
has the same output distribution for all authorized coalitions `S` (as in deterministic threshold
BLS), then every adversary—even unbounded—has advantage `0` in Attack Game 22.4. -/
theorem privacyAdvantage_eq_zero_of_coalitionIndep
    (T : ThresholdScheme n PK SK M PartSig Sig) [DecidablePred T.access.authorized]
    (hindep : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval T.keyGen).support →
      ∀ S₀ S₁, T.access.authorized S₀ → T.access.authorized S₁ → ∀ m,
        ProbComp.eval (T.signCoalition pk sk S₀ m) = ProbComp.eval (T.signCoalition pk sk S₁ m))
    (A : PrivacyAdversary n PK SK M PartSig Sig) :
    T.privacyAdvantage A = 0 := by
  by_cases hc : T.access.authorized A.corrupt
  · simp [privacyAdvantage, privacyExperiment, hc, Experiment.advantage]
  · have heq : ProbComp.eval (T.privacyExperiment A false) =
        ProbComp.eval (T.privacyExperiment A true) := by
      simp only [privacyExperiment, ite_eq_right hc, ProbComp.eval_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
      rw [ProbOracleComp.eval_run, ProbOracleComp.eval_run]
      congr 1
      funext q
      cases q with
      | inl k => rfl
      | inr x =>
        cases x with
        | inl _ => rfl
        | inr c =>
          rcases c with ⟨m, S₀, S₁⟩
          dsimp only [OracleComp.sumHandler, privacyOracle]
          by_cases hauth : T.access.authorized S₀ ∧ T.access.authorized S₁
          · simp only [hauth, and_self, ↓reduceIte, Bool.false_eq_true]
            exact hindep pk sk hkeys S₀ S₁ hauth.left hauth.right m
          · simp only [hauth, ↓reduceIte]
    simp [privacyAdvantage, Experiment.advantage, heq]

/-- **Edge case (`t = n` / `AccessStructure.all`)**: when only `Finset.univ` is authorized, every
threshold scheme achieves advantage `0` in Attack Game 22.4. -/
theorem privacyAdvantage_eq_zero_of_all
    (T : ThresholdScheme n PK SK M PartSig Sig) [DecidablePred T.access.authorized]
    (hall : T.access = AccessStructure.all (Fin n))
    (A : PrivacyAdversary n PK SK M PartSig Sig) :
    T.privacyAdvantage A = 0 := by
  apply T.privacyAdvantage_eq_zero_of_coalitionIndep
  intro pk sk _ S₀ S₁ h₀ h₁ m
  rw [hall] at h₀ h₁
  have hs0 : S₀ = Finset.univ := (AccessStructure.all_authorized_iff_eq_univ S₀).mp h₀
  have hs1 : S₁ = Finset.univ := (AccessStructure.all_authorized_iff_eq_univ S₁).mp h₁
  rw [hs0, hs1]

/-- Threshold `(n, n)` corollary: when `T.access = AccessStructure.threshold (Fin n) n`, every
scheme achieves advantage `0` in Attack Game 22.4. -/
theorem privacyAdvantage_eq_zero_of_threshold_n
    (T : ThresholdScheme n PK SK M PartSig Sig) [DecidablePred T.access.authorized]
    (hthr : T.access = AccessStructure.threshold (Fin n) n)
    (A : PrivacyAdversary n PK SK M PartSig Sig) :
    T.privacyAdvantage A = 0 :=
  T.privacyAdvantage_eq_zero_of_all
    (hthr.trans (by
      simpa [Fintype.card_fin] using (AccessStructure.all_eq_threshold (Party := Fin n)).symm))
    A

end ThresholdScheme

namespace AccountableScheme

variable {n : ℕ} {PK SK M PartSig Sig : Type}

/-- Explicit PTS distinguisher against any subset-trace-correct `AccountableScheme`: corrupts `∅`,
submits one challenge `(m, S₀, S₁)`, and tests whether `trace pk m σ` is a subset of `S₁`. -/
@[expose] def traceSubsetAdversary (T : AccountableScheme n PK SK M PartSig Sig)
    (S₀ S₁ : Finset (Fin n)) (m : M) : PrivacyAdversary n PK SK M PartSig Sig where
  corrupt := ∅
  run pk _ := do
    let sigOpt ← ProbOracleComp.query (spec := PrivacySpec n M PartSig Sig) (.inr (m, S₀, S₁))
    return match sigOpt with
      | some σ =>
          match T.trace pk m σ with
          | some S' => decide (S' ⊆ S₁)
          | none => false
      | none => false

/-- **Accountability vs. Privacy Separation (`TraceSubsetCorrect`)**: if `S₀` and `S₁` are
authorized coalitions whose intersection `S₀ ∩ S₁` is unauthorized and `¬ T.access.authorized ∅`,
then `traceSubsetAdversary` achieves exact advantage `1` in Attack Game 22.4. -/
theorem privacyAdvantage_traceSubsetAdversary_eq_one
    (T : AccountableScheme n PK SK M PartSig Sig) [DecidablePred T.access.authorized]
    (hsub : T.TraceSubsetCorrect) (hempty : ¬ T.access.authorized ∅)
    {S₀ S₁ : Finset (Fin n)} (h₀ : T.access.authorized S₀) (h₁ : T.access.authorized S₁)
    (hinter : ¬ T.access.authorized (S₀ ∩ S₁)) (m : M) :
    T.toThresholdScheme.privacyAdvantage (traceSubsetAdversary T S₀ S₁ m) = 1 := by
  have hfalse : ProbComp.eval
      (T.toThresholdScheme.privacyExperiment (traceSubsetAdversary T S₀ S₁ m) false) =
      PMF.pure false := by
    simp only [ThresholdScheme.privacyExperiment, traceSubsetAdversary, ite_eq_right hempty,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, privacyOracle, ProbComp.eval_bind]
    rw [← PMF.bind_const (ProbComp.eval T.keyGen) (PMF.pure false)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    rcases keys with ⟨pk, sk⟩
    dsimp only
    simp only [h₀, h₁, and_self, ↓reduceIte, Bool.false_eq_true]
    rw [← PMF.bind_const (ProbComp.eval (T.signCoalition pk sk S₀ m)) (PMF.pure false)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun optSig hopt => ?_
    obtain ⟨σ, S', rfl, _, htr, hS', hS'sub⟩ := hsub pk sk hkeys S₀ h₀ m optSig hopt
    have hnot : ¬ (S' ⊆ S₁) := fun hsub₁ =>
      hinter (T.access.mono (Finset.subset_inter hS'sub hsub₁) hS')
    simp [htr, hnot]
  have htrue : ProbComp.eval
      (T.toThresholdScheme.privacyExperiment (traceSubsetAdversary T S₀ S₁ m) true) =
      PMF.pure true := by
    simp only [ThresholdScheme.privacyExperiment, traceSubsetAdversary, ite_eq_right hempty,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, privacyOracle, ProbComp.eval_bind]
    rw [← PMF.bind_const (ProbComp.eval T.keyGen) (PMF.pure true)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    rcases keys with ⟨pk, sk⟩
    dsimp only
    simp only [h₀, h₁, and_self, ↓reduceIte]
    rw [← PMF.bind_const (ProbComp.eval (T.signCoalition pk sk S₁ m)) (PMF.pure true)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun optSig hopt => ?_
    obtain ⟨σ, S', rfl, _, htr, _, hS'sub⟩ := hsub pk sk hkeys S₁ h₁ m optSig hopt
    simp [htr, hS'sub]
  simp [ThresholdScheme.privacyAdvantage, Experiment.advantage, hfalse, htrue,
    Game.advantage, Game.succProbability]

/-- For `(t, n)` threshold access structures with `1 ≤ t < n`, any `TraceSubsetCorrect` ATS has an
explicit `PrivacyAdversary` achieving exact advantage `1` in Attack Game 22.4. -/
theorem exists_privacyAdvantage_eq_one_of_threshold
    (T : AccountableScheme n PK SK M PartSig Sig) [DecidablePred T.access.authorized]
    {t : ℕ} (ht₁ : 1 ≤ t) (htn : t < n)
    (hthr : T.access = AccessStructure.threshold (Fin n) t)
    (hsub : T.TraceSubsetCorrect) (m : M) :
    ∃ A : PrivacyAdversary n PK SK M PartSig Sig, T.toThresholdScheme.privacyAdvantage A = 1 := by
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < t
  let i₀ : Fin n := ⟨0, by omega⟩
  let it : Fin n := ⟨t, htn⟩
  let S₁ : Finset (Fin n) := insert it (S₀.erase i₀)
  have hi0_mem : i₀ ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [i₀]⟩
  have hit_not : it ∉ S₀.erase i₀ := by
    simp [S₀, it]
  have hS0_card : S₀.card = t := by
    have hbij : S₀ = (Finset.range t).attach.image
        fun k => ⟨k.val, (Finset.mem_range.mp k.property).trans htn⟩ := by
      ext x
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
      exact ⟨fun hx => ⟨x.val, hx, rfl⟩, fun ⟨k, hk, hkx⟩ => hkx ▸ hk⟩
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      ext
      simpa [Fin.ext_iff] using hab
  have hS1_card : S₁.card = t := by
    rw [Finset.card_insert_of_notMem hit_not, Finset.card_erase_of_mem hi0_mem, hS0_card]
    omega
  have hempty : ¬ T.access.authorized ∅ := by
    rw [hthr, AccessStructure.threshold_authorized_iff]
    simp only [Finset.card_empty]
    omega
  have h₀ : T.access.authorized S₀ := by
    rw [hthr, AccessStructure.threshold_authorized_iff, hS0_card]
  have h₁ : T.access.authorized S₁ := by
    rw [hthr, AccessStructure.threshold_authorized_iff, hS1_card]
  have hinter : ¬ T.access.authorized (S₀ ∩ S₁) := by
    rw [hthr, AccessStructure.threshold_authorized_iff]
    have hsub_inter : S₀ ∩ S₁ ⊆ S₀.erase i₀ := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hx0, hx1⟩
      rcases Finset.mem_insert.mp hx1 with rfl | hxer
      · exfalso
        simp [S₀, it] at hx0
      · exact hxer
    have hcard_inter : (S₀ ∩ S₁).card ≤ t - 1 := by
      calc (S₀ ∩ S₁).card ≤ (S₀.erase i₀).card := Finset.card_le_card hsub_inter
        _ = t - 1 := by rw [Finset.card_erase_of_mem hi0_mem, hS0_card]
    omega
  exact ⟨traceSubsetAdversary T S₀ S₁ m,
    privacyAdvantage_traceSubsetAdversary_eq_one T hsub hempty h₀ h₁ hinter m⟩

/-- Coalition-tagging wrapper turning any `ThresholdScheme` into an `AccountableScheme` whose
signatures carry the signing coalition `(S, σ)`. -/
@[expose] def tagCoalition (T : ThresholdScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] :
    AccountableScheme n PK SK M PartSig (Finset (Fin n) × Sig) where
  access := T.access
  keyGen := T.keyGen
  shareSign := T.shareSign
  combine pk m S shares := (Option.map fun σ => (S, σ)) <$> T.combine pk m S shares
  verify pk m p := decide (T.access.authorized p.fst) && T.verify pk m p.snd
  trace pk m p :=
    if T.access.authorized p.fst && T.verify pk m p.snd then some p.fst else none

theorem tagCoalition_traceSound (T : ThresholdScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] :
    (tagCoalition T).TraceSound := by
  intro pk sk _ m p hp
  simp only [tagCoalition, Bool.and_eq_true, decide_eq_true_eq] at hp
  refine ⟨p.fst, ?_, hp.left⟩
  simp [tagCoalition, hp.left, hp.right]

theorem tagCoalition_traceCorrect (T : ThresholdScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] (hcorr : T.Correct) :
    (tagCoalition T).TraceCorrect := by
  intro pk sk hkeys S hS m optTag hopt
  simp only [tagCoalition, ThresholdScheme.signCoalition, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hopt
  obtain ⟨shares, hshares, optSig, hcomb, rfl⟩ := hopt
  have hmem : optSig ∈ (ProbComp.eval (T.signCoalition pk sk S m)).support := by
    simp only [ThresholdScheme.signCoalition, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    exact ⟨shares, hshares, hcomb⟩
  obtain ⟨σ, rfl, hver⟩ := hcorr pk sk hkeys S hS m optSig hmem
  have hSa : T.access.authorized S := hS
  refine ⟨(S, σ), rfl, ?_, ?_⟩
  · simp [tagCoalition, hSa, hver]
  · simp [tagCoalition, hSa, hver]

end AccountableScheme

end Private

section Asymptotic

/-- A security-parameter-indexed family of threshold signature schemes. -/
structure ThresholdFamily where
  /-- Number of parties at security parameter `k`. -/
  parties : ℕ → ℕ
  /-- Public key type at security parameter `k`. -/
  PK : ℕ → Type
  /-- Secret share type at security parameter `k`. -/
  SK : ℕ → Type
  /-- Message type at security parameter `k`. -/
  M : ℕ → Type
  /-- Partial signature type at security parameter `k`. -/
  PartSig : ℕ → Type
  /-- Signature type at security parameter `k`. -/
  Sig : ℕ → Type
  /-- Scheme at security parameter `k`. -/
  scheme : ∀ k, ThresholdScheme (parties k) (PK k) (SK k) (M k) (PartSig k) (Sig k)
  /-- Decidable authorization at each security parameter. -/
  [decAuth : ∀ k, DecidablePred (scheme k).access.authorized]
  /-- Decidable message equality at each security parameter. -/
  [decM : ∀ k, DecidableEq (M k)]

attribute [instance] ThresholdFamily.decAuth ThresholdFamily.decM

/-- A security-parameter-indexed family of accountable threshold signature schemes. -/
structure AccountableFamily where
  /-- Number of parties at security parameter `k`. -/
  parties : ℕ → ℕ
  /-- Public key type at security parameter `k`. -/
  PK : ℕ → Type
  /-- Secret share type at security parameter `k`. -/
  SK : ℕ → Type
  /-- Message type at security parameter `k`. -/
  M : ℕ → Type
  /-- Partial signature type at security parameter `k`. -/
  PartSig : ℕ → Type
  /-- Signature type at security parameter `k`. -/
  Sig : ℕ → Type
  /-- Accountable scheme at security parameter `k`. -/
  accScheme : ∀ k, AccountableScheme (parties k) (PK k) (SK k) (M k) (PartSig k) (Sig k)
  /-- Decidable authorization at each security parameter. -/
  [decAuth : ∀ k, DecidablePred (accScheme k).access.authorized]
  /-- Decidable message equality at each security parameter. -/
  [decM : ∀ k, DecidableEq (M k)]

attribute [instance] AccountableFamily.decAuth AccountableFamily.decM

/-- Project an `AccountableFamily` to its underlying `ThresholdFamily`. -/
@[expose] def AccountableFamily.toThresholdFamily (F : AccountableFamily) : ThresholdFamily where
  parties := F.parties
  PK := F.PK
  SK := F.SK
  M := F.M
  PartSig := F.PartSig
  Sig := F.Sig
  scheme k := (F.accScheme k).toThresholdScheme
  decAuth k := F.decAuth k
  decM k := F.decM k

namespace ThresholdFamily

/-- Static-corruption threshold unforgeability of a `ThresholdFamily` against an adversary class
`Adm` ([BonehShoup2023], Attack Game 22.1). -/
@[expose] def Unforgeable (F : ThresholdFamily)
    (Adm : (∀ k, ThresholdScheme.CorruptAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop) : Prop :=
  Game.Indistinguishable
    (fun A k => ProbComp.eval ((F.scheme k).unforgeExperiment (A k)))
    (fun _ _ => PMF.pure false) Adm

/-- Signer-subset privacy of a `ThresholdFamily` in Attack Game 22.4 ([BonehShoup2023],
Section 22.2.5) against an adversary class `Adm`. -/
@[expose] def SubsetPrivate (F : ThresholdFamily)
    (Adm : (∀ k, PrivacyAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop) : Prop :=
  Game.Indistinguishable
    (fun A k => ProbComp.eval ((F.scheme k).privacyExperiment (A k) false))
    (fun A k => ProbComp.eval ((F.scheme k).privacyExperiment (A k) true)) Adm

/-- **Private Threshold Signature (`PTS`)** ([BonehShoup2023], Definition 22.10): correct,
unforgeable against `AdmUnf`, and subset-private against `AdmPriv`. -/
@[expose] def Private (F : ThresholdFamily)
    (AdmUnf : (∀ k, ThresholdScheme.CorruptAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop)
    (AdmPriv : (∀ k, PrivacyAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop) : Prop :=
  (∀ k, (F.scheme k).Correct) ∧ F.Unforgeable AdmUnf ∧ F.SubsetPrivate AdmPriv

/-- Coalition-independent signing distributions imply `SubsetPrivate` against every adversary
class. -/
theorem SubsetPrivate.of_coalitionIndep {F : ThresholdFamily}
    (hindep : ∀ k pk sk, (pk, sk) ∈ (ProbComp.eval (F.scheme k).keyGen).support →
      ∀ S₀ S₁, (F.scheme k).access.authorized S₀ → (F.scheme k).access.authorized S₁ → ∀ m,
        ProbComp.eval ((F.scheme k).signCoalition pk sk S₀ m) =
          ProbComp.eval ((F.scheme k).signCoalition pk sk S₁ m))
    (Adm : (∀ k, PrivacyAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop) :
    F.SubsetPrivate Adm := by
  intro A _
  have h0 : ∀ k, Game.advantage
      (ProbComp.eval ((F.scheme k).privacyExperiment (A k) false))
      (ProbComp.eval ((F.scheme k).privacyExperiment (A k) true)) = 0 :=
    fun k => (F.scheme k).privacyAdvantage_eq_zero_of_coalitionIndep (hindep k) (A k)
  simp only [h0]
  exact negligible_zero

end ThresholdFamily

namespace AccountableFamily

/-- Victim-framing security of an `AccountableFamily` in Attack Game 22.3 against an adversary
class `Adm`. -/
@[expose] def VictimFramingSecure (F : AccountableFamily)
    (Adm : (∀ k, AccountableScheme.VictimFramingAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop) : Prop :=
  Game.Indistinguishable
    (fun A k => ProbComp.eval (AccountableScheme.victimFramingExperiment (F.accScheme k) (A k)))
    (fun _ _ => PMF.pure false) Adm

/-- **Accountable Threshold Signature (`ATS`) security** ([BonehShoup2023], Definition 22.9):
trace correctness, trace soundness, threshold
unforgeability, and victim-framing security. -/
@[expose] def Accountable (F : AccountableFamily)
    (AdmUnf : (∀ k, ThresholdScheme.CorruptAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop)
    (AdmFrame : (∀ k, AccountableScheme.VictimFramingAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop) : Prop :=
  (∀ k, (F.accScheme k).TraceCorrect ∧ (F.accScheme k).TraceSound) ∧
    F.toThresholdFamily.Unforgeable AdmUnf ∧ F.VictimFramingSecure AdmFrame

/-- Unbounded victim-framing indistinguishability together with `TraceSound`, `0 < F.parties k`,
nonempty messages/signatures, and polynomially bounded `parties` implies unbounded threshold
unforgeability. -/
theorem unforgeable_of_victimFraming_unbounded {F : AccountableFamily}
    (hsound : ∀ k, (F.accScheme k).TraceSound)
    (hpos : ∀ k, 0 < F.parties k)
    (hM : ∀ k, Nonempty (F.M k)) (hSig : ∀ k, Nonempty (F.Sig k))
    (hpoly : PolynomiallyBounded F.parties)
    (hsec : Game.Indistinguishable
      (fun (A : ∀ k, AccountableScheme.VictimFramingAdversary (F.parties k) (F.PK k) (F.SK k)
        (F.M k) (F.PartSig k) (F.Sig k)) k =>
        ProbComp.eval (AccountableScheme.victimFramingExperiment (F.accScheme k) (A k)))
      (fun _ _ => PMF.pure false) (fun _ => True)) :
    F.toThresholdFamily.Unforgeable (fun _ => True) := by
  intro A _
  classical
  have hex : ∀ k, ∃ B : AccountableScheme.VictimFramingAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k),
      Experiment.succProbability ((F.toThresholdFamily.scheme k).unforgeExperiment (A k)) ≤
        (F.parties k : ℝ≥0) *
          Experiment.succProbability
            (AccountableScheme.victimFramingExperiment (F.accScheme k) B) := by
    intro k
    have hk := (F.accScheme k).exists_succProbability_unforge_le_card_mul (hsound k) (A k)
    rcases hk with h0 | ⟨B, _, hle⟩
    · refine ⟨⟨⟨0, hpos k⟩,
        fun _ _ => pure (Classical.choice (hM k), Classical.choice (hSig k))⟩, ?_⟩
      change Experiment.succProbability
        ((F.accScheme k).toThresholdScheme.unforgeExperiment (A k)) ≤ _
      rw [h0]
      positivity
    · exact ⟨B, hle⟩
  choose B hB using hex
  have hneg := hsec.negligible_succProbability B True.intro
  have hmul : Negligible (fun k => (F.parties k : ℝ≥0) *
      Game.succProbability (ProbComp.eval
        (AccountableScheme.victimFramingExperiment (F.accScheme k) (B k)))) := by
    simpa only [mul_comm] using Negligible.polynomiallyBounded_mul hneg hpoly
  refine negligible_of_le hmul fun k => ?_
  simpa only [Game.advantage_pure_false, Experiment.succProbability] using hB k

/-- Any adversary family achieving advantage `1` at every parameter refutes `SubsetPrivate`. -/
theorem not_subsetPrivate_of_advantage_one {F : ThresholdFamily}
    {AdmUnf : (∀ k, ThresholdScheme.CorruptAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop}
    {AdmPriv : (∀ k, PrivacyAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop}
    (hadm : ∃ A : (∀ k, PrivacyAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)),
      AdmPriv A ∧ ∀ k, (F.scheme k).privacyAdvantage (A k) = 1) :
    ¬ F.SubsetPrivate AdmPriv ∧ ¬ F.Private AdmUnf AdmPriv := by
  have hnot : ¬ F.SubsetPrivate AdmPriv := by
    intro hpriv
    obtain ⟨A, hAadm, hAone⟩ := hadm
    have hneg := hpriv A hAadm
    have heq : (fun k => Game.advantage
        (ProbComp.eval ((F.scheme k).privacyExperiment (A k) false))
        (ProbComp.eval ((F.scheme k).privacyExperiment (A k) true))) = fun _ => 1 := by
      funext k
      exact hAone k
    rw [heq] at hneg
    exact not_negligible_const one_ne_zero hneg
  exact ⟨hnot, fun h => hnot h.right.right⟩

/-- Every `AccountableFamily` with nontrivial `(t k, F.parties k)` threshold access (`1 ≤ t k <
parties k`) and `TraceSubsetCorrect` admits an explicit adversary family achieving advantage `1` at
every security parameter `k`. -/
theorem exists_privacyAdvantage_eq_one_family {F : AccountableFamily}
    (t : ℕ → ℕ) (ht₁ : ∀ k, 1 ≤ t k) (htn : ∀ k, t k < F.parties k)
    (hthr : ∀ k, (F.accScheme k).access = AccessStructure.threshold (Fin (F.parties k)) (t k))
    (hsub : ∀ k, (F.accScheme k).TraceSubsetCorrect) (m : ∀ k, F.M k) :
    ∃ A : (∀ k, PrivacyAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)),
      ∀ k, (F.toThresholdFamily.scheme k).privacyAdvantage (A k) = 1 := by
  choose A hA using fun k =>
    (F.accScheme k).exists_privacyAdvantage_eq_one_of_threshold (ht₁ k) (htn k) (hthr k) (hsub k)
      (m k)
  exact ⟨A, hA⟩

/-- **Accountability vs. Privacy Separation (`AccountableFamily`)**: no nontrivial `(t k, F.parties
k)` threshold family with `1 ≤ t k < F.parties k` and `TraceSubsetCorrect` can satisfy unbounded
`SubsetPrivate` (or `Private`). -/
theorem not_subsetPrivate_of_threshold {F : AccountableFamily}
    (t : ℕ → ℕ) (ht₁ : ∀ k, 1 ≤ t k) (htn : ∀ k, t k < F.parties k)
    (hthr : ∀ k, (F.accScheme k).access = AccessStructure.threshold (Fin (F.parties k)) (t k))
    (hsub : ∀ k, (F.accScheme k).TraceSubsetCorrect) (m : ∀ k, F.M k) :
    ¬ F.toThresholdFamily.SubsetPrivate (fun _ => True) := by
  obtain ⟨A, hA⟩ := exists_privacyAdvantage_eq_one_family t ht₁ htn hthr hsub m
  exact (not_subsetPrivate_of_advantage_one (F := F.toThresholdFamily)
    (AdmUnf := fun _ => True) ⟨A, True.intro, hA⟩).left

end AccountableFamily

end Asymptotic

end Cslib.Crypto.Protocols.Threshold
