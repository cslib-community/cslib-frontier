/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Protocols.Threshold.Signature
public import CslibFrontier.Languages.Probabilistic.SampleEach
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SuppCases

/-!
# Accountable and Private Threshold Signatures

This module builds **Accountable Threshold Signatures (`ATS`)** and **Private Threshold Signatures
(`PTS`)** from [BonehShoup2023], Version 0.6, Section 22.2.5 ("Accountability versus privacy",
printed pp. 938–943 / PDF pp. 952–957) directly on top of
`Cslib.Crypto.Protocols.Threshold.Signature.Scheme` (Definition 22.3, with separate verification
key `VK` and combiner public key `PKC`):

* **Coalition signing (`Scheme.signCoalition`)**: runs `ProbComp.sampleEach` across a coalition
  `J : Finset Party` and combines the resulting shares via `S.combine pkc m`.
* **Accountable threshold signatures (`AccountableScheme`, Definition 22.8)**: extends
  `Signature.Scheme` with a deterministic public tracing algorithm `trace : VK → M → Sig →
  Option (Finset Party)`, together with `TraceSound`, `TraceCorrect` (on `J.card = T.threshold`,
  matching Definition 22.8), and `TraceSubsetCorrect` (generalizing to `T.threshold ≤ J.card`).
* **Victim-framing security (Attack Game 22.3 and Definition 22.9)**: two-stage probabilistic
  `VictimFramingAdversary` (choosing `(victim, st)` at setup and receiving `(vk, pkc)` and all
  keys outside `victim`), `victimFramingExperiment`, `multiVictimFramingExperiment`, exact
  embedding `VictimFramingAdversary.toStaticForger`, uniform randomized victim-guessing reduction
  `toVictimFraming`, concrete `Fintype.card Party`-factor reductions from both multi-victim framing
  and gap-secure threshold unforgeability (`thresholdEufCmaExperiment`, Attack Game 22.9 / Remark
  22.17) to single-victim framing, and asymptotic `VictimFramingSecure`.
* **Private threshold signatures (Attack Game 22.4 and Definition 22.10, fixed-parameter form)**:
  public-only `PTSAdversary` receiving only `vk` (never `pkc`), `Scheme.ptsExperiment` comparing
  `S` against a regular non-threshold `Cslib.Crypto.Signature.Scheme VK SK₁ M Sig`,
  `Scheme.ptsAdvantage`, `Scheme.regularOfCoalitionIndep` (keeping `pkc` inside `S₁`'s secret key),
  fixed-parameter asymptotic `Scheme.FixedParamsPrivate`, and an **original** quantitative
  `≥ 3 / 4` accountability-vs.-privacy separation (`traceSubsetAdversary`,
  `ptsAdvantage_traceSubsetAdversary_ge`, `not_fixedParamsPrivate_of_coalition_pair`,
  `not_fixedParamsPrivate_of_threshold`).

## Scope

This module models the typed program-level syntax, attack games, concrete reductions, asymptotic
predicates, and original accountability-vs.-privacy separations of [BonehShoup2023], Version 0.6,
Section 22.2.5 (Definitions 22.8–22.10, Attack Games 22.3–22.4; printed pp. 938–943 / PDF
pp. 952–957), noting the following deviations from the source text:

* Inheriting `Signature.Scheme` fixes `(Party, threshold)` in the scheme type rather than letting
  adversaries choose `(N, t)` at setup. In particular, `Scheme.FixedParamsPrivate` compares each
  security parameter `κ` against a `κ`-indexed regular scheme `S₁ κ`, so it models fixed-parameter
  coalition hiding (dropping Definition 22.10's `(N, t)`-hiding requirement, which is why
  unanimous `t = N` coexistence `FixedParamsPrivate.of_unanimous` holds even when `vk` reveals
  `N`). Refuting `FixedParamsPrivate` is therefore strictly stronger than refuting `(N, t)`-hiding
  PTS privacy at any fixed schedule `(N(κ), t(κ))`.
* `AccountableScheme.TraceSound` requires `T.threshold ≤ J.card` (allowing traced coalitions of
  size `≥ t` rather than exact size `t`), and `TraceSubsetCorrect` generalizes `TraceCorrect` from
  `J.card = T.threshold` to `T.threshold ≤ J.card`.
* The concrete randomized victim-guessing bounds `succProbability_multiVictimFraming_le_card_mul`,
  `succProbability_thresholdEufCma_le_multiVictim`, and
  `succProbability_thresholdEufCma_le_card_mul` are intermediate concrete reduction steps connecting
  Attack Game 22.9 (`thresholdEufCmaExperiment`) and multi-victim framing to Attack Game 22.3
  (`victimFramingExperiment`); their uniform strict-PPT word-level companion
  (`WordAccountableScheme`, `wordToVictimFraming`, `isPPT_wordToVictimFraming`,
  `succProbability_wordVictimFraming_eq_mul_toVictimFraming`, and asymptotic closure
  `WordAccountableScheme.VictimFramingSecure.thresholdStaticEUFCMA`) is formalized in
  `CslibFrontier/Crypto/Protocols/Threshold/AccountablePrivate/Word.lean`.
* The quantitative `≥ 3 / 4` ATS-vs.-PTS separation (`ptsAdvantage_traceSubsetAdversary_ge`,
  `not_fixedParamsPrivate_of_coalition_pair`, `not_fixedParamsPrivate_of_threshold`) is original
  (formalizing the informal tension between accountability and privacy discussed in
  [BonehShoup2023], Section 22.2.5).
* No framing-secure ATS construction (such as [BonehShoup2023], Section 22.2.1's per-party signed
  tag or Section 22.2.6's BLS-ATS) or interactive signing protocol is included here (`#5684`).

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.signCoalition`: honest coalition signing
  producing `Option Sig` via `S.combine pkc m`.
* `Cslib.Crypto.Protocols.Threshold.Signature.AccountableScheme`,
  `AccountableScheme.TraceSound`, `AccountableScheme.TraceCorrect`,
  `AccountableScheme.TraceSubsetCorrect`: accountable threshold signature schemes
  ([BonehShoup2023], Definition 22.8).
* `Cslib.Crypto.Protocols.Threshold.Signature.VictimFramingAdversary`,
  `victimFramingExperiment`, `multiVictimFramingExperiment`, `toVictimFraming`,
  `VictimFramingSecure`: Attack Game 22.3, uniform randomized victim-guessing reduction, and
  asymptotic victim-framing security ([BonehShoup2023], Definition 22.9).
* `Cslib.Crypto.Protocols.Threshold.Signature.PTSAdversary`, `Scheme.ptsExperiment`,
  `Scheme.ptsAdvantage`, `Scheme.regularOfCoalitionIndep`, `Scheme.FixedParamsPrivate`: Attack
  Game 22.4 and fixed-parameter PTS privacy against a regular `Signature.Scheme` (after
  [BonehShoup2023], Definition 22.10).

## Main results

* `Cslib.Crypto.Protocols.Threshold.Signature.eval_multiVictimFraming_toStaticForger`: exact
  distribution preservation when embedding `VictimFramingAdversary` into `StaticForger`.
* `Cslib.Crypto.Protocols.Threshold.Signature.succProbability_multiVictimFraming_le_card_mul`,
  `succProbability_thresholdEufCma_le_multiVictim`,
  `succProbability_thresholdEufCma_le_card_mul`: concrete uniform randomized victim-guessing
  reduction steps from multi-victim framing and gap-secure threshold unforgeability (Attack Game
  22.9) to Attack Game 22.3 under `TraceSound`.
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.ptsAdvantage_regularOfCoalitionIndep_eq_zero`,
  `Scheme.FixedParamsPrivate.of_coalitionIndep`, `Scheme.FixedParamsPrivate.of_unanimous`:
  coalition-independent signing and unanimous `t = N` schemes achieve exact advantage `0` in
  fixed-parameter Attack Game 22.4.
* `AccountableScheme.ptsAdvantage_traceSubsetAdversary_ge`,
  `AccountableScheme.not_fixedParamsPrivate_of_coalition_pair`,
  `AccountableScheme.not_fixedParamsPrivate_of_threshold`: original quantitative accountability vs.
  privacy separation (`ptsAdvantage ≥ 3 / 4` against every regular `Signature.Scheme`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 22.2.1, Definition 22.3 (printed p. 930 / PDF p. 944), Section 22.2.5 (Definitions
  22.8–22.10, Attack Games 22.3–22.4; printed pp. 938–943 / PDF pp. 952–957), and Section 22.6.1
  (Attack Game 22.9 / Remark 22.17; printed pp. 988–990 / PDF pp. 1002–1004).
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.Signature

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section CoalitionSigning

variable {Party VK PKC SK M Share Sig : Type}

/-- Honest coalition signing: every party in `J` independently runs `S.signShare (sk i) m` via
`ProbComp.sampleEach`, and `S.combine pkc m` combines the resulting partial share map, returning
`some sig` on `.signature sig` and `none` on `.blame _`. -/
@[expose] noncomputable def Scheme.signCoalition [DecidableEq Party]
    (S : Scheme Party VK PKC SK M Share Sig)
    (pkc : PKC) (sk : Party → SK) (J : Finset Party) (m : M) : ProbComp (Option Sig) := do
  let shares ← ProbComp.sampleEach (ι := J) fun i => S.signShare (sk i.val) m
  let shareMap : Party → Option Share := fun i =>
    if hi : i ∈ J then some (shares ⟨i, hi⟩) else none
  return match S.combine pkc m shareMap with
  | .signature sig => some sig
  | .blame _ => none

/-- Under `Scheme.Correct`, every output in the support of `S.signCoalition pkc sk J m` for a
coalition `J` of size at least `S.threshold` is `some sig` accepted by `S.verify vk m`. -/
theorem Scheme.mem_support_signCoalition_of_correct [DecidableEq Party]
    {S : Scheme Party VK PKC SK M Share Sig} (hcorr : S.Correct)
    {vk : VK} {pkc : PKC} {sk : Party → SK}
    (hkeys : (vk, pkc, sk) ∈ (ProbComp.eval S.keyGen).support)
    {J : Finset Party} (hJ : S.threshold ≤ J.card) (m : M)
    {optSig : Option Sig} (hopt : optSig ∈ (ProbComp.eval (S.signCoalition pkc sk J m)).support) :
    ∃ sig, optSig = some sig ∧ S.verify vk m sig = true := by
  simp only [Scheme.signCoalition] at hopt
  supp_cases hopt with ⟨shares, hshares, rfl⟩
  rw [ProbComp.mem_support_sampleEach_iff] at hshares
  obtain ⟨sig, hcomb, hver⟩ := hcorr vk pkc sk m J
    (fun i => if hi : i ∈ J then some (shares ⟨i, hi⟩) else none) hkeys hJ
    (fun i hi => ⟨shares ⟨i, hi⟩, hshares ⟨i, hi⟩, by simp [hi]⟩)
    (fun i hi => by simp [hi])
  exact ⟨sig, by simp [hcomb], hver⟩

end CoalitionSigning

section Accountable

/-- An **Accountable Threshold Signature (`ATS`)** scheme ([BonehShoup2023], Version 0.6,
Definition 22.8, printed pp. 939–940 / PDF pp. 953–954): extends `Signature.Scheme` with a
deterministic public tracing algorithm `trace vk m sig` returning an identified signing coalition
or `none`. -/
structure AccountableScheme (Party VK PKC SK M Share Sig : Type)
    extends Scheme Party VK PKC SK M Share Sig where
  /-- Deterministic public tracing algorithm identifying the signing coalition for
  `(vk, m, sig)`. -/
  trace : VK → M → Sig → Option (Finset Party)

variable {Party VK PKC SK M Share Sig τ : Type}

/-- Trace soundness ([BonehShoup2023], Version 0.6, Definition 22.8, printed p. 939 / PDF p. 953,
relaxing exact size `t` to `T.threshold ≤ J.card`): under every supported key triple `(vk, pkc,
sk)`, every verifying signature traces to `some J` with at least `T.threshold` parties. -/
@[expose] def AccountableScheme.TraceSound
    (T : AccountableScheme Party VK PKC SK M Share Sig) : Prop :=
  ∀ vk pkc sk, (vk, pkc, sk) ∈ (ProbComp.eval T.keyGen).support →
    ∀ m sig, T.verify vk m sig = true →
      ∃ J, T.trace vk m sig = some J ∧ T.threshold ≤ J.card

/-- Exact trace correctness ([BonehShoup2023], Version 0.6, Definition 22.8, printed pp. 939–940 /
PDF pp. 953–954): honestly signing `m` with any `T.threshold`-element coalition `J` produces
`some sig` that verifies and traces to `some J`. -/
@[expose] def AccountableScheme.TraceCorrect [DecidableEq Party]
    (T : AccountableScheme Party VK PKC SK M Share Sig) : Prop :=
  ∀ vk pkc sk, (vk, pkc, sk) ∈ (ProbComp.eval T.keyGen).support →
    ∀ J : Finset Party, J.card = T.threshold → ∀ m,
      ∀ optSig ∈ (ProbComp.eval (T.signCoalition pkc sk J m)).support,
        ∃ sig, optSig = some sig ∧ T.verify vk m sig = true ∧ T.trace vk m sig = some J

/-- Subset trace correctness (superset generalization matching `Scheme.Correct`): honestly signing
`m` with any coalition `J` of size at least `T.threshold` produces `some sig` that verifies and
traces to a sub-coalition `J' ⊆ J` of size at least `T.threshold`. When `J.card = T.threshold`,
this forces `J' = J` (recovering `TraceCorrect`). -/
@[expose] def AccountableScheme.TraceSubsetCorrect [DecidableEq Party]
    (T : AccountableScheme Party VK PKC SK M Share Sig) : Prop :=
  ∀ vk pkc sk, (vk, pkc, sk) ∈ (ProbComp.eval T.keyGen).support →
    ∀ J : Finset Party, T.threshold ≤ J.card → ∀ m,
      ∀ optSig ∈ (ProbComp.eval (T.signCoalition pkc sk J m)).support,
        ∃ sig J', optSig = some sig ∧ T.verify vk m sig = true ∧
          T.trace vk m sig = some J' ∧ T.threshold ≤ J'.card ∧ J' ⊆ J

/-- Two-stage adversary for **Attack Game 22.3 (ATS victim-framing game)** ([BonehShoup2023],
Version 0.6, §22.2.5, printed p. 940 / PDF p. 954): Stage 1 (`choose`) probabilistically selects
the target honest party `victim` and state `st`; Stage 2 (`forge`) receives `st`, `vk`, `pkc`, and
all secret shares except `victim`'s (`corruptKeys (Finset.univ.erase victim) sk`), queries a
partial-signing oracle for `victim`, and outputs `(m, sig)`. -/
structure VictimFramingAdversary (Party VK PKC SK M Share Sig τ : Type) where
  /-- Stage 1: probabilistically select the target honest victim and internal state. -/
  choose : ProbComp (Party × τ)
  /-- Stage 2: given `st`, `vk`, `pkc`, all shares outside `victim`, and `victim`'s partial-signing
  oracle, output `(m, sig)`. -/
  forge : τ → VK → PKC → (Party → Option SK) →
    ProbOracleComp (fun _ : M => Share) (M × Sig)

/-- Winning condition of Attack Game 22.3 (single victim): `sig` verifies under `vk` on `m`,
`victim` lies in the traced coalition `J`, and `m` was never queried to `victim`'s partial-signing
oracle. -/
@[expose] def victimFramingWin [DecidableEq Party] [DecidableEq M]
    (T : AccountableScheme Party VK PKC SK M Share Sig)
    (victim : Party) (vk : VK) (m : M) (sig : Sig) (log : List (M × Share)) : Bool :=
  T.verify vk m sig &&
    (match T.trace vk m sig with
    | some J => decide (victim ∈ J)
    | none => false) &&
    decide (m ∉ log.map Prod.fst)

/-- **Attack Game 22.3 (ATS victim-framing game)** ([BonehShoup2023], Version 0.6, §22.2.5,
printed p. 940 / PDF p. 954, with fixed `(Party, threshold)`): Stage 1 selects `(victim, st)`,
key generation samples `(vk, pkc, sk)`, Stage 2 receives `(st, vk, pkc)` and all secret shares
except `sk victim` with adaptive signing-share queries for `victim`, and accepts when
`victimFramingWin` holds. -/
@[expose] def victimFramingExperiment [Fintype Party] [DecidableEq Party] [DecidableEq M]
    (T : AccountableScheme Party VK PKC SK M Share Sig)
    (A : VictimFramingAdversary Party VK PKC SK M Share Sig τ) : Experiment := do
  let (victim, st) ← A.choose
  let (vk, pkc, sk) ← T.keyGen
  let ((m, sig), log) ←
    (A.forge st vk pkc (corruptKeys (Finset.univ.erase victim) sk)).runLog
      (fun m => T.signShare (sk victim) m)
  return victimFramingWin T victim vk m sig log

/-- Winning condition of the general corrupt-coalition framing game: `sig` verifies on `m` and
`trace vk m sig` returns `some J` containing some uncorrupted party `v ∉ corrupt` who was never
queried on `m`. -/
@[expose] def multiVictimFramingWin [DecidableEq Party] [DecidableEq M]
    (T : AccountableScheme Party VK PKC SK M Share Sig)
    (corrupt : Finset Party) (vk : VK) (m : M) (sig : Sig)
    (log : List ((Party × M) × Option Share)) : Bool :=
  T.verify vk m sig &&
    match T.trace vk m sig with
    | some J => decide (∃ v ∈ J, v ∉ corrupt ∧ (v, m) ∉ log.map Prod.fst)
    | none => false

/-- General corrupt-coalition framing experiment for any `StaticForger`: unlike
`thresholdEufCmaExperiment`, `corrupt` is unrestricted (may have size `≥ T.threshold`, e.g.
`N - 1` parties framing a single honest party). -/
@[expose] def multiVictimFramingExperiment [DecidableEq Party] [DecidableEq M]
    (T : AccountableScheme Party VK PKC SK M Share Sig)
    (A : StaticForger Party VK PKC SK M Share Sig τ) : Experiment := do
  let (corrupt, st) ← A.choose
  let (vk, pkc, sk) ← T.keyGen
  let ((m, sig), log) ←
    (A.forge st vk pkc (corruptKeys corrupt sk)).runLogWith
      (signingSharePolicy T.toScheme corrupt sk)
  return multiVictimFramingWin T corrupt vk m sig log

/-- Embed a single-victim framing adversary into `StaticForger` by corrupting
`Finset.univ.erase victim` and forwarding queries for `victim`. -/
@[expose] def VictimFramingAdversary.toStaticForger [Fintype Party] [DecidableEq Party]
    [Inhabited Share]
    (A : VictimFramingAdversary Party VK PKC SK M Share Sig τ) :
    StaticForger Party VK PKC SK M Share Sig (Party × τ) where
  choose := (fun (v, st) => (Finset.univ.erase v, (v, st))) <$> A.choose
  forge := fun (v, st) vk pkc corruptK =>
    ProbOracleComp.simulate
      (fun m => (fun opt => opt.getD default) <$> ProbOracleComp.query (v, m))
      (A.forge st vk pkc corruptK)

/-- Uniform randomized victim-guessing reduction (following the victim-guessing technique of
[BonehShoup2023], Version 0.6, §22.2.5, p. 940): runs `A.choose`, guesses `v ← ProbComp.uniform
Party` uniformly at setup, masks `otherKeys` to `corrupt`, answers queries to `i ∈ corrupt` with
`none`, forwards queries to `v` to `v`'s oracle, and simulates all remaining honest parties locally
using `otherKeys`. -/
@[expose] noncomputable def toVictimFraming [Fintype Party] [Nonempty Party] [DecidableEq Party]
    (S : Scheme Party VK PKC SK M Share Sig)
    (A : StaticForger Party VK PKC SK M Share Sig τ) :
    VictimFramingAdversary Party VK PKC SK M Share Sig (Finset Party × τ × Party) where
  choose := do
    let (corrupt, st) ← A.choose
    let v ← ProbComp.uniform Party
    return (v, (corrupt, st, v))
  forge := fun (corrupt, st, v) vk pkc otherKeys =>
    ProbOracleComp.simulate
      (fun (i, m) =>
        if i ∈ corrupt then pure none
        else if i = v then some <$> ProbOracleComp.query m
        else match otherKeys i with
          | some ski => some <$> ProbOracleComp.sample (S.signShare ski m)
          | none => pure none)
      (A.forge st vk pkc fun i => if i ∈ corrupt then otherKeys i else none)

private theorem eval_runLogWith_toStaticForger [Fintype Party] [DecidableEq Party]
    [Inhabited Share] (S : Scheme Party VK PKC SK M Share Sig)
    (sk : Party → SK) (victim : Party)
    {α : Type} (prog : ProbOracleComp (fun _ : M => Share) α) :
    ProbComp.eval
      ((ProbOracleComp.simulate
        (fun m => (fun opt => opt.getD default) <$> ProbOracleComp.query (victim, m))
        prog).runLogWith (signingSharePolicy S (Finset.univ.erase victim) sk)) =
    (ProbComp.eval (prog.runLog fun m => S.signShare (sk victim) m)).map
      (fun res => (res.fst, res.snd.map fun e => ((victim, e.fst), some e.snd))) := by
  let rep : List (M × Share) → List ((Party × M) × Option Share) :=
    List.map fun e => ((victim, e.fst), some e.snd)
  let oVictim : (q : M) → StateT (List (M × Share)) PMF Share :=
    fun m s => ProbComp.eval ((fun r => (r, s ++ [(m, r)])) <$> S.signShare (sk victim) m)
  let oMulti :
      (q : Party × M) → StateT (List ((Party × M) × Option Share)) PMF (Option Share) :=
    fun q s => ProbComp.eval
      (ProbOracleComp.logOracle (signingSharePolicy S (Finset.univ.erase victim) sk) q s)
  let oMulti' : (q : M) → StateT (List ((Party × M) × Option Share)) PMF Share :=
    fun m s => ProbOracleComp.runWith oMulti
      ((fun opt => opt.getD default) <$> ProbOracleComp.query (victim, m)) s
  have hsim := ProbOracleComp.runWith_simulate oMulti
    (fun m => (fun opt => opt.getD default) <$> ProbOracleComp.query (victim, m)) prog []
  have hmap := ProbOracleComp.runWith_map_state oVictim oMulti' rep (fun m s => by
    simp only [oVictim, oMulti', oMulti, rep, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.logOracle, signingSharePolicy,
      Finset.mem_erase, ne_eq, not_true_eq_false, false_and, not_false_eq_true, ↓reduceIte,
      ProbComp.eval_map, PMF.map_comp, Function.comp_def, Prod.map, id_eq, List.map_append,
      List.map_cons, List.map_nil, Option.getD_some]) prog []
  change ProbComp.eval (((ProbOracleComp.simulate _ prog).runState _).run []) =
    (ProbComp.eval ((prog.runState _).run [])).map _
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState]
  exact hsim.trans hmap.symm

/-- Embedding `A : VictimFramingAdversary` into `StaticForger` preserves the exact distribution of
Attack Game 22.3. -/
theorem eval_multiVictimFraming_toStaticForger [Fintype Party] [DecidableEq Party] [DecidableEq M]
    [Inhabited Share] (T : AccountableScheme Party VK PKC SK M Share Sig)
    (A : VictimFramingAdversary Party VK PKC SK M Share Sig τ) :
    ProbComp.eval (multiVictimFramingExperiment T A.toStaticForger) =
      ProbComp.eval (victimFramingExperiment T A) := by
  simp only [multiVictimFramingExperiment, victimFramingExperiment,
    VictimFramingAdversary.toStaticForger, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
  refine congrArg _ (funext fun ⟨victim, st⟩ => ?_)
  dsimp only [Function.comp_def]
  refine congrArg _ (funext fun ⟨vk, pkc, sk⟩ => ?_)
  have hrun := eval_runLogWith_toStaticForger T.toScheme sk victim
    (A.forge st vk pkc (corruptKeys (Finset.univ.erase victim) sk))
  change (ProbComp.eval _ >>= fun res => ProbComp.eval (pure _)) =
    (ProbComp.eval _ >>= fun res => ProbComp.eval (pure _))
  simp only [Probability.PMF.monad_bind_eq_bind]
  rw [hrun, PMF.bind_map]
  refine congrArg _ (funext fun ⟨⟨m, sig⟩, log⟩ => ?_)
  simp only [Function.comp_def, ProbComp.eval_pure, multiVictimFramingWin, victimFramingWin]
  congr 1
  cases T.verify vk m sig
  · simp
  · cases T.trace vk m sig
    · simp
    · rename_i J
      simp only [Bool.true_and]
      refine Bool.eq_iff_iff.mpr ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_map,
        Finset.mem_erase, Finset.mem_univ, and_true, not_not]
      constructor
      · rintro ⟨v, hvJ, rfl, hvm⟩
        exact ⟨hvJ, fun ⟨⟨m', sh⟩, hmem, hm⟩ => hvm ⟨((v, m'), some sh),
          ⟨(m', sh), hmem, rfl⟩, by simpa using hm⟩⟩
      · rintro ⟨hvJ, hm⟩
        refine ⟨victim, hvJ, rfl, fun ⟨⟨⟨i, m'⟩, opt⟩, ⟨⟨m'', sh⟩, hmem, hpair⟩, heq⟩ => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj hpair).left
        exact hm ⟨(m'', sh), hmem, (Prod.mk.inj heq).right⟩

/-- Project a multi-party signing log onto the queries directed at `v` that returned `some`. -/
private def filterVictimLog [DecidableEq Party] (v : Party)
    (log : List ((Party × M) × Option Share)) : List (M × Share) :=
  log.filterMap fun entry =>
    if entry.fst.fst = v then
      entry.snd.map fun sh => (entry.fst.snd, sh)
    else none

private theorem mem_map_filterVictimLog_of_notMem [DecidableEq Party]
    (v : Party) (corrupt : Finset Party) (hv : v ∉ corrupt)
    (S : Scheme Party VK PKC SK M Share Sig) (sk : Party → SK)
    {α : Type} (prog : ProbOracleComp (fun _ : Party × M => Option Share) α)
    (res : α × List ((Party × M) × Option Share))
    (hres : res ∈ (ProbComp.eval (prog.runLogWith (signingSharePolicy S corrupt sk))).support)
    (m : M) :
    m ∈ (filterVictimLog v res.snd).map Prod.fst ↔ (v, m) ∈ res.snd.map Prod.fst := by
  simp only [List.mem_map, filterVictimLog, List.mem_filterMap]
  constructor
  · rintro ⟨⟨m', sh⟩, ⟨⟨⟨i, m''⟩, opt⟩, hentry, hfilt⟩, rfl⟩
    split_ifs at hfilt with hiv
    obtain ⟨_, -, hpm⟩ := Option.map_eq_some_iff.mp hfilt
    exact ⟨((i, m''), opt), hentry, Prod.ext hiv (Prod.mk.inj hpm).left⟩
  · rintro ⟨⟨⟨i, m''⟩, opt⟩, hentry, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hsome : opt.isSome = true := ProbOracleComp.forall_mem_runLogWith
      (P := fun p : (Party × M) × Option Share => p.fst.fst = i → p.snd.isSome = true)
      (fun _ ⟨j, qm⟩ _ h _ hr heq => by
        simp only [signingSharePolicy] at h
        rw [show j = i from heq, ite_eq_left hv] at h
        obtain rfl := Option.some.inj h
        supp_cases hr
        rfl) prog hres ((i, m''), opt) hentry rfl
    cases opt with
    | none => simp at hsome
    | some sh => exact ⟨(m'', sh), ⟨((i, m''), some sh), hentry, by simp⟩, rfl⟩

private theorem eval_runLogWith_toVictimFraming [Fintype Party] [DecidableEq Party]
    (S : Scheme Party VK PKC SK M Share Sig)
    (corrupt : Finset Party) (sk : Party → SK) (v : Party) (hv : v ∉ corrupt)
    {α : Type} (prog : ProbOracleComp (fun _ : Party × M => Option Share) α) :
    (ProbComp.eval (prog.runLogWith (signingSharePolicy S corrupt sk))).map
      (fun res => (res.fst, filterVictimLog v res.snd)) =
    ProbComp.eval
      ((ProbOracleComp.simulate
        (fun (i, m) =>
          if i ∈ corrupt then pure none
          else if i = v then some <$> ProbOracleComp.query m
          else match corruptKeys (Finset.univ.erase v) sk i with
            | some ski => some <$> ProbOracleComp.sample (S.signShare ski m)
            | none => pure none)
        prog).runLog (fun m => S.signShare (sk v) m)) := by
  let oMulti q s := ProbComp.eval (ProbOracleComp.logOracle (signingSharePolicy S corrupt sk) q s)
  let oVictim m s := ProbComp.eval ((fun r => (r, s ++ [(m, r)])) <$> S.signShare (sk v) m)
  let handler : (q : Party × M) → ProbOracleComp (fun _ : M => Share) (Option Share) :=
    fun (i, m) => if i ∈ corrupt then pure none else if i = v then some <$> ProbOracleComp.query m
      else match corruptKeys (Finset.univ.erase v) sk i with
        | some ski => some <$> ProbOracleComp.sample (S.signShare ski m)
        | none => pure none
  have hmap := ProbOracleComp.runWith_map_state oMulti
    (fun q s => ProbOracleComp.runWith oVictim (handler q) s) (filterVictimLog v)
    (fun ⟨i, m⟩ s => by
      dsimp only [oMulti, handler, ProbOracleComp.logOracle, signingSharePolicy]
      by_cases hic : i ∈ corrupt
      · simp [hic, ProbComp.eval_pure, default]
      · by_cases hiv : i = v
        · subst hiv
          simp [hic, filterVictimLog, List.filterMap_append, oVictim, ProbComp.eval_map,
            PMF.map_comp, Function.comp_def, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query]
        · simp [hic, hiv, corruptKeys, filterVictimLog, List.filterMap_append, ProbComp.eval_map,
            PMF.map_comp, Function.comp_def, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_sample]) prog []
  simp only [ProbOracleComp.runLogWith, ProbOracleComp.runLog, ProbOracleComp.eval_runState]
  exact hmap.trans (ProbOracleComp.runWith_simulate oVictim handler prog []).symm

private theorem multiVictim_fixed_le_sum [Fintype Party] [Nonempty Party] [DecidableEq Party]
    [DecidableEq M] (T : AccountableScheme Party VK PKC SK M Share Sig)
    (A : StaticForger Party VK PKC SK M Share Sig τ) (corrupt : Finset Party) (st : τ) :
    (ProbComp.eval (do
      let (vk, pkc, sk) ← T.keyGen
      let ((m, sig), log) ←
        (A.forge st vk pkc (corruptKeys corrupt sk)).runLogWith
          (signingSharePolicy T.toScheme corrupt sk)
      return multiVictimFramingWin T corrupt vk m sig log)) true ≤
    ∑ v : Party,
      (ProbComp.eval (do
        let (vk, pkc, sk) ← T.keyGen
        let ((m, sig), log) ←
          ((toVictimFraming T.toScheme A).forge (corrupt, st, v) vk pkc
            (corruptKeys (Finset.univ.erase v) sk)).runLog (fun m => T.signShare (sk v) m)
        return victimFramingWin T v vk m sig log)) true := by
  let joint := do
    let keys ← T.keyGen
    let res ← (A.forge st keys.fst keys.snd.fst (corruptKeys corrupt keys.snd.snd)).runLogWith
      (signingSharePolicy T.toScheme corrupt keys.snd.snd)
    return (keys, res)
  have hmap := Cslib.Probability.PMF.map_true_le_sum (ProbComp.eval joint)
    (Finset.univ.filter (· ∉ corrupt))
    (E := fun ⟨⟨vk, _, _⟩, ⟨m, sig⟩, log⟩ => multiVictimFramingWin T corrupt vk m sig log)
    (F := fun v ⟨⟨vk, _, _⟩, ⟨m, sig⟩, log⟩ =>
      victimFramingWin T v vk m sig (filterVictimLog v log))
    (fun ⟨⟨vk, pkc, sk⟩, ⟨m, sig⟩, log⟩ hsupp hx => by
      simp only [joint] at hsupp
      supp_cases hsupp with ⟨_, _, _, hres, rfl, rfl⟩
      simp only [multiVictimFramingWin, Bool.and_eq_true] at hx
      rcases htr_eq : T.trace vk m sig with _ | J
      · simp [htr_eq] at hx
      · simp only [htr_eq, decide_eq_true_eq] at hx
        obtain ⟨hver, v, hvJ, hvnot, hvm⟩ := hx
        have hmem := (mem_map_filterVictimLog_of_notMem v corrupt hvnot T.toScheme sk
          (A.forge st vk pkc (corruptKeys corrupt sk)) ((m, sig), log) hres m).not.mpr hvm
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvnot⟩, by
          simp [victimFramingWin, hver, htr_eq, hvJ, hmem]⟩)
  refine (show _ = ((ProbComp.eval joint).map
      fun ⟨⟨vk, _, _⟩, ⟨m, sig⟩, log⟩ => multiVictimFramingWin T corrupt vk m sig log) true by
    simp [joint, ProbComp.eval_bind, PMF.map, Function.comp_def, PMF.bind_bind]).trans_le
      (hmap.trans ((le_of_eq (Finset.sum_congr rfl fun v hv => ?_)).trans
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _))))
  have hvnot : v ∉ corrupt := (Finset.mem_filter.mp hv).right
  simp only [joint, toVictimFraming, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun ⟨vk, pkc, sk⟩ => congrArg _ ?_
  have hkeys : (fun i =>
      if i ∈ corrupt then corruptKeys (Finset.univ.erase v) sk i else none) =
      corruptKeys corrupt sk := funext fun i => by
    by_cases hic : i ∈ corrupt
    · simp [corruptKeys, hic, show i ≠ v from fun h => hvnot (h ▸ hic)]
    · simp [corruptKeys, hic]
  rw [hkeys, ← eval_runLogWith_toVictimFraming T.toScheme corrupt sk v hvnot, PMF.bind_map]
  rfl

/-- Concrete uniform randomized victim-guessing reduction step (after [BonehShoup2023], Version 0.6,
§22.2.5, p. 940): the multi-victim framing probability of any `StaticForger` `A` is at most
`Fintype.card Party` times the single-victim framing probability of `toVictimFraming T.toScheme A`.
-/
theorem succProbability_multiVictimFraming_le_card_mul [Fintype Party] [Nonempty Party]
    [DecidableEq Party] [DecidableEq M]
    (T : AccountableScheme Party VK PKC SK M Share Sig)
    (A : StaticForger Party VK PKC SK M Share Sig τ) :
    (multiVictimFramingExperiment T A).succProbability ≤
      (Fintype.card Party : ℝ≥0) *
        (victimFramingExperiment T (toVictimFraming T.toScheme A)).succProbability := by
  let N : ℕ := Fintype.card Party
  have hmass : (ProbComp.eval (multiVictimFramingExperiment T A)) true ≤
      (N : ℝ≥0∞) * (ProbComp.eval (victimFramingExperiment T (toVictimFraming T.toScheme A)))
        true := by
    simp only [multiVictimFramingExperiment, victimFramingExperiment, toVictimFraming,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun ⟨corrupt, st⟩ => ?_
    rw [← mul_assoc, mul_comm (N : ℝ≥0∞), mul_assoc]
    gcongr
    rw [ProbComp.eval_uniform, PMF.bind_apply (PMF.uniformOfFintype Party), tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, ← Finset.mul_sum, ← mul_assoc, N,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_mul]
    simpa only [toVictimFraming, ProbComp.eval_bind, ProbComp.eval_pure] using
      multiVictim_fixed_le_sum T A corrupt st
  ennreal_to_nnreal [Experiment.succProbability, Game.succProbability] using hmass

/-- Concrete reduction step: under `TraceSound`, gap-secure threshold unforgeability
(`thresholdEufCmaExperiment`, [BonehShoup2023], Attack Game 22.9 / Remark 22.17) reduces with
factor `1` to the general corrupt-coalition framing game (`multiVictimFramingExperiment`). -/
theorem succProbability_thresholdEufCma_le_multiVictim [DecidableEq Party] [DecidableEq M]
    (T : AccountableScheme Party VK PKC SK M Share Sig) (hsound : T.TraceSound)
    (A : StaticForger Party VK PKC SK M Share Sig τ) :
    (thresholdEufCmaExperiment T.toScheme A).succProbability ≤
      (multiVictimFramingExperiment T A).succProbability := by
  simp only [thresholdEufCmaExperiment, unforgeableExperimentOn, multiVictimFramingExperiment,
    Experiment.succProbability, ProbComp.eval_bind]
  refine Game.succProbability_bind_mono_on_support _ fun ⟨corrupt, st⟩ _ =>
    Game.succProbability_bind_mono_on_support _ fun ⟨vk, pkc, sk⟩ hkeys =>
      Game.succProbability_bind_mono_on_support _ fun ⟨⟨m, sig⟩, log⟩ _ => ?_
  simp only [ProbComp.eval_pure, Game.succProbability, PMF.pure_apply, eq_comm (a := true)]
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exfalso
    apply h₂
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁
    obtain ⟨⟨_, hfresh⟩, hver⟩ := h₁
    obtain ⟨J, htr, hJcard⟩ := hsound vk pkc sk hkeys m sig hver
    simp only [multiVictimFramingWin, hver, htr, Bool.true_and, decide_eq_true_eq]
    by_contra hnone
    push Not at hnone
    have hsub : J ⊆ corrupt ∪ queriedHonestParties corrupt m log := by
      intro v hvJ
      by_cases hvc : v ∈ corrupt
      · exact Finset.mem_union_left _ hvc
      · refine Finset.mem_union_right _ ?_
        obtain ⟨⟨⟨i, m'⟩, opt⟩, hentry, heq⟩ := List.mem_map.mp (hnone v hvJ hvc)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        simp only [queriedHonestParties, List.mem_toFinset, List.mem_filterMap]
        exact ⟨((i, m'), opt), hentry, by simp [hvc]⟩
    finset_card [freshThresholdMsg]
  · exact zero_le_one
  · exact le_rfl

/-- Concrete uniform randomized victim-guessing reduction step: under `TraceSound`, gap-secure
threshold unforgeability (`thresholdEufCmaExperiment`, Attack Game 22.9) is bounded by
`Fintype.card Party` times the single-victim framing probability (`victimFramingExperiment`, Attack
Game 22.3) of `toVictimFraming T.toScheme A`. -/
theorem succProbability_thresholdEufCma_le_card_mul [Fintype Party] [Nonempty Party]
    [DecidableEq Party] [DecidableEq M]
    (T : AccountableScheme Party VK PKC SK M Share Sig) (hsound : T.TraceSound)
    (A : StaticForger Party VK PKC SK M Share Sig τ) :
    (thresholdEufCmaExperiment T.toScheme A).succProbability ≤
      (Fintype.card Party : ℝ≥0) *
        (victimFramingExperiment T (toVictimFraming T.toScheme A)).succProbability :=
  (succProbability_thresholdEufCma_le_multiVictim T hsound A).trans
    (succProbability_multiVictimFraming_le_card_mul T A)

/-- Asymptotic **ATS victim-framing security** ([BonehShoup2023], Version 0.6, §22.2.5, Attack Game
22.3 and Definition 22.9, printed p. 940 / PDF p. 954) against an admissibility class `Admissible`.

Deviations from [BonehShoup2023] Definition 22.9: `(Party κ, (T κ).threshold)` is fixed per
security parameter rather than adversary-chosen `(N, t)`; `(Party, VK, PKC, SK, M, Share, Sig)` are
arbitrary types without fixed polynomial-time encodings or efficiency certificates; `Admissible` is
an open caller-supplied predicate matching Definition 22.9 only when instantiated with efficient
adversaries (cited headlines cannot leave `Admissible` open); and `0 < (T κ).threshold ≤
Fintype.card (Party κ)` is not enforced. -/
@[expose] def VictimFramingSecure
    {Party VK PKC SK M Share Sig : ℕ → Type}
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)] [∀ κ, DecidableEq (M κ)]
    (T : (κ : ℕ) → AccountableScheme (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ))
    (Admissible : ∀ {τ : ℕ → Type},
      ((κ : ℕ) → VictimFramingAdversary (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ)
        (Sig κ) (τ κ)) →
      Prop) : Prop :=
  ∀ {τ : ℕ → Type},
    Game.Indistinguishable
      (fun (A : (κ : ℕ) → VictimFramingAdversary (Party κ) (VK κ) (PKC κ) (SK κ) (M κ)
          (Share κ) (Sig κ) (τ κ))
        κ => ProbComp.eval (victimFramingExperiment (T κ) (A κ)))
      (fun _ _ => PMF.pure false)
      Admissible

end Accountable

section Private

variable {Party VK PKC SK SK₁ M Share Sig : Type}

/-- Public-only adversary for **Attack Game 22.4** ([BonehShoup2023], Version 0.6, §22.2.5.2,
printed pp. 941–942 / PDF pp. 955–956, for fixed `(Party, threshold)`): receives only the public
verification key `vk` (not the combiner key `pkc`, secret shares, or a partial-signing oracle) and
queries `(m, J)` for a coalition signature. -/
abbrev PTSAdversary (Party VK M Sig : Type) : Type :=
  VK → ProbOracleComp (fun _ : M × Finset Party => Option Sig) Bool

/-- **Attack Game 22.4 (Private threshold signature security)** ([BonehShoup2023], Version 0.6,
§22.2.5.2, printed pp. 941–942 / PDF pp. 955–956, for fixed `(Party, threshold)`): when
`b = false`, sample `(vk, pkc, sk) ← S.keyGen`, hand only `vk` to `A` (keeping `pkc` internal to
the combiner), and answer `(m, J)` queries with `S.signCoalition pkc sk J m` whenever
`S.threshold ≤ J.card` (and `pure none` otherwise); when `b = true`, sample
`(vk₁, sk₁) ← S₁.keyGen`, hand `vk₁` to `A`, and answer `(m, J)` queries with
`some <$> S₁.sign sk₁ m` whenever `S.threshold ≤ J.card` (and `pure none` otherwise). -/
@[expose] noncomputable def Scheme.ptsExperiment [DecidableEq Party]
    (S : Scheme Party VK PKC SK M Share Sig) (S₁ : Cslib.Crypto.Signature.Scheme VK SK₁ M Sig)
    (A : PTSAdversary Party VK M Sig) (b : Bool) : Experiment :=
  if b then do
    let (vk₁, sk₁) ← S₁.keyGen
    (A vk₁).run fun (m, J) =>
      if S.threshold ≤ J.card then some <$> S₁.sign sk₁ m else pure none
  else do
    let (vk, pkc, sk) ← S.keyGen
    (A vk).run fun (m, J) =>
      if S.threshold ≤ J.card then S.signCoalition pkc sk J m else pure none

/-- Distinguishing advantage `|Pr[W₀] - Pr[W₁]|` of `A` between `S` and `S₁` in Attack Game 22.4.
-/
@[expose] noncomputable def Scheme.ptsAdvantage [DecidableEq Party]
    (S : Scheme Party VK PKC SK M Share Sig) (S₁ : Cslib.Crypto.Signature.Scheme VK SK₁ M Sig)
    (A : PTSAdversary Party VK M Sig) : ℝ≥0 :=
  Experiment.advantage (S.ptsExperiment S₁ A false) (S.ptsExperiment S₁ A true)

/-- Regular non-threshold signature scheme derived from a coalition-independent `Scheme` by keeping
`(pkc, sk)` inside the regular secret key and signing with `Finset.univ`. -/
@[expose] noncomputable def Scheme.regularOfCoalitionIndep [Fintype Party] [DecidableEq Party]
    [Inhabited Sig] (S : Scheme Party VK PKC SK M Share Sig) :
    Cslib.Crypto.Signature.Scheme VK (PKC × (Party → SK)) M Sig where
  keyGen := (fun ⟨vk, pkc, sk⟩ => (vk, (pkc, sk))) <$> S.keyGen
  sign k m := (fun opt => opt.getD default) <$> S.signCoalition k.fst k.snd Finset.univ m
  verify := S.verify

/-- Coalition-independent signing implies exact advantage `0` in fixed-parameter Attack Game 22.4:
if `S.Correct` and `S.signCoalition pkc sk J m` has the same distribution for all coalitions `J` of
size at least `S.threshold`, then `S.regularOfCoalitionIndep` achieves advantage `0` against every
public-only adversary `A`. -/
theorem Scheme.ptsAdvantage_regularOfCoalitionIndep_eq_zero [Fintype Party] [DecidableEq Party]
    [Inhabited Sig] (S : Scheme Party VK PKC SK M Share Sig) (hcorr : S.Correct)
    (hindep : ∀ vk pkc sk, (vk, pkc, sk) ∈ (ProbComp.eval S.keyGen).support →
      ∀ J₀ J₁ : Finset Party, S.threshold ≤ J₀.card → S.threshold ≤ J₁.card → ∀ m,
        ProbComp.eval (S.signCoalition pkc sk J₀ m) = ProbComp.eval (S.signCoalition pkc sk J₁ m))
    (A : PTSAdversary Party VK M Sig) :
    S.ptsAdvantage S.regularOfCoalitionIndep A = 0 := by
  have heq : ProbComp.eval (S.ptsExperiment S.regularOfCoalitionIndep A false) =
      ProbComp.eval (S.ptsExperiment S.regularOfCoalitionIndep A true) := by
    simp only [Scheme.ptsExperiment, Scheme.regularOfCoalitionIndep, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
    dsimp only [Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨vk, pkc, sk⟩ hkeys => ?_
    rw [ProbOracleComp.eval_run, ProbOracleComp.eval_run]
    congr 1
    funext q
    cases q with
    | inl _ => rfl
    | inr c =>
      rcases c with ⟨m, J⟩
      dsimp only [OracleComp.sumHandler]
      by_cases hauth : S.threshold ≤ J.card
      · have huniv : S.threshold ≤ (Finset.univ : Finset Party).card :=
          hauth.trans (Finset.card_le_univ J)
        simp only [hauth, ↓reduceIte, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
        rw [hindep vk pkc sk hkeys J Finset.univ hauth huniv m]
        symm
        calc (ProbComp.eval (S.signCoalition pkc sk Finset.univ m)).map
              (fun x => some (x.getD default))
            = (ProbComp.eval (S.signCoalition pkc sk Finset.univ m)).map id := by
              refine PMF.map_congr_on_support _ _ _ fun opt hopt => ?_
              obtain ⟨sig, rfl, -⟩ := S.mem_support_signCoalition_of_correct hcorr hkeys huniv m
                hopt
              rfl
          _ = ProbComp.eval (S.signCoalition pkc sk Finset.univ m) := PMF.map_id _
      · simp only [hauth, ↓reduceIte]
  simp [Scheme.ptsAdvantage, Experiment.advantage, heq]

/-- Predicate tested by `traceSubsetAdversary`: `optSig = some sig` traces under `(vk, m)` to a
sub-coalition `J' ⊆ J` of size at least `T.threshold`. -/
@[expose] def AccountableScheme.checkTraceSubset [DecidableEq Party]
    (T : AccountableScheme Party VK PKC SK M Share Sig)
    (vk : VK) (m : M) (J : Finset Party) : Option Sig → Bool
  | some sig =>
      match T.trace vk m sig with
      | some J' => decide (T.threshold ≤ J'.card ∧ J' ⊆ J)
      | none => false
  | none => false

/-- Explicit 2-query Attack Game 22.4 distinguisher against an `AccountableScheme`: given
coalitions `J₀, J₁` of size at least `T.threshold` whose intersection has size `< T.threshold`,
queries `(m, J₀)` and `(m, J₁)` and checks that both replies trace inside their respective queried
coalitions. -/
@[expose] def AccountableScheme.traceSubsetAdversary [DecidableEq Party]
    (T : AccountableScheme Party VK PKC SK M Share Sig)
    (J₀ J₁ : Finset Party) (m : M) : PTSAdversary Party VK M Sig :=
  fun vk => do
    let sig₀ ← ProbOracleComp.query (spec := fun _ : M × Finset Party => Option Sig) (m, J₀)
    let sig₁ ← ProbOracleComp.query (spec := fun _ : M × Finset Party => Option Sig) (m, J₁)
    return T.checkTraceSubset vk m J₀ sig₀ && T.checkTraceSubset vk m J₁ sig₁

private theorem bind_and_le_quarter_of_disjoint {α : Type*} (μ : PMF α) {p₀ p₁ : α → Bool}
    (hdisj : ∀ a, p₀ a = true → p₁ a = false) :
    (μ.bind fun a => μ.bind fun b => PMF.pure (p₀ a && p₁ b)) true ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have heq_mul : (μ.bind fun a => μ.bind fun b => PMF.pure (p₀ a && p₁ b)) true =
      (μ.map p₀) true * (μ.map p₁) true := by
    rw [PMF.bind_apply, Cslib.Probability.PMF.map_apply_true, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [mul_assoc]
    congr 1
    cases hp : p₀ a <;> simp [PMF.bind_apply, PMF.pure_apply]
  have hsum_le : (μ.map p₀) true + (μ.map p₁) true ≤ 1 := by
    have hm := Cslib.Probability.PMF.map_true_mono μ (E := p₀)
      (F := fun a => !p₁ a) fun a _ h => by simp [hdisj a h]
    rw [Cslib.Probability.PMF.map_not_true] at hm
    exact add_le_of_le_tsub_right_of_le (PMF.coe_le_one _ _) hm
  rw [heq_mul]
  ennreal_to_nnreal at hsum_le ⊢
  set x : ℝ := (((μ.map p₀) true).toNNReal : ℝ)
  set y : ℝ := (((μ.map p₁) true).toNNReal : ℝ)
  have hxy : x + y ≤ 1 := by exact_mod_cast hsum_le
  exact_mod_cast (by nlinarith [sq_nonneg (x - y), NNReal.coe_nonneg ((μ.map p₀) true).toNNReal,
    NNReal.coe_nonneg ((μ.map p₁) true).toNNReal] : x * y ≤ 1 / 4)

private theorem ptsAdvantage_traceSubsetAdversary_ge_of_pair [DecidableEq Party]
    (T : AccountableScheme Party VK PKC SK M Share Sig)
    {J₀ J₁ : Finset Party} (h₀ : T.threshold ≤ J₀.card) (h₁ : T.threshold ≤ J₁.card)
    (hinter : (J₀ ∩ J₁).card < T.threshold) (m : M)
    (htr₀ : ∀ vk pkc sk, (vk, pkc, sk) ∈ (ProbComp.eval T.keyGen).support →
      ∀ optSig ∈ (ProbComp.eval (T.signCoalition pkc sk J₀ m)).support,
        ∃ sig J', optSig = some sig ∧ T.trace vk m sig = some J' ∧
          T.threshold ≤ J'.card ∧ J' ⊆ J₀)
    (htr₁ : ∀ vk pkc sk, (vk, pkc, sk) ∈ (ProbComp.eval T.keyGen).support →
      ∀ optSig ∈ (ProbComp.eval (T.signCoalition pkc sk J₁ m)).support,
        ∃ sig J', optSig = some sig ∧ T.trace vk m sig = some J' ∧
          T.threshold ≤ J'.card ∧ J' ⊆ J₁)
    (S₁_reg : Cslib.Crypto.Signature.Scheme VK SK₁ M Sig) :
    (3 / 4 : ℝ≥0) ≤ T.toScheme.ptsAdvantage S₁_reg (T.traceSubsetAdversary J₀ J₁ m) := by
  let A := T.traceSubsetAdversary J₀ J₁ m
  have hfalse :
      ProbComp.eval (T.toScheme.ptsExperiment S₁_reg A false) = PMF.pure true := by
    simp only [Scheme.ptsExperiment, A, AccountableScheme.traceSubsetAdversary, Bool.false_eq_true,
      ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      ProbComp.eval_bind, h₀, h₁]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ⟨vk, pkc, sk⟩ hkeys =>
      (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun opt₀ hopt₀ => by
        obtain ⟨sig₀, J₀', rfl, htr₀', hJ₀, hsub₀⟩ := htr₀ vk pkc sk hkeys opt₀ hopt₀
        refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun opt₁ hopt₁ => by
          obtain ⟨sig₁, J₁', rfl, htr₁', hJ₁, hsub₁⟩ := htr₁ vk pkc sk hkeys opt₁ hopt₁
          simp [AccountableScheme.checkTraceSubset, htr₀', hJ₀, hsub₀, htr₁', hJ₁, hsub₁,
            ProbComp.eval_pure]).trans (by simp)).trans (by simp)).trans (by simp)
  have htrue_le : (T.toScheme.ptsExperiment S₁_reg A true).succProbability ≤ (1 / 4 : ℝ≥0) := by
    have hdisj (vk₁ : VK) (sig : Sig) :
        T.checkTraceSubset vk₁ m J₀ (some sig) = true →
          T.checkTraceSubset vk₁ m J₁ (some sig) = false := by
      intro hp0
      by_contra hp1
      cases htr : T.trace vk₁ m sig <;>
        simp [AccountableScheme.checkTraceSubset, htr] at hp0 hp1
      finset_card
    have hmass : (ProbComp.eval (T.toScheme.ptsExperiment S₁_reg A true)) true ≤
        ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      simp only [Scheme.ptsExperiment, A, AccountableScheme.traceSubsetAdversary, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, h₀, h₁, PMF.bind_map,
        Function.comp_def]
      exact Cslib.Probability.PMF.bind_apply_le_on_support _ fun ⟨vk₁, sk₁⟩ _ =>
        bind_and_le_quarter_of_disjoint (ProbComp.eval (S₁_reg.sign sk₁ m)) (hdisj vk₁)
    ennreal_to_nnreal [Experiment.succProbability, Game.succProbability] using hmass
  have hreal : (3 / 4 : ℝ) ≤ (T.toScheme.ptsAdvantage S₁_reg A : ℝ) := by
    rw [Scheme.ptsAdvantage, Experiment.coe_advantage, ← Experiment.coe_succProbability,
      ← Experiment.coe_succProbability]
    have hle : ((T.toScheme.ptsExperiment S₁_reg A true).succProbability : ℝ) ≤ 1 / 4 := by
      exact_mod_cast htrue_le
    simp only [Experiment.succProbability, Game.succProbability, hfalse, PMF.pure_apply_self,
      ENNReal.toNNReal_one, NNReal.coe_one] at hle ⊢
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact_mod_cast hreal

/-- **Original quantitative Accountability vs. Privacy Separation (`TraceSubsetCorrect` vs. Attack
Game 22.4)**: if `J₀` and `J₁` have size at least `T.threshold` while `(J₀ ∩ J₁).card <
T.threshold`, then the 2-query distinguisher `T.traceSubsetAdversary J₀ J₁ m` distinguishes `T`
from every regular signature scheme `S₁_reg` with advantage at least `3 / 4` (formalizing the
informal accountability-vs.-privacy tension of [BonehShoup2023], Section 22.2.5). -/
theorem AccountableScheme.ptsAdvantage_traceSubsetAdversary_ge [DecidableEq Party]
    (T : AccountableScheme Party VK PKC SK M Share Sig) (hsub : T.TraceSubsetCorrect)
    {J₀ J₁ : Finset Party} (h₀ : T.threshold ≤ J₀.card) (h₁ : T.threshold ≤ J₁.card)
    (hinter : (J₀ ∩ J₁).card < T.threshold) (m : M)
    (S₁_reg : Cslib.Crypto.Signature.Scheme VK SK₁ M Sig) :
    (3 / 4 : ℝ≥0) ≤ T.toScheme.ptsAdvantage S₁_reg (T.traceSubsetAdversary J₀ J₁ m) :=
  ptsAdvantage_traceSubsetAdversary_ge_of_pair T h₀ h₁ hinter m
    (fun vk pkc sk hkeys opt hopt => by
      obtain ⟨sig, J', h1, -, h3, h4, h5⟩ := hsub vk pkc sk hkeys J₀ h₀ m opt hopt
      exact ⟨sig, J', h1, h3, h4, h5⟩)
    (fun vk pkc sk hkeys opt hopt => by
      obtain ⟨sig, J', h1, -, h3, h4, h5⟩ := hsub vk pkc sk hkeys J₁ h₁ m opt hopt
      exact ⟨sig, J', h1, h3, h4, h5⟩)
    S₁_reg

/-- Construct two `t`-element subsets `J₀, J₁ ⊆ Fin n` whose intersection has size `t - 1` when
`1 ≤ t < n`. -/
@[expose] def AccountableScheme.thresholdDisjointPair (n t : ℕ) (ht₁ : 1 ≤ t) (htn : t < n) :
    Finset (Fin n) × Finset (Fin n) :=
  let J₀ : Finset (Fin n) := Finset.Iio ⟨t, htn⟩
  let J₁ : Finset (Fin n) := insert ⟨t, htn⟩ (J₀.erase ⟨0, by omega⟩)
  (J₀, J₁)

private theorem thresholdDisjointPair_spec (n t : ℕ) (ht₁ : 1 ≤ t) (htn : t < n) :
    let (J₀, J₁) := AccountableScheme.thresholdDisjointPair n t ht₁ htn
    J₀.card = t ∧ J₁.card = t ∧ (J₀ ∩ J₁).card < t := by
  dsimp only [AccountableScheme.thresholdDisjointPair]
  set i₀ : Fin n := ⟨0, by omega⟩
  set it : Fin n := ⟨t, htn⟩
  set J₀ : Finset (Fin n) := Finset.Iio it
  have hi0 : i₀ ∈ J₀ := Finset.mem_Iio.mpr (by simpa [Fin.lt_def, i₀, it])
  have hit : it ∉ J₀ := fun h => (Finset.mem_Iio.mp h).ne rfl
  have hJ0 : J₀.card = t := Fin.card_Iio it
  exact ⟨hJ0, by finset_card, by finset_card⟩

/-- Fixed-parameter **Private Threshold Signature (`PTS`) security** (fixed-`(Party κ, threshold)`
coalition-hiding form of [BonehShoup2023], Version 0.6, Attack Game 22.4 and Definition 22.10,
printed pp. 941–942 / PDF pp. 955–956): there exists a `κ`-indexed regular signature scheme `S₁`
such that no admissible public-only adversary distinguishes `S κ` from `S₁ κ` in `ptsExperiment`.

Deviation from [BonehShoup2023] Definition 22.10: fixing `(Party κ, (S κ).threshold)` per security
parameter with a `κ`-indexed `S₁ κ` drops Definition 22.10's `(N, t)`-hiding requirement — only
the signing coalition `J` is hidden, not `(N, t)`. Consequently, unanimous `t = N` coexistence
(`of_unanimous`) holds even if `vk` reveals `N`, while any refutation of `FixedParamsPrivate`
rules out full `(N, t)`-hiding PTS privacy as well. -/
@[expose] def Scheme.FixedParamsPrivate
    {Party VK PKC SK M Share Sig : ℕ → Type} [∀ κ, DecidableEq (Party κ)]
    (S : (κ : ℕ) → Scheme (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ))
    (Admissible : ((κ : ℕ) → PTSAdversary (Party κ) (VK κ) (M κ) (Sig κ)) → Prop) : Prop :=
  ∃ (SK₁ : ℕ → Type)
    (S₁ : ∀ κ, Cslib.Crypto.Signature.Scheme (VK κ) (SK₁ κ) (M κ) (Sig κ)),
    Game.Indistinguishable
      (fun A κ => ProbComp.eval ((S κ).ptsExperiment (S₁ κ) (A κ) false))
      (fun A κ => ProbComp.eval ((S κ).ptsExperiment (S₁ κ) (A κ) true)) Admissible

/-- Coalition-independent signing distributions (with `Scheme.Correct`) imply `FixedParamsPrivate`
against every adversary class `Admissible`. -/
theorem Scheme.FixedParamsPrivate.of_coalitionIndep
    {Party VK PKC SK M Share Sig : ℕ → Type}
    [∀ κ, Finite (Party κ)] [∀ κ, DecidableEq (Party κ)] [∀ κ, Inhabited (Sig κ)]
    {S : (κ : ℕ) → Scheme (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ)}
    (hcorr : ∀ κ, (S κ).Correct)
    (hindep : ∀ κ vk pkc sk, (vk, pkc, sk) ∈ (ProbComp.eval (S κ).keyGen).support →
      ∀ J₀ J₁ : Finset (Party κ), (S κ).threshold ≤ J₀.card → (S κ).threshold ≤ J₁.card → ∀ m,
        ProbComp.eval ((S κ).signCoalition pkc sk J₀ m) =
          ProbComp.eval ((S κ).signCoalition pkc sk J₁ m))
    (Admissible : ((κ : ℕ) → PTSAdversary (Party κ) (VK κ) (M κ) (Sig κ)) → Prop) :
    Scheme.FixedParamsPrivate S Admissible := by
  have : ∀ κ, Fintype (Party κ) := fun κ => Fintype.ofFinite (Party κ)
  refine ⟨fun κ => PKC κ × (Party κ → SK κ), fun κ => (S κ).regularOfCoalitionIndep, fun A _ => ?_⟩
  have h0 : ∀ κ, Game.advantage
      (ProbComp.eval ((S κ).ptsExperiment (S κ).regularOfCoalitionIndep (A κ) false))
      (ProbComp.eval ((S κ).ptsExperiment (S κ).regularOfCoalitionIndep (A κ) true)) = 0 :=
    fun κ => (S κ).ptsAdvantage_regularOfCoalitionIndep_eq_zero (hcorr κ) (hindep κ) (A κ)
  simp only [h0]
  exact negligible_zero

/-- Unanimous `t = N` edge case: when `(S κ).threshold = Fintype.card (Party κ)` so only
`Finset.univ` is authorized, any correct scheme family satisfies `FixedParamsPrivate Admissible`
(coalition-hiding privacy for fixed `(Party κ, threshold)`; note this does not assert
`(N, t)`-hiding if `vk` reveals `N`). -/
theorem Scheme.FixedParamsPrivate.of_unanimous
    {Party VK PKC SK M Share Sig : ℕ → Type}
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)] [∀ κ, Inhabited (Sig κ)]
    {S : (κ : ℕ) → Scheme (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ)}
    (hcorr : ∀ κ, (S κ).Correct)
    (huniv : ∀ κ, (S κ).threshold = Fintype.card (Party κ))
    (Admissible : ((κ : ℕ) → PTSAdversary (Party κ) (VK κ) (M κ) (Sig κ)) → Prop) :
    Scheme.FixedParamsPrivate S Admissible := by
  apply Scheme.FixedParamsPrivate.of_coalitionIndep hcorr
  intro κ vk pkc sk _ J₀ J₁ h₀ h₁ m
  have h0' : J₀ = Finset.univ := Finset.eq_univ_of_card J₀
    (Nat.le_antisymm (Finset.card_le_univ J₀) (huniv κ ▸ h₀))
  have h1' : J₁ = Finset.univ := Finset.eq_univ_of_card J₁
    (Nat.le_antisymm (Finset.card_le_univ J₁) (huniv κ ▸ h₁))
  rw [h0', h1']

/-- **Original quantitative Accountability vs. Privacy Separation (general coalition pair)**: given
explicit coalitions `J₀ κ, J₁ κ` of size at least `(T κ).threshold` with `(J₀ κ ∩ J₁ κ).card <
(T κ).threshold` and messages `m κ`, any `TraceSubsetCorrect` family refutes `FixedParamsPrivate`
against every `Admissible` class admitting `traceSubsetAdversary`. -/
theorem AccountableScheme.not_fixedParamsPrivate_of_coalition_pair
    {Party VK PKC SK M Share Sig : ℕ → Type} [∀ κ, DecidableEq (Party κ)]
    {T : (κ : ℕ) → AccountableScheme (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ)}
    {Admissible : ((κ : ℕ) → PTSAdversary (Party κ) (VK κ) (M κ) (Sig κ)) → Prop}
    (hsub : ∀ κ, (T κ).TraceSubsetCorrect)
    (J₀ J₁ : ∀ κ, Finset (Party κ))
    (h₀ : ∀ κ, (T κ).threshold ≤ (J₀ κ).card)
    (h₁ : ∀ κ, (T κ).threshold ≤ (J₁ κ).card)
    (hinter : ∀ κ, (J₀ κ ∩ J₁ κ).card < (T κ).threshold)
    (m : ∀ κ, M κ)
    (hadm : Admissible fun κ => (T κ).traceSubsetAdversary (J₀ κ) (J₁ κ) (m κ)) :
    ¬ Scheme.FixedParamsPrivate (fun κ => (T κ).toScheme) Admissible := by
  rintro ⟨SK₁, S₁_reg, hind⟩
  have hneg := hind (fun κ => (T κ).traceSubsetAdversary (J₀ κ) (J₁ κ) (m κ)) hadm
  have hge : ∀ κ, (3 / 4 : ℝ≥0) ≤ Game.advantage
      (ProbComp.eval ((T κ).toScheme.ptsExperiment (S₁_reg κ)
        ((T κ).traceSubsetAdversary (J₀ κ) (J₁ κ) (m κ)) false))
      (ProbComp.eval ((T κ).toScheme.ptsExperiment (S₁_reg κ)
        ((T κ).traceSubsetAdversary (J₀ κ) (J₁ κ) (m κ)) true)) :=
    fun κ => (T κ).ptsAdvantage_traceSubsetAdversary_ge (hsub κ) (h₀ κ) (h₁ κ) (hinter κ)
      (m κ) (S₁_reg κ)
  exact not_negligible_const (by norm_num : (3 / 4 : ℝ≥0) ≠ 0) (negligible_of_le hneg hge)

/-- **Original quantitative Accountability vs. Privacy Separation for `(t, n)` threshold schemes
(`1 ≤ t κ < n κ`)**: any `TraceCorrect` family (matching [BonehShoup2023], Definition 22.8 on
exact `t`-element coalitions) refutes `FixedParamsPrivate` against every `Admissible` class
admitting the 2-query `traceSubsetAdversary` on the canonical pair `thresholdDisjointPair`. -/
theorem AccountableScheme.not_fixedParamsPrivate_of_threshold
    {n : ℕ → ℕ} {VK PKC SK M Share Sig : ℕ → Type}
    {T : (κ : ℕ) → AccountableScheme (Fin (n κ)) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ)}
    {Admissible : ((κ : ℕ) → PTSAdversary (Fin (n κ)) (VK κ) (M κ) (Sig κ)) → Prop}
    (ht₁ : ∀ κ, 1 ≤ (T κ).threshold) (htn : ∀ κ, (T κ).threshold < n κ)
    (hcorr : ∀ κ, (T κ).TraceCorrect) (m : ∀ κ, M κ)
    (hadm : Admissible fun κ =>
      let pair := AccountableScheme.thresholdDisjointPair (n κ) (T κ).threshold (ht₁ κ) (htn κ)
      (T κ).traceSubsetAdversary pair.fst pair.snd (m κ)) :
    ¬ Scheme.FixedParamsPrivate (fun κ => (T κ).toScheme) Admissible := by
  rintro ⟨SK₁, S₁_reg, hind⟩
  let A (κ : ℕ) :=
    let pair := AccountableScheme.thresholdDisjointPair (n κ) (T κ).threshold (ht₁ κ) (htn κ)
    (T κ).traceSubsetAdversary pair.fst pair.snd (m κ)
  have hneg := hind A hadm
  have hge : ∀ κ, (3 / 4 : ℝ≥0) ≤ Game.advantage
      (ProbComp.eval ((T κ).toScheme.ptsExperiment (S₁_reg κ) (A κ) false))
      (ProbComp.eval ((T κ).toScheme.ptsExperiment (S₁_reg κ) (A κ) true)) := by
    intro κ
    have hspec := thresholdDisjointPair_spec (n κ) (T κ).threshold (ht₁ κ) (htn κ)
    exact ptsAdvantage_traceSubsetAdversary_ge_of_pair (T κ) hspec.left.ge hspec.right.left.ge
      hspec.right.right (m κ)
      (fun vk pkc sk hkeys opt hopt => by
        obtain ⟨sig, h1, -, h3⟩ := hcorr κ vk pkc sk hkeys _ hspec.left (m κ) opt hopt
        exact ⟨sig, _, h1, h3, hspec.left.ge, Finset.Subset.rfl⟩)
      (fun vk pkc sk hkeys opt hopt => by
        obtain ⟨sig, h1, -, h3⟩ := hcorr κ vk pkc sk hkeys _ hspec.right.left (m κ) opt hopt
        exact ⟨sig, _, h1, h3, hspec.right.left.ge, Finset.Subset.rfl⟩)
      (S₁_reg κ)
  exact not_negligible_const (by norm_num : (3 / 4 : ℝ≥0) ≠ 0) (negligible_of_le hneg hge)

end Private

end Cslib.Crypto.Protocols.Threshold.Signature
