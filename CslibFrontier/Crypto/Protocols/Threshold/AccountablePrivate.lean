/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunLog
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-!
# Accountable and Private Threshold Signatures

This module formalizes **Accountable Threshold Signatures (`ATS`)** and **Private Threshold
Signatures (`PTS`)** from [BonehShoup2023], Section 22.2.5 ("Accountability versus privacy",
printed pp. 938–943 / PDF pp. 952–957):

* **Threshold signature schemes (`ThresholdScheme`)**: non-interactive threshold signing over
  `Fin n` parties and a monotone `AccessStructure (Fin n)` (specializing to `(t, n)` threshold via
  `AccessStructure.threshold (Fin n) t`), with probabilistic `keyGen`, `shareSign`, `combine`,
  deterministic `verify`, coalition execution `signCoalition`, `Correct`, and static-corruption
  threshold unforgeability (`unforgeExperiment`).
* **Accountable threshold signatures (`AccountableScheme`, Definition 22.8)**: extends
  `ThresholdScheme` with a deterministic tracing algorithm `trace : PK → M → Sig →
  Option (Finset (Fin n))`, `TraceSound`, `TraceCorrect`, and `TraceSubsetCorrect`.
* **Victim-framing security (Attack Game 22.3 and Definition 22.9)**: `victimFramingExperiment`
  (single statically chosen victim `v`, corrupting `Finset.univ.erase v` and giving the adversary a
  partial-signing oracle for `v`) and `multiVictimFramingExperiment` (arbitrary static corrupt
  coalition `corrupt`, winning if `trace` blames an uncorrupted party `v ∉ corrupt` who never
  signed `m`), with explicit reduction `toVictimFraming` and asymptotic
  `AccountableFamily.VictimFramingSecure` / `AccountableFamily.Accountable`.
* **Private threshold signatures (Attack Game 22.4 and Definition 22.10)**: `ptsExperiment`
  compares threshold signing `T` (`b = false`) against a regular non-threshold signature scheme
  `S₁ : Signature.Scheme PK SK₁ M Sig` (`b = true`) for a public-only adversary `PTSAdversary`
  issuing coalition-signing queries `(m, S)` (no secret shares, corruption, or partial-signing
  oracle), with asymptotic `ThresholdFamily.Private` quantifying `∃ SK₁ S₁`.

## Scope

This module models the typed program-level syntax, attack games, asymptotic definitions, and generic
structural reductions/separations of [BonehShoup2023], Section 22.2.5 (Definitions 22.8–22.10,
printed pp. 939–942 / PDF pp. 953–956), noting the following deviations from the source text:

* `ThresholdScheme` omits the separate combiner public key `pkc` (Definition 22.3, p. 930 / PDF
  p. 944) and fixes `(n, access)` in the scheme type rather than letting the Attack Game 22.4
  adversary choose `(N, t)` before key generation (`ThresholdFamily.Private` likewise fixes
  `(parties k, (scheme k).access)` per security parameter `k`).
* `unforgeExperiment` (Attack Game 22.1, p. 935 / PDF p. 949) provides per-party `(i, m)`
  partial-signing queries with quorum freshness `¬ authorized (corrupt ∪ queriedHonestParties)`,
  whereas Attack Game 22.1 returns all `N` partial signatures per message `m_j` with `m ∉ {m_j}`.
* `TraceCorrect` quantifies over all authorized coalitions `S` (including non-minimal supersets),
  whereas Definition 22.8 quantifies over `t`-element subsets `J`; `TraceSubsetCorrect` relaxes
  exact recovery to tracing an authorized sub-coalition `S' ⊆ S`.
* `AccountableFamily.Accountable` bundles `TraceCorrect ∧ TraceSound` with `Unforgeable` and
  `VictimFramingSecure` over caller-supplied `(AdmUnf, AdmFrame)` rather than a fixed efficient
  adversary class (`Definition 22.9` is negligible `ATSadv` for efficient adversaries).

No framing-secure ATS construction (such as [BonehShoup2023], Section 22.2.1's per-party signed tag
or Section 22.2.6's BLS-ATS), interactive signing protocol, or `IsPPT`/`IsOraclePPT` efficiency
certificate is included here; these are tracked under issue `#5684`.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.ThresholdScheme`, `ThresholdScheme.signCoalition`,
  `ThresholdScheme.Correct`, `ThresholdScheme.unforgeExperiment`: threshold signature schemes and
  unforgeability.
* `Cslib.Crypto.Protocols.Threshold.AccountableScheme`, `AccountableScheme.TraceSound`,
  `AccountableScheme.TraceCorrect`, `AccountableScheme.TraceSubsetCorrect`: accountable threshold
  signature schemes ([BonehShoup2023], Definition 22.8).
* `Cslib.Crypto.Protocols.Threshold.AccountableScheme.VictimFramingAdversary`,
  `AccountableScheme.victimFramingExperiment`, `AccountableScheme.multiVictimFramingExperiment`,
  `AccountableScheme.toVictimFraming`: Attack Game 22.3 and explicit multi-to-single victim
  reduction.
* `Cslib.Crypto.Protocols.Threshold.PTSAdversary`, `ThresholdScheme.ptsExperiment`,
  `ThresholdScheme.ptsAdvantage`: Attack Game 22.4 against a regular `Signature.Scheme`.
* `Cslib.Crypto.Protocols.Threshold.ThresholdFamily`,
  `Cslib.Crypto.Protocols.Threshold.AccountableFamily`,
  `AccountableFamily.VictimFramingSecure`, `AccountableFamily.Accountable`,
  `ThresholdFamily.Private`: asymptotic security definitions ([BonehShoup2023], Definitions 22.9
  and 22.10).

## Main results

* `Cslib.Crypto.Protocols.Threshold.AccountableScheme.eval_multiVictimFraming_toCorrupt`,
  `AccountableScheme.succProbability_multiVictimFraming_le_sum`,
  `AccountableScheme.exists_succProbability_multiVictimFraming_le`: concrete equivalence and sum /
  `1 / n` reduction from multi-victim to single-victim framing.
* `Cslib.Crypto.Protocols.Threshold.AccountableScheme.succProbability_unforge_le_multiVictim`,
  `AccountableScheme.succProbability_unforge_le_sum`,
  `AccountableScheme.exists_succProbability_unforge_le_card_mul`,
  `AccountableFamily.unforgeable_of_victimFraming`: under `TraceSound`, victim-framing security
  reduces static-corruption unforgeability.
* `Cslib.Crypto.Protocols.Threshold.ThresholdScheme.ptsAdvantage_regularOfCoalitionIndep_eq_zero`,
  `ThresholdFamily.Private.of_coalitionIndep`, `ThresholdFamily.Private.of_all`: coalition-
  independent signing and `t = n` schemes satisfy Attack Game 22.4 / `PTS` with advantage `0`.
* `Cslib.Crypto.Protocols.Threshold.AccountableScheme.ptsAdvantage_traceSubsetAdversary_ge`,
  `AccountableFamily.not_private_of_coalition_pair`,
  `AccountableFamily.not_private_of_threshold`: **accountability vs. privacy separation**: any
  nontrivial `TraceSubsetCorrect` ATS (`1 ≤ t < n`) admits a 2-query public distinguisher
  `traceSubsetAdversary` achieving advantage `≥ 3 / 4` against every regular `Signature.Scheme`,
  refuting `ThresholdFamily.Private`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 22.2.1, Definition 22.3 (p. 930 / PDF p. 944), Attack Game 22.1 (p. 935 / PDF p. 949),
  and Section 22.2.5 (Definitions 22.8–22.10, Attack Games 22.3–22.4; printed pp. 938–943 /
  PDF pp. 952–957).
-/

public section

namespace Cslib.Crypto.Protocols.Threshold

open Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Cslib.Probability
open scoped ENNReal NNReal

section BaseScheme

/-- A non-interactive threshold signature scheme over `n` parties (`Fin n`) with monotone
`access : AccessStructure (Fin n)`, public keys `PK`, per-party secret shares `SK`, messages `M`,
partial signatures `PartSig`, and combined signatures `Sig` ([BonehShoup2023], Sections 22.2.1
and 22.2.5; omits the separate combiner key `pkc` of Definition 22.3). -/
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

/-- Static-corruption threshold unforgeability experiment (modeled after [BonehShoup2023],
Attack Game 22.1, p. 935 / PDF p. 949, using per-party `(i, m)` partial-signing queries and quorum
freshness): returns `false` if `corrupt` is authorized; otherwise samples keys, runs `A` against
`corruptSigningOracle`, and evaluates `unforgeWin`. -/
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

end ThresholdScheme

end BaseScheme

section Accountable

/-- An **Accountable Threshold Signature (`ATS`)** scheme ([BonehShoup2023], Definition 22.8,
printed p. 939 / PDF p. 953): a threshold signature scheme equipped with a deterministic
algorithm `trace pk m σ` returning an identified signing coalition or `none`. -/
structure AccountableScheme (n : ℕ) (PK SK M PartSig Sig : Type)
    extends ThresholdScheme n PK SK M PartSig Sig where
  /-- Deterministic tracing algorithm identifying the signing coalition for `(pk, m, σ)`. -/
  trace : PK → M → Sig → Option (Finset (Fin n))

namespace AccountableScheme

variable {n : ℕ} {PK SK M PartSig Sig : Type}

/-- Trace soundness ([BonehShoup2023], Definition 22.8, p. 939 / PDF p. 953): under every
supported `pk`, every verifying signature traces to `some S` for an authorized coalition `S`. -/
@[expose] def TraceSound (T : AccountableScheme n PK SK M PartSig Sig) : Prop :=
  ∀ pk sk, (pk, sk) ∈ (ProbComp.eval T.keyGen).support →
    ∀ m σ, T.verify pk m σ = true →
      ∃ S, T.trace pk m σ = some S ∧ T.access.authorized S

/-- Exact trace correctness (stronger superset form of [BonehShoup2023], Definition 22.8,
pp. 939–940 / PDF pp. 953–954): honestly signing `m` with any authorized coalition `S` produces
`some σ` that verifies and traces to `some S`. -/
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

/-- An adversary for the single-victim framing game ([BonehShoup2023], Attack Game 22.3, p. 940 /
PDF p. 954): chooses a static target `victim : Fin n`, corrupts `{i // i ≠ victim}`,
queries a partial-signing oracle for `victim`, and outputs `(m, σ)`. -/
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

/-- **Attack Game 22.3 (Victim-framing game)** ([BonehShoup2023], Section 22.2.5, p. 940 / PDF
p. 954): sample keys, give the adversary `pk` and all secret shares except `sk A.victim`, allow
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
@[expose] def toVictimFraming (T : ThresholdScheme n PK SK M PartSig Sig)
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

private theorem eval_runLog_toCorrupt [Inhabited PartSig] (victim : Fin n)
    (T_victim : M → ProbComp PartSig)
    (oracle : Fin n × M → ProbComp (Option PartSig))
    (horacle : ∀ m, ProbComp.eval (oracle (victim, m)) = ProbComp.eval (some <$> T_victim m))
    {α : Type} (prog : ProbOracleComp (fun _ : M => PartSig) α) :
    ProbComp.eval
      ((ProbOracleComp.simulate
        (fun m => (fun opt => opt.getD default) <$> ProbOracleComp.query (victim, m))
        prog).runLog oracle) =
    (ProbComp.eval (prog.runLog T_victim)).map
      (fun res => (res.fst, res.snd.map fun e => ((victim, e.fst), some e.snd))) := by
  let rep : List (M × PartSig) → List ((Fin n × M) × Option PartSig) :=
    List.map fun e => ((victim, e.fst), some e.snd)
  let oVictim : (q : M) → StateT (List (M × PartSig)) PMF PartSig :=
    fun m s => ProbComp.eval ((fun r => (r, s ++ [(m, r)])) <$> T_victim m)
  let oMulti :
      (q : Fin n × M) → StateT (List ((Fin n × M) × Option PartSig)) PMF (Option PartSig) :=
    fun q s => ProbComp.eval ((fun r => (r, s ++ [(q, r)])) <$> oracle q)
  let oMulti' : (q : M) → StateT (List ((Fin n × M) × Option PartSig)) PMF PartSig :=
    fun m s => ProbOracleComp.runWith oMulti
      ((fun opt => opt.getD default) <$> ProbOracleComp.query (victim, m)) s
  have hsim := ProbOracleComp.runWith_simulate oMulti
    (fun m => (fun opt => opt.getD default) <$> ProbOracleComp.query (victim, m)) prog []
  have hmap := ProbOracleComp.runWith_map_state oVictim oMulti' rep (fun m s => by
    simp only [oVictim, oMulti', oMulti, rep, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbComp.eval_map, PMF.map_comp, Function.comp_def,
      Prod.map, id_eq, horacle m, List.map_append, List.map_cons, List.map_nil,
      Option.getD_some]) prog []
  change ProbComp.eval (((ProbOracleComp.simulate _ prog).runState _).run []) =
    (ProbComp.eval ((prog.runState _).run [])).map _
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState]
  exact hsim.trans hmap.symm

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
  have hrun := eval_runLog_toCorrupt A.victim (fun m => T.shareSign (sk A.victim) m)
    (T.toThresholdScheme.corruptSigningOracle sk (Finset.univ.erase A.victim))
    (fun m => by simp [ThresholdScheme.corruptSigningOracle, Finset.mem_erase])
    (A.run pk fun i =>
      (fun j : Finset.univ.erase A.victim => sk j.val)
        ⟨i.val, Finset.mem_erase.mpr ⟨i.property, Finset.mem_univ _⟩⟩)
  change (ProbComp.eval _ >>= fun res => ProbComp.eval (pure _)) =
    (ProbComp.eval _ >>= fun res => ProbComp.eval (pure _))
  simp only [Probability.PMF.monad_bind_eq_bind]
  rw [hrun, PMF.bind_map]
  refine congrArg _ (funext fun ⟨⟨m, σ⟩, log⟩ => ?_)
  simp only [Function.comp_def, ProbComp.eval_pure, multiVictimFramingWin, victimFramingWin]
  congr 1
  cases T.verify pk m σ
  · simp
  · cases T.trace pk m σ
    · simp
    · rename_i S
      simp only [Bool.true_and]
      refine Bool.eq_iff_iff.mpr ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨v, hvS, hvnot, hvm⟩
        have hveq : v = A.victim := by
          by_contra hne
          exact hvnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        subst hveq
        refine ⟨hvS, fun hmem => hvm ?_⟩
        obtain ⟨⟨m', psig⟩, hmem', hm⟩ := List.mem_map.mp hmem
        dsimp only at hm
        subst hm
        exact List.mem_map.mpr
          ⟨((A.victim, m'), some psig), List.mem_map.mpr ⟨(m', psig), hmem', rfl⟩, rfl⟩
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
  have hlog : ∀ entry ∈ res.snd, entry.fst.fst = v → entry.snd.isSome = true := by
    intro entry hentry heqv
    rw [← ProbOracleComp.runLogWith_some] at hres
    exact ProbOracleComp.forall_mem_runLogWith
      (O := fun _ q => some (T.corruptSigningOracle sk corrupt q))
      (P := fun p : (Fin n × M) × Option PartSig => p.fst.fst = v → p.snd.isSome = true)
      (fun _ q _ h r hr heq => by
        obtain rfl := Option.some.inj h
        dsimp only [ThresholdScheme.corruptSigningOracle] at hr
        rw [heq, ite_eq_right hv, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
        obtain ⟨_, _, rfl⟩ := hr
        rfl)
      prog hres entry hentry heqv
  simp only [List.mem_map, filterVictimLog, List.mem_filterMap]
  constructor
  · rintro ⟨⟨m', psig⟩, ⟨⟨⟨i, m''⟩, opt⟩, hentry, hfilt⟩, (rfl : m' = m)⟩
    by_cases hiv : i = v
    · simp only [hiv, ↓reduceIte, Option.map_eq_some_iff] at hfilt
      obtain ⟨p, -, hpm⟩ := hfilt
      exact ⟨((i, m''), opt), hentry,
        by simp [hiv, (Prod.mk.inj hpm).left]⟩
    · simp [hiv] at hfilt
  · rintro ⟨⟨⟨i, m''⟩, opt⟩, hentry, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hsome := hlog ((i, m''), opt) hentry rfl
    cases opt with
    | none => simp at hsome
    | some psig => exact ⟨(m'', psig), ⟨((i, m''), some psig), hentry, by simp⟩, rfl⟩

private theorem eval_runLog_toVictimFraming (T : ThresholdScheme n PK SK M PartSig Sig)
    (corrupt : Finset (Fin n)) (sk : Fin n → SK) (v : Fin n) (hv : v ∉ corrupt)
    {α : Type} (prog : ProbOracleComp (fun _ : Fin n × M => Option PartSig) α) :
    (ProbComp.eval (prog.runLog (T.corruptSigningOracle sk corrupt))).map
      (fun res => (res.fst, filterVictimLog v res.snd)) =
    ProbComp.eval
      ((ProbOracleComp.simulate
        (fun q : Fin n × M =>
          if q.fst ∈ corrupt then pure none
          else if _ : q.fst = v then
            some <$> ProbOracleComp.query q.snd
          else
            some <$> ProbOracleComp.sample (T.shareSign (sk q.fst) q.snd))
        prog).runLog (fun m => T.shareSign (sk v) m)) := by
  let oMulti : (q : Fin n × M) → StateT (List ((Fin n × M) × Option PartSig)) PMF
      (Option PartSig) :=
    fun q s => ProbComp.eval ((fun r => (r, s ++ [(q, r)])) <$> T.corruptSigningOracle sk corrupt q)
  let oVictim : (q : M) → StateT (List (M × PartSig)) PMF PartSig :=
    fun m s => ProbComp.eval ((fun r => (r, s ++ [(m, r)])) <$> T.shareSign (sk v) m)
  let handler : (q : Fin n × M) → ProbOracleComp (fun _ : M => PartSig) (Option PartSig) :=
    fun q =>
      if q.fst ∈ corrupt then pure none
      else if _ : q.fst = v then some <$> ProbOracleComp.query q.snd
      else some <$> ProbOracleComp.sample (T.shareSign (sk q.fst) q.snd)
  have hsim := ProbOracleComp.runWith_simulate oVictim handler prog []
  have hmap := ProbOracleComp.runWith_map_state oMulti
    (fun q s => ProbOracleComp.runWith oVictim (handler q) s) (filterVictimLog v) (fun q s => by
      rcases q with ⟨i, m⟩
      dsimp only [oMulti, handler, ThresholdScheme.corruptSigningOracle]
      by_cases hic : i ∈ corrupt
      · have hine : i ≠ v := fun heq => hv (heq ▸ hic)
        simp [hic, filterVictimLog, List.filterMap_append, hine, ProbComp.eval_pure]
      · by_cases hiv : i = v
        · subst hiv
          simp [hic, filterVictimLog, List.filterMap_append, oVictim, ProbComp.eval_map,
            PMF.map_comp, Function.comp_def, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query]
        · simp [hic, hiv, filterVictimLog, List.filterMap_append, ProbComp.eval_map,
            PMF.map_comp, Function.comp_def, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_sample]) prog []
  change (ProbComp.eval ((prog.runState _).run [])).map _ =
    ProbComp.eval (((ProbOracleComp.simulate _ prog).runState _).run [])
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState]
  exact hmap.trans hsim.symm

/-- The success probability in `multiVictimFramingExperiment` is bounded by the sum over all
uncorrupted parties `v ∉ A.corrupt` of `victimFramingExperiment` for `toVictimFraming`. -/
theorem succProbability_multiVictimFraming_le_sum
    (T : AccountableScheme n PK SK M PartSig Sig)
    [DecidableEq M] (A : ThresholdScheme.CorruptAdversary n PK SK M PartSig Sig) :
    Experiment.succProbability (multiVictimFramingExperiment T A) ≤
      ∑ v : { v : Fin n // v ∉ A.corrupt },
        Experiment.succProbability
          (victimFramingExperiment T (toVictimFraming T.toThresholdScheme A v.val v.property)) := by
  classical
  let joint := do
    let keys ← T.keyGen
    let res ← (A.run keys.fst fun i => keys.snd i.val).runLog
      (T.toThresholdScheme.corruptSigningOracle keys.snd A.corrupt)
    return (keys, res)
  let E : ((PK × (Fin n → SK)) × ((M × Sig) × List ((Fin n × M) × Option PartSig))) → Bool :=
    fun ⟨⟨pk, _⟩, ⟨m, σ⟩, log⟩ => multiVictimFramingWin T A.corrupt pk m σ log
  let F : { v : Fin n // v ∉ A.corrupt } →
      ((PK × (Fin n → SK)) × ((M × Sig) × List ((Fin n × M) × Option PartSig))) → Bool :=
    fun v ⟨⟨pk, _⟩, ⟨m, σ⟩, log⟩ => victimFramingWin T v.val pk m σ (filterVictimLog v.val log)
  have hunion : (ProbComp.eval (multiVictimFramingExperiment T A)) true ≤
      ∑ v : { v : Fin n // v ∉ A.corrupt },
        (ProbComp.eval
          (victimFramingExperiment T (toVictimFraming T.toThresholdScheme A v.val v.property)))
          true := by
    have hmap := Cslib.Probability.PMF.map_true_le_sum (ProbComp.eval joint) Finset.univ
      (E := E) (F := F) (fun ⟨⟨pk, sk⟩, ⟨m, σ⟩, log⟩ hsupp hx => by
        simp only [joint, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
        obtain ⟨⟨pk', sk'⟩, _, res, hres, h1, h2⟩ := hsupp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        subst h2
        simp only [E, multiVictimFramingWin, Bool.and_eq_true] at hx
        rcases hx with ⟨hver, htr⟩
        cases htr_eq : T.trace pk m σ with
        | none => simp [htr_eq] at htr
        | some S =>
          simp only [htr_eq, decide_eq_true_eq] at htr
          obtain ⟨v, hvS, hvnot, hvm⟩ := htr
          have hmem := (mem_map_filterVictimLog_of_notMem v A.corrupt hvnot T.toThresholdScheme
            sk (A.run pk fun i => sk i.val) ((m, σ), log) hres m).not.mpr hvm
          exact ⟨⟨v, hvnot⟩, Finset.mem_univ _, by
            simp only [F, victimFramingWin, hver, htr_eq, hvS, Bool.true_and, decide_true,
              decide_eq_true_eq]; exact hmem⟩)
    rw [show (ProbComp.eval (multiVictimFramingExperiment T A)) true =
        ((ProbComp.eval joint).map E) true by
      simp [multiVictimFramingExperiment, joint, E, ProbComp.eval_bind,
        PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]]
    refine hmap.trans_eq (Finset.sum_congr rfl fun v _ => ?_)
    simp only [joint, F, victimFramingExperiment, toVictimFraming, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun ⟨pk, sk⟩ => congrArg _ ?_
    rw [← eval_runLog_toVictimFraming T.toThresholdScheme A.corrupt sk v.val v.property,
      PMF.bind_map]
    rfl
  have hne : ∀ v ∈ (Finset.univ : Finset { v : Fin n // v ∉ A.corrupt }),
      (ProbComp.eval
        (victimFramingExperiment T (toVictimFraming T.toThresholdScheme A v.val v.property))) true ≠
        ∞ := fun v _ => PMF.apply_ne_top _ _
  simpa only [Experiment.succProbability, Game.succProbability, ENNReal.toNNReal_sum hne] using
    ENNReal.toNNReal_mono (ENNReal.sum_ne_top.mpr hne) hunion

/-- Some single-victim adversary `toVictimFraming` targeting an uncorrupted `v ∉ A.corrupt` achieves
at least `1 / n` of the multi-victim framing probability (or `A.corrupt = Finset.univ` and the
probability is `0`). -/
theorem exists_succProbability_multiVictimFraming_le
    (T : AccountableScheme n PK SK M PartSig Sig) [DecidableEq M]
    (A : ThresholdScheme.CorruptAdversary n PK SK M PartSig Sig) :
    ((∀ v : Fin n, v ∈ A.corrupt) ∧
      Experiment.succProbability (multiVictimFramingExperiment T A) = 0) ∨
    ∃ (v : Fin n) (hv : v ∉ A.corrupt),
      Experiment.succProbability (multiVictimFramingExperiment T A) ≤
        (n : ℝ≥0) * Experiment.succProbability
          (victimFramingExperiment T (toVictimFraming T.toThresholdScheme A v hv)) := by
  by_cases hall : ∃ v : Fin n, v ∉ A.corrupt
  · right
    obtain ⟨v₀, hv₀⟩ := hall
    let S : Finset { v : Fin n // v ∉ A.corrupt } := Finset.univ
    let f : { v : Fin n // v ∉ A.corrupt } → ℝ≥0 := fun v =>
      Experiment.succProbability
        (victimFramingExperiment T (toVictimFraming T.toThresholdScheme A v.val v.property))
    obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image S f ⟨⟨v₀, hv₀⟩, Finset.mem_univ _⟩
    refine ⟨v.val, v.property, ?_⟩
    calc Experiment.succProbability (multiVictimFramingExperiment T A)
        ≤ ∑ u : { v : Fin n // v ∉ A.corrupt }, f u := succProbability_multiVictimFraming_le_sum T A
      _ ≤ ∑ _ ∈ S, f v := Finset.sum_le_sum fun u hu => hvmax u hu
      _ = (Fintype.card { v : Fin n // v ∉ A.corrupt } : ℝ≥0) * f v := by
          simp [S, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ≥0) * f v := by
          gcongr
          exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
  · left
    push Not at hall
    have : IsEmpty { v : Fin n // v ∉ A.corrupt } := ⟨fun ⟨v, hv⟩ => hv (hall v)⟩
    have hle := succProbability_multiVictimFraming_le_sum T A
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hle
    exact ⟨hall, le_antisymm hle bot_le⟩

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

/-- Under `TraceSound`, static-corruption unforgeability is bounded by the sum of single-victim
framing probabilities over `toVictimFraming` for uncorrupted `v ∉ A.corrupt`. -/
theorem succProbability_unforge_le_sum (T : AccountableScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] [DecidableEq M] (hsound : T.TraceSound)
    (A : ThresholdScheme.CorruptAdversary n PK SK M PartSig Sig) :
    Experiment.succProbability (T.toThresholdScheme.unforgeExperiment A) ≤
      ∑ v : { v : Fin n // v ∉ A.corrupt },
        Experiment.succProbability
          (victimFramingExperiment T (toVictimFraming T.toThresholdScheme A v.val v.property)) :=
  (succProbability_unforge_le_multiVictim T hsound A).trans
    (succProbability_multiVictimFraming_le_sum T A)

/-- Under `TraceSound`, any threshold unforgeability adversary `A` either achieves probability `0`
(when `A.corrupt = Finset.univ`) or yields an uncorrupted `v ∉ A.corrupt` whose explicit
`toVictimFraming` witness bounds `1 / n` of `A`'s unforgeability success probability. -/
theorem exists_succProbability_unforge_le_card_mul (T : AccountableScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] [DecidableEq M] (hsound : T.TraceSound)
    (A : ThresholdScheme.CorruptAdversary n PK SK M PartSig Sig) :
    ((∀ v : Fin n, v ∈ A.corrupt) ∧
      Experiment.succProbability (T.toThresholdScheme.unforgeExperiment A) = 0) ∨
    ∃ (v : Fin n) (hv : v ∉ A.corrupt),
      Experiment.succProbability (T.toThresholdScheme.unforgeExperiment A) ≤
        (n : ℝ≥0) * Experiment.succProbability
          (victimFramingExperiment T (toVictimFraming T.toThresholdScheme A v hv)) := by
  have h1 := succProbability_unforge_le_multiVictim T hsound A
  rcases exists_succProbability_multiVictimFraming_le T A with ⟨hall, hzero⟩ | ⟨v, hv, hbound⟩
  · exact Or.inl ⟨hall, le_antisymm (h1.trans_eq hzero) bot_le⟩
  · exact Or.inr ⟨v, hv, h1.trans hbound⟩

end AccountableScheme

end Accountable

section Private

/-- A public-only adversary for **Attack Game 22.4** ([BonehShoup2023], Section 22.2.5.2,
printed pp. 941–942 / PDF pp. 955–956): receives only the public key `pk` (no secret shares, no
corruption, and no partial-signing oracle) and queries `(m, S)` for a coalition signature. -/
abbrev PTSAdversary (n : ℕ) (PK M Sig : Type) : Type :=
  PK → ProbOracleComp (fun _ : M × Finset (Fin n) => Option Sig) Bool

namespace ThresholdScheme

variable {n : ℕ} {PK SK SK₁ M PartSig Sig : Type}

/-- **Attack Game 22.4 (Private threshold signature security)** ([BonehShoup2023], Section
22.2.5.2, printed pp. 941–942 / PDF pp. 955–956, for fixed `(n, access)`):
when `b = false`, sample `(pk, sk) ← T.keyGen` and answer authorized `(m, S)` queries with
`T.signCoalition pk sk S m`; when `b = true`, sample `(pk₁, sk₁) ← S₁.keyGen` and answer authorized
`(m, S)` queries with the regular signature scheme `some <$> S₁.sign sk₁ m` (and unauthorized `S`
with `pure none`). -/
@[expose] def ptsExperiment (T : ThresholdScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] (S₁ : Signature.Scheme PK SK₁ M Sig)
    (A : PTSAdversary n PK M Sig) (b : Bool) : Experiment :=
  if b then do
    let (pk₁, sk₁) ← S₁.keyGen
    (A pk₁).run fun (m, S) =>
      if T.access.authorized S then some <$> S₁.sign sk₁ m else pure none
  else do
    let (pk, sk) ← T.keyGen
    (A pk).run fun (m, S) =>
      if T.access.authorized S then T.signCoalition pk sk S m else pure none

/-- Distinguishing advantage `|Pr[W₀] - Pr[W₁]|` of `A` between `T` and `S₁` in Attack Game
22.4. -/
@[expose] noncomputable def ptsAdvantage (T : ThresholdScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] (S₁ : Signature.Scheme PK SK₁ M Sig)
    (A : PTSAdversary n PK M Sig) : ℝ≥0 :=
  Experiment.advantage (T.ptsExperiment S₁ A false) (T.ptsExperiment S₁ A true)

/-- Regular non-threshold signature scheme derived from a coalition-independent `ThresholdScheme`
by signing with `Finset.univ`. -/
@[expose] def regularOfCoalitionIndep [Inhabited Sig]
    (T : ThresholdScheme n PK SK M PartSig Sig) :
    Signature.Scheme PK (PK × (Fin n → SK)) M Sig where
  keyGen := (fun ⟨pk, sk⟩ => (pk, (pk, sk))) <$> T.keyGen
  sign k m := (fun opt => opt.getD default) <$> T.signCoalition k.fst k.snd Finset.univ m
  verify := T.verify

/-- **Coalition-independent signing implies perfect PTS privacy**: if `T.Correct` and
`T.signCoalition pk sk S m` has the same distribution for all authorized coalitions `S`, then
`T.regularOfCoalitionIndep` achieves exact advantage `0` in Attack Game 22.4 for every adversary
`A`. -/
theorem ptsAdvantage_regularOfCoalitionIndep_eq_zero [Inhabited Sig]
    (T : ThresholdScheme n PK SK M PartSig Sig) [DecidablePred T.access.authorized]
    (hcorr : T.Correct)
    (hindep : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval T.keyGen).support →
      ∀ S₀ S₁, T.access.authorized S₀ → T.access.authorized S₁ → ∀ m,
        ProbComp.eval (T.signCoalition pk sk S₀ m) = ProbComp.eval (T.signCoalition pk sk S₁ m))
    (A : PTSAdversary n PK M Sig) :
    T.ptsAdvantage T.regularOfCoalitionIndep A = 0 := by
  have heq : ProbComp.eval (T.ptsExperiment T.regularOfCoalitionIndep A false) =
      ProbComp.eval (T.ptsExperiment T.regularOfCoalitionIndep A true) := by
    simp only [ptsExperiment, regularOfCoalitionIndep, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_map]
    rw [PMF.bind_map]
    dsimp only [Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
    rw [ProbOracleComp.eval_run, ProbOracleComp.eval_run]
    congr 1
    funext q
    cases q with
    | inl _ => rfl
    | inr c =>
      rcases c with ⟨m, S⟩
      dsimp only [OracleComp.sumHandler]
      by_cases hauth : T.access.authorized S
      · have huniv : T.access.authorized Finset.univ := T.access.mono (Finset.subset_univ S) hauth
        simp only [hauth, ↓reduceIte, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
        rw [hindep pk sk hkeys S Finset.univ hauth huniv m]
        symm
        calc (ProbComp.eval (T.signCoalition pk sk Finset.univ m)).map
              (fun x => some (x.getD default))
            = (ProbComp.eval (T.signCoalition pk sk Finset.univ m)).map id := by
              refine PMF.map_congr_on_support _ _ _ fun opt hopt => ?_
              obtain ⟨σ, rfl, -⟩ := hcorr pk sk hkeys Finset.univ huniv m opt hopt
              rfl
          _ = ProbComp.eval (T.signCoalition pk sk Finset.univ m) := PMF.map_id _
      · simp only [hauth, ↓reduceIte]
  simp [ptsAdvantage, Experiment.advantage, heq]

end ThresholdScheme

namespace AccountableScheme

variable {n : ℕ} {PK SK SK₁ M PartSig Sig : Type}

/-- Predicate tested by `traceSubsetAdversary`: `optSig = some σ` traces under `(pk, m)` to an
authorized sub-coalition `S' ⊆ S`. -/
@[expose] def checkTraceSubset (T : AccountableScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] (pk : PK) (m : M) (S : Finset (Fin n)) :
    Option Sig → Bool
  | some σ =>
      match T.trace pk m σ with
      | some S' => decide (T.access.authorized S' ∧ S' ⊆ S)
      | none => false
  | none => false

/-- Explicit 2-query Attack Game 22.4 distinguisher against any `TraceSubsetCorrect`
`AccountableScheme`: given authorized coalitions `S₀, S₁` with unauthorized intersection, queries
`(m, S₀)` and `(m, S₁)` and checks that both replies trace inside their respective queried
coalitions. -/
@[expose] def traceSubsetAdversary (T : AccountableScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] (S₀ S₁ : Finset (Fin n)) (m : M) :
    PTSAdversary n PK M Sig :=
  fun pk => do
    let sig₀ ← ProbOracleComp.query (spec := fun _ : M × Finset (Fin n) => Option Sig) (m, S₀)
    let sig₁ ← ProbOracleComp.query (spec := fun _ : M × Finset (Fin n) => Option Sig) (m, S₁)
    return checkTraceSubset T pk m S₀ sig₀ && checkTraceSubset T pk m S₁ sig₁

private theorem bind_and_le_quarter_of_disjoint {α : Type*} (μ : PMF α) {p₀ p₁ : α → Bool}
    (hdisj : ∀ a, p₀ a = true → p₁ a = false) :
    (μ.bind fun a => μ.bind fun b => PMF.pure (p₀ a && p₁ b)) true ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have heq_mul : (μ.bind fun a => μ.bind fun b => PMF.pure (p₀ a && p₁ b)) true =
      (μ.map p₀) true * (μ.map p₁) true := by
    rw [PMF.bind_apply, Cslib.Probability.PMF.map_apply_true, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [mul_assoc]
    congr 1
    cases hp : p₀ a
    · simp [PMF.pure_apply]
    · simp [PMF.bind_apply, PMF.pure_apply]
  have hsum_le : (μ.map p₀) true + (μ.map p₁) true ≤ 1 := by
    have hm := Cslib.Probability.PMF.map_true_mono μ (E := p₀)
      (F := fun a => !p₁ a) fun a _ h => by simp [hdisj a h]
    rw [Cslib.Probability.PMF.map_not_true] at hm
    exact add_le_of_le_tsub_right_of_le (PMF.coe_le_one _ _) hm
  have hreal : (((μ.map p₀) true).toNNReal : ℝ) * (((μ.map p₁) true).toNNReal : ℝ) ≤ 1 / 4 := by
    have hxy : (((μ.map p₀) true).toNNReal : ℝ) + (((μ.map p₁) true).toNNReal : ℝ) ≤ 1 := by
      have hnn := ENNReal.toNNReal_mono ENNReal.one_ne_top hsum_le
      rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ENNReal.toNNReal_one] at hnn
      exact_mod_cast hnn
    have hx0 : 0 ≤ (((μ.map p₀) true).toNNReal : ℝ) := NNReal.coe_nonneg _
    have hy0 : 0 ≤ (((μ.map p₁) true).toNNReal : ℝ) := NNReal.coe_nonneg _
    nlinarith [sq_nonneg ((((μ.map p₀) true).toNNReal : ℝ) - (((μ.map p₁) true).toNNReal : ℝ))]
  rw [heq_mul, ← ENNReal.coe_toNNReal (PMF.apply_ne_top (μ.map p₀) true),
    ← ENNReal.coe_toNNReal (PMF.apply_ne_top (μ.map p₁) true), ← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.mpr (by exact_mod_cast hreal)

/-- **Accountability vs. Privacy Separation (`TraceSubsetCorrect` vs. Attack Game 22.4)**: if
`S₀` and `S₁` are authorized coalitions whose intersection `S₀ ∩ S₁` is unauthorized, then the
2-query distinguisher `traceSubsetAdversary` distinguishes `T` from every regular signature scheme
`S₁_reg` with advantage at least `3 / 4` (since `T` passes both trace checks with probability `1`,
while any regular scheme draws both signatures from the same distribution on disjoint events,
yielding success probability at most `1 / 4`). -/
theorem ptsAdvantage_traceSubsetAdversary_ge (T : AccountableScheme n PK SK M PartSig Sig)
    [DecidablePred T.access.authorized] (hsub : T.TraceSubsetCorrect)
    {S₀ S₁ : Finset (Fin n)} (h₀ : T.access.authorized S₀) (h₁ : T.access.authorized S₁)
    (hinter : ¬ T.access.authorized (S₀ ∩ S₁)) (m : M)
    (S₁_reg : Signature.Scheme PK SK₁ M Sig) :
    (3 / 4 : ℝ≥0) ≤
      T.toThresholdScheme.ptsAdvantage S₁_reg (traceSubsetAdversary T S₀ S₁ m) := by
  let A := traceSubsetAdversary T S₀ S₁ m
  have hfalse :
      ProbComp.eval (T.toThresholdScheme.ptsExperiment S₁_reg A false) = PMF.pure true := by
    simp only [ThresholdScheme.ptsExperiment, A, traceSubsetAdversary, Bool.false_eq_true,
      ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      ProbComp.eval_bind, h₀, h₁]
    rw [← PMF.bind_const (ProbComp.eval T.keyGen) (PMF.pure true)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
    rw [← PMF.bind_const (ProbComp.eval (T.signCoalition pk sk S₀ m)) (PMF.pure true)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun opt₀ hopt₀ => ?_
    obtain ⟨σ₀, S₀', rfl, -, htr₀, hS₀, hsub₀⟩ := hsub pk sk hkeys S₀ h₀ m opt₀ hopt₀
    rw [← PMF.bind_const (ProbComp.eval (T.signCoalition pk sk S₁ m)) (PMF.pure true)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun opt₁ hopt₁ => ?_
    obtain ⟨σ₁, S₁', rfl, -, htr₁, hS₁, hsub₁⟩ := hsub pk sk hkeys S₁ h₁ m opt₁ hopt₁
    simp [checkTraceSubset, htr₀, hS₀, hsub₀, htr₁, hS₁, hsub₁, ProbComp.eval_pure]
  have htrue_le : Experiment.succProbability (T.toThresholdScheme.ptsExperiment S₁_reg A true) ≤
      (1 / 4 : ℝ≥0) := by
    have hdisj (pk₁ : PK) (σ : Sig) :
        checkTraceSubset T pk₁ m S₀ (some σ) = true →
          checkTraceSubset T pk₁ m S₁ (some σ) = false := by
      intro hp0
      by_contra hp1
      simp only [Bool.not_eq_false, checkTraceSubset] at hp0 hp1
      cases htr : T.trace pk₁ m σ with
      | none => simp [htr] at hp0
      | some S' =>
        simp only [htr, decide_eq_true_eq] at hp0 hp1
        exact hinter (T.access.mono (Finset.subset_inter hp0.right hp1.right) hp0.left)
    have hmass : (ProbComp.eval (T.toThresholdScheme.ptsExperiment S₁_reg A true)) true ≤
        ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      simp only [ThresholdScheme.ptsExperiment, A, traceSubsetAdversary, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, h₀, h₁, PMF.bind_map,
        Function.comp_def]
      exact Cslib.Probability.PMF.bind_apply_le_on_support _ fun ⟨pk₁, sk₁⟩ _ =>
        bind_and_le_quarter_of_disjoint (ProbComp.eval (S₁_reg.sign sk₁ m)) (hdisj pk₁)
    simpa only [Experiment.succProbability, Game.succProbability, ENNReal.toNNReal_coe] using
      ENNReal.toNNReal_mono ENNReal.coe_ne_top hmass
  have hfalse1 :
      Experiment.succProbability (T.toThresholdScheme.ptsExperiment S₁_reg A false) = 1 := by
    simp [Experiment.succProbability, Game.succProbability, hfalse]
  have hreal : (3 / 4 : ℝ) ≤ (T.toThresholdScheme.ptsAdvantage S₁_reg A : ℝ) := by
    rw [ThresholdScheme.ptsAdvantage, Experiment.coe_advantage,
      show Pr[T.toThresholdScheme.ptsExperiment S₁_reg A false] =
        (Experiment.succProbability
          (T.toThresholdScheme.ptsExperiment S₁_reg A false) : ℝ) from rfl,
      show Pr[T.toThresholdScheme.ptsExperiment S₁_reg A true] =
        (Experiment.succProbability
          (T.toThresholdScheme.ptsExperiment S₁_reg A true) : ℝ) from rfl,
      hfalse1, NNReal.coe_one]
    have hle : (Experiment.succProbability (T.toThresholdScheme.ptsExperiment S₁_reg A true) : ℝ) ≤
        1 / 4 := by exact_mod_cast htrue_le
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact_mod_cast hreal

/-- Construct two `t`-element subsets `S₀, S₁ ⊆ Fin n` whose intersection has size `t - 1` when
`1 ≤ t < n`. -/
@[expose] def thresholdDisjointPair (n t : ℕ) (ht₁ : 1 ≤ t) (htn : t < n) :
    Finset (Fin n) × Finset (Fin n) :=
  let S₀ : Finset (Fin n) := Finset.Iio ⟨t, htn⟩
  let S₁ : Finset (Fin n) := insert ⟨t, htn⟩ (S₀.erase ⟨0, by omega⟩)
  (S₀, S₁)

private theorem thresholdDisjointPair_spec (n t : ℕ) (ht₁ : 1 ≤ t) (htn : t < n) :
    let (S₀, S₁) := thresholdDisjointPair n t ht₁ htn
    S₀.card = t ∧ S₁.card = t ∧ (S₀ ∩ S₁).card < t := by
  dsimp only [thresholdDisjointPair]
  set i₀ : Fin n := ⟨0, by omega⟩
  set it : Fin n := ⟨t, htn⟩
  set S₀ : Finset (Fin n) := Finset.Iio it
  have hi0 : i₀ ∈ S₀ := Finset.mem_Iio.mpr (by simpa [Fin.lt_def, i₀, it])
  have hit : it ∉ S₀.erase i₀ := fun h => (Finset.mem_Iio.mp (Finset.mem_erase.mp h).right).ne rfl
  have hS0 : S₀.card = t := Fin.card_Iio it
  have hS1 : (insert it (S₀.erase i₀)).card = t := by
    rw [Finset.card_insert_of_notMem hit, Finset.card_erase_of_mem hi0, hS0]
    omega
  have hinter : (S₀ ∩ insert it (S₀.erase i₀)).card < t := by
    have hsub : S₀ ∩ insert it (S₀.erase i₀) ⊆ S₀.erase i₀ := fun x hx => by
      rcases Finset.mem_inter.mp hx with ⟨hx0, hx1⟩
      rcases Finset.mem_insert.mp hx1 with rfl | hxer
      · exact absurd (Finset.mem_Iio.mp hx0) (lt_irrefl it)
      · exact hxer
    have hle := (Finset.card_le_card hsub).trans_eq (by rw [Finset.card_erase_of_mem hi0, hS0])
    omega
  exact ⟨hS0, hS1, hinter⟩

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

/-- A security-parameter-indexed family of accountable threshold signature schemes extending
`ThresholdFamily` with a per-parameter tracing algorithm `trace`. -/
structure AccountableFamily extends ThresholdFamily where
  /-- Deterministic tracing algorithm at security parameter `k`. -/
  trace : ∀ k, PK k → M k → Sig k → Option (Finset (Fin (parties k)))

/-- Assemble the `AccountableScheme` at security parameter `k`. -/
@[expose, reducible] def AccountableFamily.accScheme (F : AccountableFamily) (k : ℕ) :
    AccountableScheme (F.parties k) (F.PK k) (F.SK k) (F.M k) (F.PartSig k) (F.Sig k) where
  toThresholdScheme := F.scheme k
  trace := F.trace k

namespace ThresholdFamily

/-- Static-corruption threshold unforgeability of a `ThresholdFamily` against an adversary class
`Adm` ([BonehShoup2023], Attack Game 22.1, p. 935 / PDF p. 949, with per-party queries and quorum
freshness). -/
@[expose] def Unforgeable (F : ThresholdFamily)
    (Adm : (∀ k, ThresholdScheme.CorruptAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop) : Prop :=
  Game.Indistinguishable
    (fun A k => ProbComp.eval ((F.scheme k).unforgeExperiment (A k)))
    (fun _ _ => PMF.pure false) Adm

/-- **Private Threshold Signature (`PTS`) security** ([BonehShoup2023], Attack Game 22.4 and
Definition 22.10, printed pp. 941–942 / PDF pp. 955–956, with fixed `(parties k, access)` per
security parameter): there exists a regular non-threshold signature scheme `S₁` such that no
admissible public-only adversary `A` distinguishes `F.scheme k` from `S₁ k` in `ptsExperiment`. -/
@[expose] def Private (F : ThresholdFamily)
    (Adm : (∀ k, PTSAdversary (F.parties k) (F.PK k) (F.M k) (F.Sig k)) → Prop) : Prop :=
  ∃ (SK₁ : ℕ → Type)
    (S₁ : ∀ k, Signature.Scheme (F.PK k) (SK₁ k) (F.M k) (F.Sig k)),
    Game.Indistinguishable
      (fun A k => ProbComp.eval ((F.scheme k).ptsExperiment (S₁ k) (A k) false))
      (fun A k => ProbComp.eval ((F.scheme k).ptsExperiment (S₁ k) (A k) true)) Adm

/-- Coalition-independent signing distributions (with correctness) imply `Private` against every
adversary class `Adm`. -/
theorem Private.of_coalitionIndep {F : ThresholdFamily} [∀ k, Inhabited (F.Sig k)]
    (hcorr : ∀ k, (F.scheme k).Correct)
    (hindep : ∀ k pk sk, (pk, sk) ∈ (ProbComp.eval (F.scheme k).keyGen).support →
      ∀ S₀ S₁, (F.scheme k).access.authorized S₀ → (F.scheme k).access.authorized S₁ → ∀ m,
        ProbComp.eval ((F.scheme k).signCoalition pk sk S₀ m) =
          ProbComp.eval ((F.scheme k).signCoalition pk sk S₁ m))
    (Adm : (∀ k, PTSAdversary (F.parties k) (F.PK k) (F.M k) (F.Sig k)) → Prop) :
    F.Private Adm := by
  refine ⟨fun k => F.PK k × (Fin (F.parties k) → F.SK k),
    fun k => (F.scheme k).regularOfCoalitionIndep, fun A _ => ?_⟩
  have h0 : ∀ k, Game.advantage
      (ProbComp.eval ((F.scheme k).ptsExperiment (F.scheme k).regularOfCoalitionIndep (A k) false))
      (ProbComp.eval ((F.scheme k).ptsExperiment (F.scheme k).regularOfCoalitionIndep (A k) true)) =
      0 := fun k =>
    (F.scheme k).ptsAdvantage_regularOfCoalitionIndep_eq_zero (hcorr k) (hindep k) (A k)
  simp only [h0]
  exact negligible_zero

/-- Edge case `AccessStructure.all` (`t = n`): when only `Finset.univ` is authorized and `F` is
`Correct`, `F` satisfies `Private Adm` for every adversary class `Adm`. -/
theorem Private.of_all {F : ThresholdFamily} [∀ k, Inhabited (F.Sig k)]
    (hcorr : ∀ k, (F.scheme k).Correct)
    (hall : ∀ k, (F.scheme k).access = AccessStructure.all (Fin (F.parties k)))
    (Adm : (∀ k, PTSAdversary (F.parties k) (F.PK k) (F.M k) (F.Sig k)) → Prop) :
    F.Private Adm := by
  apply Private.of_coalitionIndep hcorr
  intro k pk sk _ S₀ S₁ h₀ h₁ m
  rw [hall k] at h₀ h₁
  rw [(AccessStructure.all_authorized_iff_eq_univ S₀).mp h₀,
    (AccessStructure.all_authorized_iff_eq_univ S₁).mp h₁]

end ThresholdFamily

namespace AccountableFamily

/-- Victim-framing security of an `AccountableFamily` in Attack Game 22.3 ([BonehShoup2023],
Section 22.2.5, printed p. 940 / PDF p. 954) against an adversary class `Adm`. -/
@[expose] def VictimFramingSecure (F : AccountableFamily)
    (Adm : (∀ k, AccountableScheme.VictimFramingAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop) : Prop :=
  Game.Indistinguishable
    (fun A k => ProbComp.eval (AccountableScheme.victimFramingExperiment (F.accScheme k) (A k)))
    (fun _ _ => PMF.pure false) Adm

/-- **Accountable Threshold Signature (`ATS`) security** ([BonehShoup2023], Definition 22.9,
p. 940 / PDF p. 954): trace correctness, trace soundness, threshold unforgeability, and
victim-framing security against caller-supplied adversary classes `(AdmUnf, AdmFrame)`. -/
@[expose] def Accountable (F : AccountableFamily)
    (AdmUnf : (∀ k, ThresholdScheme.CorruptAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop)
    (AdmFrame : (∀ k, AccountableScheme.VictimFramingAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop) : Prop :=
  (∀ k, (F.accScheme k).TraceCorrect ∧ (F.accScheme k).TraceSound) ∧
    F.toThresholdFamily.Unforgeable AdmUnf ∧ F.VictimFramingSecure AdmFrame

/-- Reduction step ([BonehShoup2023], Section 22.2.5): under `TraceSound` and polynomially
bounded `parties`, victim-framing security against `AdmFrame` implies threshold unforgeability
against `AdmUnf` whenever `AdmFrame` admits replacing `A` by `toVictimFraming` at an uncorrupted
party `v` (with a dummy framing adversary when `A` corrupts all parties). -/
theorem unforgeable_of_victimFraming {F : AccountableFamily}
    (hsound : ∀ k, (F.accScheme k).TraceSound)
    (hpos : ∀ k, 0 < F.parties k)
    (hM : ∀ k, Nonempty (F.M k)) (hSig : ∀ k, Nonempty (F.Sig k))
    {AdmUnf : (∀ k, ThresholdScheme.CorruptAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop}
    {AdmFrame : (∀ k, AccountableScheme.VictimFramingAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k)) → Prop}
    (hclosed : ∀ A, AdmUnf A →
      ∀ B : (∀ k, AccountableScheme.VictimFramingAdversary (F.parties k) (F.PK k) (F.SK k)
        (F.M k) (F.PartSig k) (F.Sig k)),
      (∀ k, (∀ v : Fin (F.parties k), v ∈ (A k).corrupt) ∨
        ∃ (v : Fin (F.parties k)) (hv : v ∉ (A k).corrupt),
          B k = AccountableScheme.toVictimFraming (F.scheme k) (A k) v hv) →
      AdmFrame B)
    (hpoly : PolynomiallyBounded F.parties)
    (hsec : F.VictimFramingSecure AdmFrame) :
    F.toThresholdFamily.Unforgeable AdmUnf := by
  intro A hAadm
  classical
  have hex : ∀ k, ∃ B : AccountableScheme.VictimFramingAdversary (F.parties k) (F.PK k) (F.SK k)
      (F.M k) (F.PartSig k) (F.Sig k),
      ((∀ v : Fin (F.parties k), v ∈ (A k).corrupt) ∨
        ∃ (v : Fin (F.parties k)) (hv : v ∉ (A k).corrupt),
          B = AccountableScheme.toVictimFraming (F.scheme k) (A k) v hv) ∧
      Experiment.succProbability ((F.toThresholdFamily.scheme k).unforgeExperiment (A k)) ≤
        (F.parties k : ℝ≥0) *
          Experiment.succProbability
            (AccountableScheme.victimFramingExperiment (F.accScheme k) B) := by
    intro k
    have hk := (F.accScheme k).exists_succProbability_unforge_le_card_mul (hsound k) (A k)
    rcases hk with ⟨hall, h0⟩ | ⟨v, hv, hle⟩
    · refine ⟨⟨⟨0, hpos k⟩,
        fun _ _ => pure (Classical.choice (hM k), Classical.choice (hSig k))⟩,
        Or.inl hall, ?_⟩
      change Experiment.succProbability ((F.accScheme k).toThresholdScheme.unforgeExperiment _) ≤ _
      rw [h0]
      positivity
    · exact ⟨AccountableScheme.toVictimFraming (F.scheme k) (A k) v hv,
        Or.inr ⟨v, hv, rfl⟩, hle⟩
  choose B hBspec hB using hex
  have hneg := hsec.negligible_succProbability B (hclosed A hAadm B hBspec)
  have hmul : Negligible (fun k => (F.parties k : ℝ≥0) *
      Game.succProbability (ProbComp.eval
        (AccountableScheme.victimFramingExperiment (F.accScheme k) (B k)))) := by
    simpa only [mul_comm] using Negligible.polynomiallyBounded_mul hneg hpoly
  refine negligible_of_le hmul fun k => ?_
  simpa only [Game.advantage_pure_false, Experiment.succProbability] using hB k

/-- **Accountability vs. Privacy Separation (`AccountableFamily`)**: given explicit authorized
coalitions `S₀ k, S₁ k` with unauthorized intersection and `m k`, any adversary class `Adm`
admitting the 2-query distinguisher `traceSubsetAdversary (F.accScheme k) (S₀ k) (S₁ k) (m k)`
refutes `F.toThresholdFamily.Private Adm`. -/
theorem not_private_of_coalition_pair {F : AccountableFamily}
    {Adm : (∀ k, PTSAdversary (F.parties k) (F.PK k) (F.M k) (F.Sig k)) → Prop}
    (hsub : ∀ k, (F.accScheme k).TraceSubsetCorrect)
    (S₀ S₁ : ∀ k, Finset (Fin (F.parties k)))
    (h₀ : ∀ k, (F.scheme k).access.authorized (S₀ k))
    (h₁ : ∀ k, (F.scheme k).access.authorized (S₁ k))
    (hinter : ∀ k, ¬ (F.scheme k).access.authorized (S₀ k ∩ S₁ k))
    (m : ∀ k, F.M k)
    (hadm : Adm fun k =>
      AccountableScheme.traceSubsetAdversary (F.accScheme k) (S₀ k) (S₁ k) (m k)) :
    ¬ F.toThresholdFamily.Private Adm := by
  rintro ⟨SK₁, S₁_reg, hind⟩
  have hneg := hind
    (fun k => AccountableScheme.traceSubsetAdversary (F.accScheme k) (S₀ k) (S₁ k) (m k)) hadm
  have hge : ∀ k, (3 / 4 : ℝ≥0) ≤ Game.advantage
      (ProbComp.eval ((F.scheme k).ptsExperiment (S₁_reg k)
        (AccountableScheme.traceSubsetAdversary (F.accScheme k) (S₀ k) (S₁ k) (m k)) false))
      (ProbComp.eval ((F.scheme k).ptsExperiment (S₁_reg k)
        (AccountableScheme.traceSubsetAdversary (F.accScheme k) (S₀ k) (S₁ k) (m k)) true)) :=
    fun k => (F.accScheme k).ptsAdvantage_traceSubsetAdversary_ge (hsub k)
      (h₀ k) (h₁ k) (hinter k) (m k) (S₁_reg k)
  exact not_negligible_const (by norm_num : (3 / 4 : ℝ≥0) ≠ 0) (negligible_of_le hneg hge)

/-- **Accountability vs. Privacy Separation for `(t, n)` threshold access (`1 ≤ t k < parties k`)**:
every adversary class `Adm` admitting the explicit 2-query `traceSubsetAdversary` on the canonical
overlapping `t`-coalition pair `thresholdDisjointPair` refutes `F.toThresholdFamily.Private Adm`. -/
theorem not_private_of_threshold {F : AccountableFamily}
    {Adm : (∀ k, PTSAdversary (F.parties k) (F.PK k) (F.M k) (F.Sig k)) → Prop}
    (t : ℕ → ℕ) (ht₁ : ∀ k, 1 ≤ t k) (htn : ∀ k, t k < F.parties k)
    (hthr : ∀ k, (F.scheme k).access = AccessStructure.threshold (Fin (F.parties k)) (t k))
    (hsub : ∀ k, (F.accScheme k).TraceSubsetCorrect) (m : ∀ k, F.M k)
    (hadm : Adm fun k =>
      let pair := AccountableScheme.thresholdDisjointPair (F.parties k) (t k) (ht₁ k) (htn k)
      AccountableScheme.traceSubsetAdversary (F.accScheme k) pair.fst pair.snd (m k)) :
    ¬ F.toThresholdFamily.Private Adm := by
  let S₀ (k : ℕ) :=
    (AccountableScheme.thresholdDisjointPair (F.parties k) (t k) (ht₁ k) (htn k)).fst
  let S₁ (k : ℕ) :=
    (AccountableScheme.thresholdDisjointPair (F.parties k) (t k) (ht₁ k) (htn k)).snd
  have hspec (k : ℕ) :=
    AccountableScheme.thresholdDisjointPair_spec (F.parties k) (t k) (ht₁ k) (htn k)
  exact not_private_of_coalition_pair hsub S₀ S₁
    (fun k => by rw [hthr k, AccessStructure.threshold_authorized_iff]; exact (hspec k).left.ge)
    (fun k => by
      rw [hthr k, AccessStructure.threshold_authorized_iff]; exact (hspec k).right.left.ge)
    (fun k => by
      rw [hthr k, AccessStructure.threshold_authorized_iff]
      exact not_le_of_gt (hspec k).right.right)
    m hadm

end AccountableFamily

end Asymptotic

end Cslib.Crypto.Protocols.Threshold
