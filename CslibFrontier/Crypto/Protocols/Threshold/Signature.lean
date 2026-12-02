/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Forgery
public import CslibFrontier.Crypto.Game.Order
public import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind

/-!
# Threshold signatures

Formalizes threshold signature schemes `(G, S, V, C)` and their security and reliability notions
following [BonehShoup2023], Chapter 22 (Definitions 22.3--22.7 and Attack Games 22.1--22.2):
correctness, static-corruption unforgeability (both unqueried-message and threshold-quota
freshness), accurate blaming, consistency, and robustness via iterative culprit elimination.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.Signature.CombineResult`: output of threshold combination
  (either a combined signature or a set of blamed parties).
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme`: a threshold signature scheme
  `(threshold, keyGen, signShare, verify, combine)` over an arbitrary finite party type.
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.WellFormed`: `1 ≤ t ≤ |Party|`.
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.Correct`: valid honest shares on any subset of
  size at least `t` combine to a verifying signature (Definition 22.3).
* `Cslib.Crypto.Protocols.Threshold.Signature.StaticForger`,
  `Cslib.Crypto.Protocols.Threshold.Signature.eufCmaExperiment`,
  `Cslib.Crypto.Protocols.Threshold.Signature.thresholdEufCmaExperiment`,
  `Cslib.Crypto.Protocols.Threshold.Signature.StaticEUFCMA`,
  `Cslib.Crypto.Protocols.Threshold.Signature.ThresholdStaticEUFCMA`: static-corruption
  unforgeability games and asymptotic notions (Attack Game 22.1, Definition 22.4).
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.AccurateBlaming`: blaming never accuses
  honest parties or returns `∅` when `< t` parties are corrupt (Definition 22.5).
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.consistencyExperiment`,
  `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.Consistent`,
  `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.ExactConsistent`: consistency game and
  computational/unconditional consistency notions (Attack Game 22.2, Definition 22.6).
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.robustCombine`,
  `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.Robust`: iterative culprit-eliminating
  combiner and threshold robustness (Definition 22.7).
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.HonestMixedConsistent`,
  `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.ValidCombineStep`: single-step combiner
  validity condition.

## Main results

* `Cslib.Crypto.Protocols.Threshold.Signature.succProbability_eufCmaExperiment_le_threshold`,
  `Cslib.Crypto.Protocols.Threshold.Signature.StaticEUFCMA.of_thresholdGame`,
  `Cslib.Crypto.Protocols.Threshold.Signature.eval_eufCmaExperiment_eq_threshold_of_maxCorrupt`:
  threshold-quota unforgeability implies unqueried-message unforgeability, and the two agree under
  maximal (`t - 1`) static corruption.
* `Cslib.Crypto.Protocols.Threshold.Signature.eval_consistencyExperiment_of_honest`,
  `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.consistent_of_honest`:
  honest consistency: any correct scheme defeats every honest-share consistency adversary.
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.validCombineStep_iff_consistent_and_blaming`,
  `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.robust_of_accurateBlaming_of_exactConsistent`,
  `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.correct_of_accurateBlaming_of_exactConsistent`:
  single-step characterization and proof that accurate blaming plus exact consistency imply both
  robustness and correctness (for `1 ≤ t`).
* `Cslib.Crypto.Protocols.Threshold.Signature.not_staticEUFCMA_of_succProbability_eq_const`,
  `Cslib.Crypto.Protocols.Threshold.Signature.not_staticEUFCMA_of_alwaysVerify`,
  `Cslib.Crypto.Protocols.Threshold.Signature.not_consistent_of_unverified_combine`,
  `Cslib.Crypto.Protocols.Threshold.Signature.not_accurateBlaming_of_emptyBlame`,
  `Cslib.Crypto.Protocols.Threshold.Signature.not_accurateBlaming_of_blame_not_corrupt`,
  `Cslib.Crypto.Protocols.Threshold.Signature.not_robust_of_emptyBlame`,
  `Cslib.Crypto.Protocols.Threshold.Signature.not_robust_of_unverified_combine`:
  refutation criteria for broken threshold signature schemes.

## Scope

Static corruptions only (adaptive corruptions are out of scope). Both computational (`Admissible`
adversary-class) and unconditional/exact definitions are kept generic over the party, key, message,
share, and signature types, without fixing a concrete PPT encoding. The security definitions follow
the chapter-level exposition of [BonehShoup2023], Chapter 22; concrete threshold schemes (such as
threshold Schnorr or BLS) and interactive signing rounds are left to separate modules.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Chapter 22,
  Definitions 22.3--22.7 and Attack Games 22.1--22.2.
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.Signature

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- Output of combining threshold signature shares: either a combined signature or a set of blamed
culprit parties ([BonehShoup2023], Definition 22.3). -/
inductive CombineResult (Party Sig : Type) : Type where
  | signature (sig : Sig)
  | blame (culprits : Finset Party)

/-- Exposed decidable equality on `CombineResult` so concrete tests can reduce it via `decide`. -/
@[expose] def CombineResult.decEq {Party Sig : Type} [DecidableEq Party] [DecidableEq Sig] :
    (a b : CombineResult Party Sig) → Decidable (a = b)
  | .signature s₁, .signature s₂ =>
      if h : s₁ = s₂ then isTrue (h ▸ rfl)
      else isFalse (fun heq => by cases heq; exact h rfl)
  | .blame c₁, .blame c₂ =>
      if h : c₁ = c₂ then isTrue (h ▸ rfl)
      else isFalse (fun heq => by cases heq; exact h rfl)
  | .signature _, .blame _ => isFalse (fun heq => by cases heq)
  | .blame _, .signature _ => isFalse (fun heq => by cases heq)

instance {Party Sig : Type} [DecidableEq Party] [DecidableEq Sig] :
    DecidableEq (CombineResult Party Sig) :=
  CombineResult.decEq

/-- A threshold signature scheme `(G, S, V, C)` ([BonehShoup2023], Definition 22.3),
parameterized by party identifiers `Party`, verification keys `VK`, secret signing-key shares `SK`,
messages `M`, signature shares `Share`, and combined signatures `Sig`. -/
structure Scheme (Party VK SK M Share Sig : Type) where
  /-- Threshold `t` of shares required to construct a signature. -/
  threshold : ℕ
  /-- Probabilistic key generation outputting `(vk, sk)` where `sk i` is party `i`'s secret
  key share. -/
  keyGen : ProbComp (VK × (Party → SK))
  /-- Probabilistic share generation algorithm taking `(sk_i, m)` to a signature share. -/
  signShare : SK → M → ProbComp Share
  /-- Deterministic signature verification algorithm. -/
  verify : VK → M → Sig → Bool
  /-- Deterministic share combination algorithm returning either a signature or blamed parties. -/
  combine : VK → M → (Party → Option Share) → CombineResult Party Sig

section ShareMaps

variable {Party Share : Type}

/-- Parties whose entry in `shares` is `some _`. -/
@[expose] def submittedParties [Fintype Party]
    (shares : Party → Option Share) : Finset Party :=
  Finset.univ.filter fun i => (shares i).isSome

@[simp] theorem mem_submittedParties [Fintype Party]
    (shares : Party → Option Share) (i : Party) :
    i ∈ submittedParties shares ↔ (shares i).isSome := by
  simp [submittedParties]

theorem mem_submittedParties_iff_ne_none [Fintype Party]
    (shares : Party → Option Share) (i : Party) :
    i ∈ submittedParties shares ↔ shares i ≠ none := by
  simp [submittedParties, Option.isSome_iff_ne_none]

/-- Restrict a partial share map `shares` to the subset `J`. -/
@[expose] def restrictShares [DecidableEq Party] (J : Finset Party)
    (shares : Party → Option Share) : Party → Option Share :=
  fun i => if i ∈ J then shares i else none

@[simp] theorem restrictShares_apply_mem [DecidableEq Party] {J : Finset Party}
    {shares : Party → Option Share} {i : Party} (hi : i ∈ J) :
    restrictShares J shares i = shares i := by
  simp [restrictShares, hi]

@[simp] theorem restrictShares_apply_not_mem [DecidableEq Party] {J : Finset Party}
    {shares : Party → Option Share} {i : Party} (hi : i ∉ J) :
    restrictShares J shares i = none := by
  simp [restrictShares, hi]

@[simp] theorem restrictShares_univ [Fintype Party] [DecidableEq Party]
    (shares : Party → Option Share) :
    restrictShares (Finset.univ : Finset Party) shares = shares := by
  ext i
  simp [restrictShares]

@[simp] theorem submittedParties_restrictShares [Fintype Party] [DecidableEq Party]
    (J : Finset Party) (shares : Party → Option Share) :
    submittedParties (restrictShares J shares) = submittedParties shares ∩ J := by
  ext i
  by_cases hi : i ∈ J <;> simp [hi]

/-- Partial share map built from a full honest share family `σ` on subset `J`. -/
@[expose] def honestShares [DecidableEq Party] (J : Finset Party)
    (σ : Party → Share) : Party → Option Share :=
  fun i => if i ∈ J then some (σ i) else none

@[simp] theorem honestShares_apply_mem [DecidableEq Party] {J : Finset Party}
    {σ : Party → Share} {i : Party} (hi : i ∈ J) :
    honestShares J σ i = some (σ i) := by
  simp [honestShares, hi]

@[simp] theorem honestShares_apply_not_mem [DecidableEq Party] {J : Finset Party}
    {σ : Party → Share} {i : Party} (hi : i ∉ J) :
    honestShares J σ i = none := by
  simp [honestShares, hi]

@[simp] theorem submittedParties_honestShares [Fintype Party] [DecidableEq Party]
    (J : Finset Party) (σ : Party → Share) :
    submittedParties (honestShares J σ) = J := by
  ext i
  simp [submittedParties, honestShares]

/-- Mixed partial share map on pool `J`: corrupt parties in `J ∩ corrupt` supply `advShares i`,
honest parties in `J \ corrupt` supply `some (honest i)`, and parties outside `J` give `none`. -/
@[expose] def mergeShares [DecidableEq Party] (corrupt J : Finset Party)
    (advShares : Party → Option Share) (honest : Party → Share) : Party → Option Share :=
  fun i => if i ∈ J then (if i ∈ corrupt then advShares i else some (honest i)) else none

@[simp] theorem mergeShares_apply_honest [DecidableEq Party] {corrupt J : Finset Party}
    {advShares : Party → Option Share} {honest : Party → Share} {i : Party}
    (hiJ : i ∈ J) (hic : i ∉ corrupt) :
    mergeShares corrupt J advShares honest i = some (honest i) := by
  simp [mergeShares, hiJ, hic]

@[simp] theorem mergeShares_apply_corrupt [DecidableEq Party] {corrupt J : Finset Party}
    {advShares : Party → Option Share} {honest : Party → Share} {i : Party}
    (hiJ : i ∈ J) (hic : i ∈ corrupt) :
    mergeShares corrupt J advShares honest i = advShares i := by
  simp [mergeShares, hiJ, hic]

@[simp] theorem mergeShares_apply_not_mem [DecidableEq Party] {corrupt J : Finset Party}
    {advShares : Party → Option Share} {honest : Party → Share} {i : Party}
    (hiJ : i ∉ J) :
    mergeShares corrupt J advShares honest i = none := by
  simp [mergeShares, hiJ]

theorem restrictShares_mergeShares [DecidableEq Party] {corrupt J K : Finset Party}
    {advShares : Party → Option Share} {honest : Party → Share} :
    restrictShares K (mergeShares corrupt J advShares honest) =
      mergeShares corrupt (K ∩ J) advShares honest := by
  ext i
  by_cases hiK : i ∈ K <;> by_cases hiJ : i ∈ J <;> simp [restrictShares, mergeShares, hiK, hiJ]

end ShareMaps

section Correctness

variable {Party VK SK M Share Sig : Type}

/-- Well-formedness of threshold bounds: `1 ≤ t ≤ |Party|` ([BonehShoup2023], Definition 22.3).
-/
@[expose] def Scheme.WellFormed [Fintype Party]
    (S : Scheme Party VK SK M Share Sig) : Prop :=
  1 ≤ S.threshold ∧ S.threshold ≤ Fintype.card Party

/-- Threshold correctness ([BonehShoup2023], Definition 22.3): for every generated `(vk, sk)`,
message `m`, subset `J` of size at least `S.threshold`, and partial share map supported on `J`
whose `J`-entries come from `S.signShare (sk i) m`, `S.combine vk m shares` outputs a signature
that `S.verify` accepts. -/
@[expose] def Scheme.Correct
    (S : Scheme Party VK SK M Share Sig) : Prop :=
  ∀ (vk : VK) (sk : Party → SK) (m : M) (J : Finset Party)
    (shares : Party → Option Share),
    (vk, sk) ∈ (ProbComp.eval S.keyGen).support →
    S.threshold ≤ J.card →
    (∀ i ∈ J, ∃ δ ∈ (ProbComp.eval (S.signShare (sk i) m)).support, shares i = some δ) →
    (∀ i, i ∉ J → shares i = none) →
    ∃ sig, S.combine vk m shares = .signature sig ∧ S.verify vk m sig = true

/-- Correctness specialized to a total family of honest shares restricted to `J`. -/
theorem Scheme.Correct.on_honestShares [DecidableEq Party]
    {S : Scheme Party VK SK M Share Sig} (hcorr : S.Correct)
    {vk : VK} {sk : Party → SK} {m : M} {J : Finset Party} {σ : Party → Share}
    (hkey : (vk, sk) ∈ (ProbComp.eval S.keyGen).support)
    (hcard : S.threshold ≤ J.card)
    (hhon : ∀ i ∈ J, σ i ∈ (ProbComp.eval (S.signShare (sk i) m)).support) :
    ∃ sig, S.combine vk m (honestShares J σ) = .signature sig ∧ S.verify vk m sig = true := by
  refine hcorr vk sk m J (honestShares J σ) hkey hcard ?_ ?_
  · intro i hi
    exact ⟨σ i, hhon i hi, honestShares_apply_mem hi⟩
  · intro i hi
    exact honestShares_apply_not_mem hi

end Correctness

section Unforgeability

variable {Party VK SK M Share Sig τ : Type}

/-- Two-stage static-corruption threshold signature adversary (Attack Game 22.1 in
[BonehShoup2023]): Stage 1 (`choose`) selects the static corrupt set `corrupt` and state `st`;
Stage 2 (`forge`) receives `st`, `vk`, and only the corrupt key shares `i ↦ some (sk i)` for
`i ∈ corrupt`, queries an honest-party signing-share oracle on `(i, m)`, and outputs `(m, sig)`. -/
structure StaticForger (Party VK SK M Share Sig τ : Type) where
  /-- Stage 1: statically select the corrupted party set and internal state. -/
  choose : ProbComp (Finset Party × τ)
  /-- Stage 2: forge a signature `(m, sig)` given `vk`, corrupt secret keys, and a signing-share
  oracle. -/
  forge : τ → VK → (Party → Option SK) →
    ProbOracleComp (fun _ : Party × M => Option Share) (M × Sig)

/-- Key view exposed to a static adversary: `some (sk i)` when `i ∈ corrupt`, `none` otherwise. -/
@[expose] def corruptKeys [DecidableEq Party] (corrupt : Finset Party)
    (sk : Party → SK) : Party → Option SK :=
  fun i => if i ∈ corrupt then some (sk i) else none

/-- Signing-share oracle policy for static corruption `corrupt`: queries `(i, m)` with
`i ∉ corrupt` are answered with `some <$> S.signShare (sk i) m` and logged; queries with
`i ∈ corrupt` are refused (`none`, returning `default = none` without logging). -/
@[expose] def signingSharePolicy [DecidableEq Party]
    (S : Scheme Party VK SK M Share Sig) (corrupt : Finset Party) :
    Signer (Party → SK) (Party × M) (Option Share) :=
  fun sk _log (i, m) =>
    if i ∉ corrupt then some (some <$> S.signShare (sk i) m) else none

/-- Unqueried-message freshness: no logged signing-share query targeted message `m`. -/
@[expose] def freshUnqueriedMsg (log : List ((Party × M) × Option Share)) (m : M) : Prop :=
  ∀ entry ∈ log, match entry with | ((_, qm), _) => qm ≠ m

instance [DecidableEq M] (log : List ((Party × M) × Option Share)) (m : M) :
    Decidable (freshUnqueriedMsg log m) :=
  decidable_of_iff (∀ entry ∈ log, match entry with | ((_, qm), _) => qm ≠ m) Iff.rfl

/-- Distinct honest parties queried for a signing share on message `m` in `log`. -/
@[expose] def queriedHonestParties [DecidableEq Party] [DecidableEq M]
    (corrupt : Finset Party) (m : M)
    (log : List ((Party × M) × Option Share)) : Finset Party :=
  (log.filterMap fun entry =>
    match entry with
    | ((i, qm), _) => if i ∉ corrupt ∧ qm = m then some i else none).toFinset

/-- Threshold-quota freshness (Attack Game 22.1 in [BonehShoup2023]): the number of corrupted
parties plus distinct honest parties queried on `m` is strictly below `S.threshold`. -/
@[expose] def freshThresholdMsg [DecidableEq Party] [DecidableEq M]
    (S : Scheme Party VK SK M Share Sig) (corrupt : Finset Party)
    (log : List ((Party × M) × Option Share)) (m : M) : Prop :=
  corrupt.card + (queriedHonestParties corrupt m log).card < S.threshold

instance [DecidableEq Party] [DecidableEq M] (S : Scheme Party VK SK M Share Sig)
    (corrupt : Finset Party) (log : List ((Party × M) × Option Share)) (m : M) :
    Decidable (freshThresholdMsg S corrupt log m) :=
  decidable_of_iff (corrupt.card + (queriedHonestParties corrupt m log).card < S.threshold) Iff.rfl

@[simp] theorem queriedHonestParties_of_freshUnqueriedMsg [DecidableEq Party] [DecidableEq M]
    {corrupt : Finset Party} {m : M} {log : List ((Party × M) × Option Share)}
    (hfresh : freshUnqueriedMsg log m) :
    queriedHonestParties corrupt m log = ∅ := by
  ext i
  simp only [queriedHonestParties, List.mem_toFinset, List.mem_filterMap, Finset.notMem_empty,
    iff_false, not_exists, not_and]
  intro entry hmem hEq
  rcases entry with ⟨⟨j, qm⟩, resp⟩
  have hne := hfresh ((j, qm), resp) hmem
  dsimp only at hEq hne
  split_ifs at hEq with hc
  · exact hne hc.right

/-- Parameterized static-corruption forgery experiment accepting a caller-chosen freshness
predicate `fresh`. -/
@[expose] def unforgeableExperimentOn [DecidableEq Party]
    (S : Scheme Party VK SK M Share Sig)
    (A : StaticForger Party VK SK M Share Sig τ)
    (fresh : Finset Party → List ((Party × M) × Option Share) → M → Prop)
    [∀ c log m, Decidable (fresh c log m)] : Experiment := do
  let (corrupt, st) ← A.choose
  let (vk, sk) ← S.keyGen
  let ((m, sig), log) ←
    (A.forge st vk (corruptKeys corrupt sk)).runLogWith (signingSharePolicy S corrupt sk)
  return decide (corrupt.card < S.threshold) &&
    decide (fresh corrupt log m) &&
    S.verify vk m sig

/-- Static-corruption EUF-CMA experiment requiring `m` never to have been queried to any honest
signing-share oracle. -/
@[expose] def eufCmaExperiment [DecidableEq Party] [DecidableEq M]
    (S : Scheme Party VK SK M Share Sig)
    (A : StaticForger Party VK SK M Share Sig τ) : Experiment :=
  unforgeableExperimentOn S A fun _ log m => freshUnqueriedMsg log m

/-- Static-corruption threshold EUF-CMA experiment (Attack Game 22.1 in [BonehShoup2023]):
forbids forging a signature unless the adversary stayed strictly below `S.threshold` corrupted plus
queried honest shares on `m`. -/
@[expose] def thresholdEufCmaExperiment [DecidableEq Party] [DecidableEq M]
    (S : Scheme Party VK SK M Share Sig)
    (A : StaticForger Party VK SK M Share Sig τ) : Experiment :=
  unforgeableExperimentOn S A (freshThresholdMsg S)

/-- Asymptotic static-corruption unforgeability (unqueried-message variant) against an
admissibility class `Admissible`. -/
@[expose] def StaticEUFCMA
    {Party VK SK M Share Sig : ℕ → Type}
    [∀ κ, DecidableEq (Party κ)] [∀ κ, DecidableEq (M κ)]
    (S : (κ : ℕ) → Scheme (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ))
    (Admissible : ∀ {τ : ℕ → Type},
      ((κ : ℕ) → StaticForger (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ) (τ κ)) →
      Prop) : Prop :=
  ∀ {τ : ℕ → Type},
    Game.Indistinguishable
      (fun (A : (κ : ℕ) → StaticForger (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ) (τ κ))
        κ => ProbComp.eval (eufCmaExperiment (S κ) (A κ)))
      (fun _ _ => PMF.pure false)
      Admissible

/-- Asymptotic static-corruption threshold unforgeability (Definition 22.4 in [BonehShoup2023])
against an admissibility class `Admissible`. -/
@[expose] def ThresholdStaticEUFCMA
    {Party VK SK M Share Sig : ℕ → Type}
    [∀ κ, DecidableEq (Party κ)] [∀ κ, DecidableEq (M κ)]
    (S : (κ : ℕ) → Scheme (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ))
    (Admissible : ∀ {τ : ℕ → Type},
      ((κ : ℕ) → StaticForger (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ) (τ κ)) →
      Prop) : Prop :=
  ∀ {τ : ℕ → Type},
    Game.Indistinguishable
      (fun (A : (κ : ℕ) → StaticForger (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ) (τ κ))
        κ => ProbComp.eval (thresholdEufCmaExperiment (S κ) (A κ)))
      (fun _ _ => PMF.pure false)
      Admissible

private theorem eval_true_unforgeableExperimentOn_mono [DecidableEq Party]
    (S : Scheme Party VK SK M Share Sig)
    (A : StaticForger Party VK SK M Share Sig τ)
    (fresh₁ fresh₂ : Finset Party → List ((Party × M) × Option Share) → M → Prop)
    [∀ c log m, Decidable (fresh₁ c log m)]
    [∀ c log m, Decidable (fresh₂ c log m)]
    (himp : ∀ c log m, c.card < S.threshold → fresh₁ c log m → fresh₂ c log m) :
    ProbComp.eval (unforgeableExperimentOn S A fresh₁) true ≤
      ProbComp.eval (unforgeableExperimentOn S A fresh₂) true := by
  simp only [unforgeableExperimentOn, ProbComp.eval_bind]
  refine PMF.bind_apply_mono_on_support _ true fun cst _ => ?_
  rcases cst with ⟨corrupt, st⟩
  refine PMF.bind_apply_mono_on_support _ true fun vksk _ => ?_
  rcases vksk with ⟨vk, sk⟩
  refine PMF.bind_apply_mono_on_support _ true fun outLog _ => ?_
  rcases outLog with ⟨⟨m, sig⟩, log⟩
  simp only [ProbComp.eval_pure, PMF.pure_apply]
  by_cases hc : corrupt.card < S.threshold
  · by_cases hf₁ : fresh₁ corrupt log m
    · have hf₂ := himp corrupt log m hc hf₁
      cases S.verify vk m sig <;> simp [hc, hf₁, hf₂]
    · simp [hc, hf₁]
  · simp [hc]

/-- Success probability in the unqueried-message experiment is at most the success probability in
the threshold-quota experiment. -/
theorem succProbability_eufCmaExperiment_le_threshold [DecidableEq Party] [DecidableEq M]
    (S : Scheme Party VK SK M Share Sig)
    (A : StaticForger Party VK SK M Share Sig τ) :
    (eufCmaExperiment S A).succProbability ≤ (thresholdEufCmaExperiment S A).succProbability := by
  refine Game.succProbability_mono ?_
  exact eval_true_unforgeableExperimentOn_mono S A
    (fun _ log m => freshUnqueriedMsg log m) (freshThresholdMsg S)
    fun c log m hc hfresh => by
      simp only [freshThresholdMsg, queriedHonestParties_of_freshUnqueriedMsg hfresh,
        Finset.card_empty, add_zero]
      exact hc

/-- Any scheme family satisfying the threshold-quota `Game.Indistinguishable` bound (in
particular `ThresholdStaticEUFCMA S Admissible`) satisfies `StaticEUFCMA S Admissible`. -/
theorem StaticEUFCMA.of_thresholdGame
    {Party VK SK M Share Sig : ℕ → Type}
    [∀ κ, DecidableEq (Party κ)] [∀ κ, DecidableEq (M κ)]
    {S : (κ : ℕ) → Scheme (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ)}
    {Admissible : ∀ {τ : ℕ → Type},
      ((κ : ℕ) → StaticForger (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ) (τ κ)) →
      Prop}
    (hsec : ∀ {τ : ℕ → Type},
      Game.Indistinguishable
        (fun (A : (κ : ℕ) →
            StaticForger (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ) (τ κ))
          κ => ProbComp.eval (thresholdEufCmaExperiment (S κ) (A κ)))
        (fun _ _ => PMF.pure false)
        Admissible) :
    StaticEUFCMA S Admissible := by
  intro τ A hA
  have hnegl := hsec A hA
  simp only [Game.advantage_pure_false] at hnegl ⊢
  intro d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hnegl d)
    (Filter.Eventually.of_forall fun _ => zero_le)
    (Filter.Eventually.of_forall fun κ =>
      mul_le_mul' le_rfl (succProbability_eufCmaExperiment_le_threshold (S κ) (A κ)))

private theorem runLogWith_signingSharePolicy_mem_honest [DecidableEq Party] {α : Type}
    (S : Scheme Party VK SK M Share Sig) (corrupt : Finset Party) (sk : Party → SK)
    (prog : ProbOracleComp (fun _ : Party × M => Option Share) α) :
    ∀ z ∈ (ProbComp.eval (prog.runLogWith (signingSharePolicy S corrupt sk))).support,
      match z with
      | (_, log) => ∀ entry ∈ log, match entry with | ((i, _), _) => i ∉ corrupt := by
  intro ⟨out, log⟩ hz entry hmem
  have hmem' : entry ∈ log := hmem
  refine ProbOracleComp.forall_mem_runLogWith
    (P := fun entry => match entry with | ((i, _), _) => i ∉ corrupt)
    (fun _ q program hprog _ _ => ?_) prog hz entry hmem'
  rcases q with ⟨i, qm⟩
  simp only [signingSharePolicy] at hprog
  split_ifs at hprog with hi
  exact hi

/-- Under maximal static corruption (`corrupt.card + 1 = S.threshold`), threshold-quota freshness
coincides with unqueried-message freshness on every log produced by `signingSharePolicy`. -/
theorem freshThresholdMsg_iff_freshUnqueriedMsg_of_maxCorrupt [DecidableEq Party] [DecidableEq M]
    {S : Scheme Party VK SK M Share Sig} {corrupt : Finset Party}
    (hmax : corrupt.card < S.threshold → corrupt.card + 1 = S.threshold)
    (hc : corrupt.card < S.threshold)
    {log : List ((Party × M) × Option Share)}
    (hhon : ∀ entry ∈ log, match entry with | ((i, _), _) => i ∉ corrupt) (m : M) :
    freshThresholdMsg S corrupt log m ↔ freshUnqueriedMsg log m := by
  constructor
  · intro hthresh
    have hEq := hmax hc
    have hcard : (queriedHonestParties corrupt m log).card = 0 := by
      simp only [freshThresholdMsg] at hthresh
      omega
    have hempty : queriedHonestParties corrupt m log = ∅ := Finset.card_eq_zero.mp hcard
    intro entry hmem
    rcases entry with ⟨⟨i, qm⟩, resp⟩
    have hi : i ∉ corrupt := hhon ((i, qm), resp) hmem
    intro hqm
    have him : i ∈ queriedHonestParties corrupt m log := by
      simp only [queriedHonestParties, List.mem_toFinset, List.mem_filterMap]
      exact ⟨((i, qm), resp), hmem, by simp [hi, hqm]⟩
    rw [hempty] at him
    exact Finset.notMem_empty i him
  · intro hfresh
    simp only [freshThresholdMsg, queriedHonestParties_of_freshUnqueriedMsg hfresh,
      Finset.card_empty, add_zero]
    exact hc

/-- When a static forger always corrupts `S.threshold - 1` parties (whenever it chooses `< t`
corruptions), `eufCmaExperiment` and `thresholdEufCmaExperiment` induce identical output
distributions. -/
theorem eval_eufCmaExperiment_eq_threshold_of_maxCorrupt [DecidableEq Party] [DecidableEq M]
    (S : Scheme Party VK SK M Share Sig)
    (A : StaticForger Party VK SK M Share Sig τ)
    (hmax : ∀ corrupt st, (corrupt, st) ∈ (ProbComp.eval A.choose).support →
      corrupt.card < S.threshold → corrupt.card + 1 = S.threshold) :
    ProbComp.eval (eufCmaExperiment S A) =
      ProbComp.eval (thresholdEufCmaExperiment S A) := by
  simp only [eufCmaExperiment, thresholdEufCmaExperiment]
  simp only [unforgeableExperimentOn, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun cst hcst => ?_
  rcases cst with ⟨corrupt, st⟩
  refine PMF.bind_congr_on_support _ _ _ fun vksk _ => ?_
  rcases vksk with ⟨vk, sk⟩
  refine PMF.bind_congr_on_support _ _ _ fun outLog houtLog => ?_
  rcases outLog with ⟨⟨m, sig⟩, log⟩
  by_cases hc : corrupt.card < S.threshold
  · have hhon := runLogWith_signingSharePolicy_mem_honest S corrupt sk
      (A.forge st vk (corruptKeys corrupt sk)) ((m, sig), log) houtLog
    have hiff := freshThresholdMsg_iff_freshUnqueriedMsg_of_maxCorrupt
      (fun h => hmax corrupt st hcst h) hc hhon m
    have hdec : decide (freshUnqueriedMsg log m) = decide (freshThresholdMsg S corrupt log m) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hiff.symm)
    simp [hc, hdec]
  · simp [hc]

/-- If an admissible static forger achieves a constant nonzero success probability across all
security parameters, the scheme family fails `StaticEUFCMA`. -/
theorem not_staticEUFCMA_of_succProbability_eq_const
    {Party VK SK M Share Sig : ℕ → Type}
    [∀ κ, DecidableEq (Party κ)] [∀ κ, DecidableEq (M κ)]
    {S : (κ : ℕ) → Scheme (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ)}
    {Admissible : ∀ {τ : ℕ → Type},
      ((κ : ℕ) → StaticForger (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ) (τ κ)) →
      Prop}
    {τ : ℕ → Type}
    (A : (κ : ℕ) → StaticForger (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ) (τ κ))
    (hA : Admissible A) {c : ℝ≥0} (hc : c ≠ 0)
    (hwin : ∀ κ, (eufCmaExperiment (S κ) (A κ)).succProbability = c) :
    ¬ StaticEUFCMA S Admissible := by
  intro hsec
  have hnegl := hsec A hA
  simp only [Game.advantage_pure_false] at hnegl
  have heq :
      (fun κ => Game.succProbability (ProbComp.eval (eufCmaExperiment (S κ) (A κ)))) =
        fun _ => c := funext fun κ => hwin κ
  rw [heq] at hnegl
  exact not_negligible_const hc hnegl

/-- A scheme family with `1 ≤ threshold` whose verifier unconditionally accepts some fixed
`(m, sig)` for all supported keys fails `StaticEUFCMA` against unbounded static adversaries. -/
theorem not_staticEUFCMA_of_alwaysVerify
    {Party VK SK M Share Sig : ℕ → Type}
    [∀ κ, DecidableEq (Party κ)] [∀ κ, DecidableEq (M κ)]
    {S : (κ : ℕ) → Scheme (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ)}
    (ht : ∀ κ, 1 ≤ (S κ).threshold)
    (hwit : ∀ κ, ∃ m : M κ, ∃ sig : Sig κ, ∀ vk sk,
      (vk, sk) ∈ (ProbComp.eval (S κ).keyGen).support → (S κ).verify vk m sig = true) :
    ¬ StaticEUFCMA S (fun {_} _ => True) := by
  choose m sig hsig using hwit
  let A : (κ : ℕ) → StaticForger (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ) Unit :=
    fun κ => ⟨pure (∅, ()), fun _ _ _ => pure (m κ, sig κ)⟩
  refine not_staticEUFCMA_of_succProbability_eq_const A trivial one_ne_zero fun κ => ?_
  have heval : ProbComp.eval (eufCmaExperiment (S κ) (A κ)) = PMF.pure true := by
    change ProbComp.eval (do
      let (corrupt, _) ← pure (∅, ())
      let (vk, sk) ← (S κ).keyGen
      let ((m', sig'), log) ←
        (pure (m κ, sig κ) :
          ProbOracleComp (fun _ : Party κ × M κ => Option (Share κ)) _).runLogWith
          (signingSharePolicy (S κ) corrupt sk)
      return decide (corrupt.card < (S κ).threshold) &&
        decide (freshUnqueriedMsg log m') &&
        (S κ).verify vk m' sig') = PMF.pure true
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      ProbOracleComp.runLogWith, ProbOracleComp.runState_pure, StateT.run_pure]
    refine (PMF.bind_congr_on_support (ProbComp.eval (S κ).keyGen) _ (fun _ => PMF.pure true)
      fun vksk hvksk => ?_).trans (by simp)
    rcases vksk with ⟨vk, sk⟩
    have hcard : 0 < (S κ).threshold := Nat.lt_of_lt_of_le Nat.zero_lt_one (ht κ)
    have hfresh : freshUnqueriedMsg ([] : List ((Party κ × M κ) × Option (Share κ))) (m κ) :=
      fun _ h => by cases h
    simp [hcard, hfresh, hsig κ vk sk hvksk]
  simp only [Experiment.succProbability, heval, Game.succProbability, PMF.pure_apply]
  simp

end Unforgeability

section Blaming

variable {Party VK SK M Share Sig : Type}

/-- Accurate blaming ([BonehShoup2023], Definition 22.5): when fewer than `S.threshold` parties
are corrupt (`corrupt.card < S.threshold`), at least `S.threshold` parties submitted shares, and
every submitted party outside `corrupt` supplied a valid honest share for `(sk, m)`, if
`S.combine vk m shares` blames a set `culprits`, then `culprits` is nonempty and consists solely
of submitted corrupt parties (`culprits ⊆ submittedParties shares ∩ corrupt`). -/
@[expose] def Scheme.AccurateBlaming [Fintype Party] [DecidableEq Party]
    (S : Scheme Party VK SK M Share Sig) : Prop :=
  ∀ (vk : VK) (sk : Party → SK) (corrupt : Finset Party) (m : M)
    (shares : Party → Option Share) (culprits : Finset Party),
    (vk, sk) ∈ (ProbComp.eval S.keyGen).support →
    corrupt.card < S.threshold →
    S.threshold ≤ (submittedParties shares).card →
    (∀ i ∈ submittedParties shares \ corrupt,
      ∃ δ ∈ (ProbComp.eval (S.signShare (sk i) m)).support, shares i = some δ) →
    S.combine vk m shares = .blame culprits →
    culprits.Nonempty ∧ culprits ⊆ submittedParties shares ∩ corrupt

/-- A combiner that outputs `.blame ∅` on an admissible share vector fails `AccurateBlaming`. -/
theorem not_accurateBlaming_of_emptyBlame [Fintype Party] [DecidableEq Party]
    {S : Scheme Party VK SK M Share Sig}
    {vk : VK} {sk : Party → SK} {corrupt : Finset Party} {m : M}
    {shares : Party → Option Share}
    (hkey : (vk, sk) ∈ (ProbComp.eval S.keyGen).support)
    (hc : corrupt.card < S.threshold)
    (hcard : S.threshold ≤ (submittedParties shares).card)
    (hhon : ∀ i ∈ submittedParties shares \ corrupt,
      ∃ δ ∈ (ProbComp.eval (S.signShare (sk i) m)).support, shares i = some δ)
    (hblame : S.combine vk m shares = .blame ∅) :
    ¬ S.AccurateBlaming := by
  intro hacc
  obtain ⟨hne, _⟩ := hacc vk sk corrupt m shares ∅ hkey hc hcard hhon hblame
  simp at hne

/-- A combiner that blames a party outside `submittedParties shares ∩ corrupt` on an admissible
share vector fails `AccurateBlaming`. -/
theorem not_accurateBlaming_of_blame_not_corrupt [Fintype Party] [DecidableEq Party]
    {S : Scheme Party VK SK M Share Sig}
    {vk : VK} {sk : Party → SK} {corrupt : Finset Party} {m : M}
    {shares : Party → Option Share} {culprits : Finset Party} {j : Party}
    (hkey : (vk, sk) ∈ (ProbComp.eval S.keyGen).support)
    (hc : corrupt.card < S.threshold)
    (hcard : S.threshold ≤ (submittedParties shares).card)
    (hhon : ∀ i ∈ submittedParties shares \ corrupt,
      ∃ δ ∈ (ProbComp.eval (S.signShare (sk i) m)).support, shares i = some δ)
    (hblame : S.combine vk m shares = .blame culprits)
    (hjmem : j ∈ culprits)
    (hjbad : j ∉ submittedParties shares ∩ corrupt) :
    ¬ S.AccurateBlaming := by
  intro hacc
  obtain ⟨_, hsub⟩ := hacc vk sk corrupt m shares culprits hkey hc hcard hhon hblame
  exact hjbad (hsub hjmem)

end Blaming

section Consistency

variable {Party VK SK M Share Sig : Type}

/-- Adversary against threshold signature consistency (Attack Game 22.2 in [BonehShoup2023]):
given `(vk, sk)`, it chooses a message `m` and a partial share vector `shares`. -/
abbrev ConsistencyAdversary (Party VK SK M Share : Type) : Type :=
  VK → (Party → SK) → ProbComp (M × (Party → Option Share))

/-- Threshold signature consistency experiment (Attack Game 22.2 in [BonehShoup2023]):
samples `(vk, sk) ← S.keyGen` and `(m, shares) ← A vk sk`, winning iff at least `S.threshold`
parties submitted shares and `S.combine vk m shares` outputs a signature rejected by `S.verify`. -/
@[expose] def Scheme.consistencyExperiment [Fintype Party]
    (S : Scheme Party VK SK M Share Sig)
    (A : ConsistencyAdversary Party VK SK M Share) : Experiment := do
  let (vk, sk) ← S.keyGen
  let (m, shares) ← A vk sk
  let won : Bool :=
    match S.combine vk m shares with
    | .signature sig => decide (S.threshold ≤ (submittedParties shares).card) && !S.verify vk m sig
    | .blame _ => false
  return won

/-- Computational/asymptotic threshold signature consistency (Definition 22.6 in [BonehShoup2023])
against an admissibility class `Admissible`. -/
@[expose] def Scheme.Consistent
    {Party VK SK M Share Sig : ℕ → Type} [∀ κ, Fintype (Party κ)]
    (S : (κ : ℕ) → Scheme (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ))
    (Admissible : ((κ : ℕ) → ConsistencyAdversary (Party κ) (VK κ) (SK κ) (M κ) (Share κ)) →
      Prop) : Prop :=
  Game.Indistinguishable
    (fun A κ => ProbComp.eval ((S κ).consistencyExperiment (A κ)))
    (fun _ _ => PMF.pure false)
    Admissible

/-- Unconditional/exact consistency for a single scheme: on every supported key pair `(vk, sk)`,
message `m`, and partial share vector with at least `S.threshold` submitted shares, any signature
returned by `S.combine` verifies under `S.verify`. -/
@[expose] def Scheme.ExactConsistent [Fintype Party]
    (S : Scheme Party VK SK M Share Sig) : Prop :=
  ∀ (vk : VK) (sk : Party → SK) (m : M) (shares : Party → Option Share) (sig : Sig),
    (vk, sk) ∈ (ProbComp.eval S.keyGen).support →
    S.threshold ≤ (submittedParties shares).card →
    S.combine vk m shares = .signature sig →
    S.verify vk m sig = true

/-- An exact-consistent scheme forces every consistency adversary to lose with probability `1`. -/
theorem eval_consistencyExperiment_eq_pure_false_of_exactConsistent [Fintype Party]
    {S : Scheme Party VK SK M Share Sig} (hcon : S.ExactConsistent)
    (A : ConsistencyAdversary Party VK SK M Share) :
    ProbComp.eval (S.consistencyExperiment A) = PMF.pure false := by
  simp only [Scheme.consistencyExperiment, ProbComp.eval_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun vksk hkey => ?_).trans
    (by simp)
  rcases vksk with ⟨vk, sk⟩
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun msh _ => ?_).trans
    (by simp)
  rcases msh with ⟨m, shares⟩
  simp only [ProbComp.eval_pure]
  cases hcomb : S.combine vk m shares with
  | blame _ => simp
  | signature sig =>
    by_cases hcard : S.threshold ≤ (submittedParties shares).card
    · have hver := hcon vk sk m shares sig hkey hcard hcomb
      simp [hcard, hver]
    · simp [hcard]

/-- Pointwise exact consistency implies asymptotic consistency against every adversary class. -/
theorem Scheme.ExactConsistent.consistent
    {Party VK SK M Share Sig : ℕ → Type} [∀ κ, Fintype (Party κ)]
    {S : (κ : ℕ) → Scheme (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ)}
    {Admissible : ((κ : ℕ) → ConsistencyAdversary (Party κ) (VK κ) (SK κ) (M κ) (Share κ)) →
      Prop}
    (hcon : ∀ κ, (S κ).ExactConsistent) :
    Scheme.Consistent S Admissible := by
  intro A _
  simp only [Game.advantage_pure_false]
  have hzero :
      (fun κ => Game.succProbability (ProbComp.eval ((S κ).consistencyExperiment (A κ)))) =
        fun _ => 0 := by
    funext κ
    rw [eval_consistencyExperiment_eq_pure_false_of_exactConsistent (hcon κ) (A κ)]
    simp [Game.succProbability]
  rw [hzero]
  exact negligible_zero

/-- A consistency adversary is honest-share restricted if whenever it outputs `(m, shares)` with
at least `S.threshold` submitted shares on a supported key pair `(vk, sk)`, every submitted party's
share lies in the support of `S.signShare (sk i) m`. -/
@[expose] def HonestConsistencyAdversary [Fintype Party]
    (S : Scheme Party VK SK M Share Sig)
    (A : ConsistencyAdversary Party VK SK M Share) : Prop :=
  ∀ (vk : VK) (sk : Party → SK) (m : M) (shares : Party → Option Share),
    (vk, sk) ∈ (ProbComp.eval S.keyGen).support →
    (m, shares) ∈ (ProbComp.eval (A vk sk)).support →
    S.threshold ≤ (submittedParties shares).card →
    ∀ i ∈ submittedParties shares,
      ∃ δ ∈ (ProbComp.eval (S.signShare (sk i) m)).support, shares i = some δ

/-- **Honest consistency**: if `S` is correct, then every honest-share consistency adversary wins
the consistency experiment with probability `0`. -/
theorem eval_consistencyExperiment_of_honest [Fintype Party]
    {S : Scheme Party VK SK M Share Sig} (hcorr : S.Correct)
    {A : ConsistencyAdversary Party VK SK M Share} (hhon : HonestConsistencyAdversary S A) :
    ProbComp.eval (S.consistencyExperiment A) = PMF.pure false := by
  simp only [Scheme.consistencyExperiment, ProbComp.eval_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun vksk hkey => ?_).trans
    (by simp)
  rcases vksk with ⟨vk, sk⟩
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun msh hmsh => ?_).trans
    (by simp)
  rcases msh with ⟨m, shares⟩
  simp only [ProbComp.eval_pure]
  by_cases hcard : S.threshold ≤ (submittedParties shares).card
  · obtain ⟨sig, hcomb, hver⟩ := hcorr vk sk m (submittedParties shares) shares hkey hcard
      (hhon vk sk m shares hkey hmsh hcard)
      (fun i hi => by
        by_contra hne
        exact hi ((mem_submittedParties_iff_ne_none shares i).mpr hne))
    simp [hcomb, hcard, hver]
  · cases hcomb : S.combine vk m shares <;> simp [hcard]

/-- Pointwise correctness yields asymptotic consistency against every honest-share adversary class.
-/
theorem Scheme.consistent_of_honest
    {Party VK SK M Share Sig : ℕ → Type}
    [∀ κ, Fintype (Party κ)]
    {S : (κ : ℕ) → Scheme (Party κ) (VK κ) (SK κ) (M κ) (Share κ) (Sig κ)}
    {Admissible : ((κ : ℕ) → ConsistencyAdversary (Party κ) (VK κ) (SK κ) (M κ) (Share κ)) →
      Prop}
    (hcorr : ∀ κ, (S κ).Correct)
    (hhon : ∀ A, Admissible A → ∀ κ, HonestConsistencyAdversary (S κ) (A κ)) :
    Scheme.Consistent S Admissible := by
  intro A hA
  simp only [Game.advantage_pure_false]
  have hzero :
      (fun κ => Game.succProbability (ProbComp.eval ((S κ).consistencyExperiment (A κ)))) =
        fun _ => 0 := by
    funext κ
    rw [eval_consistencyExperiment_of_honest (hcorr κ) (hhon A hA κ)]
    simp [Game.succProbability]
  rw [hzero]
  exact negligible_zero

/-- Witnessing an unverified combined signature from at least `S.threshold` shares produces a
constant consistency adversary with strictly positive success probability. -/
theorem exists_consistencyAdversary_succProbability_pos_of_unverified_combine [Fintype Party]
    {S : Scheme Party VK SK M Share Sig}
    {vk₀ : VK} {sk₀ : Party → SK} {m₀ : M} {shares₀ : Party → Option Share} {sig₀ : Sig}
    (hkey : (vk₀, sk₀) ∈ (ProbComp.eval S.keyGen).support)
    (hcard : S.threshold ≤ (submittedParties shares₀).card)
    (hcomb : S.combine vk₀ m₀ shares₀ = .signature sig₀)
    (hver : S.verify vk₀ m₀ sig₀ = false) :
    ∃ A : ConsistencyAdversary Party VK SK M Share,
      0 < (S.consistencyExperiment A).succProbability := by
  refine ⟨fun _ _ => pure (m₀, shares₀), ?_⟩
  simp only [Experiment.succProbability, Game.succProbability, Scheme.consistencyExperiment,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  have hp0 : (ProbComp.eval S.keyGen) (vk₀, sk₀) ≠ 0 :=
    (PMF.mem_support_iff (ProbComp.eval S.keyGen) (vk₀, sk₀)).mp hkey
  have hle : (ProbComp.eval S.keyGen) (vk₀, sk₀) ≤
      (ProbComp.eval S.keyGen).bind
        (fun vksk => PMF.pure (match S.combine vksk.fst m₀ shares₀ with
          | .signature sig =>
              decide (S.threshold ≤ (submittedParties shares₀).card) && !S.verify vksk.fst m₀ sig
          | .blame _ => false)) true := by
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (vk₀, sk₀))
    simp [hcomb, hcard, hver]
  have hlt : 0 < (ProbComp.eval S.keyGen).bind
      (fun vksk => PMF.pure (match S.combine vksk.fst m₀ shares₀ with
        | .signature sig =>
            decide (S.threshold ≤ (submittedParties shares₀).card) && !S.verify vksk.fst m₀ sig
        | .blame _ => false)) true :=
    lt_of_lt_of_le (pos_iff_ne_zero.mpr hp0) hle
  exact ENNReal.toNNReal_pos hlt.ne' (PMF.apply_ne_top _ true)

/-- A scheme admitting an unverified combined signature on `≥ S.threshold` shares violates
unconditional `Consistent` (when repeated across `κ`). -/
theorem not_consistent_of_unverified_combine [Fintype Party]
    {S : Scheme Party VK SK M Share Sig}
    {vk₀ : VK} {sk₀ : Party → SK} {m₀ : M} {shares₀ : Party → Option Share} {sig₀ : Sig}
    (hkey : (vk₀, sk₀) ∈ (ProbComp.eval S.keyGen).support)
    (hcard : S.threshold ≤ (submittedParties shares₀).card)
    (hcomb : S.combine vk₀ m₀ shares₀ = .signature sig₀)
    (hver : S.verify vk₀ m₀ sig₀ = false) :
    ¬ Scheme.Consistent (fun _ => S) (fun _ => True) := by
  obtain ⟨A, hpos⟩ :=
    exists_consistencyAdversary_succProbability_pos_of_unverified_combine hkey hcard hcomb hver
  intro hcon
  have hnegl := hcon (fun _ => A) trivial
  simp only [Game.advantage_pure_false] at hnegl
  exact not_negligible_const hpos.ne' hnegl

end Consistency

section Robustness

variable {Party VK SK M Share Sig : Type}

/-- Consistency restricted to admissible mixed share vectors (`corrupt.card < S.threshold` and
valid honest shares on `submittedParties shares \ corrupt`). -/
@[expose] def Scheme.HonestMixedConsistent [Fintype Party] [DecidableEq Party]
    (S : Scheme Party VK SK M Share Sig) : Prop :=
  ∀ (vk : VK) (sk : Party → SK) (corrupt : Finset Party) (m : M)
    (shares : Party → Option Share) (sig : Sig),
    (vk, sk) ∈ (ProbComp.eval S.keyGen).support →
    corrupt.card < S.threshold →
    S.threshold ≤ (submittedParties shares).card →
    (∀ i ∈ submittedParties shares \ corrupt,
      ∃ δ ∈ (ProbComp.eval (S.signShare (sk i) m)).support, shares i = some δ) →
    S.combine vk m shares = .signature sig →
    S.verify vk m sig = true

/-- Exact consistency implies `HonestMixedConsistent`. -/
theorem Scheme.ExactConsistent.honestMixedConsistent [Fintype Party] [DecidableEq Party]
    {S : Scheme Party VK SK M Share Sig} (hcon : S.ExactConsistent) :
    S.HonestMixedConsistent :=
  fun vk sk _ m shares sig hkey _ hcard _ hcomb => hcon vk sk m shares sig hkey hcard hcomb

/-- Single-step validity of `S.combine`: on every admissible partial share vector (`< t` corrupt,
`≥ t` submitted, honest shares outside `corrupt`), `S.combine` either returns a verified signature
or blames a nonempty subset of submitted corrupt parties. -/
@[expose] def Scheme.ValidCombineStep [Fintype Party] [DecidableEq Party]
    (S : Scheme Party VK SK M Share Sig) : Prop :=
  ∀ (vk : VK) (sk : Party → SK) (corrupt : Finset Party) (m : M)
    (shares : Party → Option Share),
    (vk, sk) ∈ (ProbComp.eval S.keyGen).support →
    corrupt.card < S.threshold →
    S.threshold ≤ (submittedParties shares).card →
    (∀ i ∈ submittedParties shares \ corrupt,
      ∃ δ ∈ (ProbComp.eval (S.signShare (sk i) m)).support, shares i = some δ) →
    match S.combine vk m shares with
    | .signature sig => S.verify vk m sig = true
    | .blame culprits =>
        culprits.Nonempty ∧ culprits ⊆ submittedParties shares ∩ corrupt

/-- Single-step combiner validity holds if and only if the scheme has both honest-mixed
consistency and accurate blaming. -/
theorem Scheme.validCombineStep_iff_consistent_and_blaming
    [Fintype Party] [DecidableEq Party] (S : Scheme Party VK SK M Share Sig) :
    S.ValidCombineStep ↔ S.HonestMixedConsistent ∧ S.AccurateBlaming := by
  constructor
  · intro hstep
    refine ⟨?_, ?_⟩
    · intro vk sk corrupt m shares sig hkey hc hcard hhon hcomb
      have hres := hstep vk sk corrupt m shares hkey hc hcard hhon
      simpa [hcomb] using hres
    · intro vk sk corrupt m shares culprits hkey hc hcard hhon hblame
      have hres := hstep vk sk corrupt m shares hkey hc hcard hhon
      simpa [hblame] using hres
  · rintro ⟨hcon, hacc⟩ vk sk corrupt m shares hkey hc hcard hhon
    cases hcomb : S.combine vk m shares with
    | signature sig => exact hcon vk sk corrupt m shares sig hkey hc hcard hhon hcomb
    | blame culprits => exact hacc vk sk corrupt m shares culprits hkey hc hcard hhon hcomb

/-- Exact consistency and accurate blaming yield single-step combiner validity. -/
theorem Scheme.ValidCombineStep.of_exactConsistent_of_accurateBlaming
    [Fintype Party] [DecidableEq Party] {S : Scheme Party VK SK M Share Sig}
    (hcon : S.ExactConsistent) (hacc : S.AccurateBlaming) : S.ValidCombineStep :=
  (S.validCombineStep_iff_consistent_and_blaming).mpr
    ⟨hcon.honestMixedConsistent, hacc⟩

/-- Single-step combiner validity implies threshold correctness (`Def. 22.3`) whenever
`1 ≤ S.threshold`. -/
theorem Scheme.ValidCombineStep.correct [Fintype Party] [DecidableEq Party]
    {S : Scheme Party VK SK M Share Sig}
    (ht : 1 ≤ S.threshold) (hstep : S.ValidCombineStep) : S.Correct := by
  intro vk sk m J shares hkey hcard hhon hzero
  have hsub : submittedParties shares = J := by
    ext i
    rw [mem_submittedParties_iff_ne_none]
    exact ⟨fun hne => by by_contra hi; exact hne (hzero i hi),
      fun hi => by obtain ⟨δ, _, hEq⟩ := hhon i hi; simp [hEq]⟩
  have hstep' := hstep vk sk ∅ m shares hkey
    (by simp only [Finset.card_empty]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
    (by simpa [hsub] using hcard)
    (by
      intro i hi
      rw [Finset.sdiff_empty, hsub] at hi
      exact hhon i hi)
  cases hcomb : S.combine vk m shares with
  | signature sig =>
    simp only [hcomb] at hstep'
    exact ⟨sig, rfl, hstep'⟩
  | blame culprits =>
    simp only [hcomb, Finset.inter_empty, Finset.subset_empty] at hstep'
    obtain ⟨⟨x, hx⟩, hemp⟩ := hstep'
    rw [hemp] at hx
    exact False.elim (Finset.notMem_empty x hx)

/-- Accurate blaming plus exact consistency imply threshold correctness (`1 ≤ S.threshold`). -/
theorem Scheme.correct_of_accurateBlaming_of_exactConsistent [Fintype Party] [DecidableEq Party]
    {S : Scheme Party VK SK M Share Sig}
    (ht : 1 ≤ S.threshold) (hacc : S.AccurateBlaming) (hcon : S.ExactConsistent) :
    S.Correct :=
  (Scheme.ValidCombineStep.of_exactConsistent_of_accurateBlaming hcon hacc).correct ht

/-- Iterative culprit-elimination loop for robust share combination ([BonehShoup2023],
Definition 22.7): starting from pool `J`, repeatedly invokes `S.combine` on `restrictShares J
shares` and drops blamed nonempty subsets of `J` for at most `fuel` steps. -/
@[expose] def Scheme.robustCombineLoop [DecidableEq Party]
    (S : Scheme Party VK SK M Share Sig) :
    ℕ → Finset Party → VK → M → (Party → Option Share) → CombineResult Party Sig
  | 0, J, vk, m, shares => S.combine vk m (restrictShares J shares)
  | fuel + 1, J, vk, m, shares =>
      match S.combine vk m (restrictShares J shares) with
      | .signature sig => .signature sig
      | .blame culprits =>
          if culprits.Nonempty ∧ culprits ⊆ J then
            S.robustCombineLoop fuel (J \ culprits) vk m shares
          else
            .blame culprits

/-- Robust combiner starting from the full party set `Finset.univ` with fuel
`Fintype.card Party`. -/
@[expose] def Scheme.robustCombine [Fintype Party] [DecidableEq Party]
    (S : Scheme Party VK SK M Share Sig) (vk : VK) (m : M)
    (shares : Party → Option Share) : CombineResult Party Sig :=
  S.robustCombineLoop (Fintype.card Party) Finset.univ vk m shares

/-- Threshold signature robustness ([BonehShoup2023], Definition 22.7): whenever fewer than
`S.threshold` parties are corrupt, at least `S.threshold` parties remain honest, and every honest
party submits a valid share for `(sk, m)`, `S.robustCombine vk m shares` succeeds with a verified
signature. -/
@[expose] def Scheme.Robust [Fintype Party] [DecidableEq Party]
    (S : Scheme Party VK SK M Share Sig) : Prop :=
  ∀ (vk : VK) (sk : Party → SK) (corrupt : Finset Party) (m : M)
    (shares : Party → Option Share),
    (vk, sk) ∈ (ProbComp.eval S.keyGen).support →
    corrupt.card < S.threshold →
    S.threshold ≤ (Finset.univ \ corrupt).card →
    (∀ i ∈ Finset.univ \ corrupt,
      ∃ δ ∈ (ProbComp.eval (S.signShare (sk i) m)).support, shares i = some δ) →
    ∃ sig, S.robustCombine vk m shares = .signature sig ∧ S.verify vk m sig = true

private theorem Scheme.ValidCombineStep.robustCombineLoop_spec [Fintype Party] [DecidableEq Party]
    {S : Scheme Party VK SK M Share Sig} (hstep : S.ValidCombineStep)
    {vk : VK} {sk : Party → SK} {corrupt : Finset Party} {m : M}
    {shares : Party → Option Share}
    (hkey : (vk, sk) ∈ (ProbComp.eval S.keyGen).support)
    (hc : corrupt.card < S.threshold)
    (hmaj : S.threshold ≤ (Finset.univ \ corrupt).card)
    (hhon : ∀ i ∈ Finset.univ \ corrupt,
      ∃ δ ∈ (ProbComp.eval (S.signShare (sk i) m)).support, shares i = some δ) :
    ∀ fuel (J : Finset Party),
      Finset.univ \ corrupt ⊆ J →
      (J ∩ corrupt).card ≤ fuel →
      ∃ sig,
        S.robustCombineLoop fuel J vk m shares = .signature sig ∧ S.verify vk m sig = true := by
  have hvalidStep : ∀ (J : Finset Party), Finset.univ \ corrupt ⊆ J →
      match S.combine vk m (restrictShares J shares) with
      | .signature sig => S.verify vk m sig = true
      | .blame culprits =>
          culprits.Nonempty ∧ culprits ⊆ submittedParties (restrictShares J shares) ∩ corrupt := by
    intro J hsub
    have hcard : S.threshold ≤ (submittedParties (restrictShares J shares)).card := by
      refine hmaj.trans (Finset.card_le_card fun i hi => ?_)
      rw [submittedParties_restrictShares, Finset.mem_inter, mem_submittedParties_iff_ne_none]
      obtain ⟨δ, _, hEq⟩ := hhon i hi
      exact ⟨by simp [hEq], hsub hi⟩
    have hhonJ : ∀ i ∈ submittedParties (restrictShares J shares) \ corrupt,
        ∃ δ ∈ (ProbComp.eval (S.signShare (sk i) m)).support,
          restrictShares J shares i = some δ := by
      intro i hi
      rw [Finset.mem_sdiff, submittedParties_restrictShares, Finset.mem_inter] at hi
      have hiu : i ∈ Finset.univ \ corrupt := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi.right⟩
      obtain ⟨δ, hδ, hEq⟩ := hhon i hiu
      exact ⟨δ, hδ, by simp [hi.left.right, hEq]⟩
    exact hstep vk sk corrupt m (restrictShares J shares) hkey hc hcard hhonJ
  intro fuel
  induction fuel with
  | zero =>
    intro J hsub hle
    have hinter : J ∩ corrupt = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    have hvalid := hvalidStep J hsub
    simp only [Scheme.robustCombineLoop]
    cases hcomb : S.combine vk m (restrictShares J shares) with
    | signature sig =>
      simp only [hcomb] at hvalid
      exact ⟨sig, rfl, hvalid⟩
    | blame culprits =>
      simp only [hcomb, submittedParties_restrictShares] at hvalid
      have hsub_empty : culprits ⊆ ∅ := by
        intro i hi
        have him := hvalid.right hi
        rw [Finset.mem_inter, Finset.mem_inter] at him
        have hmem : i ∈ J ∩ corrupt := Finset.mem_inter.mpr ⟨him.left.right, him.right⟩
        rw [hinter] at hmem
        exact hmem
      obtain ⟨x, hx⟩ := hvalid.left
      exact False.elim (Finset.notMem_empty x (hsub_empty hx))
  | succ fuel' ih =>
    intro J hsub hle
    have hvalid := hvalidStep J hsub
    simp only [Scheme.robustCombineLoop]
    cases hcomb : S.combine vk m (restrictShares J shares) with
    | signature sig =>
      simp only [hcomb] at hvalid
      exact ⟨sig, rfl, hvalid⟩
    | blame culprits =>
      simp only [hcomb, submittedParties_restrictShares] at hvalid
      have hsubJ : culprits ⊆ J := fun x hx => by
        have hmem := hvalid.right hx
        rw [Finset.mem_inter, Finset.mem_inter] at hmem
        exact hmem.left.right
      have hsubC : culprits ⊆ corrupt := fun x hx => (Finset.mem_inter.mp (hvalid.right hx)).right
      dsimp only
      split_ifs with hif
      · have hsub' : Finset.univ \ corrupt ⊆ J \ culprits := fun i hi =>
          Finset.mem_sdiff.mpr ⟨hsub hi, fun hic => (Finset.mem_sdiff.mp hi).right (hsubC hic)⟩
        have hlt : ((J \ culprits) ∩ corrupt).card < (J ∩ corrupt).card := by
          refine Finset.card_lt_card ⟨fun i hi => ?_, ?_⟩
          · rw [Finset.mem_inter, Finset.mem_sdiff] at hi
            exact Finset.mem_inter.mpr ⟨hi.left.left, hi.right⟩
          · obtain ⟨x, hx⟩ := hvalid.left
            intro hsup
            have hx' : x ∈ (J \ culprits) ∩ corrupt :=
              hsup (Finset.mem_inter.mpr ⟨hsubJ hx, hsubC hx⟩)
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx').left).right hx
        exact ih (J \ culprits) hsub' (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hle))
      · exact False.elim (hif ⟨hvalid.left, hsubJ⟩)

/-- Single-step combiner validity implies robustness (`Def. 22.7`). -/
theorem Scheme.ValidCombineStep.robust [Fintype Party] [DecidableEq Party]
    {S : Scheme Party VK SK M Share Sig} (hstep : S.ValidCombineStep) : S.Robust := by
  intro vk sk corrupt m shares hkey hc hmaj hhon
  refine hstep.robustCombineLoop_spec hkey hc hmaj hhon (Fintype.card Party) Finset.univ
    (fun _ hi => Finset.mem_univ _) ?_
  simpa using (Finset.card_le_univ corrupt)

/-- Accurate blaming and exact consistency together imply robustness ([BonehShoup2023],
Definition 22.7). -/
theorem Scheme.robust_of_accurateBlaming_of_exactConsistent [Fintype Party] [DecidableEq Party]
    {S : Scheme Party VK SK M Share Sig}
    (hacc : S.AccurateBlaming) (hcon : S.ExactConsistent) : S.Robust :=
  (Scheme.ValidCombineStep.of_exactConsistent_of_accurateBlaming hcon hacc).robust

/-- If `S.combine` blames `∅` on `Finset.univ` for an admissible honest-majority input, then
`S.robustCombine` returns `.blame ∅`, refuting `S.Robust`. -/
theorem not_robust_of_emptyBlame [Fintype Party] [DecidableEq Party]
    {S : Scheme Party VK SK M Share Sig}
    {vk : VK} {sk : Party → SK} {corrupt : Finset Party} {m : M}
    {shares : Party → Option Share}
    (hkey : (vk, sk) ∈ (ProbComp.eval S.keyGen).support)
    (hc : corrupt.card < S.threshold)
    (hmaj : S.threshold ≤ (Finset.univ \ corrupt).card)
    (hhon : ∀ i ∈ Finset.univ \ corrupt,
      ∃ δ ∈ (ProbComp.eval (S.signShare (sk i) m)).support, shares i = some δ)
    (hblame : S.combine vk m shares = .blame ∅) :
    ¬ S.Robust := by
  intro hrob
  obtain ⟨sig, hloop, _⟩ := hrob vk sk corrupt m shares hkey hc hmaj hhon
  have hpos : 0 < Fintype.card Party :=
    lt_of_lt_of_le (Nat.zero_lt_of_lt hc) (hmaj.trans (Finset.card_le_univ _))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  simp only [Scheme.robustCombine, hn, Scheme.robustCombineLoop, restrictShares_univ, hblame]
    at hloop
  simp at hloop

/-- If `S.combine` immediately returns an unverified signature on `Finset.univ` for an admissible
honest-majority input, then `S.robustCombine` outputs that unverified signature, refuting
`S.Robust`. -/
theorem not_robust_of_unverified_combine [Fintype Party] [DecidableEq Party]
    {S : Scheme Party VK SK M Share Sig}
    {vk : VK} {sk : Party → SK} {corrupt : Finset Party} {m : M}
    {shares : Party → Option Share} {sig : Sig}
    (hkey : (vk, sk) ∈ (ProbComp.eval S.keyGen).support)
    (hc : corrupt.card < S.threshold)
    (hmaj : S.threshold ≤ (Finset.univ \ corrupt).card)
    (hhon : ∀ i ∈ Finset.univ \ corrupt,
      ∃ δ ∈ (ProbComp.eval (S.signShare (sk i) m)).support, shares i = some δ)
    (hcomb : S.combine vk m shares = .signature sig)
    (hver : S.verify vk m sig = false) :
    ¬ S.Robust := by
  intro hrob
  obtain ⟨sig', hloop, hver'⟩ := hrob vk sk corrupt m shares hkey hc hmaj hhon
  have hpos : 0 < Fintype.card Party :=
    lt_of_lt_of_le (Nat.zero_lt_of_lt hc) (hmaj.trans (Finset.card_le_univ _))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  simp only [Scheme.robustCombine, hn, Scheme.robustCombineLoop, restrictShares_univ, hcomb,
    CombineResult.signature.injEq] at hloop
  subst hloop
  simp [hver] at hver'

end Robustness

end Cslib.Crypto.Protocols.Threshold.Signature
