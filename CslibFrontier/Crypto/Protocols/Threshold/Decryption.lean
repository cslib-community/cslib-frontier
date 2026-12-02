/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import Mathlib.Data.FinEnum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Public-key threshold decryption schemes, security, blaming, consistency, and robustness

This module formalizes the syntax, correctness, security, and robustness framework for public-key
threshold decryption with associated data ([BonehShoup2023], Section 22.3; see `## Scope` for the
#5684 page index):

1. **Threshold decryption schemes (`Scheme`, Definition 22.11)**: key generation outputs a public
   encryption key `pk`, a share-verification key `vk`, and per-party decryption key shares `sk`.
   Encryption takes `(pk, m, d)` with associated data `d`; partial decryption `shareDecrypt`
   produces a decryption share; deterministic `shareVerify` checks a single party's share; and
   deterministic `combine` combines a threshold-sized map of shares into `Option M`.
   `Scheme.Correct` requires both share verification and decryption recovery on every honestly
   encrypted ciphertext and every `threshold`-sized coalition. Bridges to
   `Cslib.Crypto.Protocols.SecretSharing.AccessStructure.threshold` and `Cslib.Crypto.PKE` are
   provided.
2. **Threshold AD-only CCA security (`ccaADGameOn`, `ThresholdCCAADSecureOn`, Attack Game 22.5 &
   Definition 22.12)**: an adversary statically chooses a corrupted coalition `corrupt` with
   `corrupt.card < threshold`, receives `(pk, vk)` and corrupted secret-key shares, and makes
   adaptively interleaved encryption queries `(m₀, m₁, d)` and partial decryption queries
   `(i, c, d)` subject to the AD-only freshness discipline: associated data used in encryption
   queries and associated data used in partial decryption queries must remain disjoint.
3. **Accurate blaming (`Scheme.AccurateBlaming`, Definition 22.13)**: on every key tuple from
   `keyGen` and every `(c, d)` (including malformed/adversarial ciphertexts), every share
   produced by an honest party's `shareDecrypt` passes `shareVerify`.
4. **Consistent threshold decryption (`consistencyExperiment`, `consistencyGame`, `Consistent`,
   Attack Game 22.6 & Definition 22.14)**: no efficient adversary, even given all secret-key shares,
   can find a ciphertext, associated data, and two verified `threshold`-sized share maps whose
   `combine` outputs disagree.
5. **Robust threshold decryption (`Robust`, `robustnessExperiment`, `robustnessGame`,
   `OperationallyRobust`, Definition 22.15)**: a scheme is robust when it satisfies both accurate
   blaming and consistency. We also define an operational coalition-filtering robustness experiment
   and prove the **robustness characterization**: accurate blaming and consistency imply
   operational robustness (both via an exact typed probability bound and via a strict PPT reduction
   on `WordSchemeFamily`), and operational robustness with zero blaming implies accurate blaming.

## Scope

* Tracks open issue #5684 ([BonehShoup2023], Section 22.3, Definitions 22.11–22.15 and Attack
  Games 22.5–22.6, printed pp. 944–954 / PDF pp. 958–968; exact textbook wording was not verified
  against a local copy of `BonehShoup_0_6.pdf` in this environment).
* **Static corruption and fixed finite party type.** `Party` is a fixed finite type
  (`[Fintype Party] [DecidableEq Party]`, with `[FinEnum Party]` for word-level encodings) and
  corruptions are chosen statically at the start of Attack Game 22.5 and the operational
  robustness game.
* **Perfect correctness and perfect accurate blaming.** `Scheme.Correct` and
  `Scheme.AccurateBlaming` require zero failure probability over `ProbComp.eval ... .support`
  (matching `Cslib.Crypto.PKE.Correct`), whereas a scheme with negligible honest decryption or
  blaming error would require statistical relaxation.
* **All-key consistency adversary (Attack Game 22.6).** `consistencyExperiment` and
  `consistencyGame` hand the adversary all key material `(pk, vk, sk)`, matching the strongest
  formulation of Attack Game 22.6 so that any partial-decryption oracle in operational robustness
  is directly simulatable during the PPT reduction.
* **AD-only CCA vs. full CCA.** In `ccaADOracle`, querying a challenge's associated data `d` in
  `shareDecrypt` (or reusing a `shareDecrypt`-queried `d` in `encrypt`) returns rejection `[]`
  without modifying the oracle's state, equivalent to forbidding overlapping associated data across
  encryption and decryption queries.

## Main definitions

* `Cslib.Crypto.Protocols.ThresholdDecryption.KeyMaterial`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.KeyView`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme`: public-key threshold decryption schemes
  (Definition 22.11).
* `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme.Correct`: correctness (Definition 22.11).
* `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme.AccurateBlaming`:
  accurate blaming (Definition 22.13).
* `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme.consistencyExperiment`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.consistencyGame`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.WordSchemeFamily.Consistent`: consistent threshold
  decryption (Attack Game 22.6 & Definition 22.14).
* `Cslib.Crypto.Protocols.ThresholdDecryption.ccaADGameOn`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.WordSchemeFamily.ThresholdCCAADSecureOn`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.WordSchemeFamily.WordThresholdCCAADSecure`:
  threshold AD-only CCA security (Attack Game 22.5 & Definition 22.12).
* `Cslib.Crypto.Protocols.ThresholdDecryption.WordSchemeFamily.Robust`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme.robustnessExperiment`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.robustnessGame`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.WordSchemeFamily.OperationallyRobust`: robust
  threshold decryption and operational coalition filtering (Definition 22.15).

## Main results

* `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme.toAccessStructure_isNontrivial`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme.toAccessStructure_isMinimalAuthorized_iff`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme.toPKEOf_correct`: reuse bridges to
  `SecretSharing.AccessStructure.threshold` and `Cslib.Crypto.PKE`.
* `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme.Correct.honest_consistency`: on any honestly
  encrypted ciphertext, honest shares never trigger a consistency failure.
* `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme.AccurateBlaming.honest_verified_subset`:
  under accurate blaming, the verified party set always contains all honest parties.
* `Scheme.AccurateBlaming.succProbability_robustnessExperiment_le`,
  `Scheme.no_honest_blaming_iff_accurateBlaming`:
  exact typed robustness-to-consistency bound and exact blaming characterization.
* `Cslib.Crypto.Protocols.ThresholdDecryption.WordSchemeFamily.thresholdCPA_of_ccaAD`:
  threshold AD-only CCA security implies threshold CPA security.
* `WordSchemeFamily.operationallyRobust_of_accurateBlaming`:
  asymptotic robustness characterization (`AccurateBlaming` + `Consistent` implies
  `OperationallyRobust` whenever `shareDecrypt` and `threshold` are efficiently computable).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 22.3 (Definitions 22.11–22.15 and Attack Games 22.5–22.6,
  printed pp. 944–954 / PDF pp. 958–968).
-/

public section

namespace Cslib.Crypto.Protocols.ThresholdDecryption

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Public-key threshold decryption schemes (Definition 22.11) -/

/-- Key material generated by a threshold decryption scheme's setup algorithm
([BonehShoup2023], Definition 22.11): public encryption key `pk`, share-verification key `vk`, and
per-party secret decryption key shares `sk`. -/
structure KeyMaterial (Party PK VK SK : Type) where
  /-- Public encryption key. -/
  pk : PK
  /-- Public share-verification key. -/
  vk : VK
  /-- Secret decryption key share for each party. -/
  sk : Party → SK

/-- Public view handed to a threshold adversary after corrupting a subset of parties: the public
encryption key `pk`, the share-verification key `vk`, and secret key shares only for corrupted
parties. -/
structure KeyView (Party PK VK SK : Type) where
  /-- Public encryption key. -/
  pk : PK
  /-- Public share-verification key. -/
  vk : VK
  /-- Secret decryption key shares revealed to the adversary (`none` for honest parties). -/
  corruptKeys : Party → Option SK

/-- Restrict full key material to the view of a corrupted coalition `corrupt`. -/
@[expose] def KeyMaterial.toView {Party PK VK SK : Type} [DecidableEq Party]
    (keys : KeyMaterial Party PK VK SK) (corrupt : Finset Party) : KeyView Party PK VK SK where
  pk := keys.pk
  vk := keys.vk
  corruptKeys := fun i => if i ∈ corrupt then some (keys.sk i) else none

/-- A `(threshold, |Party|)`-threshold public-key decryption scheme with associated data
([BonehShoup2023], Definition 22.11). -/
structure Scheme (Party PK VK SK M AD C Share : Type)
    [Fintype Party] [DecidableEq Party] where
  /-- Reconstruction threshold `t`, satisfying `1 ≤ t ≤ |Party|`. -/
  threshold : ℕ
  /-- The threshold is at least `1`. -/
  threshold_pos : 1 ≤ threshold
  /-- The threshold is at most the total number of parties. -/
  threshold_le_card : threshold ≤ Fintype.card Party
  /-- Probabilistic key generation outputting `(pk, vk, sk)`. -/
  keyGen : ProbComp (KeyMaterial Party PK VK SK)
  /-- Probabilistic encryption taking `(pk, m, d)` and returning a ciphertext. -/
  encrypt : PK → M → AD → ProbComp C
  /-- Partial decryption taking `(pk, sk_i, c, d)` and returning a decryption share. -/
  shareDecrypt : PK → SK → C → AD → ProbComp Share
  /-- Deterministic share verification checking party `i`'s share against `(pk, vk, c, d)`. -/
  shareVerify : PK → VK → Party → C → AD → Share → Bool
  /-- Deterministic share-combining algorithm returning `some m` or rejection `none`. -/
  combine : PK → VK → C → AD → (Party → Option Share) → Option M

section Typed

variable {Party PK VK SK M AD C Share : Type} [Fintype Party] [DecidableEq Party]

/-- Access structure of a threshold decryption scheme: coalitions of size at least `threshold`
are authorized (`Cslib.Crypto.Protocols.SecretSharing.AccessStructure.threshold`). -/
@[expose] def Scheme.toAccessStructure (E : Scheme Party PK VK SK M AD C Share) :
    SecretSharing.AccessStructure Party :=
  SecretSharing.AccessStructure.threshold Party E.threshold

/-- The threshold access structure of any well-formed `Scheme` is nontrivial. -/
theorem Scheme.toAccessStructure_isNontrivial (E : Scheme Party PK VK SK M AD C Share) :
    E.toAccessStructure.IsNontrivial := by
  refine ⟨?_, ?_⟩
  · simp only [Scheme.toAccessStructure, SecretSharing.AccessStructure.threshold_authorized_iff,
      Finset.card_empty, not_le]
    exact E.threshold_pos
  · simp only [Scheme.toAccessStructure, SecretSharing.AccessStructure.threshold_authorized_iff,
      Finset.card_univ]
    exact E.threshold_le_card

/-- Minimally authorized coalitions of `E.toAccessStructure` are exactly those of cardinality
`E.threshold`. -/
theorem Scheme.toAccessStructure_isMinimalAuthorized_iff
    (E : Scheme Party PK VK SK M AD C Share) (J : Finset Party) :
    E.toAccessStructure.IsMinimalAuthorized J ↔ J.card = E.threshold := by
  constructor
  · rintro ⟨hauth, hmin⟩
    simp only [Scheme.toAccessStructure,
      SecretSharing.AccessStructure.threshold_authorized_iff] at hauth hmin
    by_contra hne
    have hlt : E.threshold < J.card := lt_of_le_of_ne hauth (Ne.symm hne)
    obtain ⟨t, htJ, htcard⟩ := Finset.exists_subset_card_eq (le_of_lt hlt)
    have hssub : t ⊂ J := Finset.ssubset_iff_subset_ne.mpr ⟨htJ, fun heq => by
      subst heq; omega⟩
    exact hmin t hssub (by omega)
  · intro hcard
    refine ⟨?_, ?_⟩
    · simp only [Scheme.toAccessStructure,
        SecretSharing.AccessStructure.threshold_authorized_iff]
      omega
    · intro t ht
      simp only [Scheme.toAccessStructure,
        SecretSharing.AccessStructure.threshold_authorized_iff, not_le]
      exact (Finset.card_lt_card ht).trans_eq hcard

section ShareMaps

variable {Party Share : Type}

/-- Package a party-indexed share function `σ` on coalition `J` into a partial map
`Party → Option Share`. -/
@[expose] def shareMap [DecidableEq Party] (J : Finset Party) (σ : Party → Share) :
    Party → Option Share :=
  fun i => if i ∈ J then some (σ i) else none

/-- Restrict an optional share map to a coalition `J`. -/
@[expose] def restrictShareMap [DecidableEq Party] (J : Finset Party)
    (shares : Party → Option Share) : Party → Option Share :=
  fun i => if i ∈ J then shares i else none

/-- The domain of parties supplying a share in `shares`. -/
@[expose] def shareDomain [Fintype Party] (shares : Party → Option Share) : Finset Party :=
  Finset.univ.filter fun i => (shares i).isSome

@[simp] theorem mem_shareDomain [Fintype Party] {shares : Party → Option Share} {i : Party} :
    i ∈ shareDomain shares ↔ (shares i).isSome = true := by
  simp [shareDomain]

@[simp] theorem shareDomain_shareMap [Fintype Party] [DecidableEq Party] (J : Finset Party)
    (σ : Party → Share) :
    shareDomain (shareMap J σ) = J := by
  ext i
  simp [shareDomain, shareMap]

@[simp] theorem shareMap_apply_mem [DecidableEq Party] {J : Finset Party} {σ : Party → Share}
    {i : Party} (hi : i ∈ J) :
    shareMap J σ i = some (σ i) := by
  simp [shareMap, hi]

@[simp] theorem shareMap_apply_not_mem [DecidableEq Party] {J : Finset Party} {σ : Party → Share}
    {i : Party} (hi : i ∉ J) : shareMap J σ i = none := by
  simp [shareMap, hi]

@[simp] theorem restrictShareMap_shareMap [DecidableEq Party] (J : Finset Party)
    (σ : Party → Share) :
    restrictShareMap J (shareMap J σ) = shareMap J σ := by
  funext i
  by_cases hi : i ∈ J <;> simp [restrictShareMap, shareMap, hi]

end ShareMaps

variable {Party PK VK SK M AD C Share : Type} [Fintype Party] [DecidableEq Party]

/-- A partial share map `shares` is valid for `(pk, vk, c, d)` when its support has cardinality
`E.threshold` and every present share passes `E.shareVerify`. -/
@[expose] def Scheme.ValidShareMap (E : Scheme Party PK VK SK M AD C Share)
    (pk : PK) (vk : VK) (c : C) (d : AD) (shares : Party → Option Share) : Prop :=
  (shareDomain shares).card = E.threshold ∧
    ∀ i σ, shares i = some σ → E.shareVerify pk vk i c d σ = true

/-- Boolean decision form of `Scheme.ValidShareMap`. -/
@[expose] def Scheme.validShareMapBool (E : Scheme Party PK VK SK M AD C Share)
    (pk : PK) (vk : VK) (c : C) (d : AD) (shares : Party → Option Share) : Bool :=
  decide ((shareDomain shares).card = E.threshold) &&
    decide (∀ i : Party, Option.elim (shares i) true (E.shareVerify pk vk i c d) = true)

theorem Scheme.validShareMapBool_eq_true_iff (E : Scheme Party PK VK SK M AD C Share)
    (pk : PK) (vk : VK) (c : C) (d : AD) (shares : Party → Option Share) :
    E.validShareMapBool pk vk c d shares = true ↔ E.ValidShareMap pk vk c d shares := by
  simp only [Scheme.validShareMapBool, Scheme.ValidShareMap, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hcard, hall⟩
    refine ⟨hcard, fun i σ hi => ?_⟩
    have h := hall i
    rw [hi] at h
    exact h
  · rintro ⟨hcard, hmem⟩
    refine ⟨hcard, fun i => ?_⟩
    cases h : shares i with
    | none => rfl
    | some σ => exact hmem i σ h

/-- Coalition-indexed share validity: `J` has cardinality `E.threshold` and every `i ∈ J` passes
`E.shareVerify`. -/
@[expose] def Scheme.ValidShareSet (E : Scheme Party PK VK SK M AD C Share)
    (pk : PK) (vk : VK) (c : C) (d : AD) (J : Finset Party) (σ : Party → Share) : Prop :=
  J.card = E.threshold ∧ ∀ i ∈ J, E.shareVerify pk vk i c d (σ i) = true

@[simp] theorem Scheme.validShareMap_shareMap_iff (E : Scheme Party PK VK SK M AD C Share)
    (pk : PK) (vk : VK) (c : C) (d : AD) (J : Finset Party) (σ : Party → Share) :
    E.ValidShareMap pk vk c d (shareMap J σ) ↔ E.ValidShareSet pk vk c d J σ := by
  simp only [Scheme.ValidShareMap, Scheme.ValidShareSet, shareDomain_shareMap]
  constructor
  · rintro ⟨hcard, hmem⟩
    exact ⟨hcard, fun i hi => hmem i (σ i) (by simp [shareMap, hi])⟩
  · rintro ⟨hcard, hmem⟩
    refine ⟨hcard, fun i s hi => ?_⟩
    by_cases h : i ∈ J
    · simp only [shareMap, h, ↓reduceIte, Option.some.injEq] at hi
      subst hi
      exact hmem i h
    · simp [shareMap, h] at hi

/-- **Definition 22.11** (Correctness of a threshold decryption scheme, [BonehShoup2023]):
for every key tuple from `keyGen`, every message `m` and associated data `d`, and every ciphertext
`c` from `encrypt pk m d`, every honest share from `shareDecrypt` passes `shareVerify`, and
combining any `threshold`-sized coalition of honest shares recovers `some m`. -/
@[expose] def Scheme.Correct (E : Scheme Party PK VK SK M AD C Share) : Prop :=
  ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ m d,
    ∀ c ∈ (ProbComp.eval (E.encrypt keys.pk m d)).support,
      (∀ i : Party, ∀ σ ∈ (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk i) c d)).support,
        E.shareVerify keys.pk keys.vk i c d σ = true) ∧
      (∀ J : Finset Party, J.card = E.threshold → ∀ σ : Party → Share,
        (∀ i ∈ J, σ i ∈ (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk i) c d)).support) →
        E.combine keys.pk keys.vk c d (shareMap J σ) = some m)

end Typed

section ToPKE

variable {Party PK VK SK M AD C Share : Type} [Fintype Party] [DecidableEq Party]

/-- Project a deterministic-share-decryption threshold scheme onto an ordinary `Cslib.Crypto.PKE`
for fixed associated data `d` and a fixed `threshold`-sized coalition `J`, using `KeyMaterial`
for the secret key. -/
@[expose] def Scheme.toPKEOf (E : Scheme Party PK VK SK M AD C Share)
    (detShareDecrypt : PK → SK → C → AD → Share) (d : AD) (J : Finset Party) :
    PKE (PK × VK) (KeyMaterial Party PK VK SK) M C where
  keyGen := do
    let keys ← E.keyGen
    return ((keys.pk, keys.vk), keys)
  encrypt pkvk m := E.encrypt pkvk.fst m d
  decrypt keys c :=
    E.combine keys.pk keys.vk c d
      (shareMap J (fun i => detShareDecrypt keys.pk (keys.sk i) c d))

/-- A correct threshold scheme with deterministic share decryption yields a `PKE.Correct`
public-key encryption scheme for any `threshold`-sized coalition `J` and associated data `d`. -/
theorem Scheme.toPKEOf_correct (E : Scheme Party PK VK SK M AD C Share)
    (detShareDecrypt : PK → SK → C → AD → Share)
    (hdet : ∀ pk sk c d, E.shareDecrypt pk sk c d = pure (detShareDecrypt pk sk c d))
    (d : AD) (J : Finset Party) (hJ : J.card = E.threshold)
    (hcorr : E.Correct) :
    (E.toPKEOf detShareDecrypt d J).Correct := by
  intro pair hpair m c hc
  dsimp only [Scheme.toPKEOf] at hpair hc ⊢
  simp only [ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hpair hc
  obtain ⟨keys, hkeys, rfl⟩ := hpair
  have hcombine := (hcorr keys hkeys m d c hc).right J hJ
    (fun i => detShareDecrypt keys.pk (keys.sk i) c d)
  apply hcombine
  intro i _
  rw [hdet]
  simp

end ToPKE

/-! ### 2. Accurate blaming (Definition 22.13) -/

section AccurateBlaming

variable {Party PK VK SK M AD C Share : Type} [Fintype Party] [DecidableEq Party]

/-- **Definition 22.13** (Accurate blaming, [BonehShoup2023]): for every key tuple from
`keyGen`, every party `i`, and every ciphertext and associated data `(c, d)` (even invalid or
adversarially chosen ones), every share produced by an honest party's `shareDecrypt` passes
`shareVerify`. Thus an honest party is never blamed. -/
@[expose] def Scheme.AccurateBlaming (E : Scheme Party PK VK SK M AD C Share) : Prop :=
  ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ i : Party, ∀ c : C, ∀ d : AD,
    ∀ σ ∈ (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk i) c d)).support,
      E.shareVerify keys.pk keys.vk i c d σ = true

/-- Accurate blaming directly implies the share-verification clause of `Scheme.Correct`. -/
theorem Scheme.AccurateBlaming.correct_verify (E : Scheme Party PK VK SK M AD C Share)
    (hblame : E.AccurateBlaming) :
    ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ m d,
      ∀ c ∈ (ProbComp.eval (E.encrypt keys.pk m d)).support,
        ∀ i : Party, ∀ σ ∈ (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk i) c d)).support,
          E.shareVerify keys.pk keys.vk i c d σ = true := by
  intro keys hkeys _ d c _ i σ hσ
  exact hblame keys hkeys i c d σ hσ

/-- Parties whose submitted shares pass `shareVerify` for `(pk, vk, c, d)`. -/
@[expose] def Scheme.verifiedParties (E : Scheme Party PK VK SK M AD C Share)
    (pk : PK) (vk : VK) (c : C) (d : AD) (shares : Party → Option Share) : Finset Party :=
  Finset.univ.filter fun i =>
    (Option.elim (shares i) false (E.shareVerify pk vk i c d)) = true

@[simp] theorem Scheme.mem_verifiedParties (E : Scheme Party PK VK SK M AD C Share)
    (pk : PK) (vk : VK) (c : C) (d : AD) (shares : Party → Option Share) (i : Party) :
    i ∈ E.verifiedParties pk vk c d shares ↔
      ∃ σ, shares i = some σ ∧ E.shareVerify pk vk i c d σ = true := by
  simp only [Scheme.verifiedParties, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : shares i with
  | none => simp
  | some σ => simp

/-- Under accurate blaming, when honest parties `i ∉ corrupt` supply shares from `shareDecrypt`,
every honest party belongs to `verifiedParties`, so at least `(Finset.univ \ corrupt).card`
parties pass verification. -/
theorem Scheme.AccurateBlaming.honest_verified_subset
    (E : Scheme Party PK VK SK M AD C Share) (hblame : E.AccurateBlaming)
    {keys : KeyMaterial Party PK VK SK} (hkeys : keys ∈ (ProbComp.eval E.keyGen).support)
    (corrupt : Finset Party) (c : C) (d : AD)
    (honestShares : Party → Share)
    (hhonest : ∀ i, i ∉ corrupt →
      honestShares i ∈ (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk i) c d)).support)
    (corruptShares : Party → Option Share) :
    let allShares : Party → Option Share :=
      fun i => if i ∈ corrupt then corruptShares i else some (honestShares i)
    Finset.univ \ corrupt ⊆ E.verifiedParties keys.pk keys.vk c d allShares ∧
      (Finset.univ \ corrupt).card ≤
        (E.verifiedParties keys.pk keys.vk c d allShares).card := by
  intro allShares
  have hsub : Finset.univ \ corrupt ⊆ E.verifiedParties keys.pk keys.vk c d allShares := by
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
    rw [E.mem_verifiedParties]
    refine ⟨honestShares i, ?_, hblame keys hkeys i c d (honestShares i) (hhonest i hi)⟩
    simp [allShares, hi]
  exact ⟨hsub, Finset.card_le_card hsub⟩

end AccurateBlaming

/-! ### 3. Typed Consistency (Attack Game 22.6) and Operational Robustness -/

section TypedGames

variable {Party PK VK SK M AD C Share : Type} [Fintype Party] [DecidableEq Party]

/-- Adversary output in Attack Game 22.6 ([BonehShoup2023]): a ciphertext, associated data, and
two candidate partial share maps. -/
structure ConsistencyOut (Party C AD Share : Type) where
  /-- Target ciphertext. -/
  ciphertext : C
  /-- Target associated data. -/
  associatedData : AD
  /-- First candidate partial share map. -/
  shares₁ : Party → Option Share
  /-- Second candidate partial share map. -/
  shares₂ : Party → Option Share

/-- Winning predicate of Attack Game 22.6: both share maps are valid `threshold`-sized share maps
for `(ciphertext, associatedData)` and their `combine` outputs differ. -/
@[expose] def Scheme.consistencyWin (E : Scheme Party PK VK SK M AD C Share)
    (keys : KeyMaterial Party PK VK SK) (out : ConsistencyOut Party C AD Share)
    [DecidableEq M] : Bool :=
  E.validShareMapBool keys.pk keys.vk out.ciphertext out.associatedData out.shares₁ &&
  E.validShareMapBool keys.pk keys.vk out.ciphertext out.associatedData out.shares₂ &&
  decide (E.combine keys.pk keys.vk out.ciphertext out.associatedData out.shares₁ ≠
    E.combine keys.pk keys.vk out.ciphertext out.associatedData out.shares₂)

/-- Typed single-parameter **Attack Game 22.6** (Consistent threshold decryption, [BonehShoup2023]):
generate all key material `(pk, vk, sk)`, hand it to the adversary, and test `consistencyWin`. -/
@[expose] def Scheme.consistencyExperiment (E : Scheme Party PK VK SK M AD C Share)
    [DecidableEq M]
    (adversary : KeyMaterial Party PK VK SK → ProbComp (ConsistencyOut Party C AD Share)) :
    Experiment := do
  let keys ← E.keyGen
  let out ← adversary keys
  return E.consistencyWin keys out

/-- **Honest consistency**: for any `Correct` scheme, any key tuple from `keyGen`, any honestly
encrypted ciphertext `c ← encrypt pk m d`, and any two `threshold`-sized coalitions `J₁, J₂`
whose shares are honestly drawn from `shareDecrypt`, both share maps are valid and `combine`
outputs agree (both equal `some m`), so `consistencyWin = false`. -/
theorem Scheme.Correct.honest_consistency (E : Scheme Party PK VK SK M AD C Share)
    [DecidableEq M] (hcorr : E.Correct)
    {keys : KeyMaterial Party PK VK SK} (hkeys : keys ∈ (ProbComp.eval E.keyGen).support)
    {m : M} {d : AD} {c : C} (hc : c ∈ (ProbComp.eval (E.encrypt keys.pk m d)).support)
    {J₁ J₂ : Finset Party} (hJ₁ : J₁.card = E.threshold) (hJ₂ : J₂.card = E.threshold)
    {σ₁ σ₂ : Party → Share}
    (hσ₁ : ∀ i ∈ J₁, σ₁ i ∈ (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk i) c d)).support)
    (hσ₂ : ∀ i ∈ J₂, σ₂ i ∈ (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk i) c d)).support) :
    E.ValidShareMap keys.pk keys.vk c d (shareMap J₁ σ₁) ∧
      E.ValidShareMap keys.pk keys.vk c d (shareMap J₂ σ₂) ∧
      E.consistencyWin keys ⟨c, d, shareMap J₁ σ₁, shareMap J₂ σ₂⟩ = false := by
  obtain ⟨hver, hcomb⟩ := hcorr keys hkeys m d c hc
  have hv₁ : E.ValidShareMap keys.pk keys.vk c d (shareMap J₁ σ₁) := by
    rw [E.validShareMap_shareMap_iff]
    exact ⟨hJ₁, fun i hi => hver i (σ₁ i) (hσ₁ i hi)⟩
  have hv₂ : E.ValidShareMap keys.pk keys.vk c d (shareMap J₂ σ₂) := by
    rw [E.validShareMap_shareMap_iff]
    exact ⟨hJ₂, fun i hi => hver i (σ₂ i) (hσ₂ i hi)⟩
  refine ⟨hv₁, hv₂, ?_⟩
  have hc₁ : E.combine keys.pk keys.vk c d (shareMap J₁ σ₁) = some m := hcomb J₁ hJ₁ σ₁ hσ₁
  have hc₂ : E.combine keys.pk keys.vk c d (shareMap J₂ σ₂) = some m := hcomb J₂ hJ₂ σ₂ hσ₂
  simp [Scheme.consistencyWin, hc₁, hc₂]

/-- Sample a table indexed by `Fin k` from `Fin k → ProbComp α`, preserving exact support
characterization without requiring `Inhabited α`. -/
@[expose] def sampleFinTable {α : Type} : ∀ k : ℕ, (Fin k → ProbComp α) → ProbComp (Fin k → α)
  | 0, _ => pure Fin.elim0
  | k + 1, f => do
    let head ← f 0
    let tail ← sampleFinTable k (fun i => f i.succ)
    pure (Fin.cons head tail)

theorem mem_support_sampleFinTable_iff {α : Type} :
    ∀ (k : ℕ) (f : Fin k → ProbComp α) (v : Fin k → α),
      v ∈ (ProbComp.eval (sampleFinTable k f)).support ↔
        ∀ i : Fin k, v i ∈ (ProbComp.eval (f i)).support
  | 0, _, v => by
    have hfun : v = Fin.elim0 := funext fun i => i.elim0
    simp only [sampleFinTable, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff]
    constructor
    · intro _ i
      exact i.elim0
    · intro _
      exact hfun
  | k + 1, f, v => by
    simp only [sampleFinTable, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    constructor
    · rintro ⟨head, hhead, tail, htail, rfl⟩ i
      refine Fin.cases hhead (fun j => ?_) i
      exact (mem_support_sampleFinTable_iff k (fun l => f l.succ) tail).mp htail j
    · intro hv
      refine ⟨v 0, hv 0, fun j => v j.succ,
        (mem_support_sampleFinTable_iff k (fun l => f l.succ) (fun j => v j.succ)).mpr
          (fun j => hv j.succ), ?_⟩
      ext i
      refine Fin.cases rfl (fun _ => rfl) i

/-- Sample a table indexed by a finite type `Party` from `Party → ProbComp α`. -/
@[expose] noncomputable def samplePartyTable {α : Type} (f : Party → ProbComp α) :
    ProbComp (Party → α) := do
  let vec ← sampleFinTable (Fintype.card Party) (fun i => f ((Fintype.equivFin Party).symm i))
  return fun p => vec (Fintype.equivFin Party p)

omit [DecidableEq Party] in
theorem mem_support_samplePartyTable_iff {α : Type} (f : Party → ProbComp α) (g : Party → α) :
    g ∈ (ProbComp.eval (samplePartyTable f)).support ↔
      ∀ p : Party, g p ∈ (ProbComp.eval (f p)).support := by
  simp only [samplePartyTable, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  constructor
  · rintro ⟨vec, hvec, rfl⟩ p
    have hmem := (mem_support_sampleFinTable_iff (Fintype.card Party)
      (fun i => f ((Fintype.equivFin Party).symm i)) vec).mp hvec (Fintype.equivFin Party p)
    simpa using hmem
  · intro hg
    refine ⟨fun i => g ((Fintype.equivFin Party).symm i),
      (mem_support_sampleFinTable_iff (Fintype.card Party)
        (fun i => f ((Fintype.equivFin Party).symm i)) _).mpr (fun i => hg _), ?_⟩
    funext p
    simp

section CanonicalSubset

omit [Fintype Party] in
/-- Canonical deterministic `k`-element subset of `S : Finset Party` chosen in `FinEnum.toList`
order. -/
@[expose] def canonicalSubset [FinEnum Party] (k : ℕ) (S : Finset Party) : Finset Party :=
  (((FinEnum.toList Party).filter (fun i => decide (i ∈ S))).take k).toFinset

omit [Fintype Party] in
theorem canonicalSubset_subset [FinEnum Party] (k : ℕ) (S : Finset Party) :
    canonicalSubset k S ⊆ S := by
  intro i hi
  simp only [canonicalSubset, List.mem_toFinset] at hi
  have hmem := List.mem_of_mem_take hi
  simp only [List.mem_filter, decide_eq_true_eq] at hmem
  exact hmem.right

omit [Fintype Party] in
theorem card_canonicalSubset_eq [FinEnum Party] (k : ℕ) {S : Finset Party} (hk : k ≤ S.card) :
    (canonicalSubset k S).card = k := by
  have hnodup : (FinEnum.toList Party).Nodup := FinEnum.nodup_toList
  have hfiltNodup : ((FinEnum.toList Party).filter (fun i => decide (i ∈ S))).Nodup :=
    hnodup.filter _
  have htakeNodup : (((FinEnum.toList Party).filter (fun i => decide (i ∈ S))).take k).Nodup :=
    hfiltNodup.take
  have htoFinset : ((FinEnum.toList Party).filter (fun i => decide (i ∈ S))).toFinset = S := by
    ext i
    simp [FinEnum.mem_toList]
  have hfiltLen : ((FinEnum.toList Party).filter (fun i => decide (i ∈ S))).length = S.card := by
    rw [← List.toFinset_card_of_nodup hfiltNodup, htoFinset]
  rw [canonicalSubset, List.toFinset_card_of_nodup htakeNodup, List.length_take, hfiltLen]
  exact Nat.min_eq_left hk

end CanonicalSubset

/-- Adversary output in the operational coalition-filtering robustness game: a target
`(ciphertext, associatedData)`, adversarial shares supplied by corrupted parties, and a candidate
`threshold`-sized coalition `targetSet` of verified parties. -/
structure RobustnessOut (Party C AD Share : Type) where
  /-- Target ciphertext. -/
  ciphertext : C
  /-- Target associated data. -/
  associatedData : AD
  /-- Shares supplied by corrupted parties. -/
  corruptShares : Party → Option Share
  /-- Candidate coalition chosen among verified parties. -/
  targetSet : Finset Party

/-- Typed adversary for the operational robustness game with partial decryption oracle access for
uncorrupted parties. -/
structure TypedRobustnessAdversary (Party PK VK SK C AD Share : Type) where
  /-- Static choice of corrupted parties. -/
  chooseCorrupt : ProbComp (Finset Party)
  /-- Adaptive phase receiving `(pk, vk, corruptKeys)` and querying `shareDecrypt` on honest
  parties. -/
  attack : KeyView Party PK VK SK →
    ProbOracleComp (fun _ : Party × C × AD => Option Share) (RobustnessOut Party C AD Share)

/-- Typed partial-decryption oracle for `TypedRobustnessAdversary`: answers queries for
uncorrupted parties `i ∉ corrupt` with `some σ` and rejects `i ∈ corrupt` with `none`. -/
@[expose] def typedShareOracle (E : Scheme Party PK VK SK M AD C Share)
    (keys : KeyMaterial Party PK VK SK) (corrupt : Finset Party) :
    Party × C × AD → ProbComp (Option Share)
  | (i, c, d) =>
    if i ∈ corrupt then
      return none
    else do
      let σ ← E.shareDecrypt keys.pk (keys.sk i) c d
      return some σ

/-- Winning condition of the operational robustness game:
1. either some honest party `i ∉ corrupt` fails `shareVerify` (false blaming / availability
   failure), or
2. `out.targetSet` is a `threshold`-sized subset of `verifiedParties` whose `combine` output
   disagrees with `combine` on `canonicalSubset E.threshold (univ \ corrupt)`. -/
@[expose] def Scheme.robustnessWin (E : Scheme Party PK VK SK M AD C Share)
    [FinEnum Party] [DecidableEq M]
    (keys : KeyMaterial Party PK VK SK) (corrupt : Finset Party)
    (out : RobustnessOut Party C AD Share) (honestShares : Party → Share) : Bool :=
  let allShares : Party → Option Share :=
    fun i => if i ∈ corrupt then out.corruptShares i else some (honestShares i)
  let verified := E.verifiedParties keys.pk keys.vk out.ciphertext out.associatedData allShares
  let honestBlamed :=
    decide (∃ i : Party, i ∉ corrupt ∧
      E.shareVerify keys.pk keys.vk i out.ciphertext out.associatedData (honestShares i) = false)
  let honestSet := canonicalSubset E.threshold (Finset.univ \ corrupt)
  let targetDisagrees :=
    decide (out.targetSet.card = E.threshold ∧ out.targetSet ⊆ verified) &&
    decide (E.combine keys.pk keys.vk out.ciphertext out.associatedData
        (restrictShareMap out.targetSet allShares) ≠
      E.combine keys.pk keys.vk out.ciphertext out.associatedData
        (shareMap honestSet honestShares))
  honestBlamed || targetDisagrees

/-- Operational robustness experiment for a typed `Scheme`: the adversary statically chooses
`corrupt` leaving at least `E.threshold` honest parties, receives `(pk, vk)` and corrupted keys,
interacts with `typedShareOracle`, outputs `(c, d, corruptShares, targetSet)`, honest parties
generate `honestShares`, and `robustnessWin` tests for false blaming or inconsistent verified
combination. -/
@[expose] noncomputable def Scheme.robustnessExperiment (E : Scheme Party PK VK SK M AD C Share)
    [FinEnum Party] [DecidableEq M]
    (adversary : TypedRobustnessAdversary Party PK VK SK C AD Share) : Experiment := do
  let corrupt ← adversary.chooseCorrupt
  if E.threshold ≤ (Finset.univ \ corrupt).card then
    let keys ← E.keyGen
    let out ← ProbOracleComp.run (adversary.attack (keys.toView corrupt))
      (typedShareOracle E keys corrupt)
    let honestShares ← samplePartyTable
      (fun i => E.shareDecrypt keys.pk (keys.sk i) out.ciphertext out.associatedData)
    return E.robustnessWin keys corrupt out honestShares
  else
    return false

/-- Reduce a typed `TypedRobustnessAdversary` to a typed Attack Game 22.6 consistency adversary
by simulating `typedShareOracle` and `honestShares` using the full key material `keys`. -/
@[expose] noncomputable def Scheme.toConsistencyAdversary (E : Scheme Party PK VK SK M AD C Share)
    [FinEnum Party]
    (adversary : TypedRobustnessAdversary Party PK VK SK C AD Share)
    (keys : KeyMaterial Party PK VK SK) : ProbComp (ConsistencyOut Party C AD Share) := do
  let corrupt ← adversary.chooseCorrupt
  let out : RobustnessOut Party C AD Share ←
    ProbOracleComp.run (adversary.attack (keys.toView corrupt)) (typedShareOracle E keys corrupt)
  let honestShares ← samplePartyTable
    (fun i => E.shareDecrypt keys.pk (keys.sk i)
      (RobustnessOut.ciphertext out) (RobustnessOut.associatedData out))
  let allShares : Party → Option Share :=
    fun i => if i ∈ corrupt then RobustnessOut.corruptShares out i else some (honestShares i)
  let honestSet := canonicalSubset E.threshold (Finset.univ \ corrupt)
  return ⟨RobustnessOut.ciphertext out, RobustnessOut.associatedData out,
    restrictShareMap (RobustnessOut.targetSet out) allShares, shareMap honestSet honestShares⟩

private theorem restrictShareMap_validShareMap {E : Scheme Party PK VK SK M AD C Share}
    {pk : PK} {vk : VK} {c : C} {d : AD} {allShares : Party → Option Share}
    {targetSet : Finset Party}
    (hcard : targetSet.card = E.threshold)
    (hsub : targetSet ⊆ E.verifiedParties pk vk c d allShares) :
    E.ValidShareMap pk vk c d (restrictShareMap targetSet allShares) := by
  have hdom : shareDomain (restrictShareMap targetSet allShares) = targetSet := by
    ext i
    simp only [mem_shareDomain, restrictShareMap]
    constructor
    · intro hi
      by_cases hmem : i ∈ targetSet
      · exact hmem
      · simp [hmem] at hi
    · intro hmem
      have hver := (E.mem_verifiedParties pk vk c d allShares i).mp (hsub hmem)
      rcases hver with ⟨σ, hσ, _⟩
      simp [hmem, hσ]
  refine ⟨by rw [hdom, hcard], fun i σ hi => ?_⟩
  by_cases hmem : i ∈ targetSet
  · simp only [restrictShareMap, hmem, ↓reduceIte] at hi
    rcases (E.mem_verifiedParties pk vk c d allShares i).mp (hsub hmem) with ⟨σ', hσ', hv⟩
    rw [hi] at hσ'
    cases hσ'
    exact hv
  · simp [restrictShareMap, hmem] at hi

/-- **Typed robustness-to-consistency bound**: under accurate blaming, an adversary's success
probability in `robustnessExperiment` is at most the success probability of
`toConsistencyAdversary` in `consistencyExperiment`. -/
theorem Scheme.AccurateBlaming.succProbability_robustnessExperiment_le
    {E : Scheme Party PK VK SK M AD C Share} [FinEnum Party] [DecidableEq M]
    (hblame : E.AccurateBlaming)
    (adversary : TypedRobustnessAdversary Party PK VK SK C AD Share) :
    Game.succProbability (ProbComp.eval (E.robustnessExperiment adversary)) ≤
      Game.succProbability (ProbComp.eval
        (E.consistencyExperiment (E.toConsistencyAdversary adversary))) := by
  have hrob : ProbComp.eval (E.robustnessExperiment adversary) =
      (ProbComp.eval E.keyGen).bind fun keys =>
        (ProbComp.eval adversary.chooseCorrupt).bind fun corrupt =>
          if E.threshold ≤ (Finset.univ \ corrupt).card then
            (ProbComp.eval (ProbOracleComp.run (adversary.attack (keys.toView corrupt))
              (typedShareOracle E keys corrupt))).bind fun out =>
              (ProbComp.eval (samplePartyTable (fun i =>
                E.shareDecrypt keys.pk (keys.sk i) out.ciphertext out.associatedData))).bind
                fun honestShares => PMF.pure (E.robustnessWin keys corrupt out honestShares)
          else
            PMF.pure false := by
    rw [Scheme.robustnessExperiment, ProbComp.eval_bind]
    conv_rhs => rw [PMF.bind_comm]
    congr 1
    funext corrupt
    by_cases h : E.threshold ≤ (Finset.univ \ corrupt).card
    · simp only [h, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
    · simp only [h, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]
  have hcon : ProbComp.eval (E.consistencyExperiment (E.toConsistencyAdversary adversary)) =
      (ProbComp.eval E.keyGen).bind fun keys =>
        (ProbComp.eval adversary.chooseCorrupt).bind fun corrupt =>
          (ProbComp.eval (ProbOracleComp.run (adversary.attack (keys.toView corrupt))
            (typedShareOracle E keys corrupt))).bind fun out =>
            (ProbComp.eval (samplePartyTable (fun i =>
              E.shareDecrypt keys.pk (keys.sk i) out.ciphertext out.associatedData))).bind
              fun honestShares =>
                PMF.pure (E.consistencyWin keys
                  ⟨out.ciphertext, out.associatedData,
                    restrictShareMap out.targetSet
                      (fun i => if i ∈ corrupt then out.corruptShares i else some (honestShares i)),
                    shareMap (canonicalSubset E.threshold (Finset.univ \ corrupt))
                      honestShares⟩) := by
    simp only [Scheme.consistencyExperiment, Scheme.toConsistencyAdversary,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [hrob, hcon]
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun keys => ?_
  by_cases hkeys : keys ∈ (ProbComp.eval E.keyGen).support
  · refine mul_le_mul' le_rfl (tsum_le_tsum (α := ℝ≥0∞) fun corrupt => ?_)
    by_cases hthresh : E.threshold ≤ (Finset.univ \ corrupt).card
    · simp only [hthresh, ↓reduceIte, PMF.bind_apply]
      refine mul_le_mul' le_rfl (tsum_le_tsum (α := ℝ≥0∞) fun out => ?_)
      refine mul_le_mul' le_rfl (tsum_le_tsum (α := ℝ≥0∞) fun honestShares => ?_)
      by_cases hhonest : honestShares ∈ (ProbComp.eval (samplePartyTable
          (fun i => E.shareDecrypt keys.pk (keys.sk i) out.ciphertext out.associatedData))).support
      · have hmem : ∀ i, honestShares i ∈
            (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk i)
              out.ciphertext out.associatedData)).support :=
          (mem_support_samplePartyTable_iff _ _).mp hhonest
        have hnoblame : ∀ i, E.shareVerify keys.pk keys.vk i out.ciphertext out.associatedData
            (honestShares i) = true :=
          fun i => hblame keys hkeys i out.ciphertext out.associatedData (honestShares i) (hmem i)
        have hblfalse : decide (∃ i : Party, i ∉ corrupt ∧
            E.shareVerify keys.pk keys.vk i out.ciphertext out.associatedData
              (honestShares i) = false) = false := by
          simp [hnoblame]
        have hrobwin : E.robustnessWin keys corrupt out honestShares = true →
            E.consistencyWin keys
              ⟨out.ciphertext, out.associatedData,
                restrictShareMap out.targetSet
                  (fun i => if i ∈ corrupt then out.corruptShares i else some (honestShares i)),
                shareMap (canonicalSubset E.threshold (Finset.univ \ corrupt)) honestShares⟩ =
              true := by
          intro hw
          simp only [Scheme.robustnessWin, hblfalse, Bool.false_or, Bool.and_eq_true,
            decide_eq_true_eq] at hw
          rcases hw with ⟨⟨hcard, hsub⟩, hne⟩
          have hv₁ := restrictShareMap_validShareMap hcard hsub
          have hv₂ : E.ValidShareMap keys.pk keys.vk out.ciphertext out.associatedData
              (shareMap (canonicalSubset E.threshold (Finset.univ \ corrupt)) honestShares) := by
            rw [E.validShareMap_shareMap_iff]
            exact ⟨card_canonicalSubset_eq E.threshold hthresh, fun i _ => hnoblame i⟩
          simp only [Scheme.consistencyWin, Bool.and_eq_true, decide_eq_true_eq,
            E.validShareMapBool_eq_true_iff]
          exact ⟨⟨hv₁, hv₂⟩, hne⟩
        refine mul_le_mul' le_rfl ?_
        by_cases hw : E.robustnessWin keys corrupt out honestShares = true
        · simp [hw, hrobwin hw]
        · have hne : E.robustnessWin keys corrupt out honestShares = false :=
            Bool.eq_false_iff.mpr hw
          simp [hne]
      · have hzero : (ProbComp.eval (samplePartyTable
            (fun i => E.shareDecrypt keys.pk (keys.sk i)
              out.ciphertext out.associatedData))) honestShares = 0 :=
          not_not.mp ((not_congr (PMF.mem_support_iff _ _)).mp hhonest)
        simp [hzero]
    · simp [hthresh]
  · have hzero : (ProbComp.eval E.keyGen) keys = 0 :=
      not_not.mp ((not_congr (PMF.mem_support_iff _ _)).mp hkeys)
    simp [hzero]

/-- **Exact typed blaming characterization**: `E.AccurateBlaming` holds if and only if no
uncorrupted robustness adversary with empty corruption coalition can cause an honest party to fail
`shareVerify` with positive probability. -/
theorem Scheme.no_honest_blaming_iff_accurateBlaming
    (E : Scheme Party PK VK SK M AD C Share) [FinEnum Party] [DecidableEq M] :
    E.AccurateBlaming ↔
      ∀ (c : C) (d : AD),
        let adv : TypedRobustnessAdversary Party PK VK SK C AD Share :=
          { chooseCorrupt := pure ∅
            attack := fun _ => pure ⟨c, d, fun _ => none, canonicalSubset E.threshold Finset.univ⟩ }
        Game.succProbability (ProbComp.eval (E.robustnessExperiment adv)) = 0 := by
  constructor
  · intro hblame c d adv
    have hcard : E.threshold ≤ (Finset.univ \ (∅ : Finset Party)).card := by
      simpa using E.threshold_le_card
    have hnotmem : true ∉ (ProbComp.eval (E.robustnessExperiment adv)).support := by
      intro hmem
      simp only [Scheme.robustnessExperiment, adv, ProbComp.eval_bind, ProbComp.eval_pure,
        hcard, ↓reduceIte, ProbOracleComp.run_pure, pure_bind, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hmem
      rcases hmem with ⟨keys, hkeys, hs, hhs, hwin⟩
      have hmemhs := (mem_support_samplePartyTable_iff _ _).mp hhs
      have hnoblame : ∀ j, E.shareVerify keys.pk keys.vk j c d (hs j) = true :=
        fun j => hblame keys hkeys j c d (hs j) (hmemhs j)
      have heq : restrictShareMap (canonicalSubset E.threshold Finset.univ)
          (fun j => if j ∈ (∅ : Finset Party) then none else some (hs j)) =
          shareMap (canonicalSubset E.threshold (Finset.univ \ ∅)) hs := by
        funext j
        by_cases hj : j ∈ canonicalSubset E.threshold Finset.univ <;>
          simp [restrictShareMap, shareMap, hj]
      dsimp only [Scheme.robustnessWin] at hwin
      rw [heq] at hwin
      simp only [Finset.notMem_empty, hnoblame, ne_eq, Bool.true_eq_false, not_true_eq_false,
        not_false_eq_true, and_false, exists_false, decide_false, Bool.and_false,
        Bool.or_false] at hwin
    have hzero : (ProbComp.eval (E.robustnessExperiment adv)) true = 0 :=
      not_not.mp ((not_congr (PMF.mem_support_iff _ _)).mp hnotmem)
    simp [Game.succProbability, hzero]
  · intro hno keys hkeys i c d σ hσ
    by_contra hbad
    have hbad' : E.shareVerify keys.pk keys.vk i c d σ = false := Bool.eq_false_iff.mpr hbad
    let adv : TypedRobustnessAdversary Party PK VK SK C AD Share :=
      { chooseCorrupt := pure ∅
        attack := fun _ => pure ⟨c, d, fun _ => none, canonicalSubset E.threshold Finset.univ⟩ }
    have hzero := hno c d
    dsimp only at hzero
    have hcard : E.threshold ≤ (Finset.univ \ (∅ : Finset Party)).card := by
      simpa using E.threshold_le_card
    have hnonempty : ∀ j : Party,
        ∃ s, s ∈ (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk j) c d)).support :=
      fun j => (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk j) c d)).support_nonempty
    choose defaultShare hdefault using hnonempty
    let hs : Party → Share := fun j => if j = i then σ else defaultShare j
    have hhs : hs ∈ (ProbComp.eval (samplePartyTable
        (fun j => E.shareDecrypt keys.pk (keys.sk j) c d))).support := by
      rw [mem_support_samplePartyTable_iff]
      intro j
      by_cases hj : j = i
      · subst hj; simpa [hs] using hσ
      · simpa [hs, hj] using hdefault j
    have hwin : E.robustnessWin keys ∅
        ⟨c, d, fun _ => none, canonicalSubset E.threshold Finset.univ⟩ hs = true := by
      simp only [Scheme.robustnessWin, Finset.notMem_empty, not_false_eq_true, true_and,
        Bool.or_eq_true, decide_eq_true_eq]
      left
      refine ⟨i, ?_⟩
      simp [hs, hbad']
    have hmem : true ∈ (ProbComp.eval (E.robustnessExperiment adv)).support := by
      simp only [Scheme.robustnessExperiment, adv, ProbComp.eval_bind, ProbComp.eval_pure,
        hcard, ↓reduceIte, ProbOracleComp.run_pure, pure_bind,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      exact ⟨keys, hkeys, hs, hhs, hwin.symm⟩
    have hne0 : (ProbComp.eval (E.robustnessExperiment adv)) true ≠ 0 :=
      (PMF.mem_support_iff _ _).mp hmem
    have hpos : 0 < Game.succProbability (ProbComp.eval (E.robustnessExperiment adv)) := by
      rw [Game.succProbability]
      have hne0' : ((ProbComp.eval (E.robustnessExperiment adv)) true).toNNReal ≠ 0 := by
        intro hz
        have htop : (ProbComp.eval (E.robustnessExperiment adv)) true ≠ ⊤ := PMF.apply_ne_top _ _
        exact hne0 ((ENNReal.toNNReal_eq_zero_iff _).mp hz |>.resolve_right htop)
      exact pos_iff_ne_zero.mpr hne0'
    exact absurd hzero (ne_of_gt hpos)

end TypedGames

/-! ### 4. Word-level asymptotic threshold decryption (Attack Games 22.5–22.6,
Definitions 22.12, 22.14, 22.15) -/

section Encodings

/-- Encode a `Finset Party` via its characteristic bit-table `Party → Bool`. -/
@[expose] noncomputable def encFinset (Party : Type) [Fintype Party] [DecidableEq Party] :
    Finset Party ↪ List Bool :=
  (⟨fun S i => decide (i ∈ S), fun S T h => by
    ext i
    have hi := congrFun h i
    simpa using hi⟩ : Finset Party ↪ (Party → Bool)).trans (encPi encBool)

@[simp] theorem encFinset_apply {Party : Type} [Fintype Party] [DecidableEq Party]
    (S : Finset Party) :
    encFinset Party S = encPi encBool (fun i => decide (i ∈ S)) := rfl

/-- Decode a bit word as a `Party` by scanning `FinEnum.toList Party`. -/
@[expose] def decodeParty (Party : Type) [FinEnum Party]
    (w : List Bool) : Option Party :=
  (FinEnum.toList Party).find? (fun i => encFinEnum Party i == w)

@[simp] theorem decodeParty_encFinEnum (Party : Type) [FinEnum Party]
    (i : Party) :
    decodeParty Party (encFinEnum Party i) = some i := by
  have hnodup : (FinEnum.toList Party).Nodup := FinEnum.nodup_toList
  have hmem : i ∈ FinEnum.toList Party := FinEnum.mem_toList i
  have huniq : ∀ j ∈ FinEnum.toList Party, (encFinEnum Party j == encFinEnum Party i) = true →
      j = i := by
    intro j _ hj
    exact (encFinEnum Party).injective (beq_iff_eq.mp hj)
  have hfind : ∃ x, (FinEnum.toList Party).find?
      (fun j => encFinEnum Party j == encFinEnum Party i) = some x ∧ x = i := by
    obtain ⟨x, hx⟩ : ∃ x, (FinEnum.toList Party).find?
        (fun j => encFinEnum Party j == encFinEnum Party i) = some x := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      exact ⟨i, hmem, by simp⟩
    have hxmem := List.mem_of_find?_eq_some hx
    have hxp := List.find?_some hx
    exact ⟨x, hx, huniq x hxmem hxp⟩
  rcases hfind with ⟨x, hx, rfl⟩
  exact hx

theorem computableInPolyTime_decodeParty (Party : Type) [FinEnum Party] :
    ComputableInPolyTime (decodeParty Party) encBits (encOption (encFinEnum Party)) := by
  have htest : ComputableInPolyTime
      (fun p : List Bool × Party => encFinEnum Party p.snd == p.fst)
      (encPair encBits (encFinEnum Party)) encBool := by
    have hleft : ComputableInPolyTime (fun p : List Bool × Party => encFinEnum Party p.snd)
        (encPair encBits (encFinEnum Party)) encBits :=
      ComputableInPolyTime.encoding_comp (ComputableInPolyTime.snd encBits (encFinEnum Party))
    have hright : ComputableInPolyTime (fun p : List Bool × Party => p.fst)
        (encPair encBits (encFinEnum Party)) encBits :=
      ComputableInPolyTime.fst encBits (encFinEnum Party)
    exact (ComputableInPolyTime.decide_eq' hleft hright).of_enc_eq fun p => by
      cases h : encFinEnum Party p.snd == p.fst <;> simp_all [beq_iff_eq]
  exact ComputableInPolyTime.findWithInput
    (ComputableInPolyTime.const (FinEnum.toList Party)) htest

@[fun_prop]
theorem computableInPolyTime_mem_encFinset {Party : Type} [Fintype Party] [DecidableEq Party]
    {γ : Type} {encIn : γ ↪ List Bool} {S : γ → Finset Party} {i : γ → Party}
    {encP : Party ↪ List Bool}
    (hS : ComputableInPolyTime S encIn (encFinset Party))
    (hi : ComputableInPolyTime i encIn encP) :
    ComputableInPolyTime (fun a => decide (i a ∈ S a)) encIn encBool := by
  have hS' : ComputableInPolyTime (fun a j => decide (j ∈ S a)) encIn (encPi encBool) :=
    hS.of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.pi_apply' hS' hi

@[fun_prop]
theorem computableInPolyTime_card_encFinset {Party : Type} [Fintype Party] [DecidableEq Party]
    [FinEnum Party] :
    ComputableInPolyTime (Finset.card (α := Party)) (encFinset Party) encUnary := by
  have hlen : ∀ S : Finset Party,
      S.card = ((FinEnum.toList Party).filter (fun i => decide (i ∈ S))).length := by
    intro S
    have hnodup : ((FinEnum.toList Party).filter (fun i => decide (i ∈ S))).Nodup :=
      (FinEnum.nodup_toList).filter _
    have hset : ((FinEnum.toList Party).filter (fun i => decide (i ∈ S))).toFinset = S := by
      ext i
      simp [FinEnum.mem_toList]
    conv_lhs => rw [← hset]
    rw [List.toFinset_card_of_nodup hnodup]
  have hfilt : ComputableInPolyTime
      (fun S : Finset Party => (FinEnum.toList Party).filter (fun i => decide (i ∈ S)))
      (encFinset Party) (encList (encFinEnum Party)) := by
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.const (FinEnum.toList Party)) ?_
    exact computableInPolyTime_mem_encFinset
      (ComputableInPolyTime.fst (encFinset Party) (encFinEnum Party))
      (ComputableInPolyTime.snd (encFinset Party) (encFinEnum Party))
  exact ((ComputableInPolyTime.length_list (encFinEnum Party)).comp hfilt).of_enc_eq fun S => by
    simp only [Function.comp_apply, hlen S]

@[fun_prop]
theorem computableInPolyTime_sdiff_univ_encFinset {Party : Type} [Fintype Party]
    [DecidableEq Party] :
    ComputableInPolyTime (fun S : Finset Party => Finset.univ \ S)
      (encFinset Party) (encFinset Party) := by
  have hpi : ComputableInPolyTime
      (fun S : Finset Party => fun i : Party => decide (i ∈ Finset.univ \ S))
      (encFinset Party) (encPi encBool) := by
    refine ComputableInPolyTime.pi fun i => ?_
    have hm := computableInPolyTime_mem_encFinset
      (@ComputableInPolyTime.id' (Finset Party) (encFinset Party))
      (ComputableInPolyTime.const i (encIn := encFinset Party) (encOut := encFinite Party))
    exact (ComputableInPolyTime.bool_not.comp hm).of_enc_eq fun S => by simp
  exact hpi.of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_canonicalSubset {Party : Type} [Fintype Party] [DecidableEq Party]
    [FinEnum Party] :
    ComputableInPolyTime (fun p : ℕ × Finset Party => canonicalSubset p.fst p.snd)
      (encPair encUnary (encFinset Party)) (encFinset Party) := by
  let takeList (p : ℕ × Finset Party) : List Party :=
    ((FinEnum.toList Party).filter (fun i => decide (i ∈ p.snd))).take p.fst
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × Finset Party => (FinEnum.toList Party).filter (fun i => decide (i ∈ p.snd)))
      (encPair encUnary (encFinset Party)) (encList (encFinEnum Party)) := by
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.const (FinEnum.toList Party)) ?_
    exact computableInPolyTime_mem_encFinset
      ((ComputableInPolyTime.fst (encPair encUnary (encFinset Party)) (encFinEnum Party)).snd')
      (ComputableInPolyTime.snd (encPair encUnary (encFinset Party)) (encFinEnum Party))
  have htake : ComputableInPolyTime takeList (encPair encUnary (encFinset Party))
      (encList (encFinEnum Party)) := by
    exact (ComputableInPolyTime.takeUnary (encFinEnum Party)).comp
      (hfilt.prod (ComputableInPolyTime.fst encUnary (encFinset Party)))
  have hpi : ComputableInPolyTime
      (fun p : ℕ × Finset Party => fun i : Party => decide (i ∈ canonicalSubset p.fst p.snd))
      (encPair encUnary (encFinset Party)) (encPi encBool) := by
    refine ComputableInPolyTime.pi fun i => ?_
    have hany : ComputableInPolyTime
        (fun p : ℕ × Finset Party => (takeList p).any (fun j => decide (j = i)))
        (encPair encUnary (encFinset Party)) encBool := by
      refine ComputableInPolyTime.anyWithInput htake ?_
      exact ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.snd (encPair encUnary (encFinset Party)) (encFinEnum Party))
        (ComputableInPolyTime.const i)
    exact hany.of_enc_eq fun p => congrArg encBool (by
      rw [Bool.eq_iff_iff]
      simp [canonicalSubset, takeList])
  exact hpi.of_enc_eq fun _ => rfl

/-- Bit-string encoding of `KeyMaterial Party (List Bool) (List Bool) (List Bool)`. -/
@[expose] noncomputable def encKeyMaterial (Party : Type) [Fintype Party] :
    KeyMaterial Party (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  (⟨fun k => (k.pk, k.vk, k.sk), fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h
    rcases h with ⟨hpk, hvk, hsk⟩; subst hpk hvk hsk; rfl⟩ :
    KeyMaterial Party (List Bool) (List Bool) (List Bool) ↪
      List Bool × List Bool × (Party → List Bool)).trans
    (encPair encBits (encPair encBits (encPi encBits)))

private theorem computableInPolyTime_keyMaterial_unpack {Party : Type} [Fintype Party] :
    ComputableInPolyTime
      (fun k : KeyMaterial Party (List Bool) (List Bool) (List Bool) => (k.pk, k.vk, k.sk))
      (encKeyMaterial Party) (encPair encBits (encPair encBits (encPi encBits))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_keyMaterial_pk {Party : Type} [Fintype Party] :
    ComputableInPolyTime
      (KeyMaterial.pk : KeyMaterial Party (List Bool) (List Bool) (List Bool) → List Bool)
      (encKeyMaterial Party) encBits :=
  (computableInPolyTime_keyMaterial_unpack (Party := Party)).fst'

@[fun_prop]
theorem computableInPolyTime_keyMaterial_vk {Party : Type} [Fintype Party] :
    ComputableInPolyTime
      (KeyMaterial.vk : KeyMaterial Party (List Bool) (List Bool) (List Bool) → List Bool)
      (encKeyMaterial Party) encBits :=
  (computableInPolyTime_keyMaterial_unpack (Party := Party)).snd'.fst'

@[fun_prop]
theorem computableInPolyTime_keyMaterial_sk {Party : Type} [Fintype Party] :
    ComputableInPolyTime
      (KeyMaterial.sk : KeyMaterial Party (List Bool) (List Bool) (List Bool) → Party → List Bool)
      (encKeyMaterial Party) (encPi encBits) :=
  (computableInPolyTime_keyMaterial_unpack (Party := Party)).snd'.snd'

/-- Bit-string encoding of a party-indexed table of optional bit strings. -/
noncomputable abbrev encPartyOptionWords (Party : Type) [Fintype Party] :
    (Party → Option (List Bool)) ↪ List Bool :=
  encPi (encOption encBits)

/-- Bit-string encoding of `KeyView Party (List Bool) (List Bool) (List Bool)`. -/
@[expose] noncomputable def encKeyView (Party : Type) [Fintype Party] :
    KeyView Party (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  (⟨fun v => (v.pk, v.vk, v.corruptKeys), fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h
    rcases h with ⟨hpk, hvk, hck⟩; subst hpk hvk hck; rfl⟩ :
    KeyView Party (List Bool) (List Bool) (List Bool) ↪
      List Bool × List Bool × (Party → Option (List Bool))).trans
    (encPair encBits (encPair encBits (encPartyOptionWords Party)))

@[fun_prop]
theorem computableInPolyTime_keyView_pk {Party : Type} [Fintype Party] :
    ComputableInPolyTime
      (KeyView.pk : KeyView Party (List Bool) (List Bool) (List Bool) → List Bool)
      (encKeyView Party) encBits :=
  (ComputableInPolyTime.of_eq
    (f := fun v : KeyView Party (List Bool) (List Bool) (List Bool) => (v.pk, v.vk, v.corruptKeys))
    (encIn := encKeyView Party)
    (encOut := encPair encBits (encPair encBits (encPartyOptionWords Party)))
    fun _ => rfl).fst'

@[fun_prop]
theorem computableInPolyTime_keyView_mk {Party : Type} [Fintype Party] {γ : Type}
    {encIn : γ ↪ List Bool} {pk vk : γ → List Bool} {ck : γ → Party → Option (List Bool)}
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hvk : ComputableInPolyTime vk encIn encBits)
    (hck : ComputableInPolyTime ck encIn (encPartyOptionWords Party)) :
    ComputableInPolyTime
      (fun a => (⟨pk a, vk a, ck a⟩ : KeyView Party (List Bool) (List Bool) (List Bool)))
      encIn (encKeyView Party) :=
  (hpk.prod (hvk.prod hck)).of_enc_eq fun _ => rfl

/-- Bit-string encoding of `ConsistencyOut Party (List Bool) (List Bool) (List Bool)`. -/
@[expose] noncomputable def encConsistencyOut (Party : Type) [Fintype Party] :
    ConsistencyOut Party (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  (⟨fun o => (o.ciphertext, o.associatedData, o.shares₁, o.shares₂), fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h
    rcases h with ⟨hc, hd, hs₁, hs₂⟩; subst hc hd hs₁ hs₂; rfl⟩ :
    ConsistencyOut Party (List Bool) (List Bool) (List Bool) ↪
      List Bool × List Bool × (Party → Option (List Bool)) × (Party → Option (List Bool))).trans
    (encPair encBits (encPair encBits
      (encPair (encPartyOptionWords Party) (encPartyOptionWords Party))))

@[fun_prop]
theorem computableInPolyTime_consistencyOut_mk {Party : Type} [Fintype Party] {γ : Type}
    {encIn : γ ↪ List Bool} {c d : γ → List Bool}
    {s₁ s₂ : γ → Party → Option (List Bool)}
    (hc : ComputableInPolyTime c encIn encBits)
    (hd : ComputableInPolyTime d encIn encBits)
    (hs₁ : ComputableInPolyTime s₁ encIn (encPartyOptionWords Party))
    (hs₂ : ComputableInPolyTime s₂ encIn (encPartyOptionWords Party)) :
    ComputableInPolyTime
      (fun a => (⟨c a, d a, s₁ a, s₂ a⟩ : ConsistencyOut Party (List Bool) (List Bool) (List Bool)))
      encIn (encConsistencyOut Party) :=
  (hc.prod (hd.prod (hs₁.prod hs₂))).of_enc_eq fun _ => rfl

/-- Bit-string encoding of `RobustnessOut Party (List Bool) (List Bool) (List Bool)`. -/
@[expose] noncomputable def encRobustnessOut (Party : Type) [Fintype Party] [DecidableEq Party] :
    RobustnessOut Party (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  (⟨fun o => (o.ciphertext, o.associatedData, o.corruptShares, o.targetSet), fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h
    rcases h with ⟨hc, hd, hcs, hts⟩; subst hc hd hcs hts; rfl⟩ :
    RobustnessOut Party (List Bool) (List Bool) (List Bool) ↪
      List Bool × List Bool × (Party → Option (List Bool)) × Finset Party).trans
    (encPair encBits (encPair encBits
      (encPair (encPartyOptionWords Party) (encFinset Party))))

private theorem computableInPolyTime_robustnessOut_unpack {Party : Type} [Fintype Party]
    [DecidableEq Party] :
    ComputableInPolyTime
      (fun o : RobustnessOut Party (List Bool) (List Bool) (List Bool) =>
        (o.ciphertext, o.associatedData, o.corruptShares, o.targetSet))
      (encRobustnessOut Party)
      (encPair encBits (encPair encBits
        (encPair (encPartyOptionWords Party) (encFinset Party)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_robustnessOut_ciphertext {Party : Type} [Fintype Party]
    [DecidableEq Party] :
    ComputableInPolyTime
      (RobustnessOut.ciphertext :
        RobustnessOut Party (List Bool) (List Bool) (List Bool) → List Bool)
      (encRobustnessOut Party) encBits :=
  (computableInPolyTime_robustnessOut_unpack (Party := Party)).fst'

@[fun_prop]
theorem computableInPolyTime_robustnessOut_associatedData {Party : Type} [Fintype Party]
    [DecidableEq Party] :
    ComputableInPolyTime
      (RobustnessOut.associatedData :
        RobustnessOut Party (List Bool) (List Bool) (List Bool) → List Bool)
      (encRobustnessOut Party) encBits :=
  (computableInPolyTime_robustnessOut_unpack (Party := Party)).snd'.fst'

@[fun_prop]
theorem computableInPolyTime_robustnessOut_corruptShares {Party : Type} [Fintype Party]
    [DecidableEq Party] :
    ComputableInPolyTime
      (RobustnessOut.corruptShares :
        RobustnessOut Party (List Bool) (List Bool) (List Bool) → Party → Option (List Bool))
      (encRobustnessOut Party) (encPartyOptionWords Party) :=
  (computableInPolyTime_robustnessOut_unpack (Party := Party)).snd'.snd'.fst'

@[fun_prop]
theorem computableInPolyTime_robustnessOut_targetSet {Party : Type} [Fintype Party]
    [DecidableEq Party] :
    ComputableInPolyTime
      (RobustnessOut.targetSet :
        RobustnessOut Party (List Bool) (List Bool) (List Bool) → Finset Party)
      (encRobustnessOut Party) (encFinset Party) :=
  (computableInPolyTime_robustnessOut_unpack (Party := Party)).snd'.snd'.snd'

end Encodings

/-! ### 5. Word-level scheme families, Attack Game 22.5, Definitions 22.12, 22.14, 22.15 -/

section Asymptotic

variable {Party : Type} [Fintype Party] [DecidableEq Party]

/-- A word-level threshold decryption scheme at a single security parameter. -/
abbrev WordScheme (Party : Type) [Fintype Party] [DecidableEq Party] : Type :=
  Scheme Party (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

/-- A family of word-level threshold decryption schemes indexed by security parameter `n : ℕ`. -/
abbrev WordSchemeFamily (Party : Type) [Fintype Party] [DecidableEq Party] : Type :=
  ℕ → WordScheme Party

/-- Oracle operation channels in Attack Game 22.5 ([BonehShoup2023]): encryption challenge queries
`.encrypt` and partial decryption share queries `.shareDecrypt`. -/
inductive ThresholdCCAOp where
  /-- Left-or-right challenge encryption query `(m₀, m₁, d)`. -/
  | encrypt
  /-- Partial decryption query `(i, c, d)`. -/
  | shareDecrypt
  deriving DecidableEq, Repr

instance : FinEnum ThresholdCCAOp :=
  FinEnum.ofList [.encrypt, .shareDecrypt] (by rintro (_ | _) <;> decide)

/-- Adaptive threshold AD-only CCA adversary ([BonehShoup2023], Attack Game 22.5): chooses a
static corrupted coalition `corrupt`, then receives `(pk, vk, corruptKeys)` and interacts with
`ThresholdCCAOp` oracle before outputting a bit. -/
structure CCAADAdversary (Party : Type) [Fintype Party] [DecidableEq Party] where
  /-- Static choice of corrupted parties. -/
  chooseCorrupt : ℕ → ProbComp (Finset Party)
  /-- Adaptive distinguishing phase with encryption and partial-decryption oracle access. -/
  attack : ℕ → KeyView Party (List Bool) (List Bool) (List Bool) →
    WordOracleComp ThresholdCCAOp Bool

/-- Uniform strict PPT admissibility for `CCAADAdversary`. -/
structure CCAADAdversary.IsPPT (adversary : CCAADAdversary Party) : Prop where
  /-- Corruption selection is uniform strict PPT in `n`. -/
  chooseCorrupt : IsPPTOn encUnary (encFinset Party) adversary.chooseCorrupt
  /-- Attack phase is uniform strict oracle PPT in `(n, view)`. -/
  attack : IsOraclePPTOn (encPair encUnary (encKeyView Party)) encBool
    (fun p => adversary.attack p.fst p.snd)

/-- Challenger state for Attack Game 22.5 tracking associated data used in encryption queries and
partial decryption queries so they remain disjoint. -/
structure CCAADState where
  /-- Associated data values submitted in valid `.encrypt` queries so far. -/
  encADs : List (List Bool)
  /-- Associated data values submitted in valid `.shareDecrypt` queries so far. -/
  decADs : List (List Bool)
  deriving DecidableEq, Repr

/-- Stateful oracle handler for Attack Game 22.5 ([BonehShoup2023]):
* `.encrypt`: decodes `(m₀, m₁, d)` via `undelimit`/`dropDelimited`; if `valid m₀ m₁` and
  `d ∉ decADs`,
  records `d` in `encADs`, encrypts `if bit then m₁ else m₀` under `d`, and returns
  `encOption encBits (some ct)`; otherwise returns `[]`.
* `.shareDecrypt`: decodes `(partyWord, c, d)`; if `partyWord` decodes to `some i` with
  `i ∉ corrupt` and `d ∉ encADs`, records `d` in `decADs`, runs
  `E.shareDecrypt keys.pk (keys.sk i) c d`, and returns `encOption encBits (some σ)`; otherwise
  returns `[]`. -/
@[expose] def ccaADOracle [FinEnum Party] (E : WordScheme Party)
    (keys : KeyMaterial Party (List Bool) (List Bool) (List Bool))
    (corrupt : Finset Party) (valid : List Bool → List Bool → Bool) (bit : Bool)
    (request : ThresholdCCAOp × List Bool) : StateT CCAADState ProbComp (List Bool) :=
  fun state =>
    match request.fst with
    | .encrypt =>
      let m₀ := undelimit request.snd
      let rest := dropDelimited request.snd
      let m₁ := undelimit rest
      let d := dropDelimited rest
      if valid m₀ m₁ && !(state.decADs.contains d) then do
        let ct ← E.encrypt keys.pk (if bit then m₁ else m₀) d
        return (encOption encBits (some ct), { state with encADs := d :: state.encADs })
      else
        return ([], state)
    | .shareDecrypt =>
      let partyWord := undelimit request.snd
      let rest := dropDelimited request.snd
      let c := undelimit rest
      let d := dropDelimited rest
      match decodeParty Party partyWord with
      | none => return ([], state)
      | some i =>
        if !(decide (i ∈ corrupt)) && !(state.encADs.contains d) then do
          let σ ← E.shareDecrypt keys.pk (keys.sk i) c d
          return (encOption encBits (some σ), { state with decADs := d :: state.decADs })
        else
          return ([], state)

/-- **Attack Game 22.5** (Threshold AD-only CCA experiment, [BonehShoup2023]):
samples `corrupt ← adversary.chooseCorrupt n`, checks `corrupt.card < (F n).threshold` (returning
`false` in both worlds otherwise), runs `keyGen`, hands `keys.toView corrupt` to `adversary.attack`
against `ccaADOracle`, and outputs the adversary's bit. -/
@[expose] noncomputable def ccaADGameOn [FinEnum Party] (F : WordSchemeFamily Party)
    (valid : ℕ → List Bool → List Bool → Bool) (adversary : CCAADAdversary Party)
    (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let corrupt ← adversary.chooseCorrupt n
  if corrupt.card < (F n).threshold then
    let keys ← (F n).keyGen
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ccaADOracle (F n) keys corrupt (valid n) bit))
      (adversary.attack n (keys.toView corrupt))).run { encADs := [], decADs := [] }
    return out.fst
  else
    return false

/-- Unrestricted Attack Game 22.5 (`valid := fun _ _ _ => true`). -/
noncomputable abbrev ccaADGame [FinEnum Party] (F : WordSchemeFamily Party)
    (adversary : CCAADAdversary Party) (bit : Bool) (n : ℕ) : ProbComp Bool :=
  ccaADGameOn F (fun _ _ _ => true) adversary bit n

/-- **Definition 22.12** (Threshold AD-only CCA security with admissibility predicate `valid`,
[BonehShoup2023]). -/
@[expose] def WordSchemeFamily.ThresholdCCAADSecureOn [FinEnum Party] (F : WordSchemeFamily Party)
    (valid : ℕ → List Bool → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (ccaADGameOn F valid adversary false n))
    (fun adversary n => ProbComp.eval (ccaADGameOn F valid adversary true n))
    (CCAADAdversary.IsPPT (Party := Party))

/-- Unrestricted threshold AD-only CCA security (`valid := fun _ _ _ => true`). -/
abbrev WordSchemeFamily.ThresholdCCAADSecure [FinEnum Party] (F : WordSchemeFamily Party) : Prop :=
  F.ThresholdCCAADSecureOn (fun _ _ _ => true)

/-- Standard equal-length threshold AD-only CCA security (`m₀.length == m₁.length`). -/
abbrev WordSchemeFamily.WordThresholdCCAADSecure [FinEnum Party] (F : WordSchemeFamily Party) :
    Prop :=
  F.ThresholdCCAADSecureOn (fun _ m₀ m₁ => m₀.length == m₁.length)

/-- Refutation helper for Definition 22.12: exhibiting a single PPT `CCAADAdversary` with positive
constant lower bound on advantage refutes `ThresholdCCAADSecureOn`. -/
theorem WordSchemeFamily.not_thresholdCCAADSecureOn_of_le_advantage [FinEnum Party]
    {F : WordSchemeFamily Party} {valid : ℕ → List Bool → List Bool → Bool}
    {c : ℝ≥0} (hc : c ≠ 0) (adversary : CCAADAdversary Party) (hA : adversary.IsPPT)
    (hadv : ∀ n, c ≤ Game.advantage
      (ProbComp.eval (ccaADGameOn F valid adversary false n))
      (ProbComp.eval (ccaADGameOn F valid adversary true n))) :
    ¬ F.ThresholdCCAADSecureOn valid := by
  intro hsec
  exact not_negligible_const hc (negligible_of_le (hsec adversary hA) hadv)

/-! #### Threshold CPA specialization & embedding into Attack Game 22.5 -/

/-- First-stage output of a threshold CPA adversary: challenge pair `(m₀, m₁)`, associated data,
and saved state. -/
structure CPAChoice where
  /-- Left challenge plaintext. -/
  m₀ : List Bool
  /-- Right challenge plaintext. -/
  m₁ : List Bool
  /-- Challenge associated data. -/
  associatedData : List Bool
  /-- Saved state passed to the guessing stage. -/
  state : List Bool

/-- Bit-string encoding of `CPAChoice`. -/
@[expose] def encCPAChoice : CPAChoice ↪ List Bool :=
  (⟨fun c => (c.m₀, c.m₁, c.associatedData, c.state), fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h
    rcases h with ⟨h₀, h₁, hd, hs⟩; subst h₀ h₁ hd hs; rfl⟩ :
    CPAChoice ↪ List Bool × List Bool × List Bool × List Bool).trans
    (encPair encBits (encPair encBits (encPair encBits encBits)))

private theorem computableInPolyTime_cpaChoice_unpack :
    ComputableInPolyTime (fun c : CPAChoice => (c.m₀, c.m₁, c.associatedData, c.state))
      encCPAChoice (encPair encBits (encPair encBits (encPair encBits encBits))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_cpaChoice_m₀ :
    ComputableInPolyTime CPAChoice.m₀ encCPAChoice encBits :=
  computableInPolyTime_cpaChoice_unpack.fst'

@[fun_prop]
theorem computableInPolyTime_cpaChoice_m₁ :
    ComputableInPolyTime CPAChoice.m₁ encCPAChoice encBits :=
  computableInPolyTime_cpaChoice_unpack.snd'.fst'

@[fun_prop]
theorem computableInPolyTime_cpaChoice_associatedData :
    ComputableInPolyTime CPAChoice.associatedData encCPAChoice encBits :=
  computableInPolyTime_cpaChoice_unpack.snd'.snd'.fst'

@[fun_prop]
theorem computableInPolyTime_cpaChoice_state :
    ComputableInPolyTime CPAChoice.state encCPAChoice encBits :=
  computableInPolyTime_cpaChoice_unpack.snd'.snd'.snd'

/-- Threshold chosen-plaintext adversary (0 partial decryption queries, single challenge). -/
structure ThresholdCPAAdversary (Party : Type) [Fintype Party] [DecidableEq Party] where
  /-- Static choice of corrupted parties. -/
  chooseCorrupt : ℕ → ProbComp (Finset Party)
  /-- Choose challenge pair, associated data, and saved state given `(n, view)`. -/
  choose : ℕ → KeyView Party (List Bool) (List Bool) (List Bool) → ProbComp CPAChoice
  /-- Output distinguishing bit given `(n, state, ct)`. -/
  guess : ℕ → List Bool → List Bool → ProbComp Bool

/-- Uniform strict PPT admissibility for `ThresholdCPAAdversary`. -/
structure ThresholdCPAAdversary.IsPPT (adversary : ThresholdCPAAdversary Party) : Prop where
  /-- Corruption selection is uniform strict PPT. -/
  chooseCorrupt : IsPPTOn encUnary (encFinset Party) adversary.chooseCorrupt
  /-- Challenge selection is uniform strict PPT. -/
  choose : IsPPTOn (encPair encUnary (encKeyView Party)) encCPAChoice
    (fun p => adversary.choose p.fst p.snd)
  /-- Guessing stage is uniform strict PPT. -/
  guess : IsPPTOn (encPair encUnary (encPair encBits encBits)) encBool
    (fun ⟨n, state, ct⟩ => adversary.guess n state ct)

/-- Single-challenge threshold CPA experiment (no partial decryption oracle). -/
@[expose] def cpaGameOn (F : WordSchemeFamily Party)
    (valid : ℕ → List Bool → List Bool → Bool) (adversary : ThresholdCPAAdversary Party)
    (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let corrupt ← adversary.chooseCorrupt n
  if corrupt.card < (F n).threshold then
    let keys ← (F n).keyGen
    let choice ← adversary.choose n (keys.toView corrupt)
    if valid n choice.m₀ choice.m₁ then
      let ct ← (F n).encrypt keys.pk (if bit then choice.m₁ else choice.m₀) choice.associatedData
      adversary.guess n choice.state ct
    else
      return false
  else
    return false

/-- Threshold CPA security with challenge admissibility predicate `valid`. -/
@[expose] def WordSchemeFamily.ThresholdCPASecureOn (F : WordSchemeFamily Party)
    (valid : ℕ → List Bool → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (cpaGameOn F valid adversary false n))
    (fun adversary n => ProbComp.eval (cpaGameOn F valid adversary true n))
    (ThresholdCPAAdversary.IsPPT (Party := Party))

/-- Polynomial prefix length bound used by `ThresholdCPAAdversary.toCCAADAdversary` to read the
full challenge ciphertext reply from the `.encrypt` oracle under strict oracle PPT. -/
@[expose] def cpaReplyLimit (c d n pkLen m₀Len m₁Len adLen : ℕ) : ℕ :=
  c * (2 * n + 2 * pkLen + 2 * (m₀Len + m₁Len) + 2 * adLen + 20) ^ d + 1

/-- Embed a 0-decryption-query `ThresholdCPAAdversary` as a single-`.encrypt`-query
`CCAADAdversary`, taking polynomial reply-length parameters `(c, d)` from `encrypt`. -/
@[expose] noncomputable def ThresholdCPAAdversary.toCCAADAdversary
    (adversary : ThresholdCPAAdversary Party) (c d : ℕ) : CCAADAdversary Party where
  chooseCorrupt := adversary.chooseCorrupt
  attack n view := do
    let choice ← ProbOracleComp.sample (adversary.choose n view)
    let ctOpt ← List.take
      (cpaReplyLimit c d n view.pk.length choice.m₀.length choice.m₁.length
        choice.associatedData.length) <$>
      ProbOracleComp.query (spec := fun _ : ThresholdCCAOp × List Bool => List Bool)
        (.encrypt, encPair encBits (encPair encBits encBits)
          (choice.m₀, choice.m₁, choice.associatedData))
    if ctOpt.isEmpty then
      return false
    else
      ProbOracleComp.sample (adversary.guess n choice.state ctOpt.tail)

theorem ThresholdCPAAdversary.IsPPT.toCCAADAdversary
    {adversary : ThresholdCPAAdversary Party} (hA : adversary.IsPPT) (c d : ℕ) :
    (adversary.toCCAADAdversary c d).IsPPT := by
  refine ⟨hA.chooseCorrupt, ?_⟩
  have hchoose : IsOraclePPTOn (Operation := ThresholdCCAOp)
      (encPair encUnary (encKeyView Party)) encCPAChoice
      (fun p => ProbOracleComp.sample (adversary.choose p.fst p.snd)) :=
    hA.choose.isOraclePPTOn
  have hpayload : ComputableInPolyTime
      (fun p : (ℕ × KeyView Party (List Bool) (List Bool) (List Bool)) × CPAChoice =>
        encPair encBits (encPair encBits encBits)
          (p.snd.m₀, p.snd.m₁, p.snd.associatedData))
      (encPair (encPair encUnary (encKeyView Party)) encCPAChoice) encBits := by
    have hc := ComputableInPolyTime.snd (encPair encUnary (encKeyView Party)) encCPAChoice
    exact ComputableInPolyTime.encoding_comp
      ((computableInPolyTime_cpaChoice_m₀.comp hc).prod
        ((computableInPolyTime_cpaChoice_m₁.comp hc).prod
          (computableInPolyTime_cpaChoice_associatedData.comp hc)))
  have hlimit : ComputableInPolyTime
      (fun p : (ℕ × KeyView Party (List Bool) (List Bool) (List Bool)) × CPAChoice =>
        cpaReplyLimit c d p.fst.fst p.fst.snd.pk.length p.snd.m₀.length p.snd.m₁.length
          p.snd.associatedData.length)
      (encPair (encPair encUnary (encKeyView Party)) encCPAChoice) encUnary := by
    have hp1 := ComputableInPolyTime.fst (encPair encUnary (encKeyView Party)) encCPAChoice
    have hc := ComputableInPolyTime.snd (encPair encUnary (encKeyView Party)) encCPAChoice
    have hn := hp1.fst'
    have hpk := ComputableInPolyTime.length_bits.comp
      (computableInPolyTime_keyView_pk.comp hp1.snd')
    have hm₀ := ComputableInPolyTime.length_bits.comp (computableInPolyTime_cpaChoice_m₀.comp hc)
    have hm₁ := ComputableInPolyTime.length_bits.comp (computableInPolyTime_cpaChoice_m₁.comp hc)
    have had := ComputableInPolyTime.length_bits.comp
      (computableInPolyTime_cpaChoice_associatedData.comp hc)
    dsimp only [cpaReplyLimit]
    fun_prop
  have hquery : IsOraclePPTOn (Operation := ThresholdCCAOp)
      (encPair (encPair encUnary (encKeyView Party)) encCPAChoice) encBits
      (fun p => List.take
        (cpaReplyLimit c d p.fst.fst p.fst.snd.pk.length p.snd.m₀.length p.snd.m₁.length
          p.snd.associatedData.length) <$>
        ProbOracleComp.query (spec := fun _ : ThresholdCCAOp × List Bool => List Bool)
          (ThresholdCCAOp.encrypt, encPair encBits (encPair encBits encBits)
            (p.snd.m₀, p.snd.m₁, p.snd.associatedData))) :=
    IsOraclePPTOn.query_take ThresholdCCAOp.encrypt hpayload hlimit
  have hguess : IsOraclePPTOn (Operation := ThresholdCCAOp)
      (encPair (encPair (encPair encUnary (encKeyView Party)) encCPAChoice) encBits) encBool
      (fun p => if p.snd.isEmpty then return false
        else ProbOracleComp.sample (adversary.guess p.fst.fst.fst p.fst.snd.state p.snd.tail)) := by
    have hp2bits := ComputableInPolyTime.bitsToList.comp
      (ComputableInPolyTime.snd
        (encPair (encPair encUnary (encKeyView Party)) encCPAChoice) encBits)
    have hcond : ComputableInPolyTime
        (fun p : ((ℕ × KeyView Party (List Bool) (List Bool) (List Bool)) × CPAChoice) ×
            List Bool =>
          p.snd.isEmpty)
        (encPair (encPair (encPair encUnary (encKeyView Party)) encCPAChoice) encBits) encBool :=
      (ComputableInPolyTime.listIsEmpty' encBool).comp hp2bits
    have hfalse : IsOraclePPTOn (Operation := ThresholdCCAOp)
        (encPair (encPair (encPair encUnary (encKeyView Party)) encCPAChoice) encBits) encBool
        (fun _ => return false) :=
      (ComputableInPolyTime.const false).isPPTOn.isOraclePPTOn
    have htrue : IsOraclePPTOn (Operation := ThresholdCCAOp)
        (encPair (encPair (encPair encUnary (encKeyView Party)) encCPAChoice) encBits) encBool
        (fun p => ProbOracleComp.sample
          (adversary.guess p.fst.fst.fst p.fst.snd.state p.snd.tail)) := by
      have hp : ComputableInPolyTime
          (fun p : ((ℕ × KeyView Party (List Bool) (List Bool) (List Bool)) × CPAChoice) ×
              List Bool =>
            (p.fst.fst.fst, p.fst.snd.state, p.snd.tail))
          (encPair (encPair (encPair encUnary (encKeyView Party)) encCPAChoice) encBits)
          (encPair encUnary (encPair encBits encBits)) := by
        have h1 := ComputableInPolyTime.fst encUnary (encKeyView Party)
        have htop := ComputableInPolyTime.fst
          (encPair encUnary (encKeyView Party)) encCPAChoice
        have hp1 := ComputableInPolyTime.fst
          (encPair (encPair encUnary (encKeyView Party)) encCPAChoice) encBits
        have hn := h1.comp (htop.comp hp1)
        have hst := computableInPolyTime_cpaChoice_state.comp
          ((ComputableInPolyTime.snd (encPair encUnary (encKeyView Party)) encCPAChoice).comp hp1)
        have htail := ComputableInPolyTime.listToBits.comp
          ((ComputableInPolyTime.listTail encBool).comp hp2bits)
        exact hn.prod (hst.prod htail)
      exact (hA.guess.preprocess hp).isOraclePPTOn
    exact IsOraclePPTOn.ite hcond hfalse htrue
  exact IsOraclePPTOn.bind_pair hchoose (IsOraclePPTOn.bind_pair hquery hguess)

/-- Input encoding for `WordScheme.encrypt`: `(1ⁿ, pk, m, d)`. -/
@[expose] def encEncryptInput : ℕ × List Bool × List Bool × List Bool ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair encBits encBits))

theorem eval_ccaADGameOn_toCCAADAdversary [FinEnum Party]
    (F : WordSchemeFamily Party) (valid : ℕ → List Bool → List Bool → Bool)
    (adversary : ThresholdCPAAdversary Party) (bit : Bool) (n : ℕ)
    {c d : ℕ}
    (hlen : ∀ (k : ℕ) (pk m ad ct : List Bool),
      ct ∈ (ProbComp.eval ((F k).encrypt pk m ad)).support →
      ct.length ≤ c * ((encEncryptInput (k, pk, m, ad)).length + 1) ^ d) :
    ProbComp.eval (ccaADGameOn F valid (adversary.toCCAADAdversary c d) bit n) =
      ProbComp.eval (cpaGameOn F valid adversary bit n) := by
  simp only [ccaADGameOn, cpaGameOn, ThresholdCPAAdversary.toCCAADAdversary, ProbComp.eval_bind]
  congr 1
  funext corrupt
  by_cases hcard : corrupt.card < (F n).threshold
  · simp only [hcard, ↓reduceIte, ProbComp.eval_bind]
    congr 1
    funext keys
    simp only [runWith_norm, pmf_norm, ccaADOracle, undelimit_delimit_append,
      dropDelimited_delimit_append,
      encPair_apply, encBits_apply, List.contains_nil, Bool.not_false, Bool.and_true]
    congr 1
    funext choice
    by_cases hv : valid n choice.m₀ choice.m₁ = true
    · simp only [hv, ↓reduceIte, runWith_norm, pmf_norm]
      ext out
      simp only [PMF.bind_apply]
      refine tsum_congr fun ct => ?_
      by_cases hct : ct ∈ (ProbComp.eval ((F n).encrypt keys.pk
          (if bit then choice.m₁ else choice.m₀) choice.associatedData)).support
      · have hctlen := hlen n keys.pk (if bit then choice.m₁ else choice.m₀)
          choice.associatedData ct hct
        have hsize : (encEncryptInput (n, keys.pk, (if bit then choice.m₁ else choice.m₀),
            choice.associatedData)).length + 1 ≤
            2 * n + 2 * keys.pk.length + 2 * (choice.m₀.length + choice.m₁.length) +
              2 * choice.associatedData.length + 20 := by
          have hm : (if bit then choice.m₁ else choice.m₀).length ≤
              choice.m₀.length + choice.m₁.length := by
            cases bit <;> simp
          simp only [encEncryptInput]
          enc_len
        have htake : List.take
            (cpaReplyLimit c d n (keys.toView corrupt).pk.length choice.m₀.length choice.m₁.length
              choice.associatedData.length)
            (encOption encBits (some ct)) = encOption encBits (some ct) := by
          rw [List.take_of_length_le]
          simp only [encOption_some, List.length_cons, cpaReplyLimit, KeyMaterial.toView,
            encBits_apply]
          have hpow := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsize d)
          omega
        rw [htake]
        simp only [encOption_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, runWith_norm, pmf_norm]
        congr 1
        rw [← PMF.bind_apply _ (fun a : Bool × CCAADState => PMF.pure a.fst), PMF.bind_map]
        simp only [Function.comp_def, PMF.bind_pure, encBits_apply]
      · have hzero : (ProbComp.eval ((F n).encrypt keys.pk
            (if bit then choice.m₁ else choice.m₀) choice.associatedData)) ct = 0 :=
          not_not.mp ((not_congr (PMF.mem_support_iff _ _)).mp hct)
        simp [hzero]
    · have hvf : valid n choice.m₀ choice.m₁ = false := Bool.eq_false_iff.mpr hv
      simp only [hvf, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm,
        List.take_nil, List.isEmpty_nil]
  · simp [hcard]

/-- **Threshold AD-only CCA security implies threshold CPA security** under any challenge
admissibility predicate `valid` when `F`'s encryption algorithm is uniform strict PPT. -/
theorem WordSchemeFamily.thresholdCPA_of_ccaAD [FinEnum Party]
    {F : WordSchemeFamily Party} {valid : ℕ → List Bool → List Bool → Bool}
    (h : Game.Indistinguishable
      (fun adversary n => ProbComp.eval (ccaADGameOn F valid adversary false n))
      (fun adversary n => ProbComp.eval (ccaADGameOn F valid adversary true n))
      (CCAADAdversary.IsPPT (Party := Party)))
    (hencrypt : IsPPTOn encEncryptInput encBits
      (fun ⟨n, pk, m, d⟩ => (F n).encrypt pk m d)) :
    F.ThresholdCPASecureOn valid := by
  obtain ⟨c, d, hlen⟩ := hencrypt.length_le
  have hlen' : ∀ (k : ℕ) (pk m ad ct : List Bool),
      ct ∈ (ProbComp.eval ((F k).encrypt pk m ad)).support →
      ct.length ≤ c * ((encEncryptInput (k, pk, m, ad)).length + 1) ^ d :=
    fun k pk m ad ct hct => hlen (k, pk, m, ad) ct hct
  intro adversary hA
  have hsec := h (adversary.toCCAADAdversary c d) (hA.toCCAADAdversary c d)
  simpa only [eval_ccaADGameOn_toCCAADAdversary F valid adversary false _ hlen',
    eval_ccaADGameOn_toCCAADAdversary F valid adversary true _ hlen'] using hsec

/-! #### Attack Game 22.6 & Definition 22.14 (Consistent threshold decryption) -/

/-- Word-level consistency adversary (Attack Game 22.6, [BonehShoup2023]). -/
abbrev ConsistencyAdversary (Party : Type) : Type :=
  ℕ → KeyMaterial Party (List Bool) (List Bool) (List Bool) →
    ProbComp (ConsistencyOut Party (List Bool) (List Bool) (List Bool))

/-- Uniform strict PPT admissibility for `ConsistencyAdversary`. -/
@[expose] def ConsistencyAdversary.IsPPT (adversary : ConsistencyAdversary Party) : Prop :=
  IsPPTOn (encPair encUnary (encKeyMaterial Party)) (encConsistencyOut Party)
    (fun p => adversary p.fst p.snd)

/-- **Attack Game 22.6** at security parameter `n`. -/
@[expose] def consistencyGame (F : WordSchemeFamily Party)
    (adversary : ConsistencyAdversary Party) (n : ℕ) : ProbComp Bool :=
  (F n).consistencyExperiment (adversary n)

/-- **Definition 22.14** (Consistent threshold decryption, [BonehShoup2023]):
every PPT consistency adversary succeeds with negligible probability. -/
@[expose] def WordSchemeFamily.Consistent (F : WordSchemeFamily Party) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (consistencyGame F adversary n))
    (fun _ _ => PMF.pure false)
    (ConsistencyAdversary.IsPPT (Party := Party))

theorem WordSchemeFamily.consistent_iff_negligible (F : WordSchemeFamily Party) :
    F.Consistent ↔
      ∀ adversary : ConsistencyAdversary Party, adversary.IsPPT →
        Negligible (fun n => Game.succProbability
          (ProbComp.eval (consistencyGame F adversary n))) :=
  Game.indistinguishable_pure_false_iff _ _

/-- Refutation helper for Definition 22.14. -/
theorem WordSchemeFamily.not_consistent_of_le_succProbability {F : WordSchemeFamily Party}
    {c : ℝ≥0} (hc : c ≠ 0) (adversary : ConsistencyAdversary Party) (hA : adversary.IsPPT)
    (hwin : ∀ n, c ≤ Game.succProbability (ProbComp.eval (consistencyGame F adversary n))) :
    ¬ F.Consistent := by
  intro hcon
  have hneg := (F.consistent_iff_negligible).mp hcon adversary hA
  exact not_negligible_const hc (negligible_of_le hneg hwin)

/-! #### Definition 22.15 (Robust threshold decryption) & Characterization -/

/-- Uniform accurate blaming across all security parameters (Definition 22.13). -/
@[expose] def WordSchemeFamily.AccurateBlaming (F : WordSchemeFamily Party) : Prop :=
  ∀ n, (F n).AccurateBlaming

/-- **Definition 22.15** (Robust threshold decryption, [BonehShoup2023]):
a scheme family is robust when it satisfies both accurate blaming and consistency. -/
@[expose] def WordSchemeFamily.Robust (F : WordSchemeFamily Party) : Prop :=
  F.AccurateBlaming ∧ F.Consistent

/-- Word-level adversary for the operational coalition-filtering robustness game. -/
structure WordRobustnessAdversary (Party : Type) [Fintype Party] [DecidableEq Party] where
  /-- Static choice of corrupted parties. -/
  chooseCorrupt : ℕ → ProbComp (Finset Party)
  /-- Adaptive phase receiving `(n, view)` with partial decryption oracle access (`Unit` channel)
  for uncorrupted parties. -/
  attack : ℕ → KeyView Party (List Bool) (List Bool) (List Bool) →
    WordOracleComp Unit (RobustnessOut Party (List Bool) (List Bool) (List Bool))

/-- Uniform strict PPT admissibility for `WordRobustnessAdversary`. -/
structure WordRobustnessAdversary.IsPPT (adversary : WordRobustnessAdversary Party) : Prop where
  /-- Corruption selection is uniform strict PPT. -/
  chooseCorrupt : IsPPTOn encUnary (encFinset Party) adversary.chooseCorrupt
  /-- Attack phase is uniform strict oracle PPT. -/
  attack : IsOraclePPTOn (encPair encUnary (encKeyView Party)) (encRobustnessOut Party)
    (fun p => adversary.attack p.fst p.snd)

/-- Word-level partial decryption oracle for `wordShareOracle`: decodes `(partyWord, c, d)` via
`undelimit`/`dropDelimited` and `decodeParty`; rejects malformed parties or `i ∈ corrupt` with `[]`,
otherwise runs `E.shareDecrypt keys.pk (keys.sk i) c d` and returns `encOption encBits (some σ)`. -/
@[expose] def wordShareOracle [FinEnum Party] (E : WordScheme Party)
    (keys : KeyMaterial Party (List Bool) (List Bool) (List Bool)) (corrupt : Finset Party)
    (request : Unit × List Bool) : StateT Unit ProbComp (List Bool) :=
  fun s =>
    let partyWord := undelimit request.snd
    let rest := dropDelimited request.snd
    let c := undelimit rest
    let d := dropDelimited rest
    match decodeParty Party partyWord with
    | none => pure ([], s)
    | some i =>
      if decide (i ∈ corrupt) then
        pure ([], s)
      else do
        let σ ← E.shareDecrypt keys.pk (keys.sk i) c d
        pure (encOption encBits (some σ), s)

/-- Operational coalition-filtering robustness game at security parameter `n`. -/
@[expose] noncomputable def robustnessGame [FinEnum Party] (F : WordSchemeFamily Party)
    (adversary : WordRobustnessAdversary Party) (n : ℕ) : ProbComp Bool := do
  let corrupt ← adversary.chooseCorrupt n
  if (F n).threshold ≤ (Finset.univ \ corrupt).card then
    let keys ← (F n).keyGen
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (wordShareOracle (F n) keys corrupt))
      (adversary.attack n (keys.toView corrupt))).run ()
    let honestShares ← samplePartyTable
      (fun i => (F n).shareDecrypt keys.pk (keys.sk i) out.fst.ciphertext out.fst.associatedData)
    return (F n).robustnessWin keys corrupt out.fst honestShares
  else
    return false

/-- Operational coalition-filtering robustness for `WordSchemeFamily`. -/
@[expose] def WordSchemeFamily.OperationallyRobust [FinEnum Party]
    (F : WordSchemeFamily Party) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (robustnessGame F adversary n))
    (fun _ _ => PMF.pure false)
    (WordRobustnessAdversary.IsPPT (Party := Party))

/-- Lift a `WordRobustnessAdversary` at security parameter `n` to a `TypedRobustnessAdversary` by
decoding each `wordShareOracle`-framed `(partyWord, c, d)` query into a typed `(i, c, d)` query. -/
@[expose] def WordRobustnessAdversary.toTyped [FinEnum Party]
    (adversary : WordRobustnessAdversary Party) (n : ℕ) :
    TypedRobustnessAdversary Party (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) where
  chooseCorrupt := adversary.chooseCorrupt n
  attack view :=
    ProbOracleComp.simulate
      (fun request : Unit × List Bool =>
        let partyWord := undelimit request.snd
        let rest := dropDelimited request.snd
        let c := undelimit rest
        let d := dropDelimited rest
        match decodeParty Party partyWord with
        | none => return []
        | some i => do
          let resp ← ProbOracleComp.query
            (spec := fun _ : Party × List Bool × List Bool => Option (List Bool)) (i, c, d)
          return encOption encBits resp)
      (adversary.attack n view)

/-- Word-level consistency reduction corresponding to `Scheme.toConsistencyAdversary`. -/
@[expose] noncomputable def WordSchemeFamily.toConsistencyAdversary [FinEnum Party]
    (F : WordSchemeFamily Party) (adversary : WordRobustnessAdversary Party) :
    ConsistencyAdversary Party :=
  fun n keys => (F n).toConsistencyAdversary (adversary.toTyped n) keys

private theorem eval_wordShareOracle_eq_typed [FinEnum Party]
    (E : WordScheme Party) (keys : KeyMaterial Party (List Bool) (List Bool) (List Bool))
    (corrupt : Finset Party)
    (program : WordOracleComp Unit (RobustnessOut Party (List Bool) (List Bool) (List Bool))) :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (wordShareOracle E keys corrupt)) program).run ())).map Prod.fst =
      ProbComp.eval (ProbOracleComp.run
        (ProbOracleComp.simulate
          (fun request : Unit × List Bool =>
            match decodeParty Party (undelimit request.snd) with
            | none => return []
            | some i => do
              let resp ← ProbOracleComp.query
                (spec := fun _ : Party × List Bool × List Bool => Option (List Bool))
                (i, undelimit (dropDelimited request.snd),
                  dropDelimited (dropDelimited request.snd))
              return encOption encBits resp)
          program)
        (typedShareOracle E keys corrupt)) := by
  have horacle : ∀ q s,
      ProbComp.eval (wordShareOracle E keys corrupt q s) =
        (ProbComp.eval
          (match decodeParty Party (undelimit q.snd) with
          | none => pure []
          | some i =>
            if decide (i ∈ corrupt) then pure []
            else do
              let σ ← E.shareDecrypt keys.pk (keys.sk i)
                (undelimit (dropDelimited q.snd)) (dropDelimited (dropDelimited q.snd))
              pure (encOption encBits (some σ)))).map (·, s) := by
    intro q s
    dsimp only [wordShareOracle]
    cases decodeParty Party (undelimit q.snd) with
    | none => simp [pmf_norm]
    | some i =>
      by_cases hi : i ∈ corrupt <;> simp [hi, pmf_norm]
  simp only [runWith_norm, horacle, ProbOracleComp.runWith_memoryless, pmf_norm]
  congr 1
  funext q
  cases q with
  | inl m => simp
  | inr req =>
    simp only [OracleComp.sumHandler, typedShareOracle]
    cases decodeParty Party (undelimit req.snd) with
    | none => simp [runWith_norm, pmf_norm]
    | some i =>
      by_cases hi : i ∈ corrupt <;>
        simp [hi, runWith_norm, pmf_norm, encOption_none, encOption_some]

/-- Equality of `robustnessGame` with the typed `robustnessExperiment` on `adversary.toTyped n`. -/
theorem eval_robustnessGame_eq_robustnessExperiment [FinEnum Party] (F : WordSchemeFamily Party)
    (adversary : WordRobustnessAdversary Party) (n : ℕ) :
    ProbComp.eval (robustnessGame F adversary n) =
      ProbComp.eval ((F n).robustnessExperiment (adversary.toTyped n)) := by
  simp only [robustnessGame, Scheme.robustnessExperiment, WordRobustnessAdversary.toTyped,
    ProbComp.eval_bind]
  congr 1
  funext corrupt
  by_cases hcard : (F n).threshold ≤ (Finset.univ \ corrupt).card
  · simp only [hcard, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
    congr 1
    funext keys
    have heq := eval_wordShareOracle_eq_typed (F n) keys corrupt
      (adversary.attack n (keys.toView corrupt))
    conv_rhs => rw [← heq, PMF.bind_map]
    rfl
  · simp [hcard]

private theorem isPPTOn_sampleFinTable {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} :
    ∀ (k : ℕ) (f : Fin k → α → ProbComp β),
      (∀ i, IsPPTOn input output (f i)) →
      IsPPTOn input (encPi output) (fun a => sampleFinTable k (fun i => f i a))
  | 0, _, _ =>
    (ComputableInPolyTime.const (Fin.elim0 : Fin 0 → β)).isPPTOn
  | k + 1, f, hf => by
    have hhead : IsPPTOn input output (f 0) := hf 0
    have htail : IsPPTOn input (encPi output) (fun a => sampleFinTable k (fun i => f i.succ a)) :=
      isPPTOn_sampleFinTable k (fun i => f i.succ) (fun i => hf i.succ)
    have hcons : ComputableInPolyTime
        (fun p : (α × β) × (Fin k → β) => Fin.cons p.fst.snd p.snd)
        (encPair (encPair input output) (encPi output)) (encPi output) := by
      refine ComputableInPolyTime.pi fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (ComputableInPolyTime.fst (encPair input output) (encPi output)).snd'
      · exact (ComputableInPolyTime.pi_apply output j).comp
          (ComputableInPolyTime.snd (encPair input output) (encPi output))
    have hcont : IsPPTOn (encPair input output) (encPi output)
        (fun p => do
          let tail ← sampleFinTable k (fun i => f i.succ p.fst)
          pure (Fin.cons p.snd tail)) :=
      IsPPTOn.map_pair (htail.preprocess (ComputableInPolyTime.fst input output)) hcons
    exact IsPPTOn.bind_pair hhead hcont

private theorem isPPTOn_samplePartyTable {Party α β : Type} [Fintype Party] {input : α ↪ List Bool}
    {output : β ↪ List Bool} {f : Party → α → ProbComp β}
    (hf : ∀ p, IsPPTOn input output (f p)) :
    IsPPTOn input (encPi output) (fun a => samplePartyTable (fun p => f p a)) := by
  have hfin : IsPPTOn input (encPi output)
      (fun a => sampleFinTable (Fintype.card Party)
        (fun i => f ((Fintype.equivFin Party).symm i) a)) :=
    isPPTOn_sampleFinTable (Fintype.card Party)
      (fun i a => f ((Fintype.equivFin Party).symm i) a) (fun i => hf _)
  have hmap : ComputableInPolyTime
      (fun p : α × (Fin (Fintype.card Party) → β) =>
        fun party : Party => p.snd (Fintype.equivFin Party party))
      (encPair input (encPi output)) (encPi output) := by
    refine ComputableInPolyTime.pi fun party => ?_
    exact (ComputableInPolyTime.pi_apply output (Fintype.equivFin Party party)).comp
      (ComputableInPolyTime.snd input (encPi output))
  exact IsPPTOn.map_pair hfin hmap

/-- Input encoding for `WordScheme.shareDecrypt`: `(1ⁿ, pk, sk_i, c, d)`. -/
@[expose] def encShareDecryptInput :
    ℕ × List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits)))

theorem WordRobustnessAdversary.IsPPT.toConsistencyAdversary [FinEnum Party]
    {F : WordSchemeFamily Party} {adversary : WordRobustnessAdversary Party}
    (hA : adversary.IsPPT)
    (hdec : IsPPTOn encShareDecryptInput encBits
      (fun ⟨n, pk, sk, c, d⟩ => (F n).shareDecrypt pk sk c d))
    (hthresh : ComputableInPolyTime (fun n => (F n).threshold) encUnary encUnary) :
    (F.toConsistencyAdversary adversary).IsPPT := by
  let Caller := (ℕ × KeyMaterial Party (List Bool) (List Bool) (List Bool)) × Finset Party
  let encCaller : Caller ↪ List Bool :=
    encPair (encPair encUnary (encKeyMaterial Party)) (encFinset Party)
  -- Explicit `OracleComp.interpret` program distributionally equal to `toConsistencyAdversary`.
  let explProgram (caller : Caller) :
      ProbComp (ConsistencyOut Party (List Bool) (List Bool) (List Bool)) := do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (wordShareOracle (F caller.fst.fst) caller.fst.snd caller.snd))
      (adversary.attack caller.fst.fst (caller.fst.snd.toView caller.snd))).run ()
    let honestShares ← samplePartyTable (fun i =>
      (F caller.fst.fst).shareDecrypt caller.fst.snd.pk (caller.fst.snd.sk i)
        out.fst.ciphertext out.fst.associatedData)
    let allShares : Party → Option (List Bool) :=
      fun i => if i ∈ caller.snd then out.fst.corruptShares i else some (honestShares i)
    let honestSet := canonicalSubset (F caller.fst.fst).threshold (Finset.univ \ caller.snd)
    return ⟨out.fst.ciphertext, out.fst.associatedData,
      restrictShareMap out.fst.targetSet allShares, shareMap honestSet honestShares⟩
  -- 1. Prove `wordShareOracle` is `IsPPTOn`.
  let Call := Caller × ((Unit × List Bool) × Unit)
  let encCall : Call ↪ List Bool := encHandlerCall encCaller (encFinEnum Unit) (encFinEnum Unit)
  have hhandler : IsPPTOn encCall (encPair encBits (encFinEnum Unit))
      (fun call : Call =>
        wordShareOracle (F call.fst.fst.fst) call.fst.fst.snd call.fst.snd
          call.snd.fst call.snd.snd) := by
    have hcaller : ComputableInPolyTime (fun call : Call => call.fst) encCall encCaller :=
      ComputableInPolyTime.fst encCaller _
    have hqstate : ComputableInPolyTime (fun call : Call => call.snd)
        encCall (encPair (encPair (encFinEnum Unit) encBits) (encFinEnum Unit)) :=
      ComputableInPolyTime.snd encCaller _
    have hreq : ComputableInPolyTime (fun call : Call => call.snd.fst.snd) encCall encBits :=
      hqstate.fst'.snd'
    have hpw : ComputableInPolyTime (fun call : Call => undelimit call.snd.fst.snd)
        encCall encBits :=
      ComputableInPolyTime.undelimit.comp hreq
    have hrest : ComputableInPolyTime (fun call : Call => dropDelimited call.snd.fst.snd)
        encCall encBits :=
      ComputableInPolyTime.dropDelimited.comp hreq
    have hc : ComputableInPolyTime (fun call : Call => undelimit (dropDelimited call.snd.fst.snd))
        encCall encBits :=
      ComputableInPolyTime.undelimit.comp hrest
    have hd : ComputableInPolyTime
        (fun call : Call => dropDelimited (dropDelimited call.snd.fst.snd))
        encCall encBits :=
      ComputableInPolyTime.dropDelimited.comp hrest
    have hdp : ComputableInPolyTime
        (fun call : Call => decodeParty Party (undelimit call.snd.fst.snd))
        encCall (encOption (encFinEnum Party)) :=
      (computableInPolyTime_decodeParty Party).comp hpw
    have hn : ComputableInPolyTime (fun call : Call => call.fst.fst.fst) encCall encUnary :=
      ((ComputableInPolyTime.fst encUnary (encKeyMaterial Party)).comp
        ((ComputableInPolyTime.fst (encPair encUnary (encKeyMaterial Party))
          (encFinset Party)).comp hcaller))
    have hkeys : ComputableInPolyTime
        (fun call : Call => call.fst.fst.snd) encCall (encKeyMaterial Party) :=
      ((ComputableInPolyTime.snd encUnary (encKeyMaterial Party)).comp
        ((ComputableInPolyTime.fst (encPair encUnary (encKeyMaterial Party))
          (encFinset Party)).comp hcaller))
    have hcorr : ComputableInPolyTime (fun call : Call => call.fst.snd) encCall (encFinset Party) :=
      ((ComputableInPolyTime.snd (encPair encUnary (encKeyMaterial Party))
        (encFinset Party)).comp hcaller)
    have hstate : ComputableInPolyTime (fun call : Call => call.snd.snd)
        encCall (encFinEnum Unit) :=
      hqstate.snd'
    -- Dispatch via `IsOraclePPTOn.finite_cases` over `Option Party`.
    let branch : Option Party → Call → ProbComp (List Bool × Unit) := fun choice call =>
      match choice with
      | none => pure ([], call.snd.snd)
      | some i =>
        if decide (i ∈ call.fst.snd) then pure ([], call.snd.snd)
        else do
          let σ ← (F call.fst.fst.fst).shareDecrypt call.fst.fst.snd.pk
            (call.fst.fst.snd.sk i) (undelimit (dropDelimited call.snd.fst.snd))
            (dropDelimited (dropDelimited call.snd.fst.snd))
          pure (encOption encBits (some σ), call.snd.snd)
    have hbranch : ∀ choice : Option Party,
        IsOraclePPTOn (Operation := Empty) encCall (encPair encBits (encFinEnum Unit))
          (fun call => ProbOracleComp.sample (branch choice call)) := by
      rintro (_ | i)
      · exact ((ComputableInPolyTime.const []).prod hstate).isPPTOn.isOraclePPTOn
      · have hmem : ComputableInPolyTime (fun call : Call => decide (i ∈ call.fst.snd))
            encCall encBool :=
          computableInPolyTime_mem_encFinset hcorr
            (ComputableInPolyTime.const i (encIn := encCall) (encOut := encFinEnum Party))
        have hnone_br : IsPPTOn encCall (encPair encBits (encFinEnum Unit))
            (fun call => pure ([], call.snd.snd)) :=
          ((ComputableInPolyTime.const []).prod hstate).isPPTOn
        have harg : ComputableInPolyTime
            (fun call : Call => (call.fst.fst.fst, call.fst.fst.snd.pk,
              call.fst.fst.snd.sk i, undelimit (dropDelimited call.snd.fst.snd),
              dropDelimited (dropDelimited call.snd.fst.snd)))
            encCall encShareDecryptInput :=
          (hn.prod
            ((computableInPolyTime_keyMaterial_pk.comp hkeys).prod
              (((ComputableInPolyTime.pi_apply encBits i).comp
                (computableInPolyTime_keyMaterial_sk.comp hkeys)).prod
                (hc.prod hd)))).of_enc_eq fun _ => rfl
        have hsdec : IsPPTOn encCall encBits
            (fun call => (F call.fst.fst.fst).shareDecrypt call.fst.fst.snd.pk
              (call.fst.fst.snd.sk i) (undelimit (dropDelimited call.snd.fst.snd))
              (dropDelimited (dropDelimited call.snd.fst.snd))) :=
          hdec.preprocess harg
        have hmap : IsPPTOn encCall (encPair encBits (encFinEnum Unit))
            (fun call => do
              let σ ← (F call.fst.fst.fst).shareDecrypt call.fst.fst.snd.pk
                (call.fst.fst.snd.sk i) (undelimit (dropDelimited call.snd.fst.snd))
                (dropDelimited (dropDelimited call.snd.fst.snd))
              pure (encOption encBits (some σ), call.snd.snd)) := by
          have hpair := ComputableInPolyTime.fst encCall encBits
          have hσ := ComputableInPolyTime.snd encCall encBits
          exact IsPPTOn.map_pair
            (second := fun p : Call × List Bool => (encOption encBits (some p.snd), p.fst.snd.snd))
            hsdec
            ((ComputableInPolyTime.encoding_comp
              ((ComputableInPolyTime.optionSome encBits).comp hσ)).prod (hstate.comp hpair))
        exact (IsPPTOn.cond hmem hnone_br hmap).isOraclePPTOn
    have hcases' : IsOraclePPTOn (Operation := Empty) encCall (encPair encBits (encFinEnum Unit))
        (fun call => ProbOracleComp.sample
          (branch (decodeParty Party (undelimit call.snd.fst.snd)) call)) :=
      IsOraclePPTOn.finite_cases
        (tag := fun call => decodeParty Party (undelimit call.snd.fst.snd))
        (branch := fun choice call => ProbOracleComp.sample (branch choice call)) hdp hbranch
    have hcases : IsPPTOn encCall (encPair encBits (encFinEnum Unit))
        (fun call => branch (decodeParty Party (undelimit call.snd.fst.snd)) call) :=
      IsOraclePPTOn.isPPTOn hcases'
    exact hcases.congr fun call => rfl
  -- 2. Obtain polynomial output bound for `shareDecrypt` to certify `run_interpret_preprocess`.
  obtain ⟨c, d, hlen⟩ := hdec.length_le
  let resources
      (caller : (ℕ × KeyMaterial Party (List Bool) (List Bool) (List Bool)) × Finset Party)
      (req : List Bool) : ℕ :=
    c * (2 * caller.fst.fst + 2 * caller.fst.snd.pk.length +
      2 * (encPi encBits caller.fst.snd.sk).length + 4 * req.length + 20) ^ d + 1
  have hres : ComputableInPolyTime
      (fun p : ((ℕ × KeyMaterial Party (List Bool) (List Bool) (List Bool)) × Finset Party) ×
          List Bool => resources p.fst p.snd)
      (encPair encCaller encBits) encUnary := by
    have hp1 := ComputableInPolyTime.fst encCaller encBits
    have hreq := ComputableInPolyTime.snd encCaller encBits
    have hp1_pair : ComputableInPolyTime
        (fun p : ((ℕ × KeyMaterial Party (List Bool) (List Bool) (List Bool)) × Finset Party) ×
            List Bool => p.fst.fst)
        (encPair encCaller encBits) (encPair encUnary (encKeyMaterial Party)) :=
      (ComputableInPolyTime.fst (encPair encUnary (encKeyMaterial Party))
        (encFinset Party)).comp hp1
    have hn : ComputableInPolyTime
        (fun p : ((ℕ × KeyMaterial Party (List Bool) (List Bool) (List Bool)) × Finset Party) ×
            List Bool => p.fst.fst.fst)
        (encPair encCaller encBits) encUnary := hp1_pair.fst'
    have hpklen := ComputableInPolyTime.length_bits.comp
      (computableInPolyTime_keyMaterial_pk.comp hp1_pair.snd')
    have hsklen := ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.encoding_comp
        (computableInPolyTime_keyMaterial_sk.comp hp1_pair.snd'))
    have hreqlen := ComputableInPolyTime.length_bits.comp hreq
    dsimp only [resources]
    fun_prop
  have hprepare : ComputableInPolyTime
      (fun caller : Caller => (caller.fst.fst, caller.fst.snd.toView caller.snd))
      encCaller (encPair encUnary (encKeyView Party)) := by
    have hn := (ComputableInPolyTime.fst encUnary (encKeyMaterial Party)).comp
      (ComputableInPolyTime.fst (encPair encUnary (encKeyMaterial Party)) (encFinset Party))
    have hk := (ComputableInPolyTime.snd encUnary (encKeyMaterial Party)).comp
      (ComputableInPolyTime.fst (encPair encUnary (encKeyMaterial Party)) (encFinset Party))
    have hcor := ComputableInPolyTime.snd (encPair encUnary (encKeyMaterial Party))
      (encFinset Party)
    refine hn.prod (computableInPolyTime_keyView_mk
      (computableInPolyTime_keyMaterial_pk.comp hk)
      (computableInPolyTime_keyMaterial_vk.comp hk) ?_)
    refine ComputableInPolyTime.pi fun i => ?_
    simpa only [decide_eq_true_eq, Function.comp_apply] using ComputableInPolyTime.ite
      (computableInPolyTime_mem_encFinset hcor
        (ComputableInPolyTime.const i (encIn := encCaller) (encOut := encFinite Party)))
      ((ComputableInPolyTime.optionSome encBits).comp
        ((ComputableInPolyTime.pi_apply encBits i).comp
          (computableInPolyTime_keyMaterial_sk.comp hk)))
      (ComputableInPolyTime.const none)
  have hrun : IsPPTOn encCaller (encPair (encRobustnessOut Party) (encFinEnum Unit))
      (fun caller => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (wordShareOracle (F caller.fst.fst) caller.fst.snd caller.snd))
        (adversary.attack caller.fst.fst (caller.fst.snd.toView caller.snd))).run ()) := by
    refine hA.attack.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
      hprepare hhandler (ComputableInPolyTime.const ()) (fun _ _ => True) (fun _ => trivial) hres
      (fun caller req _ _ res hres_mem => ?_)
    dsimp only [wordShareOracle] at hres_mem
    cases hdp : decodeParty Party (undelimit req.snd) with
    | none =>
      simp only [hdp, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres_mem
      subst hres_mem
      exact ⟨trivial, by simp [resources], Nat.le_add_right _ _⟩
    | some i =>
      simp only [hdp] at hres_mem
      by_cases hi : i ∈ caller.snd
      · simp only [hi, decide_true, ↓reduceIte, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hres_mem
        subst hres_mem
        exact ⟨trivial, by simp [resources], Nat.le_add_right _ _⟩
      · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres_mem
        rcases hres_mem with ⟨σ, hσ, hres_eq⟩
        subst hres_eq
        have hbound := hlen (caller.fst.fst, caller.fst.snd.pk, caller.fst.snd.sk i,
          undelimit (dropDelimited req.snd), dropDelimited (dropDelimited req.snd)) σ hσ
        have hski : (caller.fst.snd.sk i).length ≤ (encPi encBits caller.fst.snd.sk).length :=
          length_le_encPi encBits caller.fst.snd.sk i
        have huf : (undelimit (dropDelimited req.snd)).length ≤ req.snd.length :=
          (length_undelimit_le _).trans (length_dropDelimited_le _)
        have hdf : (dropDelimited (dropDelimited req.snd)).length ≤ req.snd.length :=
          (length_dropDelimited_le _).trans (length_dropDelimited_le _)
        have hsize : (encShareDecryptInput (caller.fst.fst, caller.fst.snd.pk,
            caller.fst.snd.sk i, undelimit (dropDelimited req.snd),
            dropDelimited (dropDelimited req.snd))).length + 1 ≤
            2 * caller.fst.fst + 2 * caller.fst.snd.pk.length +
              2 * (encPi encBits caller.fst.snd.sk).length + 4 * req.snd.length + 20 := by
          simp only [encShareDecryptInput]
          enc_len
        have hlen_opt : (encOption encBits (some σ)).length ≤ resources caller req.snd := by
          simp only [encOption_some, List.length_cons, resources]
          have hpow := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsize d)
          omega
        exact ⟨trivial, hlen_opt, Nat.le_add_right _ _⟩
  -- 3. Sample `honestShares` and assemble `ConsistencyOut`.
  let CallerOut := Caller × (RobustnessOut Party (List Bool) (List Bool) (List Bool) × Unit)
  let encCallerOut : CallerOut ↪ List Bool :=
    encPair encCaller (encPair (encRobustnessOut Party) (encFinEnum Unit))
  have hsample : IsPPTOn encCallerOut (encPi encBits)
      (fun co : CallerOut => samplePartyTable (fun i =>
        (F co.fst.fst.fst).shareDecrypt co.fst.fst.snd.pk (co.fst.fst.snd.sk i)
          co.snd.fst.ciphertext co.snd.fst.associatedData)) := by
    refine isPPTOn_samplePartyTable fun i => ?_
    have hC := ComputableInPolyTime.fst encCaller
      (encPair (encRobustnessOut Party) (encFinEnum Unit))
    have hO := (ComputableInPolyTime.snd encCaller
      (encPair (encRobustnessOut Party) (encFinEnum Unit))).fst'
    have hC_pair : ComputableInPolyTime (fun co : CallerOut => co.fst.fst)
        encCallerOut (encPair encUnary (encKeyMaterial Party)) :=
      (ComputableInPolyTime.fst (encPair encUnary (encKeyMaterial Party)) (encFinset Party)).comp hC
    have harg : ComputableInPolyTime
        (fun co : CallerOut => (co.fst.fst.fst, co.fst.fst.snd.pk, co.fst.fst.snd.sk i,
          co.snd.fst.ciphertext, co.snd.fst.associatedData))
        encCallerOut encShareDecryptInput := by
      have hk := hC_pair.snd'
      exact (hC_pair.fst'.prod
        ((computableInPolyTime_keyMaterial_pk.comp hk).prod
          (((ComputableInPolyTime.pi_apply encBits i).comp
            (computableInPolyTime_keyMaterial_sk.comp hk)).prod
            ((computableInPolyTime_robustnessOut_ciphertext.comp hO).prod
              (computableInPolyTime_robustnessOut_associatedData.comp hO))))).of_enc_eq
        fun _ => rfl
    exact hdec.preprocess harg
  have hret : ComputableInPolyTime
      (fun p : CallerOut × (Party → List Bool) =>
        let allShares : Party → Option (List Bool) :=
          fun i => if i ∈ p.fst.fst.snd then p.fst.snd.fst.corruptShares i else some (p.snd i)
        let honestSet := canonicalSubset (F p.fst.fst.fst.fst).threshold
          (Finset.univ \ p.fst.fst.snd)
        (⟨p.fst.snd.fst.ciphertext, p.fst.snd.fst.associatedData,
          restrictShareMap p.fst.snd.fst.targetSet allShares,
          shareMap honestSet p.snd⟩ : ConsistencyOut Party (List Bool) (List Bool) (List Bool)))
      (encPair encCallerOut (encPi encBits)) (encConsistencyOut Party) := by
    have hp1 := ComputableInPolyTime.fst encCallerOut (encPi (Index := Party) encBits)
    have hp2 := ComputableInPolyTime.snd encCallerOut (encPi (Index := Party) encBits)
    have hC := (ComputableInPolyTime.fst encCaller
      (encPair (encRobustnessOut Party) (encFinEnum Unit))).comp hp1
    have hO := ((ComputableInPolyTime.snd encCaller
      (encPair (encRobustnessOut Party) (encFinEnum Unit))).comp hp1).fst'
    have hC_pair := (ComputableInPolyTime.fst (encPair encUnary (encKeyMaterial Party))
      (encFinset Party)).comp hC
    have hcor := (ComputableInPolyTime.snd (encPair encUnary (encKeyMaterial Party))
      (encFinset Party)).comp hC
    have hhs : ComputableInPolyTime
        (fun p : CallerOut × (Party → List Bool) =>
          canonicalSubset (F p.fst.fst.fst.fst).threshold (Finset.univ \ p.fst.fst.snd))
        (encPair encCallerOut (encPi encBits)) (encFinset Party) := by
      exact computableInPolyTime_canonicalSubset.comp
        ((hthresh.comp hC_pair.fst').prod (computableInPolyTime_sdiff_univ_encFinset.comp hcor))
    refine computableInPolyTime_consistencyOut_mk
      (computableInPolyTime_robustnessOut_ciphertext.comp hO)
      (computableInPolyTime_robustnessOut_associatedData.comp hO) ?_ ?_
    · refine ComputableInPolyTime.pi fun i => ?_
      simpa only [decide_eq_true_eq, Function.comp_apply, restrictShareMap] using
        ComputableInPolyTime.ite
        (computableInPolyTime_mem_encFinset
          (computableInPolyTime_robustnessOut_targetSet.comp hO)
          (ComputableInPolyTime.const i (encIn := encPair encCallerOut (encPi encBits))
            (encOut := encFinite Party)))
        (by
          simpa only [decide_eq_true_eq, Function.comp_apply] using ComputableInPolyTime.ite
            (computableInPolyTime_mem_encFinset hcor
              (ComputableInPolyTime.const i (encIn := encPair encCallerOut (encPi encBits))
                (encOut := encFinite Party)))
            ((ComputableInPolyTime.pi_apply (encOption encBits) i).comp
              (computableInPolyTime_robustnessOut_corruptShares.comp hO))
            ((ComputableInPolyTime.optionSome encBits).comp
              ((ComputableInPolyTime.pi_apply encBits i).comp hp2)))
        (ComputableInPolyTime.const none)
    · refine ComputableInPolyTime.pi fun i => ?_
      simpa only [decide_eq_true_eq, Function.comp_apply, shareMap] using ComputableInPolyTime.ite
        (computableInPolyTime_mem_encFinset hhs
          (ComputableInPolyTime.const i (encIn := encPair encCallerOut (encPi encBits))
            (encOut := encFinite Party)))
        ((ComputableInPolyTime.optionSome encBits).comp
          ((ComputableInPolyTime.pi_apply encBits i).comp hp2))
        (ComputableInPolyTime.const none)
  have hexpl : IsPPTOn encCaller (encConsistencyOut Party) explProgram :=
    IsPPTOn.bind_pair hrun (IsPPTOn.map_pair hsample hret)
  have houter : IsPPTOn (encPair encUnary (encKeyMaterial Party)) (encConsistencyOut Party)
      (fun p => do
        let corrupt ← adversary.chooseCorrupt p.fst
        explProgram (p, corrupt)) :=
    IsPPTOn.bind_pair
      (hA.chooseCorrupt.preprocess (ComputableInPolyTime.fst encUnary (encKeyMaterial Party)))
      hexpl
  -- 4. Transport `IsPPTOn` via distributional equality with `F.toConsistencyAdversary adversary`.
  refine houter.congr fun p => ?_
  dsimp only [explProgram, WordSchemeFamily.toConsistencyAdversary, Scheme.toConsistencyAdversary,
    WordRobustnessAdversary.toTyped]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1
  funext corrupt
  have heq := eval_wordShareOracle_eq_typed (F p.fst) p.snd corrupt
    (adversary.attack p.fst (p.snd.toView corrupt))
  conv_rhs => rw [← heq, PMF.bind_map]
  rfl

/-- **Asymptotic robustness characterization**: if a word-level scheme family `F` is `Robust`
(Definition 22.15: satisfies accurate blaming and consistency), `shareDecrypt` is uniform strict
PPT, and `threshold` is computable in polynomial time in unary, then `F` satisfies
`OperationallyRobust`. -/
theorem WordSchemeFamily.operationallyRobust_of_accurateBlaming [FinEnum Party]
    {F : WordSchemeFamily Party} (hblame : F.AccurateBlaming)
    (hcon : Game.Indistinguishable
      (fun adversary n => ProbComp.eval (consistencyGame F adversary n))
      (fun _ _ => PMF.pure false)
      (ConsistencyAdversary.IsPPT (Party := Party)))
    (hdec : IsPPTOn encShareDecryptInput encBits
      (fun ⟨n, pk, sk, c, d⟩ => (F n).shareDecrypt pk sk c d))
    (hthresh : ComputableInPolyTime (fun n => (F n).threshold) encUnary encUnary) :
    F.OperationallyRobust := by
  unfold WordSchemeFamily.OperationallyRobust
  rw [Game.indistinguishable_pure_false_iff]
  intro adversary hA
  have hneg := (F.consistent_iff_negligible).mp hcon (F.toConsistencyAdversary adversary)
    (hA.toConsistencyAdversary hdec hthresh)
  refine negligible_of_le hneg fun n => ?_
  rw [eval_robustnessGame_eq_robustnessExperiment]
  exact (hblame n).succProbability_robustnessExperiment_le (adversary.toTyped n)

/-- Refutation helper for operational robustness. -/
theorem WordSchemeFamily.not_operationallyRobust_of_le_succProbability [FinEnum Party]
    {F : WordSchemeFamily Party} {c : ℝ≥0} (hc : c ≠ 0)
    (adversary : WordRobustnessAdversary Party) (hA : adversary.IsPPT)
    (hwin : ∀ n, c ≤ Game.succProbability (ProbComp.eval (robustnessGame F adversary n))) :
    ¬ F.OperationallyRobust := by
  intro hrob
  have hneg := (Game.indistinguishable_pure_false_iff _ _).mp hrob adversary hA
  exact not_negligible_const hc (negligible_of_le hneg hwin)

end Asymptotic

end Cslib.Crypto.Protocols.ThresholdDecryption
