/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman.Asymptotic
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Asymptotic
public import CslibFrontier.Crypto.Protocols.Threshold.DKG.GJKR
public import CslibFrontier.Languages.Probabilistic.Notation

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel

/-!
# Verifiable Secret Sharing: Unified Interface, Feldman/Pedersen Instances, and DKG Bridge

This module provides an **original** unified game-based interface for Verifiable Secret Sharing
(`VSSScheme`) built directly on `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman`,
`Shamir.Feldman.Asymptotic`, `Shamir.Pedersen`, `Shamir.Pedersen.Asymptotic`, and
`CslibFrontier.Crypto.Protocols.Threshold.DKG` / `DKG.GJKR`.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.VSS.Dealing`,
  `Cslib.Crypto.Protocols.Threshold.VSS.CoalitionView`,
  `Cslib.Crypto.Protocols.Threshold.VSS.Opening`,
  `Cslib.Crypto.Protocols.Threshold.VSS.Equivocation`,
  `Cslib.Crypto.Protocols.Threshold.VSS.VSSScheme`: documented domain records and the unified
  VSS scheme interface `(threshold, deal, verifyShare, reconstruct)`.
* `Cslib.Crypto.Protocols.Threshold.VSS.VSSScheme.Authorized`,
  `Cslib.Crypto.Protocols.Threshold.VSS.VSSScheme.Correct`,
  `Cslib.Crypto.Protocols.Threshold.VSS.VSSScheme.Verifiable`,
  `Cslib.Crypto.Protocols.Threshold.VSS.VSSScheme.hidingGame`,
  `Cslib.Crypto.Protocols.Threshold.VSS.VSSScheme.hidingAdvantage`,
  `Cslib.Crypto.Protocols.Threshold.VSS.VSSScheme.UnconditionalHiding`,
  `Cslib.Crypto.Protocols.Threshold.VSS.VSSScheme.equivocationGame`,
  `Cslib.Crypto.Protocols.Threshold.VSS.VSSScheme.secretRecoveryGame`: correctness, unconditional
  cross-coalition verifiability, hiding game & advantage, malicious-dealer equivocation game, and
  secret-recovery (one-wayness) game.
* `Cslib.Crypto.Protocols.Threshold.VSS.feldmanVSS`,
  `Cslib.Crypto.Protocols.Threshold.VSS.feldmanSecretDistinguisher`,
  `Cslib.Crypto.Protocols.Threshold.VSS.encodeFeldmanCoalitionView`: Feldman VSS instantiation,
  non-semantic-hiding distinguisher, and typed-to-word view encoder.
* `Cslib.Crypto.Protocols.Threshold.VSS.pedersenVSS`,
  `Cslib.Crypto.Protocols.Threshold.VSS.toPedersenEquivocation`,
  `Cslib.Crypto.Protocols.Threshold.VSS.pedersenTrapdoorEquivocator`,
  `Cslib.Crypto.Protocols.Threshold.VSS.pedersenHonestEquivocationAttempt`: Pedersen VSS
  instantiation, equivocation bridge, trapdoor malicious-dealer equivocator, and honest baseline.
* `Cslib.Crypto.Protocols.Threshold.VSS.naiveUnverifiedVSS`,
  `Cslib.Crypto.Protocols.Threshold.VSS.naiveEquivocator`: naive unverified Shamir VSS and its
  malicious-dealer equivocator.
* `Cslib.Crypto.Protocols.Threshold.VSS.dkgPhase1BiasGame`,
  `Cslib.Crypto.Protocols.Threshold.VSS.dkgUniformKeyGame`,
  `Cslib.Crypto.Protocols.Threshold.VSS.dkgPhase1BiasAdvantage`: DKG Phase-1 public-key bias games
  connecting `pedersenVSS` and `feldmanVSS` directly to `Threshold.DKG` and `Threshold.DKG.GJKR`.

## Main results

* `Cslib.Crypto.Protocols.Threshold.VSS.VSSScheme.unconditionalHiding_iff_coalitionView_eq`,
  `VSSScheme.Verifiable.equivocationGame_succProbability_eq_zero`,
  `VSSScheme.UnconditionalHiding.secretRecoveryGame_succProbability_eq`:
  structural characterizations of hiding, zero equivocation under verifiability, and exact `1 / |S|`
  secret-recovery probability under unconditional hiding.
* `Cslib.Crypto.Protocols.Threshold.VSS.feldmanVSS_correct`,
  `Cslib.Crypto.Protocols.Threshold.VSS.feldmanVSS_verifiable`,
  `Cslib.Crypto.Protocols.Threshold.VSS.feldmanVSS_equivocation_eq_zero`,
  `Cslib.Crypto.Protocols.Threshold.VSS.feldmanVSS_hidingAdvantage_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.VSS.feldmanVSS_not_unconditionalHiding`,
  `Cslib.Crypto.Protocols.Threshold.VSS.feldmanVSS_coalitionView_map_encode_eq_realWordViewDist`,
  `Cslib.Crypto.Protocols.Threshold.VSS.feldmanVSS_secretRecovery_of_discreteLog`: Feldman VSS
  correctness, unconditional verifiability, zero equivocation, advantage-`1` non-semantic-hiding
  witness, typed-to-word view bridge, and asymptotic one-wayness under
  `PrimeOrderGroupFamily.DiscreteLog`.
* `Cslib.Crypto.Protocols.Threshold.VSS.pedersenVSS_correct`,
  `Cslib.Crypto.Protocols.Threshold.VSS.pedersenVSS_unconditionalHiding`,
  `Cslib.Crypto.Protocols.Threshold.VSS.pedersenVSS_equivocation_extractDLog`,
  `Cslib.Crypto.Protocols.Threshold.VSS.pedersenVSS_binding_of_discreteLog`,
  `Cslib.Crypto.Protocols.Threshold.VSS.pedersenTrapdoorEquivocator_succProbability_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.VSS.pedersenVSS_not_verifiable`,
  `Cslib.Crypto.Protocols.Threshold.VSS.pedersenHonestEquivocationAttempt_succProbability_eq_zero`:
  Pedersen VSS correctness, unconditional hiding, DL witness extraction, asymptotic computational
  binding under `PrimeOrderGroupFamily.DiscreteLog`, trapdoor malicious-dealer equivocation
  (`Game.succProbability = 1`), and honest non-vacuity (`= 0 < 1`).
* `Cslib.Crypto.Protocols.Threshold.VSS.naiveUnverifiedVSS_correct`,
  `Cslib.Crypto.Protocols.Threshold.VSS.naiveUnverifiedVSS_equivocation_succProbability_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.VSS.naiveUnverifiedVSS_not_verifiable`: naive unverified Shamir
  equivocation witness (`Game.succProbability = 1`).
* `Cslib.Crypto.Protocols.Threshold.VSS.dkg_dealerMessages_accepted_iff_vss`,
  `Cslib.Crypto.Protocols.Threshold.VSS.dkg_dealerCoins_phase1_eq_pedersenVSS`,
  `Cslib.Crypto.Protocols.Threshold.VSS.pedersenVSS_eliminates_dkgPhase1_bias`,
  `Cslib.Crypto.Protocols.Threshold.VSS.dkg_jointFeldman_rushingBias_advantage_balanced`: DKG
  bridge showing Pedersen VSS unconditional hiding eliminates the Phase-1 public-key bias channel
  (`bias advantage = 0`) that Joint-Feldman suffers (`3 / 4` vs `1 / 2`, advantage `1 / 4`).

## Scope

This module is an **original** unified VSS interface and DKG bridge reusing the existing
asymptotic discrete-logarithm reductions in `Shamir.Feldman.Asymptotic` and
`Shamir.Pedersen.Asymptotic` without introducing any new hardness assumptions. All standalone
probabilities are stated as `Pr[e] : ℝ` and all advantages in `ℝ≥0` via `Game.advantage` and
`Game.succProbability`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 (`PrimeOrderGroupFamily.DiscreteLog`) and Chapter 22 background on Feldman VSS and
  DKG (no new PDF locators claimed here; inherits the verification notes of `Shamir.Feldman`,
  `Shamir.Pedersen`, `Threshold.DKG`, and `Threshold.DKG.GJKR`).
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991].
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.VSS

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold
open Finset
open scoped NNReal

/-! ### 1. Unified VSS Scheme Interface and Security Games -/

section Interface

/-- Full output of a VSS dealer: a public commitment together with one private share per party. -/
@[ext] structure Dealing (Party Commit Share : Type*) where
  /-- Public dealer commitment broadcast to all parties. -/
  commit : Commit
  /-- Private share delivered to each party. -/
  shares : Party → Share

/-- View observed by a coalition `I` after dealing: the public commitment and `I`'s private
shares. -/
@[ext] structure CoalitionView (Party Commit Share : Type*) (I : Finset Party) where
  /-- Public dealer commitment broadcast to all parties. -/
  commit : Commit
  /-- Shares held by members of coalition `I`. -/
  shares : I → Share

/-- Restrict a full VSS `Dealing` to the `CoalitionView` of coalition `I`. -/
@[expose] def Dealing.restrict {Party Commit Share : Type*} (d : Dealing Party Commit Share)
    (I : Finset Party) : CoalitionView Party Commit Share I where
  commit := d.commit
  shares i := d.shares i.val

/-- Restricting a dealing preserves its public commitment. -/
@[simp, scoped grind =]
theorem Dealing.restrict_commit {Party Commit Share : Type*} (d : Dealing Party Commit Share)
    (I : Finset Party) :
    (d.restrict I).commit = d.commit := rfl

/-- Restricting a dealing projects each coalition member's share. -/
@[simp, scoped grind =]
theorem Dealing.restrict_shares {Party Commit Share : Type*} (d : Dealing Party Commit Share)
    (I : Finset Party) (i : I) :
    (d.restrict I).shares i = d.shares i.val := rfl

/-- A coalition opening presented against a commitment: the opening coalition and claimed shares.
Only entries for parties in `parties` are read. -/
@[ext] structure Opening (Party Share : Type*) where
  /-- Coalition presenting the opening. -/
  parties : Finset Party
  /-- Claimed share of each party. -/
  shares : Party → Share

/-- A malicious dealer's equivocation attempt: one commitment together with two claimed
openings. -/
@[ext] structure Equivocation (Party Commit Share : Type*) where
  /-- Broadcast commitment under attack. -/
  commit : Commit
  /-- First coalition opening. -/
  first : Opening Party Share
  /-- Second coalition opening. -/
  second : Opening Party Share

/-- Canonical Verifiable Secret Sharing (VSS) scheme interface with polynomial threshold `threshold`
(unauthorized coalitions satisfy `|I| ≤ threshold`, authorized coalitions satisfy
`threshold + 1 ≤ |S|`). -/
structure VSSScheme (Party Secret Commit Share : Type*) where
  /-- Privacy threshold `t`: at most `t` corrupted shares reveal no secret, while `t + 1` verified
  shares reconstruct. -/
  threshold : ℕ
  /-- Probabilistic dealing algorithm mapping a secret to a commitment and per-party shares. -/
  deal : Secret → PMF (Dealing Party Commit Share)
  /-- Public share-verification predicate checking party `i`'s share against the commitment. -/
  verifyShare : Commit → Party → Share → Prop
  /-- Deterministic reconstruction from shares held by a coalition `S`. -/
  reconstruct : (S : Finset Party) → (S → Share) → Secret

namespace VSSScheme

variable {Party Secret Commit Share : Type*}

/-- A coalition `S` is authorized for `vss` when it has at least `vss.threshold + 1` parties. -/
@[expose] def Authorized (vss : VSSScheme Party Secret Commit Share) (S : Finset Party) : Prop :=
  vss.threshold + 1 ≤ S.card

/-- Linear characterization of `VSSScheme.Authorized`. -/
@[scoped grind =]
theorem authorized_iff (vss : VSSScheme Party Secret Commit Share) (S : Finset Party) :
    vss.Authorized S ↔ vss.threshold + 1 ≤ S.card := Iff.rfl

/-- **Correctness** of a VSS scheme: every honest dealing produces shares that verify for every
party, and every authorized coalition reconstructs the dealt secret. -/
@[expose] def Correct (vss : VSSScheme Party Secret Commit Share) : Prop :=
  ∀ (s : Secret), ∀ d ∈ (vss.deal s).support,
    (∀ i : Party, vss.verifyShare d.commit i (d.shares i)) ∧
    ∀ (S : Finset Party), vss.Authorized S →
      vss.reconstruct S (fun i => d.shares i.val) = s

/-- **Unconditional verifiability (cross-coalition consistency)**: for *any* commitment `C`
(including one chosen by a malicious dealer), any two authorized coalitions holding verified shares
reconstruct the exact same secret. -/
@[expose] def Verifiable (vss : VSSScheme Party Secret Commit Share) : Prop :=
  ∀ (C : Commit) (S₁ S₂ : Finset Party), vss.Authorized S₁ → vss.Authorized S₂ →
    ∀ (σ₁ : S₁ → Share) (σ₂ : S₂ → Share),
      (∀ i : S₁, vss.verifyShare C i.val (σ₁ i)) →
      (∀ i : S₂, vss.verifyShare C i.val (σ₂ i)) →
      vss.reconstruct S₁ σ₁ = vss.reconstruct S₂ σ₂

/-- View distribution observed by coalition `I` when the dealer deals secret `s`. -/
@[expose] noncomputable def coalitionView (vss : VSSScheme Party Secret Commit Share)
    (I : Finset Party) (s : Secret) : PMF (CoalitionView Party Commit Share I) :=
  (vss.deal s).map (·.restrict I)

/-- VSS hiding experiment for coalition `I`, secret `s`, and randomized distinguisher `D`. -/
@[expose] noncomputable def hidingGame (vss : VSSScheme Party Secret Commit Share)
    (I : Finset Party) (s : Secret)
    (D : CoalitionView Party Commit Share I → PMF Bool) : Game :=
  (vss.coalitionView I s).bind D

/-- Distinguishing advantage of `D` between dealings of `s₀` and `s₁` given coalition `I`'s
view. -/
@[expose] noncomputable def hidingAdvantage (vss : VSSScheme Party Secret Commit Share)
    (I : Finset Party) (s₀ s₁ : Secret)
    (D : CoalitionView Party Commit Share I → PMF Bool) : ℝ≥0 :=
  Game.advantage (vss.hidingGame I s₀ D) (vss.hidingGame I s₁ D)

/-- Real-valued probability expansion of `hidingAdvantage`. -/
theorem coe_hidingAdvantage (vss : VSSScheme Party Secret Commit Share)
    (I : Finset Party) (s₀ s₁ : Secret)
    (D : CoalitionView Party Commit Share I → PMF Bool) :
    (vss.hidingAdvantage I s₀ s₁ D : ℝ) =
      |Pr[vss.hidingGame I s₀ D] - Pr[vss.hidingGame I s₁ D]| := by
  rw [hidingAdvantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]

/-- **Unconditional (perfect) hiding**: every unbounded distinguisher has advantage `0` between
any two secrets on every unauthorized coalition `|I| ≤ threshold`. -/
@[expose] def UnconditionalHiding (vss : VSSScheme Party Secret Commit Share) : Prop :=
  ∀ (I : Finset Party), I.card ≤ vss.threshold → ∀ (s₀ s₁ : Secret)
    (D : CoalitionView Party Commit Share I → PMF Bool),
    vss.hidingAdvantage I s₀ s₁ D = 0

/-- Vanishing hiding advantage for every distinguisher is equivalent to identical coalition views
for all secrets on every unauthorized coalition `|I| ≤ threshold`. -/
theorem unconditionalHiding_iff_coalitionView_eq (vss : VSSScheme Party Secret Commit Share) :
    vss.UnconditionalHiding ↔
      ∀ (I : Finset Party), I.card ≤ vss.threshold → ∀ (s₀ s₁ : Secret),
        vss.coalitionView I s₀ = vss.coalitionView I s₁ := by
  constructor
  · intro h I hI s₀ s₁
    ext view
    classical
    have hv := h I hI s₀ s₁ (fun r => PMF.pure (decide (r = view)))
    rw [hidingAdvantage, Game.advantage, nnDist_eq_zero, hidingGame, hidingGame,
      Game.succProbability, Game.succProbability,
      Probability.PMF.bind_pure_decide_eq_apply_true',
      Probability.PMF.bind_pure_decide_eq_apply_true'] at hv
    exact (ENNReal.toNNReal_eq_toNNReal_iff' (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)).mp hv
  · intro h I hI s₀ s₁ D
    rw [hidingAdvantage, hidingGame, hidingGame, h I hI s₀ s₁]
    exact Game.advantage_self _

/-- A constant distinguisher achieves hiding advantage `0 < 1` (non-vacuity baseline). -/
theorem constantDistinguisher_hidingAdvantage_eq_zero (vss : VSSScheme Party Secret Commit Share)
    (I : Finset Party) (s₀ s₁ : Secret) (b : Bool) :
    vss.hidingAdvantage I s₀ s₁ (fun _ => PMF.pure b) = 0 := by
  simp only [hidingAdvantage, hidingGame, PMF.bind_const, Game.advantage_self]

/-- An opening verifies against commitment `C` when its coalition is authorized and every member's
share passes `vss.verifyShare`. -/
@[expose] def OpeningVerifies (vss : VSSScheme Party Secret Commit Share) (C : Commit)
    (o : Opening Party Share) : Prop :=
  vss.Authorized o.parties ∧ ∀ i ∈ o.parties, vss.verifyShare C i (o.shares i)

/-- A malicious-dealer equivocation succeeds when both openings verify against `e.commit` yet
reconstruct distinct secrets. -/
@[expose] def EquivocationValid (vss : VSSScheme Party Secret Commit Share)
    (e : Equivocation Party Commit Share) : Prop :=
  vss.OpeningVerifies e.commit e.first ∧
    vss.OpeningVerifies e.commit e.second ∧
    vss.reconstruct e.first.parties (fun i => e.first.shares i.val) ≠
      vss.reconstruct e.second.parties (fun i => e.second.shares i.val)

/-- **Malicious-dealer equivocation (binding) game**: the dealer `A` outputs a commitment and two
openings, winning iff `vss.EquivocationValid e`. -/
@[expose] noncomputable def equivocationGame (vss : VSSScheme Party Secret Commit Share)
    (A : PMF (Equivocation Party Commit Share)) : Game :=
  open scoped Classical in
  A.map fun e => decide (vss.EquivocationValid e)

/-- Unconditional verifiability implies zero equivocation success probability against every
malicious dealer (both in `ℝ≥0` via `Game.succProbability` and in `ℝ` via `Pr[...]`). -/
theorem Verifiable.equivocationGame_succProbability_eq_zero
    {vss : VSSScheme Party Secret Commit Share} (hver : vss.Verifiable)
    (A : PMF (Equivocation Party Commit Share)) :
    Game.succProbability (vss.equivocationGame A) = 0 ∧
      Pr[vss.equivocationGame A] = 0 := by
  have hfalse : vss.equivocationGame A = PMF.pure false := by
    classical
    unfold equivocationGame
    have hfun : (fun e => decide (vss.EquivocationValid e)) = fun _ => false := by
      funext e
      rw [decide_eq_false_iff_not]
      rintro ⟨⟨hA₁, hV₁⟩, ⟨hA₂, hV₂⟩, hne⟩
      exact hne (hver e.commit e.first.parties e.second.parties hA₁ hA₂ _ _
        (fun i => hV₁ i.val i.property) (fun i => hV₂ i.val i.property))
    rw [hfun]
    simp only [PMF.map, Function.comp_def, PMF.bind_const]
  rw [hfalse]
  exact ⟨by simp [Game.succProbability], by simp⟩

/-- **Secret-recovery (one-wayness) game**: sample a uniformly random secret `s`, give adversary
`A` coalition `I`'s view, and accept iff `A` recovers `s`. -/
@[expose] noncomputable def secretRecoveryGame [Fintype Secret] [Nonempty Secret]
    (vss : VSSScheme Party Secret Commit Share) (I : Finset Party)
    (A : CoalitionView Party Commit Share I → PMF Secret) : Game :=
  open scoped Classical in
  (PMF.uniformOfFintype Secret).bind fun s =>
    (vss.coalitionView I s).bind fun view =>
      (A view).map fun s' => decide (s' = s)

/-- Under unconditional hiding, every unbounded adversary recovers a uniformly random secret from
an unauthorized coalition's view with probability exactly `1 / |Secret|`. -/
theorem UnconditionalHiding.secretRecoveryGame_succProbability_eq [Fintype Secret] [Nonempty Secret]
    {vss : VSSScheme Party Secret Commit Share} (hhide : vss.UnconditionalHiding)
    {I : Finset Party} (hI : I.card ≤ vss.threshold)
    (A : CoalitionView Party Commit Share I → PMF Secret) :
    Game.succProbability (vss.secretRecoveryGame I A) = (Fintype.card Secret : ℝ≥0)⁻¹ ∧
      Pr[vss.secretRecoveryGame I A] = (Fintype.card Secret : ℝ)⁻¹ := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty Secret›
  have hview : ∀ s : Secret, vss.coalitionView I s = vss.coalitionView I s₀ :=
    fun s => (unconditionalHiding_iff_coalitionView_eq vss).mp hhide I hI s s₀
  have hgame : vss.secretRecoveryGame I A =
      (PMF.uniformOfFintype Secret).bind fun s => PMF.pure (decide (s₀ = s)) := by
    unfold secretRecoveryGame
    simp_rw [hview]
    rw [PMF.bind_comm]
    have hconst : ∀ view : CoalitionView Party Commit Share I,
        ((PMF.uniformOfFintype Secret).bind fun s => (A view).map fun s' => decide (s' = s)) =
          (PMF.uniformOfFintype Secret).bind fun s => PMF.pure (decide (s₀ = s)) := by
      intro view
      simp only [PMF.map, Function.comp_def]
      rw [PMF.bind_comm]
      have hinner : ∀ s' : Secret,
          ((PMF.uniformOfFintype Secret).bind fun s => PMF.pure (decide (s' = s))) =
            (PMF.uniformOfFintype Secret).bind fun s => PMF.pure (decide (s₀ = s)) := by
        intro s'
        relabel_uniform ← (Equiv.swap s' s₀) with s
        congr 1
        by_cases hs : s = s₀
        · subst hs; simp
        · have hne : s' ≠ Equiv.swap s' s₀ s := by
            intro h
            exact hs (by simpa using (congrArg (Equiv.swap s' s₀) h).symm)
          simp [hne, Ne.symm hs]
      simp_rw [hinner]
      exact PMF.bind_const _ _
    simp_rw [hconst]
    exact PMF.bind_const _ _
  have hnn : Game.succProbability (vss.secretRecoveryGame I A) = (Fintype.card Secret : ℝ≥0)⁻¹ := by
    rw [hgame, Game.succProbability, Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true]
    simp
  exact ⟨hnn, by rw [← Game.coe_succProbability, hnn]; simp⟩

end VSSScheme

end Interface

/-! ### 2. Feldman VSS Instantiation, Non-Semantic-Hiding Witness, and Asymptotic DL Secrecy -/

section FeldmanInstance

variable {F Party G : Type*} [Field F] [Fintype F] [Fintype Party]
  [AddCommGroup G] [Module F G]

/-- **Feldman VSS** instantiated in `VSSScheme`, directly wrapping
`Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman`. -/
@[expose] noncomputable def feldmanVSS (params : Shamir.Params F Party) (g : G) :
    VSSScheme Party F (Fin (params.threshold + 1) → G) F where
  threshold := params.threshold
  deal s := (PMF.uniformOfFintype (Shamir.Randomness params)).map fun r =>
    ⟨Shamir.Feldman.commit params g r s, Shamir.share params r s⟩
  verifyShare C i s := Shamir.Feldman.verifyShare params g C i s
  reconstruct S σ := Shamir.reconstruct params S σ

/-- The threshold of `feldmanVSS` is `params.threshold`. -/
@[simp, scoped grind =]
theorem feldmanVSS_threshold (params : Shamir.Params F Party) (g : G) :
    (feldmanVSS params g).threshold = params.threshold := rfl

/-- Share verification of `feldmanVSS` is `Shamir.Feldman.verifyShare`. -/
@[simp, scoped grind =]
theorem feldmanVSS_verifyShare (params : Shamir.Params F Party) (g : G)
    (C : Fin (params.threshold + 1) → G) (i : Party) (s : F) :
    (feldmanVSS params g).verifyShare C i s = Shamir.Feldman.verifyShare params g C i s := rfl

/-- Reconstruction of `feldmanVSS` is `Shamir.reconstruct`. -/
@[simp, scoped grind =]
theorem feldmanVSS_reconstruct (params : Shamir.Params F Party) (g : G)
    (S : Finset Party) (σ : S → F) :
    (feldmanVSS params g).reconstruct S σ = Shamir.reconstruct params S σ := rfl

/-- **Correctness of Feldman VSS**: honest shares verify and authorized coalitions reconstruct the
dealt secret. -/
theorem feldmanVSS_correct (params : Shamir.Params F Party) (g : G) :
    (feldmanVSS params g).Correct := by
  intro s d hd
  rw [feldmanVSS, PMF.mem_support_map_iff] at hd
  rcases hd with ⟨r, -, rfl⟩
  exact ⟨fun i => Shamir.Feldman.verifyShare_commit params g r s i,
    fun S hS => Shamir.reconstruct_share_eq_secret params r s hS⟩

/-- **Unconditional verifiability of Feldman VSS**: whenever `g ≠ 0`, any two authorized coalitions
with verified shares against the same commitment vector reconstruct the same secret. -/
theorem feldmanVSS_verifiable (params : Shamir.Params F Party) {g : G} (hg : g ≠ 0) :
    (feldmanVSS params g).Verifiable :=
  fun C _ _ hS₁ hS₂ σ₁ σ₂ hver₁ hver₂ =>
    Shamir.Feldman.reconstruct_eq_of_verified params hg C hS₁ hS₂ σ₁ σ₂ hver₁ hver₂

/-- **Zero equivocation for Feldman VSS** (and checked `< 1` non-vacuity witness): whenever
`g ≠ 0`, every malicious dealer wins `equivocationGame` with probability `0 < 1`. -/
theorem feldmanVSS_equivocation_eq_zero (params : Shamir.Params F Party) {g : G} (hg : g ≠ 0)
    (A : PMF (Equivocation Party (Fin (params.threshold + 1) → G) F)) :
    Game.succProbability ((feldmanVSS params g).equivocationGame A) = 0 ∧
      Pr[(feldmanVSS params g).equivocationGame A] = 0 :=
  (feldmanVSS_verifiable params hg).equivocationGame_succProbability_eq_zero A

/-- Distinguisher breaking semantic hiding of Feldman VSS by testing `C_0 = s₀ • g`. -/
@[expose] noncomputable def feldmanSecretDistinguisher [DecidableEq G]
    (params : Shamir.Params F Party) (g : G) (I : Finset Party) (s₀ : F) :
    CoalitionView Party (Fin (params.threshold + 1) → G) F I → PMF Bool :=
  fun view => PMF.pure (decide (view.commit 0 = s₀ • g))

/-- **Non-semantic-hiding witness for Feldman VSS**: whenever `g ≠ 0` and `s₀ ≠ s₁`,
`feldmanSecretDistinguisher` distinguishes dealings of `s₀` and `s₁` with exact advantage `1`,
even for the empty coalition `I = ∅` (because `C_0 = s • g` deterministically reveals `s • g`). -/
theorem feldmanVSS_hidingAdvantage_eq_one [DecidableEq G] (params : Shamir.Params F Party)
    {g : G} (hg : g ≠ 0) (I : Finset Party) {s₀ s₁ : F} (hne : s₀ ≠ s₁) :
    (feldmanVSS params g).hidingAdvantage I s₀ s₁
      (feldmanSecretDistinguisher params g I s₀) = 1 := by
  have h0 : (feldmanVSS params g).hidingGame I s₀ (feldmanSecretDistinguisher params g I s₀) =
      PMF.pure true := by
    simp [VSSScheme.hidingGame, VSSScheme.coalitionView, feldmanVSS, feldmanSecretDistinguisher,
      PMF.map_comp, PMF.bind_map, Function.comp_def, PMF.bind_const]
  have h1 : (feldmanVSS params g).hidingGame I s₁ (feldmanSecretDistinguisher params g I s₀) =
      PMF.pure false := by
    have hneq : s₁ • g ≠ s₀ • g := fun heq => hne.symm (smul_left_injective F hg heq)
    simp [VSSScheme.hidingGame, VSSScheme.coalitionView, feldmanVSS, feldmanSecretDistinguisher,
      PMF.map_comp, PMF.bind_map, Function.comp_def, hneq, PMF.bind_const]
  rw [VSSScheme.hidingAdvantage, h0, h1, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- Feldman VSS is not unconditionally hiding whenever `g ≠ 0`. -/
theorem feldmanVSS_not_unconditionalHiding (params : Shamir.Params F Party)
    {g : G} (hg : g ≠ 0) :
    ¬ (feldmanVSS params g).UnconditionalHiding := by
  classical
  intro hhide
  have h0 := hhide ∅ (Nat.zero_le _) 0 1 (feldmanSecretDistinguisher params g ∅ 0)
  have h1 := feldmanVSS_hidingAdvantage_eq_one params hg ∅ (zero_ne_one (α := F))
  exact zero_ne_one (h0.symm.trans h1)

end FeldmanInstance

section FeldmanAsymptoticBridge

open Turing.MultiTapeTM

/-- Encode a typed `feldmanVSS` coalition view over a `PrimeOrderGroupFamily` as a word-level
`Shamir.Feldman.WordView` along a party listing `l` inside `I`. -/
@[expose] def encodeFeldmanCoalitionView (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party) {I : Finset Party}
    (l : List I)
    (view : CoalitionView Party (Fin (params.threshold + 1) → F.Carrier d)
      (ZMod (F.order d)) I) : Shamir.Feldman.WordView where
  commitments := List.ofFn fun j => F.encode d (view.commit j)
  shares := l.map fun i =>
    { node := (params.point i.val).val, value := (view.shares i).val }

/-- **Typed-to-word view bridge for Feldman VSS**: encoding the `feldmanVSS` coalition view
distribution produces `Shamir.Feldman.realWordViewDist` exactly. -/
theorem feldmanVSS_coalitionView_map_encode_eq_realWordViewDist (F : PrimeOrderGroupFamily)
    (d : F.Desc) {Party : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party) {I : Finset Party} (l : List I)
    (s : ZMod (F.order d)) :
    letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    ((feldmanVSS params (F.generator d)).coalitionView I s).map
        (encodeFeldmanCoalitionView F d params l) =
      Shamir.Feldman.realWordViewDist F d params.threshold
        (l.map fun i => (params.point i.val).val) s := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [VSSScheme.coalitionView, feldmanVSS, Shamir.Feldman.realWordViewDist, PMF.map_comp]
  congr 1
  funext r
  have hpts : (l.map fun i : I => (params.point i.val).val) =
      (l.map Subtype.val).map fun i => (params.point i).val := by
    simp
  rw [hpts, Shamir.Feldman.realWordView_eq_commit_share F d params (l.map Subtype.val) s r]
  simp [encodeFeldmanCoalitionView, Function.comp_def, Dealing.restrict]

/-- **Asymptotic computational secrecy (one-wayness) of Feldman VSS under `DiscreteLog`**:
directly bridges `feldmanVSS` to `Shamir.Feldman.negligible_secretRecoveryGame_of_discreteLog`
under `PrimeOrderGroupFamily.DiscreteLog` (no new hardness assumptions). -/
theorem feldmanVSS_secretRecovery_of_discreteLog (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (hDL : F.DiscreteLog setup)
    {threshold : F.Desc → ℕ} {coalition : F.Desc → List ℕ}
    (hthreshold : ComputableInPolyTime threshold F.encDesc encUnary)
    (hcoalition : ComputableInPolyTime coalition F.encDesc (encList encNat))
    (hvalid : ∀ n, ∀ d ∈ (setup n).support, (coalition d).length ≤ threshold d ∧
      ∀ x ∈ coalition d, (x : ZMod (F.order d)) ≠ 0)
    {A : ℕ → F.Desc × Shamir.Feldman.WordView → ProbComp (List Bool)}
    (hA : IsPPTOn (Shamir.Feldman.encAdvInput F) encBits (fun inp => A inp.1 inp.2)) :
    Negligible fun n =>
      Game.succProbability (Shamir.Feldman.secretRecoveryGame F setup threshold coalition A n) :=
  Shamir.Feldman.negligible_secretRecoveryGame_of_discreteLog F setup hDL hthreshold hcoalition
    hvalid hA

end FeldmanAsymptoticBridge

/-! ### 3. Pedersen VSS Instantiation, Unconditional Hiding, and Asymptotic DL Binding -/

/-- Convert a unified `VSS.Equivocation` for Pedersen VSS into a `Shamir.Pedersen.Equivocation`. -/
@[expose] def toPedersenEquivocation {F Party G : Type*} {t : ℕ}
    (e : Equivocation Party (Fin (t + 1) → G) (Shamir.Pedersen.Share F)) :
    Shamir.Pedersen.Equivocation F G Party t where
  commitments := e.commit
  first :=
    { parties := e.first.parties
      value := fun i => (e.first.shares i).value
      blinding := fun i => (e.first.shares i).blinding }
  second :=
    { parties := e.second.parties
      value := fun i => (e.second.shares i).value
      blinding := fun i => (e.second.shares i).blinding }

/-- `toPedersenEquivocation` preserves the commitment vector. -/
@[simp, scoped grind =]
theorem toPedersenEquivocation_commitments {F Party G : Type*} {t : ℕ}
    (e : Equivocation Party (Fin (t + 1) → G) (Shamir.Pedersen.Share F)) :
    (toPedersenEquivocation e).commitments = e.commit := rfl

section PedersenInstance

variable {F Party G : Type*} [Field F] [Fintype F] [Fintype Party]
  [AddCommGroup G] [Module F G]

/-- **Pedersen VSS** instantiated in `VSSScheme`, directly wrapping
`Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen`. -/
@[expose] noncomputable def pedersenVSS (params : Shamir.Params F Party) (g h : G) :
    VSSScheme Party F (Fin (params.threshold + 1) → G) (Shamir.Pedersen.Share F) where
  threshold := params.threshold
  deal s := (Shamir.Pedersen.dealDist params g h s).map fun d => ⟨d.commitments, d.shares⟩
  verifyShare C i sh := Shamir.Pedersen.verifyShare params g h C i sh.value sh.blinding
  reconstruct S σ := Shamir.reconstruct params S fun i => (σ i).value

/-- The threshold of `pedersenVSS` is `params.threshold`. -/
@[simp, scoped grind =]
theorem pedersenVSS_threshold (params : Shamir.Params F Party) (g h : G) :
    (pedersenVSS params g h).threshold = params.threshold := rfl

/-- Share verification of `pedersenVSS` is `Shamir.Pedersen.verifyShare`. -/
@[simp, scoped grind =]
theorem pedersenVSS_verifyShare (params : Shamir.Params F Party) (g h : G)
    (C : Fin (params.threshold + 1) → G) (i : Party) (sh : Shamir.Pedersen.Share F) :
    (pedersenVSS params g h).verifyShare C i sh =
      Shamir.Pedersen.verifyShare params g h C i sh.value sh.blinding := rfl

/-- Reconstruction of `pedersenVSS` is `Shamir.reconstruct` on secret share values. -/
@[simp, scoped grind =]
theorem pedersenVSS_reconstruct (params : Shamir.Params F Party) (g h : G)
    (S : Finset Party) (σ : S → Shamir.Pedersen.Share F) :
    (pedersenVSS params g h).reconstruct S σ =
      Shamir.reconstruct params S (fun i => (σ i).value) := rfl

/-- **Correctness of Pedersen VSS**: honest share pairs verify and authorized coalitions
reconstruct the dealt secret. -/
theorem pedersenVSS_correct (params : Shamir.Params F Party) (g h : G) :
    (pedersenVSS params g h).Correct := by
  intro s d hd
  simp only [pedersenVSS, Shamir.Pedersen.dealDist, PMF.map_comp, PMF.mem_support_map_iff] at hd
  rcases hd with ⟨⟨b₀, r_a, r_b⟩, -, rfl⟩
  exact ⟨fun i => Shamir.Pedersen.verifyShare_commit params g h r_a s r_b b₀ i,
    fun S hS => Shamir.reconstruct_share_eq_secret params r_a s hS⟩

/-- Exact distribution bridge between `(pedersenVSS params g h).coalitionView` and
`Shamir.Pedersen.coalitionViewDist`. -/
theorem pedersenVSS_coalitionView_eq_map (params : Shamir.Params F Party) (g h : G)
    (I : Finset Party) (s : F) :
    (pedersenVSS params g h).coalitionView I s =
      (Shamir.Pedersen.coalitionViewDist params g h I s).map fun d =>
        ⟨d.commitments, d.shares⟩ := by
  simp only [VSSScheme.coalitionView, pedersenVSS, Shamir.Pedersen.coalitionViewDist, PMF.map_comp]
  rfl

/-- **Unconditional (perfect) hiding of Pedersen VSS**: whenever `h = β • g` with `β ≠ 0`, every
unbounded distinguisher has exact advantage `0` on every unauthorized coalition `|I| ≤ threshold`
and every pair of secrets `s₀, s₁`. -/
theorem pedersenVSS_unconditionalHiding (params : Shamir.Params F Party) {g h : G}
    (hh : ∃ β : F, β ≠ 0 ∧ h = β • g) :
    (pedersenVSS params g h).UnconditionalHiding :=
  (VSSScheme.unconditionalHiding_iff_coalitionView_eq _).mpr fun I hI s₀ s₁ => by
    rw [pedersenVSS_coalitionView_eq_map, pedersenVSS_coalitionView_eq_map,
      Shamir.Pedersen.coalitionViewDist_eq params hh I hI s₀ s₁]

/-- Corollary: under unconditional hiding, every unbounded adversary recovers a uniform secret
from a Pedersen VSS unauthorized coalition view with probability exactly `1 / |F|`. -/
theorem pedersenVSS_secretRecovery_eq_inv_card (params : Shamir.Params F Party) {g h : G}
    (hh : ∃ β : F, β ≠ 0 ∧ h = β • g) {I : Finset Party} (hI : I.card ≤ params.threshold)
    (A : CoalitionView Party (Fin (params.threshold + 1) → G) (Shamir.Pedersen.Share F) I → PMF F) :
    Game.succProbability ((pedersenVSS params g h).secretRecoveryGame I A) =
        (Fintype.card F : ℝ≥0)⁻¹ ∧
      Pr[(pedersenVSS params g h).secretRecoveryGame I A] = (Fintype.card F : ℝ)⁻¹ :=
  (pedersenVSS_unconditionalHiding params hh).secretRecoveryGame_succProbability_eq hI A

/-- Validity in `pedersenVSS` coincides identically with `Shamir.Pedersen.Equivocation.Valid`. -/
theorem pedersenVSS_equivocationValid_iff (params : Shamir.Params F Party) (g h : G)
    (e : Equivocation Party (Fin (params.threshold + 1) → G) (Shamir.Pedersen.Share F)) :
    (pedersenVSS params g h).EquivocationValid e ↔
      (toPedersenEquivocation e).Valid params g h :=
  Iff.rfl

/-- **Discrete-log witness extraction** from any valid `pedersenVSS` equivocation when `g ≠ 0`. -/
theorem pedersenVSS_equivocation_extractDLog (params : Shamir.Params F Party) {g h : G}
    (hg : g ≠ 0)
    {e : Equivocation Party (Fin (params.threshold + 1) → G) (Shamir.Pedersen.Share F)}
    (he : (pedersenVSS params g h).EquivocationValid e) :
    (toPedersenEquivocation e).dlog params • g = h :=
  Shamir.Pedersen.Equivocation.dlog_smul_eq params hg
    ((pedersenVSS_equivocationValid_iff params g h e).mp he)

end PedersenInstance

section PedersenAsymptoticBridge

open Turing.MultiTapeTM

/-- Any valid unified `pedersenVSS` equivocation over `PrimeOrderGroupFamily` encodes to a valid
word-level `Shamir.Pedersen.WordEquivocation`. -/
theorem encodePedersenEquivocation_valid (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party) {h : F.Carrier d}
    {e : Equivocation Party (Fin (params.threshold + 1) → F.Carrier d)
      (Shamir.Pedersen.Share (ZMod (F.order d)))}
    (he : letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
      (pedersenVSS params (F.generator d) h).EquivocationValid e) :
    (Shamir.Pedersen.encodeEquivocation F d params (toPedersenEquivocation e)).Valid F d
      params.threshold h := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  exact Shamir.Pedersen.encodeEquivocation_valid F d params
    ((pedersenVSS_equivocationValid_iff params (F.generator d) h e).mp he)

/-- **Asymptotic computational binding of Pedersen VSS under `DiscreteLog`**: directly bridges
`pedersenVSS` to `Shamir.Pedersen.negligible_bindingGame_of_discreteLog` under
`PrimeOrderGroupFamily.DiscreteLog` (no new hardness assumptions). -/
theorem pedersenVSS_binding_of_discreteLog (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (hDL : F.DiscreteLog setup) (threshold : F.Desc → ℕ)
    (A : ℕ → F.Desc × List Bool → ProbComp Shamir.Pedersen.WordEquivocation)
    (hA : IsPPTOn F.encDiscreteLogInput Shamir.Pedersen.encWordEquivocation
      (fun input => A input.1 input.2)) :
    Negligible fun n =>
      Game.succProbability (Shamir.Pedersen.bindingGame F setup threshold A n) :=
  Shamir.Pedersen.negligible_bindingGame_of_discreteLog F setup hDL threshold A hA

end PedersenAsymptoticBridge

/-! ### 4. Malicious-Dealer Equivocation Attack Witnesses and Non-Vacuity -/

section AttackWitnesses

variable {F Party G : Type*} [Field F] [Fintype F] [Fintype Party]
  [AddCommGroup G] [Module F G]

/-- **Naive unverified Shamir VSS**: standard Shamir dealing and reconstruction, but with a
vacuous share verification check (`True`). -/
@[expose] noncomputable def naiveUnverifiedVSS (params : Shamir.Params F Party) :
    VSSScheme Party F Unit F where
  threshold := params.threshold
  deal s := (PMF.uniformOfFintype (Shamir.Randomness params)).map fun r =>
    ⟨(), Shamir.share params r s⟩
  verifyShare _ _ _ := True
  reconstruct S σ := Shamir.reconstruct params S σ

/-- The threshold of `naiveUnverifiedVSS` is `params.threshold`. -/
@[simp, scoped grind =]
theorem naiveUnverifiedVSS_threshold (params : Shamir.Params F Party) :
    (naiveUnverifiedVSS params).threshold = params.threshold := rfl

/-- Share verification of `naiveUnverifiedVSS` is vacuously `True`. -/
@[simp, scoped grind =]
theorem naiveUnverifiedVSS_verifyShare (params : Shamir.Params F Party) (c : Unit) (i : Party)
    (s : F) :
    (naiveUnverifiedVSS params).verifyShare c i s = True := rfl

/-- Reconstruction of `naiveUnverifiedVSS` is `Shamir.reconstruct`. -/
@[simp, scoped grind =]
theorem naiveUnverifiedVSS_reconstruct (params : Shamir.Params F Party) (S : Finset Party)
    (σ : S → F) :
    (naiveUnverifiedVSS params).reconstruct S σ = Shamir.reconstruct params S σ := rfl

/-- `naiveUnverifiedVSS` is still `Correct`, showing correctness alone does not enforce binding. -/
theorem naiveUnverifiedVSS_correct (params : Shamir.Params F Party) :
    (naiveUnverifiedVSS params).Correct := by
  intro s d hd
  rw [naiveUnverifiedVSS, PMF.mem_support_map_iff] at hd
  rcases hd with ⟨r, -, rfl⟩
  exact ⟨fun _ => trivial, fun S hS => Shamir.reconstruct_share_eq_secret params r s hS⟩

/-- Malicious dealer attacking `naiveUnverifiedVSS`: opens the dummy commitment to all-`0` shares
and all-`1` shares over `Finset.univ`, reconstructing `0 ≠ 1`. -/
@[expose] noncomputable def naiveEquivocator (_params : Shamir.Params F Party) :
    PMF (Equivocation Party Unit F) :=
  PMF.pure
    { commit := ()
      first := ⟨Finset.univ, fun _ => 0⟩
      second := ⟨Finset.univ, fun _ => 1⟩ }

omit [Fintype F] in
private theorem reconstruct_const_univ (params : Shamir.Params F Party) (a : F) :
    Shamir.reconstruct params Finset.univ (fun _ => a) = a := by
  simpa [Shamir.share_zero_randomness] using
    Shamir.reconstruct_share_eq_secret params 0 a (Shamir.authorized_univ params)

/-- **Checked malicious-dealer equivocation witness (`naiveUnverifiedVSS`)**: `naiveEquivocator`
wins `equivocationGame` with exact `Game.succProbability = 1`, `Pr[...] = 1`, and
`Game.advantage ... (PMF.pure false) = 1`. -/
theorem naiveUnverifiedVSS_equivocation_succProbability_eq_one (params : Shamir.Params F Party) :
    Game.succProbability ((naiveUnverifiedVSS params).equivocationGame (naiveEquivocator params)) =
        1 ∧
      Pr[(naiveUnverifiedVSS params).equivocationGame (naiveEquivocator params)] = 1 ∧
      Game.advantage ((naiveUnverifiedVSS params).equivocationGame (naiveEquivocator params))
        (PMF.pure false) = 1 := by
  have hvalid : (naiveUnverifiedVSS params).EquivocationValid
      ⟨(), ⟨Finset.univ, fun _ => 0⟩, ⟨Finset.univ, fun _ => 1⟩⟩ :=
    ⟨⟨Shamir.authorized_univ params, fun _ _ => trivial⟩,
      ⟨Shamir.authorized_univ params, fun _ _ => trivial⟩, by
      simp only [naiveUnverifiedVSS_reconstruct, reconstruct_const_univ]
      exact zero_ne_one⟩
  have hgame : (naiveUnverifiedVSS params).equivocationGame (naiveEquivocator params) =
      PMF.pure true := by
    classical
    simp [VSSScheme.equivocationGame, naiveEquivocator, hvalid]
  rw [hgame]
  exact ⟨by simp [Game.succProbability], by simp, by simp [Game.succProbability]⟩

/-- `naiveUnverifiedVSS` fails unconditional verifiability. -/
theorem naiveUnverifiedVSS_not_verifiable (params : Shamir.Params F Party) :
    ¬ (naiveUnverifiedVSS params).Verifiable := by
  intro hver
  have h0 := (hver.equivocationGame_succProbability_eq_zero (naiveEquivocator params)).1
  have h1 := (naiveUnverifiedVSS_equivocation_succProbability_eq_one params).1
  exact zero_ne_one (h0.symm.trans h1)

/-- **Trapdoor Pedersen malicious-dealer equivocator**: knowing the discrete-logarithm trapdoor
`α ≠ 0` with `h = α • g`, commits to the constant polynomial `(s₁, r₁)` and opens the SAME
commitment vector to both `(s₁, r₁)` and `(s₂, r₁ - (s₂ - s₁) * α⁻¹)`. -/
@[expose] noncomputable def pedersenTrapdoorEquivocator (params : Shamir.Params F Party) (g : G)
    (α s₁ r₁ s₂ : F) :
    PMF (Equivocation Party (Fin (params.threshold + 1) → G) (Shamir.Pedersen.Share F)) :=
  let r₂ : F := r₁ - (s₂ - s₁) * α⁻¹
  PMF.pure
    { commit := Shamir.Pedersen.commit params g (α • g) 0 s₁ 0 r₁
      first := ⟨Finset.univ, fun _ => ⟨s₁, r₁⟩⟩
      second := ⟨Finset.univ, fun _ => ⟨s₂, r₂⟩⟩ }

/-- **Checked trapdoor Pedersen equivocation witness**: given trapdoor `α ≠ 0` with `h = α • g`
and any two distinct secrets `s₁ ≠ s₂`, `pedersenTrapdoorEquivocator` opens the exact same
Pedersen commitment vector to `s₁` and `s₂` with `Game.succProbability = 1`, `Pr[...] = 1`, and
`Game.advantage ... (PMF.pure false) = 1`. -/
theorem pedersenTrapdoorEquivocator_succProbability_eq_one (params : Shamir.Params F Party)
    (g : G) {α : F} (hα : α ≠ 0) (r₁ : F) {s₁ s₂ : F} (hne : s₁ ≠ s₂) :
    Game.succProbability
        ((pedersenVSS params g (α • g)).equivocationGame
          (pedersenTrapdoorEquivocator params g α s₁ r₁ s₂)) = 1 ∧
      Pr[(pedersenVSS params g (α • g)).equivocationGame
          (pedersenTrapdoorEquivocator params g α s₁ r₁ s₂)] = 1 ∧
      Game.advantage
        ((pedersenVSS params g (α • g)).equivocationGame
          (pedersenTrapdoorEquivocator params g α s₁ r₁ s₂))
        (PMF.pure false) = 1 := by
  let r₂ : F := r₁ - (s₂ - s₁) * α⁻¹
  have heval : ∀ i : Party,
      Shamir.Feldman.evalCommit (Shamir.Pedersen.commit params g (α • g) 0 s₁ 0 r₁)
          (params.point i) =
        s₁ • g + r₁ • (α • g) := fun i => by
    rw [Shamir.Pedersen.evalCommit_commit, Shamir.share_zero_randomness,
      Shamir.share_zero_randomness]
  have hvalid : (pedersenVSS params g (α • g)).EquivocationValid
      ⟨Shamir.Pedersen.commit params g (α • g) 0 s₁ 0 r₁,
        ⟨Finset.univ, fun _ => ⟨s₁, r₁⟩⟩, ⟨Finset.univ, fun _ => ⟨s₂, r₂⟩⟩⟩ := by
    refine ⟨⟨Shamir.authorized_univ params, fun i _ => ?_⟩,
      ⟨Shamir.authorized_univ params, fun i _ => ?_⟩, ?_⟩
    · simp only [pedersenVSS_verifyShare, Shamir.Pedersen.verifyShare, heval i]
    · simp only [pedersenVSS_verifyShare, Shamir.Pedersen.verifyShare, heval i, r₂, smul_smul,
        ← add_smul]
      congr 1
      calc s₂ + (r₁ - (s₂ - s₁) * α⁻¹) * α
          = s₂ + r₁ * α - (s₂ - s₁) * (α⁻¹ * α) := by ring
        _ = s₁ + r₁ * α := by rw [inv_mul_cancel₀ hα, mul_one]; ring
    · simp only [pedersenVSS_reconstruct, reconstruct_const_univ]
      exact hne
  have hgame : (pedersenVSS params g (α • g)).equivocationGame
      (pedersenTrapdoorEquivocator params g α s₁ r₁ s₂) = PMF.pure true := by
    classical
    dsimp only [r₂] at hvalid
    simp [VSSScheme.equivocationGame, pedersenTrapdoorEquivocator, hvalid]
  rw [hgame]
  exact ⟨by simp [Game.succProbability], by simp, by simp [Game.succProbability]⟩

/-- Pedersen VSS is NOT unconditionally verifiable when `h = α • g` with `α ≠ 0` (its binding is
strictly computational under `DiscreteLog`). -/
theorem pedersenVSS_not_verifiable (params : Shamir.Params F Party) (g : G) {α : F}
    (hα : α ≠ 0) :
    ¬ (pedersenVSS params g (α • g)).Verifiable := by
  intro hver
  have h0 := (hver.equivocationGame_succProbability_eq_zero
    (pedersenTrapdoorEquivocator params g α 0 0 1)).1
  have h1 := (pedersenTrapdoorEquivocator_succProbability_eq_one params g hα 0
    (zero_ne_one (α := F))).1
  exact zero_ne_one (h0.symm.trans h1)

/-- Honest non-equivocating dealer for Pedersen VSS: deals `s` honestly and presents the same
honest shares as both openings, achieving `Game.succProbability = 0 < 1` (non-vacuity witness). -/
@[expose] noncomputable def pedersenHonestEquivocationAttempt (params : Shamir.Params F Party)
    (g h : G) (s : F) :
    PMF (Equivocation Party (Fin (params.threshold + 1) → G) (Shamir.Pedersen.Share F)) :=
  ((pedersenVSS params g h).deal s).map fun d =>
    ⟨d.commit, ⟨Finset.univ, d.shares⟩, ⟨Finset.univ, d.shares⟩⟩

/-- **Non-vacuity witness for Pedersen equivocation**: an honest dealing opened twice succeeds in
`equivocationGame` with probability `0 < 1`. -/
theorem pedersenHonestEquivocationAttempt_succProbability_eq_zero (params : Shamir.Params F Party)
    (g h : G) (s : F) :
    Game.succProbability
        ((pedersenVSS params g h).equivocationGame
          (pedersenHonestEquivocationAttempt params g h s)) = 0 ∧
      Game.succProbability
        ((pedersenVSS params g h).equivocationGame
          (pedersenHonestEquivocationAttempt params g h s)) < 1 := by
  have hgame : (pedersenVSS params g h).equivocationGame
      (pedersenHonestEquivocationAttempt params g h s) = PMF.pure false := by
    classical
    simp only [VSSScheme.equivocationGame, pedersenHonestEquivocationAttempt, PMF.map_comp]
    have hfun : ((fun e => decide ((pedersenVSS params g h).EquivocationValid e)) ∘
        fun d : Dealing Party (Fin (params.threshold + 1) → G) (Shamir.Pedersen.Share F) =>
          ⟨d.commit, ⟨Finset.univ, d.shares⟩, ⟨Finset.univ, d.shares⟩⟩) = fun _ => false := by
      funext d
      simp [VSSScheme.EquivocationValid]
    rw [hfun]
    simp only [PMF.map, Function.comp_def, PMF.bind_const]
  rw [hgame]
  exact ⟨by simp [Game.succProbability], by simp [Game.succProbability]⟩

end AttackWitnesses

/-! ### 5. Bridge to Distributed Key Generation (`Threshold.DKG` and `Threshold.DKG.GJKR`) -/

section DKGBridge

variable {F Party G : Type*} [Field F] [Fintype F] [Fintype Party]
  [AddCommGroup G] [Module F G]

/-- Per-party share acceptance in `Threshold.DKG.DealerMessages` is exact conjunction of
`pedersenVSS` Phase-1 share verification and `feldmanVSS` Phase-2 share verification. -/
theorem dkg_dealerMessages_accepted_iff_vss (params : Shamir.Params F Party) (g h : G)
    (m : DKG.DealerMessages params G) (i : Party) :
    m.Accepted params g h i ↔
      (pedersenVSS params g h).verifyShare m.broadcast.phase1 i
          ⟨m.secretShare i, m.blindShare i⟩ ∧
        (feldmanVSS params g).verifyShare m.broadcast.phase2 i (m.secretShare i) :=
  Iff.rfl

/-- Project one `DKG.DealerCoins` value to a `pedersenVSS` `CoalitionView` for coalition `I`. -/
@[expose] noncomputable def dealerCoinsPhase1View (params : Shamir.Params F Party) (g h : G)
    (I : Finset Party) (c : DKG.DealerCoins params) :
    CoalitionView Party (Fin (params.threshold + 1) → G) (Shamir.Pedersen.Share F) I where
  commit := (c.broadcast params g h).phase1
  shares i := ⟨(c.corruptShares params I).secretShare i, (c.corruptShares params I).blindShare i⟩

/-- Sampling uniform `DKG.DealerCoins` and publishing its Phase-1 broadcast and coalition-`I`
shares induces the exact same view distribution as `(pedersenVSS params g h).coalitionView I 0`
(independent of the dealer's secret) whenever `h = γ • g` with `γ ≠ 0` and `|I| ≤ threshold`. -/
theorem dkg_dealerCoins_phase1_eq_pedersenVSS (params : Shamir.Params F Party) {g h : G}
    (hh : ∃ γ : F, γ ≠ 0 ∧ h = γ • g) {I : Finset Party} (hI : I.card ≤ params.threshold) :
    (PMF.uniformOfFintype (DKG.DealerCoins params)).map (dealerCoinsPhase1View params g h I) =
      (pedersenVSS params g h).coalitionView I 0 := by
  let e : DKG.DealerCoins params ≃ F × (F × Shamir.Randomness params × Shamir.Randomness params) :=
    { toFun := fun c => (c.secret, (c.blind, c.secretTail, c.blindTail))
      invFun := fun (s, b, st, bt) => ⟨s, st, b, bt⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have hsplit : (PMF.uniformOfFintype (DKG.DealerCoins params)).map
        (dealerCoinsPhase1View params g h I) =
      (PMF.uniformOfFintype F).bind fun s => (pedersenVSS params g h).coalitionView I s := by
    have hrhs : ((PMF.uniformOfFintype F).bind fun s =>
        (pedersenVSS params g h).coalitionView I s) =
        (PMF.uniformOfFintype
          (F × (F × Shamir.Randomness params × Shamir.Randomness params))).map
          (fun p => dealerCoinsPhase1View params g h I (e.symm p)) := by
      rw [← Probability.PMF.uniformOfFintype_bind_map
        (f := fun s p => dealerCoinsPhase1View params g h I (e.symm (s, p)))]
      congr 1
      funext s
      simp only [VSSScheme.coalitionView, pedersenVSS, Shamir.Pedersen.dealDist, PMF.map_comp]
      rfl
    rw [hrhs]
    relabel_uniform e with c
  rw [hsplit]
  have heq : ∀ s : F, (pedersenVSS params g h).coalitionView I s =
      (pedersenVSS params g h).coalitionView I 0 := fun s =>
    (VSSScheme.unconditionalHiding_iff_coalitionView_eq _).mp
      (pedersenVSS_unconditionalHiding params hh) I hI s 0
  simp_rw [heq]
  exact PMF.bind_const _ _

/-- Phase-1 DKG public-key bias game: runs the abstracted rushing Phase-1 `New-DKG` execution
`DKG.GJKR.publicKeyDist` and tests predicate `P : G → Bool` on the resulting joint public key. -/
@[expose] noncomputable def dkgPhase1BiasGame [DecidableEq Party] (params : Shamir.Params F Party)
    (g h : G) (I : Finset Party) (adv : DKG.GJKR.Adversary params G I) (P : G → Bool) : Game :=
  (DKG.GJKR.publicKeyDist params g h I adv).map P

/-- Ideal uniform public-key reference game testing predicate `P : G → Bool`. -/
@[expose] noncomputable def dkgUniformKeyGame [Fintype G] (P : G → Bool) : Game :=
  (PMF.uniformOfFintype G).map P

/-- Distinguishing advantage measuring how far a rushing Phase-1 DKG adversary steers predicate `P`
away from a uniform group key. -/
@[expose] noncomputable def dkgPhase1BiasAdvantage [DecidableEq Party] [Fintype G]
    (params : Shamir.Params F Party) (g h : G) (I : Finset Party)
    (adv : DKG.GJKR.Adversary params G I) (P : G → Bool) : ℝ≥0 :=
  Game.advantage (dkgPhase1BiasGame params g h I adv P) (dkgUniformKeyGame P)

/-- **DKG bridge (Pedersen VSS eliminates Phase-1 key bias)**: because `pedersenVSS` is
unconditionally hiding (`h = γ • g` with `γ ≠ 0`), any rushing Phase-1 `New-DKG` adversary
satisfying `KeepsHonest` has exact public-key bias advantage `0` for every predicate `P : G → Bool`
(reusing `DKG.GJKR.newDKGPhase1_publicKey_uniform_of_keepsHonest`). -/
theorem pedersenVSS_eliminates_dkgPhase1_bias [DecidableEq Party] [Fintype G]
    (params : Shamir.Params F Party) {g h : G} (hg : Function.Surjective fun a : F => a • g)
    {I : Finset Party} (hI : I.card ≤ params.threshold) (hh : ∃ γ : F, γ ≠ 0 ∧ h = γ • g)
    (adv : DKG.GJKR.Adversary params G I) (hadv : DKG.GJKR.KeepsHonest adv) (P : G → Bool) :
    dkgPhase1BiasAdvantage params g h I adv P = 0 ∧
      Pr[dkgPhase1BiasGame params g h I adv P] = Pr[dkgUniformKeyGame P] := by
  have hlaw : dkgPhase1BiasGame params g h I adv P = dkgUniformKeyGame P := by
    rw [dkgPhase1BiasGame, dkgUniformKeyGame,
      DKG.GJKR.newDKGPhase1_publicKey_uniform_of_keepsHonest params g h hg hI hh adv hadv]
  rw [dkgPhase1BiasAdvantage, hlaw, Game.advantage_self]
  exact ⟨rfl, rfl⟩

/-- **Contrast witness (Joint-Feldman rushing bias)**: without Pedersen hiding in Phase 1, a
rushing Joint-Feldman adversary biases any balanced predicate `P` on `G` from `Pr = 1 / 2` to
`Pr = 3 / 4`, yielding exact `Game.advantage = 1 / 4`. -/
theorem dkg_jointFeldman_rushingBias_advantage_balanced [Fintype G] (g : G)
    (hg : Function.Surjective fun a : F => a • g) (P : G → Bool)
    (hbal : 2 * (Finset.univ.filter fun y => P y = true).card = Fintype.card G) :
    Pr[(DKG.GJKR.rushingBiasKeyDist F g P).map P] = 3 / 4 ∧
      Pr[dkgUniformKeyGame P] = 1 / 2 ∧
      Game.advantage ((DKG.GJKR.rushingBiasKeyDist F g P).map P) (dkgUniformKeyGame P) = 1 / 4 := by
  obtain ⟨hrush, hunif⟩ := DKG.GJKR.rushingBias_balanced (F := F) g hg P hbal
  have hprob : ∀ μ : PMF G, Pr[μ.map P] = (μ.toOuterMeasure {y | P y = true}).toReal := by
    intro μ
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  have hr : Pr[(DKG.GJKR.rushingBiasKeyDist F g P).map P] = 3 / 4 := (hprob _).trans hrush
  have hu : Pr[dkgUniformKeyGame P] = 1 / 2 := (hprob _).trans hunif
  refine ⟨hr, hu, ?_⟩
  apply NNReal.coe_injective
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hr, hu]
  norm_num

end DKGBridge

end Cslib.Crypto.Protocols.Threshold.VSS
