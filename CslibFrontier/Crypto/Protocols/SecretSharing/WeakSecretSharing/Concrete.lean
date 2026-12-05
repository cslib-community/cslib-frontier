/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.WeakSecretSharing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# Concrete Security Bounds and Threshold-Violation Attacks for Weak Secret Sharing (`n > 3t`)

This module lifts the conditional honest-dealer validity, conditional committed-secret weak
binding, and `t`-threshold Shamir-share privacy of
`CslibFrontier/Crypto/Protocols/SecretSharing/WeakSecretSharing.lean` into resource-indexed
concrete security theorems (`Game.IndistinguishableWithin` and `Game.SuccWithin`) together with
exact threshold-violation attacks (`corrupt.card ≥ t + 1` or `n = 3t`):

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.WSS.SharingPrivacyAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.sharingPrivacyGame`: concrete secret-sharing privacy
  adversary observing `corrupt`'s shares and deterministic `corruptDispute`, parameterized by a
  Boolean challenge bit `b`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.shareRecoveryAttack`: explicit Lagrange
  reconstruction distinguisher breaking privacy whenever `t + 1 ≤ corrupt.card`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.WSSValidityAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.wssValidityFailureGame`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.falseAccusationValidityAttack`: randomized honest-share
  validity-failure experiment (`r ← uniformOfFintype`) and `t + 1`-corruption false-accusation
  attack.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.WSSBindingAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.wssBindingBreakGame`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.coreEquivocationBindingAttack`: randomized
  broadcast/accusation weak-binding experiment and explicit `Shamir.interpCoeffs` equivocation
  attack when `honestCore.card ≤ t` (covering both `n = 3t` and `corrupt.card = t + 1`).

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.WSS.wss_privacy_indistinguishableWithin`: unconditional
  `0`-error `Game.IndistinguishableWithin` privacy against `≤ t` corruptions over arbitrary
  `{Within}` predicates.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.not_wss_privacy_indistinguishableWithin_of_corrupt_gt`:
  exact advantage-`1` recovery attack for `t + 1 ≤ corrupt.card` refuting
  `Game.IndistinguishableWithin` below `1`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.wssValidity_succWithin` and
  `Cslib.Crypto.Protocols.SecretSharing.WSS.not_wssValidity_succWithin_of_t_plus_one_corrupt`:
  `0`-error conditional validity (`3t < n`, `corrupt.card ≤ t`) vs probability-`1` validity break
  under `t + 1` corruptions.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.wssWeakBinding_succWithin` and
  `Cslib.Crypto.Protocols.SecretSharing.WSS.not_wssWeakBinding_succWithin_of_coreEquivocation`:
  `0`-error weak binding (`3t < n`, `corrupt.card ≤ t`, `HasConsistentCore`) vs probability-`1`
  equivocation break when `honestCore.card ≤ t` and `2t + 1 ≤ n`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SecretSharing.WSS

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing.Shamir
open scoped ENNReal NNReal

/-! ### Concrete `t`-threshold privacy and `t + 1` recovery attack -/

section ConcretePrivacy

/-- Concrete privacy adversary against Shamir-share dealing and deterministic dispute set
selection. -/
structure SharingPrivacyAdversary (F Party : ℕ → Type*)
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ)) where
  /-- Corrupt coalition `corrupt`. -/
  corrupt : ∀ κ, Finset (Party κ)
  /-- Deterministic dispute set function of corrupt shares. -/
  corruptDispute : ∀ κ, (corrupt κ → F κ) → Finset (Party κ)
  /-- Challenge secret when `b = true`. -/
  s₀ : ∀ κ, F κ
  /-- Challenge secret when `b = false`. -/
  s₁ : ∀ κ, F κ
  /-- Randomized Boolean distinguisher on `(corruptShares, disputeSet)`. -/
  distinguish : ∀ κ, ((corrupt κ → F κ) × Finset (Party κ)) → Game

/-- Concrete privacy game for secret `s₀` (`b = true`) vs `s₁` (`b = false`) under uniform
Shamir randomness. -/
noncomputable def sharingPrivacyGame {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (b : Bool) (adv : SharingPrivacyAdversary F Party params) (κ : ℕ) : Game :=
  ((Probability.PMF.uniformOfFintype (Randomness (params κ))).map fun r =>
      ((fun c : adv.corrupt κ =>
          share (params κ) r (if b then adv.s₀ κ else adv.s₁ κ) c.val),
        adv.corruptDispute κ fun c : adv.corrupt κ =>
          share (params κ) r (if b then adv.s₀ κ else adv.s₁ κ) c.val)).bind
    (adv.distinguish κ)

/-- Unconditional `0`-error concrete privacy over any `Within` predicate bounding corrupt coalition
size by `(params κ).threshold`. -/
theorem wss_privacy_indistinguishableWithin {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (Party κ)]
    {Resource : Type*} (params : ∀ κ, Params (F κ) (Party κ))
    (Within : ℕ → Resource → SharingPrivacyAdversary F Party params → Prop)
    (hc : ∀ κ r adv, Within κ r adv → (adv.corrupt κ).card ≤ (params κ).threshold) :
    Game.IndistinguishableWithin
      (sharingPrivacyGame params true) (sharingPrivacyGame params false) Within (fun _ _ => 0) := by
  intro κ r adv hW
  have hview := wss_sharingView_eq (params κ) (adv.corrupt κ) (hc κ r adv hW)
    (adv.corruptDispute κ) (adv.s₀ κ) (adv.s₁ κ)
  simp only [sharingPrivacyGame, ↓reduceIte, Bool.false_eq_true, hview, Game.advantage_self,
    le_rfl]

/-- Explicit threshold-violation recovery distinguisher using `Shamir.reconstruct` whenever
`(params κ).threshold + 1 ≤ (corrupt κ).card`. -/
noncomputable def shareRecoveryAttack {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (corrupt : ∀ κ, Finset (Party κ))
    (corruptDispute : ∀ κ, (corrupt κ → F κ) → Finset (Party κ))
    (s₀ s₁ : ∀ κ, F κ) : SharingPrivacyAdversary F Party params where
  corrupt := corrupt
  corruptDispute := corruptDispute
  s₀ := s₀
  s₁ := s₁
  distinguish κ v :=
    let _ := Classical.propDecidable
    PMF.pure (decide (reconstruct (params κ) (corrupt κ) v.1 = s₀ κ))

/-- On authorized corruptions (`t + 1 ≤ corrupt.card`), `shareRecoveryAttack` outputs `true` with
exact probability `1` when challenged on `s₀` and `false` with exact probability `1` when
challenged on `s₁ ≠ s₀`. -/
theorem sharingPrivacyGame_shareRecoveryAttack_eq
    {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (corrupt : ∀ κ, Finset (Party κ))
    (corruptDispute : ∀ κ, (corrupt κ → F κ) → Finset (Party κ))
    (s₀ s₁ : ∀ κ, F κ) {κ : ℕ}
    (hauth : (params κ).threshold + 1 ≤ (corrupt κ).card) (hne : s₁ κ ≠ s₀ κ) :
    sharingPrivacyGame params true
        (shareRecoveryAttack params corrupt corruptDispute s₀ s₁) κ = PMF.pure true ∧
      sharingPrivacyGame params false
        (shareRecoveryAttack params corrupt corruptDispute s₀ s₁) κ = PMF.pure false := by
  have hrec (s : F κ) (r : Randomness (params κ)) :
      reconstruct (params κ) (corrupt κ) (fun c : corrupt κ => share (params κ) r s c.val) = s :=
    reconstruct_share_eq_secret (params κ) r s hauth
  constructor
  · rw [sharingPrivacyGame, shareRecoveryAttack]
    simp only [PMF.map, Function.comp_def, ↓reduceIte, PMF.bind_bind, PMF.pure_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r _ =>
      ?_).trans (PMF.bind_const _ _)
    exact congrArg PMF.pure (by simp [hrec (s₀ κ) r])
  · rw [sharingPrivacyGame, shareRecoveryAttack]
    simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun r _ =>
      ?_).trans (PMF.bind_const _ _)
    exact congrArg PMF.pure (by simp [hrec (s₁ κ) r, hne])

/-- Sharp threshold-violation privacy refutation: if `(params κ).threshold + 1 ≤ (corrupt κ).card`
and `s₁ κ ≠ s₀ κ`, `shareRecoveryAttack` achieves exact advantage `1`, refuting
`Game.IndistinguishableWithin` below `1` over arbitrary `{Within}` predicates. -/
theorem not_wss_privacy_indistinguishableWithin_of_corrupt_gt
    {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (Party κ)]
    {Resource : Type*} (params : ∀ κ, Params (F κ) (Party κ))
    (corrupt : ∀ κ, Finset (Party κ))
    (corruptDispute : ∀ κ, (corrupt κ → F κ) → Finset (Party κ))
    (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource → SharingPrivacyAdversary F Party params → Prop)
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hauth : (params κ).threshold + 1 ≤ (corrupt κ).card) (hne : s₁ κ ≠ s₀ κ)
    (hA : Within κ r (shareRecoveryAttack params corrupt corruptDispute s₀ s₁))
    (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (sharingPrivacyGame params true) (sharingPrivacyGame params false) Within ε := by
  intro h
  have hbound := h κ r (shareRecoveryAttack params corrupt corruptDispute s₀ s₁) hA
  obtain ⟨ht, hf⟩ :=
    sharingPrivacyGame_shareRecoveryAttack_eq params corrupt corruptDispute s₀ s₁ hauth hne
  rw [ht, hf, Game.advantage_pure_false] at hbound
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hbound
  exact absurd (hbound.trans_lt hlt) (lt_irrefl 1)

end ConcretePrivacy

/-! ### Concrete validity (`3t < n`, `≤ t` corruptions) and `t + 1` false-accusation attack -/

section ConcreteValidity

/-- Concrete honest-dealer validity adversary choosing corrupt parties, public dispute set, secret,
and randomness-dependent common broadcast and accusation matrix. -/
structure WSSValidityAdversary (F Party : ℕ → Type*)
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ)) where
  /-- Corrupt coalition. -/
  corrupt : ∀ κ, Finset (Party κ)
  /-- Supplied dispute set. -/
  disputed : ∀ κ, Finset (Party κ)
  /-- Dealt secret. -/
  s : ∀ κ, F κ
  /-- Common broadcast as a function of the dealing randomness `r`. -/
  w : ∀ κ, Randomness (params κ) → Party κ → F κ
  /-- Accusation matrix as a function of the dealing randomness `r`. -/
  accuse : ∀ κ, Randomness (params κ) → Party κ → Party κ → Bool

/-- Randomized validity-failure experiment sampling uniform Shamir randomness `r` and checking
whether `acceptsSharing` fails or `wssReconstruct` does not recover `some (adv.s κ)`. -/
noncomputable def wssValidityFailureGame {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (adv : WSSValidityAdversary F Party params) (κ : ℕ) : Game :=
  let _ := Classical.propDecidable
  (Probability.PMF.uniformOfFintype (Randomness (params κ))).map fun r =>
    !decide (acceptsSharing (params κ) (adv.disputed κ) ∧
      wssReconstruct (params κ) (adv.accuse κ r) (adv.w κ r) = some (adv.s κ))

/-- Conditional `0`-error validity bound (`3t < n`) over arbitrary `Within` predicates enforcing
`corrupt.card ≤ t`, `disputed ⊆ corrupt`, and the honest-core broadcast/accusation interface. -/
theorem wssValidity_succWithin {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (Party κ)]
    {Resource : Type*} (params : ∀ κ, Params (F κ) (Party κ))
    (Within : ℕ → Resource → WSSValidityAdversary F Party params → Prop)
    (hn : ∀ κ, 3 * (params κ).threshold < Fintype.card (Party κ))
    (hAdmit : ∀ κ r adv, Within κ r adv →
      (adv.corrupt κ).card ≤ (params κ).threshold ∧ adv.disputed κ ⊆ adv.corrupt κ ∧
      ∀ rnd : Randomness (params κ),
        (∀ i ∉ adv.corrupt κ, adv.w κ rnd i = share (params κ) rnd (adv.s κ) i) ∧
        (∀ j ∉ adv.corrupt κ, ∀ i ∉ adv.corrupt κ, adv.accuse κ rnd j i = false) ∧
        (∀ j ∉ adv.corrupt κ, ∀ c ∈ adv.corrupt κ,
          adv.w κ rnd c ≠ share (params κ) rnd (adv.s κ) c → adv.accuse κ rnd j c = true)) :
    Game.SuccWithin (wssValidityFailureGame params) Within (fun _ _ => 0) := by
  intro κ res adv hW
  obtain ⟨hc, hdisp, hspec⟩ := hAdmit κ res adv hW
  have hgame : wssValidityFailureGame params adv κ = PMF.pure false := by
    rw [wssValidityFailureGame]
    refine (Probability.PMF.map_congr_on_support _ _ (fun _ => false) fun rnd _ => ?_).trans
      (PMF.map_const _ _)
    obtain ⟨hw, hquiet, hcatch⟩ := hspec rnd
    have hval := wss_valid (params κ) (hn κ) hc hdisp rnd (adv.s κ) hw hquiet hcatch
    simp [hval]
  rw [hgame]
  simp [Game.succProbability]

/-- Explicit `t + 1`-corruption attack where corrupt parties broadcast honest shares and accuse all
honest parties while honest parties issue zero accusations. -/
noncomputable def falseAccusationValidityAttack {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (corrupt : ∀ κ, Finset (Party κ)) (s : ∀ κ, F κ) :
    WSSValidityAdversary F Party params where
  corrupt := corrupt
  disputed _ := ∅
  s := s
  w κ rnd := share (params κ) rnd (s κ)
  accuse κ _ j i := decide (j ∈ corrupt κ ∧ i ∉ corrupt κ)

private theorem wssReconstruct_falseAccuse_eq_none {F Party : Type*}
    [Field F] [Fintype Party] [DecidableEq Party]
    (params : Params F Party) (ht : 1 ≤ params.threshold) {corrupt : Finset Party}
    (hc : corrupt.card = params.threshold + 1) (w : Party → F) :
    wssReconstruct params (fun j i => decide (j ∈ corrupt ∧ i ∉ corrupt)) w = none := by
  cases hrec : wssReconstruct params (fun j i => decide (j ∈ corrupt ∧ i ∉ corrupt)) w with
  | none => rfl
  | some s =>
    exfalso
    rcases (reconstructFiltered_eq_some_iff params _ w s).mp hrec with ⟨hcard, _⟩
    have hsub : acceptedParties params (fun j i => decide (j ∈ corrupt ∧ i ∉ corrupt)) ⊆
        corrupt := by
      intro i hi
      by_contra hiC
      have hcnt : accuserCount (fun j i => decide (j ∈ corrupt ∧ i ∉ corrupt)) i =
          corrupt.card := by
        rw [accuserCount]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiC, not_false_eq_true,
          and_true, decide_eq_true_eq]
      have hle := (Finset.mem_filter.mp hi).right
      omega
    have hle := (Finset.card_le_card hsub).trans (le_of_eq hc)
    omega

/-- Under `1 ≤ t` and `(corrupt κ).card = t + 1`, `falseAccusationValidityAttack` forces
`wssValidityFailureGame = PMF.pure true` (`= 1`) and refutes `Game.SuccWithin` below `1`. -/
theorem not_wssValidity_succWithin_of_t_plus_one_corrupt {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    {Resource : Type*} (params : ∀ κ, Params (F κ) (Party κ))
    (corrupt : ∀ κ, Finset (Party κ)) (s : ∀ κ, F κ)
    (Within : ℕ → Resource → WSSValidityAdversary F Party params → Prop)
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (ht : 1 ≤ (params κ).threshold) (hc : (corrupt κ).card = (params κ).threshold + 1)
    (hA : Within κ r (falseAccusationValidityAttack params corrupt s)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (wssValidityFailureGame params) Within ε := by
  intro h
  have hbound := h κ r (falseAccusationValidityAttack params corrupt s) hA
  have hgame :
      wssValidityFailureGame params (falseAccusationValidityAttack params corrupt s) κ =
        PMF.pure true := by
    rw [wssValidityFailureGame]
    refine (Probability.PMF.map_congr_on_support _ _ (fun _ => true) fun rnd _ => ?_).trans
      (PMF.map_const _ _)
    have hnone := wssReconstruct_falseAccuse_eq_none (params κ) ht hc
      (share (params κ) rnd (s κ))
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    dsimp only [falseAccusationValidityAttack]
    rw [hnone]
    simp
  rw [hgame] at hbound
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hbound
  exact absurd (hbound.trans_lt hlt) (lt_irrefl 1)

end ConcreteValidity

/-! ### Concrete weak binding (`3t < n`, `≤ t` corruptions) and equivocation attacks -/

section ConcreteWeakBinding

/-- Concrete weak-binding adversary choosing a corrupt-dealer share vector `v`, dispute set,
corrupt coalition, and randomized reconstruction inputs `(w, accuse)`. -/
structure WSSBindingAdversary (F Party : ℕ → Type*) where
  /-- Corrupt coalition. -/
  corrupt : ∀ κ, Finset (Party κ)
  /-- Supplied dispute set. -/
  disputed : ∀ κ, Finset (Party κ)
  /-- Dealt share vector `v`. -/
  v : ∀ κ, Party κ → F κ
  /-- Randomized broadcast and accusation profile `(w, accuse)`. -/
  strategy : ∀ κ, PMF ((Party κ → F κ) × (Party κ → Party κ → Bool))

/-- Experiment checking whether `wssReconstruct` outputs `some s'` with
`s' ≠ committedSecret params corrupt v disputed`. -/
noncomputable def wssBindingBreakGame {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (adv : WSSBindingAdversary F Party) (κ : ℕ) : Game :=
  (adv.strategy κ).map fun wa =>
    @decide (wssReconstruct (params κ) wa.2 wa.1 ≠
        some (committedSecret (params κ) (adv.corrupt κ) (adv.v κ) (adv.disputed κ)) ∧
      wssReconstruct (params κ) wa.2 wa.1 ≠ none) (Classical.propDecidable _)

/-- Concrete `0`-error weak binding (`3t < n`) over arbitrary `Within` enforcing `corrupt.card ≤ t`,
`acceptsSharing`, `HasConsistentCore`, and broadcast/accusation admissibility on support. -/
theorem wssWeakBinding_succWithin {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    {Resource : Type*} (params : ∀ κ, Params (F κ) (Party κ))
    (Within : ℕ → Resource → WSSBindingAdversary F Party → Prop)
    (hn : ∀ κ, 3 * (params κ).threshold < Fintype.card (Party κ))
    (hAdmit : ∀ κ r adv, Within κ r adv →
      (adv.corrupt κ).card ≤ (params κ).threshold ∧
      acceptsSharing (params κ) (adv.disputed κ) ∧
      HasConsistentCore (params κ) (adv.corrupt κ) (adv.v κ) (adv.disputed κ) ∧
      ∀ wa ∈ (adv.strategy κ).support,
        (∀ i ∈ honestCore (adv.corrupt κ) (adv.disputed κ), wa.1 i = adv.v κ i) ∧
        (∀ j ∉ adv.corrupt κ, ∀ i ∈ honestCore (adv.corrupt κ) (adv.disputed κ),
          wa.2 j i = false)) :
    Game.SuccWithin (wssBindingBreakGame params) Within (fun _ _ => 0) := by
  intro κ res adv hW
  obtain ⟨hc, hd, hcore, hsupp⟩ := hAdmit κ res adv hW
  have hgame : wssBindingBreakGame params adv κ = PMF.pure false := by
    rw [wssBindingBreakGame]
    refine (Probability.PMF.map_congr_on_support _ _ (fun _ => false) fun wa hwa => ?_).trans
      (PMF.map_const _ _)
    obtain ⟨hw, hquiet⟩ := hsupp wa hwa
    rcases wss_weak_binding_of_consistentCore (params κ) (hn κ) hc hd hcore hw hquiet with
      hrec | hrec <;> simp [hrec]
  rw [hgame]
  simp [Game.succProbability]

/-- Explicit weak-binding equivocation adversary via `Shamir.interpCoeffs` when
`honestCore.card ≤ params.threshold` and `2 * params.threshold + 1 ≤ n` (triggered both at `n = 3t`
with `corrupt.card = disputed.card = t` and at `corrupt.card = t + 1` with `n = 3t + 1,
disputed.card = t`). Satisfies `HasConsistentCore`, `hw`, and `hquiet` everywhere yet reconstructs
to `s* ≠ committedSecret`. -/
noncomputable def coreEquivocationBindingAttack {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (corrupt disputed : ∀ κ, Finset (Party κ))
    (hcoreLe : ∀ κ, (honestCore (corrupt κ) (disputed κ)).card ≤ (params κ).threshold) :
    WSSBindingAdversary F Party where
  corrupt := corrupt
  disputed := disputed
  v κ :=
    share (params κ)
      (interpCoeffs (params κ) (honestCore (corrupt κ) (disputed κ)) (hcoreLe κ) 0 0) 0
  strategy κ :=
    let r₀ := interpCoeffs (params κ) (honestCore (corrupt κ) (disputed κ)) (hcoreLe κ) 0 0
    let r₁ := interpCoeffs (params κ) (honestCore (corrupt κ) (disputed κ)) (hcoreLe κ) 1 0
    let c := committedSecret (params κ) (corrupt κ) (share (params κ) r₀ 0) (disputed κ)
    let w := @ite _ (c = 0) (Classical.propDecidable _) (share (params κ) r₁ 1)
      (share (params κ) r₀ 0)
    PMF.pure (w, fun _ _ => false)

/-- Properties and probability-`1` break of `coreEquivocationBindingAttack`: `HasConsistentCore`,
honest-core agreement `hw`, and universal silence `hquiet` all hold, yet `wssReconstruct` outputs
`some s* ≠ some (committedSecret ...)`. -/
theorem coreEquivocationBindingAttack_props {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (corrupt disputed : ∀ κ, Finset (Party κ))
    (hcoreLe : ∀ κ, (honestCore (corrupt κ) (disputed κ)).card ≤ (params κ).threshold)
    {κ : ℕ} (hn2 : 2 * (params κ).threshold + 1 ≤ Fintype.card (Party κ)) :
    let adv := coreEquivocationBindingAttack params corrupt disputed hcoreLe
    HasConsistentCore (params κ) (adv.corrupt κ) (adv.v κ) (adv.disputed κ) ∧
    (∀ wa ∈ (adv.strategy κ).support,
      (∀ i ∈ honestCore (adv.corrupt κ) (adv.disputed κ), wa.1 i = adv.v κ i) ∧
      (∀ j ∉ adv.corrupt κ, ∀ i ∈ honestCore (adv.corrupt κ) (adv.disputed κ),
        wa.2 j i = false)) ∧
    wssBindingBreakGame params adv κ = PMF.pure true := by
  dsimp only [coreEquivocationBindingAttack]
  set core := honestCore (corrupt κ) (disputed κ)
  set r₀ := interpCoeffs (params κ) core (hcoreLe κ) 0 0
  set r₁ := interpCoeffs (params κ) core (hcoreLe κ) 1 0
  set c := committedSecret (params κ) (corrupt κ) (share (params κ) r₀ 0) (disputed κ)
  set p₀ := Polynomial.sharingPolynomial (0 : F κ)
    (Polynomial.tailPolynomial (params κ).threshold r₀)
  have hp₀ : MatchesPolyOn (params κ) core (share (params κ) r₀ 0) p₀ := by
    refine ⟨?_, fun _ _ => rfl⟩
    exact_mod_cast Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ (0 : F κ)
      (params κ).threshold r₀
  have hacc : acceptedParties (params κ) (fun _ _ => false) = Finset.univ := by
    ext i
    simp [acceptedParties, accuserCount]
  have hr₀_eq : ∀ i ∈ core, share (params κ) r₀ 0 i = 0 := fun i hi =>
    share_interpCoeffs (params κ) core (hcoreLe κ) 0 0 ⟨i, hi⟩
  have hr₁_eq : ∀ i ∈ core, share (params κ) r₁ 1 i = 0 := fun i hi =>
    share_interpCoeffs (params κ) core (hcoreLe κ) 1 0 ⟨i, hi⟩
  have hrec0 : wssReconstruct (params κ) (fun _ _ => false) (share (params κ) r₀ 0) = some 0 := by
    rw [wssReconstruct, reconstructFiltered_eq_some_iff, hacc, Finset.card_univ]
    exact ⟨hn2, p₀, ⟨hp₀.1, fun _ _ => rfl⟩, by simp [p₀, Polynomial.sharingPolynomial_eval]⟩
  have hrec1 : wssReconstruct (params κ) (fun _ _ => false) (share (params κ) r₁ 1) = some 1 := by
    let p₁ := Polynomial.sharingPolynomial (1 : F κ)
      (Polynomial.tailPolynomial (params κ).threshold r₁)
    rw [wssReconstruct, reconstructFiltered_eq_some_iff, hacc, Finset.card_univ]
    refine ⟨hn2, p₁, ⟨?_, fun _ _ => rfl⟩, by simp [p₁, Polynomial.sharingPolynomial_eval]⟩
    exact_mod_cast Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ (1 : F κ)
      (params κ).threshold r₁
  refine ⟨⟨p₀, hp₀⟩, ?_, ?_⟩
  · intro wa hwa
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hwa
    subst hwa
    refine ⟨fun i hi => ?_, fun _ _ _ _ => rfl⟩
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte]
      exact (hr₁_eq i hi).trans (hr₀_eq i hi).symm
    · simp only [hc0, ↓reduceIte]
  · simp only [wssBindingBreakGame, PMF.map, Function.comp_def, PMF.pure_bind]
    congr 1
    rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
    let w := @ite _ (c = 0) (Classical.propDecidable _) (share (params κ) r₁ 1)
      (share (params κ) r₀ 0)
    change wssReconstruct (params κ) (fun _ _ => false) w ≠ some c ∧
      wssReconstruct (params κ) (fun _ _ => false) w ≠ none
    by_cases hc0 : c = 0
    · have hw : w = share (params κ) r₁ 1 := by simp only [w, hc0, ↓reduceIte]
      rw [hw, hrec1]
      exact ⟨by simp [hc0], Option.some_ne_none _⟩
    · have hw : w = share (params κ) r₀ 0 := by simp only [w, hc0, ↓reduceIte]
      rw [hw, hrec0]
      exact ⟨fun h => hc0 (Option.some_injective _ h).symm, Option.some_ne_none _⟩

/-- Sharp weak-binding refutation: whenever `(honestCore (corrupt κ) (disputed κ)).card ≤ t` and
`2 * t + 1 ≤ n`, `coreEquivocationBindingAttack` satisfies `HasConsistentCore`, `hw`, and
`hquiet` yet breaks weak binding with exact probability `1`, refuting `Game.SuccWithin` below `1`.
-/
theorem not_wssWeakBinding_succWithin_of_coreEquivocation {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    {Resource : Type*} (params : ∀ κ, Params (F κ) (Party κ))
    (corrupt disputed : ∀ κ, Finset (Party κ))
    (hcoreLe : ∀ κ, (honestCore (corrupt κ) (disputed κ)).card ≤ (params κ).threshold)
    (Within : ℕ → Resource → WSSBindingAdversary F Party → Prop)
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hn2 : 2 * (params κ).threshold + 1 ≤ Fintype.card (Party κ))
    (hA : Within κ r (coreEquivocationBindingAttack params corrupt disputed hcoreLe))
    (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (wssBindingBreakGame params) Within ε := by
  intro h
  have hbound := h κ r (coreEquivocationBindingAttack params corrupt disputed hcoreLe) hA
  rw [(coreEquivocationBindingAttack_props params corrupt disputed hcoreLe hn2).2.2] at hbound
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hbound
  exact absurd (hbound.trans_lt hlt) (lt_irrefl 1)

end ConcreteWeakBinding

end Cslib.Crypto.Protocols.SecretSharing.WSS
