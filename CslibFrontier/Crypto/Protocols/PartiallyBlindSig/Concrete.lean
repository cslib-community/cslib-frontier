/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.PartiallyBlindSig
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Ring

/-!
# Concrete Security Bounds and Sharpness Attacks for Abe–Okamoto Partially Blind Signatures

This module lifts the algebraic transcript completeness, sequential two-session partial
blindness, and parallel OR-branch special soundness of
`CslibFrontier/Crypto/Protocols/PartiallyBlindSig.lean` into resource-indexed concrete security
statements (`Game.IndistinguishableWithin` and `Game.SuccWithin`) together with matching
concrete tightness attacks:

## Main definitions

* `Cslib.Crypto.Protocols.PartiallyBlindSig.twoSessionSplitInfoDist`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.twoSessionSplitInfoDistSwapped`: generalized
  sequential two-session distributions allowing distinct session info tags `(z₀, z₁)`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.PartialBlindnessAdversary`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.partialBlindnessGame`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.partialBlindnessSwappedGame`: concrete sequential
  adversary and games for common info tag `z`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.SplitInfoAdversary`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.splitInfoGame`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.splitInfoSwappedGame`: concrete adversary and games for
  session-indexed info tags `(z₀, z₁)`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.infoMismatchAttack`: concrete honest-signer linking
  adversary exploiting mismatched info tags `(z₀, z₁)`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.SessionSignerAdversary`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.sessionVerifyFailureGame`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.invalidChalSplitAttack`: concrete randomized session
  verification-failure experiment and challenge-splitting cheating signer.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.ForkAdversary`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.forkGame`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.verifyForkGame`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.extractedPkDlogGame`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.extractedZDlogGame`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.knownInfoTrapdoorFork`: parallel OR-branch fork games,
  branch discrete-log extraction games, and trapdoor-info fork attack.

## Main results

* `Cslib.Crypto.Protocols.PartiallyBlindSig.partialBlindness_indistinguishableWithin` and
  `Cslib.Crypto.Protocols.PartiallyBlindSig.splitInfo_indistinguishableWithin_of_eq`: concrete
  `0`-error `Game.IndistinguishableWithin` partial blindness for matching common info (`z₀ = z₁`)
  against `ViewValid` signers over arbitrary `{Within}` predicates.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.not_splitInfo_indistinguishableWithin_of_sep`: exact
  advantage-`1` info-mismatch linking refutation below `1` over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.sessionVerifyFailure_succWithin`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.not_sessionVerify_succWithin_of_invalidChalSplit`:
  `0`-error session verification soundness against `ViewValid` signers vs probability-`1` failure
  for an invalid challenge split.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.succProbability_forkGame_le`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.forkGame_succWithin_of_dlog`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.verifyForkGame_succWithin_of_dlog`: concrete
  `εPk + εZ` discrete-log extraction bounds matching parallel OR-branch special soundness.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.not_forkGame_succWithin_of_trapdoorInfo`: exact
  probability-`1` trapdoor-info fork attack refuting `Game.SuccWithin` below `1` over arbitrary
  `{Within}` when `z = d • g`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PartiallyBlindSig

open Cslib Cslib.Crypto
open scoped ENNReal NNReal

/-! ### Generalized two-info sequential experiment and concrete partial blindness -/

section PartialBlindnessConcrete

/-- Generalized adaptive two-session partial blindness distribution where session `0` uses info
tag `z₀` and session `1` uses info tag `z₁`, returning both signatures in `(m₀, m₁)` order. -/
noncomputable def twoSessionSplitInfoDist {G M : Type*} {q : ℕ} [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G] (H : G → G → G → M → ZMod q)
    (g pk z₀ z₁ : G) (m₀ m₁ : M) (cm₀ : CommitPair G) (S₀ : ZMod q → SignerResp q)
    (cm₁ : ZMod q → CommitPair G) (S₁ : ZMod q → ZMod q → SignerResp q) :
    PMF (TwoSessionOutcome q) :=
  (sessionDist H g pk z₀ m₀ cm₀ S₀).bind fun o₀ =>
    (sessionDist H g pk z₁ m₁ (cm₁ o₀.chal) (S₁ o₀.chal)).map fun o₁ =>
      ⟨o₀.chal, o₁.chal, o₀.sig, o₁.sig⟩

/-- Swapped generalized adaptive two-session partial blindness distribution where session `0` signs
`(z₀, m₁)` and session `1` signs `(z₁, m₀)`, reported in canonical `(m₀, m₁)` signature order. -/
noncomputable def twoSessionSplitInfoDistSwapped {G M : Type*} {q : ℕ} [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G] (H : G → G → G → M → ZMod q)
    (g pk z₀ z₁ : G) (m₀ m₁ : M) (cm₀ : CommitPair G) (S₀ : ZMod q → SignerResp q)
    (cm₁ : ZMod q → CommitPair G) (S₁ : ZMod q → ZMod q → SignerResp q) :
    PMF (TwoSessionOutcome q) :=
  (sessionDist H g pk z₀ m₁ cm₀ S₀).bind fun o₀ =>
    (sessionDist H g pk z₁ m₀ (cm₁ o₀.chal) (S₁ o₀.chal)).map fun o₁ =>
      ⟨o₀.chal, o₁.chal, o₁.sig, o₀.sig⟩

/-- When `z₀ = z₁`, `twoSessionSplitInfoDist` agrees definitionally with `twoSessionDist`. -/
theorem twoSessionSplitInfoDist_eq_twoSessionDist {G M : Type*} {q : ℕ} [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G] (H : G → G → G → M → ZMod q)
    (g pk z : G) (m₀ m₁ : M) (cm₀ : CommitPair G) (S₀ : ZMod q → SignerResp q)
    (cm₁ : ZMod q → CommitPair G) (S₁ : ZMod q → ZMod q → SignerResp q) :
    twoSessionSplitInfoDist H g pk z z m₀ m₁ cm₀ S₀ cm₁ S₁ =
      twoSessionDist H g pk z m₀ m₁ cm₀ S₀ cm₁ S₁ :=
  rfl

/-- When `z₀ = z₁`, `twoSessionSplitInfoDistSwapped` agrees definitionally with
`twoSessionDistSwapped`. -/
theorem twoSessionSplitInfoDistSwapped_eq_twoSessionDistSwapped {G M : Type*} {q : ℕ} [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G] (H : G → G → G → M → ZMod q)
    (g pk z : G) (m₀ m₁ : M) (cm₀ : CommitPair G) (S₀ : ZMod q → SignerResp q)
    (cm₁ : ZMod q → CommitPair G) (S₁ : ZMod q → ZMod q → SignerResp q) :
    twoSessionSplitInfoDistSwapped H g pk z z m₀ m₁ cm₀ S₀ cm₁ S₁ =
      twoSessionDistSwapped H g pk z m₀ m₁ cm₀ S₀ cm₁ S₁ :=
  rfl

/-- Concrete sequential adaptive two-session adversary for fixed common info tag `z`. -/
structure PartialBlindnessAdversary (G M : ℕ → Type*) (q : ℕ → ℕ) where
  /-- Common info tag `z`. -/
  z : ∀ κ, G κ
  /-- First challenge message `m₀`. -/
  m₀ : ∀ κ, M κ
  /-- Second challenge message `m₁`. -/
  m₁ : ∀ κ, M κ
  /-- First-session signer commitment. -/
  cm₀ : ∀ κ, CommitPair (G κ)
  /-- First-session signer response strategy. -/
  S₀ : ∀ κ, ZMod (q κ) → SignerResp (q κ)
  /-- Adaptive second-session signer commitment. -/
  cm₁ : ∀ κ, ZMod (q κ) → CommitPair (G κ)
  /-- Adaptive second-session signer response strategy. -/
  S₁ : ∀ κ, ZMod (q κ) → ZMod (q κ) → SignerResp (q κ)
  /-- Distinguisher on `(chal₀, chal₁, sig₀, sig₁)`. -/
  distinguish : ∀ κ, TwoSessionOutcome (q κ) → Game

/-- Boolean experiment for `twoSessionDist` followed by `adv.distinguish`. -/
noncomputable def partialBlindnessGame {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (adv : PartialBlindnessAdversary G M q) (κ : ℕ) : Game :=
  (twoSessionDist (H κ) (g κ) (pk κ) (adv.z κ) (adv.m₀ κ) (adv.m₁ κ)
    (adv.cm₀ κ) (adv.S₀ κ) (adv.cm₁ κ) (adv.S₁ κ)).bind (adv.distinguish κ)

/-- Swapped Boolean experiment for `twoSessionDistSwapped` followed by `adv.distinguish`. -/
noncomputable def partialBlindnessSwappedGame {G M : ℕ → Type*} {q : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (adv : PartialBlindnessAdversary G M q) (κ : ℕ) : Game :=
  (twoSessionDistSwapped (H κ) (g κ) (pk κ) (adv.z κ) (adv.m₀ κ) (adv.m₁ κ)
    (adv.cm₀ κ) (adv.S₀ κ) (adv.cm₁ κ) (adv.S₁ κ)).bind (adv.distinguish κ)

/-- Unconditional `0`-error concrete two-session partial blindness over any resource predicate
`Within` enforcing `ViewValid` on the adversary's first- and second-session responses. -/
theorem partialBlindness_indistinguishableWithin
    {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    {Resource : Type*}
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (Within : ℕ → Resource → PartialBlindnessAdversary G M q → Prop)
    (hValid : ∀ κ r adv, Within κ r adv →
      (∀ e, ViewValid (g κ) (pk κ) (adv.z κ) (adv.cm₀ κ) e (adv.S₀ κ e)) ∧
      (∀ e₀ e₁, ViewValid (g κ) (pk κ) (adv.z κ) (adv.cm₁ κ e₀) e₁ (adv.S₁ κ e₀ e₁))) :
    Game.IndistinguishableWithin
      (partialBlindnessGame H g pk) (partialBlindnessSwappedGame H g pk)
      Within (fun _ _ => 0) := by
  intro κ r adv hW
  obtain ⟨hS₀, hS₁⟩ := hValid κ r adv hW
  simp only [partialBlindnessGame, partialBlindnessSwappedGame,
    twoSessionDist_eq_swapped (H κ) (g κ) (pk κ) (adv.z κ) (adv.m₀ κ) (adv.m₁ κ)
      (adv.cm₀ κ) (adv.S₀ κ) (adv.cm₁ κ) (adv.S₁ κ) hS₀ hS₁,
    Game.advantage_self, le_rfl]

/-- Concrete sequential adversary bundle choosing potentially distinct session info tags
`(z₀, z₁)`. -/
structure SplitInfoAdversary (G M : ℕ → Type*) (q : ℕ → ℕ) where
  /-- Info tag in session `0`. -/
  z₀ : ∀ κ, G κ
  /-- Info tag in session `1`. -/
  z₁ : ∀ κ, G κ
  /-- First challenge message `m₀`. -/
  m₀ : ∀ κ, M κ
  /-- Second challenge message `m₁`. -/
  m₁ : ∀ κ, M κ
  /-- First-session signer commitment. -/
  cm₀ : ∀ κ, CommitPair (G κ)
  /-- First-session signer response strategy. -/
  S₀ : ∀ κ, ZMod (q κ) → SignerResp (q κ)
  /-- Adaptive second-session signer commitment. -/
  cm₁ : ∀ κ, ZMod (q κ) → CommitPair (G κ)
  /-- Adaptive second-session signer response strategy. -/
  S₁ : ∀ κ, ZMod (q κ) → ZMod (q κ) → SignerResp (q κ)
  /-- Distinguisher on `(chal₀, chal₁, sig₀, sig₁)`. -/
  distinguish : ∀ κ, TwoSessionOutcome (q κ) → Game

/-- Boolean experiment running `twoSessionSplitInfoDist` and `adv.distinguish`. -/
noncomputable def splitInfoGame {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (adv : SplitInfoAdversary G M q) (κ : ℕ) : Game :=
  (twoSessionSplitInfoDist (H κ) (g κ) (pk κ) (adv.z₀ κ) (adv.z₁ κ) (adv.m₀ κ) (adv.m₁ κ)
    (adv.cm₀ κ) (adv.S₀ κ) (adv.cm₁ κ) (adv.S₁ κ)).bind (adv.distinguish κ)

/-- Swapped Boolean experiment running `twoSessionSplitInfoDistSwapped` and
`adv.distinguish`. -/
noncomputable def splitInfoSwappedGame {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (adv : SplitInfoAdversary G M q) (κ : ℕ) : Game :=
  (twoSessionSplitInfoDistSwapped (H κ) (g κ) (pk κ) (adv.z₀ κ) (adv.z₁ κ) (adv.m₀ κ)
    (adv.m₁ κ) (adv.cm₀ κ) (adv.S₀ κ) (adv.cm₁ κ) (adv.S₁ κ)).bind (adv.distinguish κ)

/-- Concrete `0`-error partial blindness for `splitInfoGame` vs `splitInfoSwappedGame` over any
`Within` enforcing matching info tags `z₀ = z₁` and `ViewValid`. -/
theorem splitInfo_indistinguishableWithin_of_eq
    {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    {Resource : Type*}
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (Within : ℕ → Resource → SplitInfoAdversary G M q → Prop)
    (hValid : ∀ κ r adv, Within κ r adv → adv.z₀ κ = adv.z₁ κ ∧
      (∀ e, ViewValid (g κ) (pk κ) (adv.z₀ κ) (adv.cm₀ κ) e (adv.S₀ κ e)) ∧
      (∀ e₀ e₁, ViewValid (g κ) (pk κ) (adv.z₀ κ) (adv.cm₁ κ e₀) e₁ (adv.S₁ κ e₀ e₁))) :
    Game.IndistinguishableWithin
      (splitInfoGame H g pk) (splitInfoSwappedGame H g pk) Within (fun _ _ => 0) := by
  intro κ r adv hW
  obtain ⟨hz, hS₀, hS₁⟩ := hValid κ r adv hW
  simp only [splitInfoGame, splitInfoSwappedGame]
  rw [hz, twoSessionSplitInfoDist_eq_twoSessionDist,
    twoSessionSplitInfoDistSwapped_eq_twoSessionDistSwapped,
    twoSessionDist_eq_swapped (H κ) (g κ) (pk κ) (adv.z₁ κ) (adv.m₀ κ) (adv.m₁ κ)
      (adv.cm₀ κ) (adv.S₀ κ) (adv.cm₁ κ) (adv.S₁ κ)
      (by simpa [hz] using hS₀) (by simpa [hz] using hS₁),
    Game.advantage_self]

end PartialBlindnessConcrete

/-! ### Info-mismatch linking attack (`z₀ ≠ z₁`, exact advantage `1`) -/

section InfoMismatchAttack

/-- Honest-signer concrete adversary on two info tags `(z₀, z₁)` that checks whether `sig₀`
verifies under `z₀` on message `m₀`. -/
noncomputable def infoMismatchAttack {G M : ℕ → Type*} {q : ℕ → ℕ}
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g : ∀ κ, G κ)
    (sk : ∀ κ, ZMod (q κ)) (sc₀ sc₁ : ∀ κ, SignerCoins (q κ))
    (z₀ z₁ : ∀ κ, G κ) (m₀ m₁ : ∀ κ, M κ) : SplitInfoAdversary G M q where
  z₀ := z₀
  z₁ := z₁
  m₀ := m₀
  m₁ := m₁
  cm₀ κ := signerCommit (g κ) (z₀ κ) (sc₀ κ)
  S₀ κ := signerRespond (sk κ) (sc₀ κ)
  cm₁ κ _ := signerCommit (g κ) (z₁ κ) (sc₁ κ)
  S₁ κ _ := signerRespond (sk κ) (sc₁ κ)
  distinguish κ o := PMF.pure (decide (verify (H κ) (g κ) (sk κ • g κ) (z₀ κ) (m₀ κ) o.sig₀))

/-- In `splitInfoGame`, `infoMismatchAttack` always obtains `sig₀` under `z₀` and `m₀` and
outputs `true` with exact probability `1`. -/
theorem splitInfoGame_infoMismatchAttack_eq_pure_true
    {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g : ∀ κ, G κ)
    (sk : ∀ κ, ZMod (q κ)) (sc₀ sc₁ : ∀ κ, SignerCoins (q κ))
    (z₀ z₁ : ∀ κ, G κ) (m₀ m₁ : ∀ κ, M κ) (κ : ℕ) :
    splitInfoGame H g (fun κ => sk κ • g κ)
      (infoMismatchAttack H g sk sc₀ sc₁ z₀ z₁ m₀ m₁) κ = PMF.pure true := by
  simp only [splitInfoGame, twoSessionSplitInfoDist, infoMismatchAttack, sessionDist,
    PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun bc₀ _ =>
    ?_).trans (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ =>
    ?_).trans (PMF.bind_const _ _)
  have hv : verify (H κ) (g κ) (sk κ • g κ) (z₀ κ) (m₀ κ)
      (userOutcome (H κ) (g κ) (sk κ • g κ) (z₀ κ) (m₀ κ)
        (signerCommit (g κ) (z₀ κ) (sc₀ κ)) (signerRespond (sk κ) (sc₀ κ)) bc₀).sig :=
    verify_userOutcome (H κ) (g κ) (sk κ • g κ) (z₀ κ) (m₀ κ) (signerCommit (g κ) (z₀ κ) (sc₀ κ))
      (signerRespond (sk κ) (sc₀ κ)) (viewValid_honest (g κ) (z₀ κ) (sk κ) (sc₀ κ)) bc₀
  exact congrArg PMF.pure (decide_eq_true hv)

/-- In `splitInfoSwappedGame`, if no `z₁`-valid signature on `m₀` also verifies under `z₀`,
`infoMismatchAttack` outputs `false` with exact probability `1`. -/
theorem splitInfoSwappedGame_infoMismatchAttack_eq_pure_false
    {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g : ∀ κ, G κ)
    (sk : ∀ κ, ZMod (q κ)) (sc₀ sc₁ : ∀ κ, SignerCoins (q κ))
    (z₀ z₁ : ∀ κ, G κ) (m₀ m₁ : ∀ κ, M κ) (κ : ℕ)
    (hsep : ∀ sig : Signature (q κ),
      verify (H κ) (g κ) (sk κ • g κ) (z₁ κ) (m₀ κ) sig →
      ¬ verify (H κ) (g κ) (sk κ • g κ) (z₀ κ) (m₀ κ) sig) :
    splitInfoSwappedGame H g (fun κ => sk κ • g κ)
      (infoMismatchAttack H g sk sc₀ sc₁ z₀ z₁ m₀ m₁) κ = PMF.pure false := by
  simp only [splitInfoSwappedGame, twoSessionSplitInfoDistSwapped, infoMismatchAttack, sessionDist,
    PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun _ _ =>
    ?_).trans (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun bc₁ _ =>
    ?_).trans (PMF.bind_const _ _)
  have hv₁ : verify (H κ) (g κ) (sk κ • g κ) (z₁ κ) (m₀ κ)
      (userOutcome (H κ) (g κ) (sk κ • g κ) (z₁ κ) (m₀ κ)
        (signerCommit (g κ) (z₁ κ) (sc₁ κ)) (signerRespond (sk κ) (sc₁ κ)) bc₁).sig :=
    verify_userOutcome (H κ) (g κ) (sk κ • g κ) (z₁ κ) (m₀ κ) (signerCommit (g κ) (z₁ κ) (sc₁ κ))
      (signerRespond (sk κ) (sc₁ κ)) (viewValid_honest (g κ) (z₁ κ) (sk κ) (sc₁ κ)) bc₁
  exact congrArg PMF.pure (decide_eq_false (hsep _ hv₁))

/-- Concrete info-mismatch refutation: whenever two sessions use info tags `z₀ κ, z₁ κ`
separated by verification on `m₀ κ` and `Within` admits `infoMismatchAttack`, even honest signing
achieves distinguishing advantage `1`, refuting `Game.IndistinguishableWithin` below `1`. -/
theorem not_splitInfo_indistinguishableWithin_of_sep
    {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    {Resource : Type*}
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g : ∀ κ, G κ)
    (sk : ∀ κ, ZMod (q κ)) (sc₀ sc₁ : ∀ κ, SignerCoins (q κ))
    (z₀ z₁ : ∀ κ, G κ) (m₀ m₁ : ∀ κ, M κ)
    (Within : ℕ → Resource → SplitInfoAdversary G M q → Prop)
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hsep : ∀ sig : Signature (q κ),
      verify (H κ) (g κ) (sk κ • g κ) (z₁ κ) (m₀ κ) sig →
      ¬ verify (H κ) (g κ) (sk κ • g κ) (z₀ κ) (m₀ κ) sig)
    (hA : Within κ r (infoMismatchAttack H g sk sc₀ sc₁ z₀ z₁ m₀ m₁))
    (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (splitInfoGame H g (fun κ => sk κ • g κ))
      (splitInfoSwappedGame H g (fun κ => sk κ • g κ))
      Within ε := by
  intro h
  have hbound := h κ r (infoMismatchAttack H g sk sc₀ sc₁ z₀ z₁ m₀ m₁) hA
  rw [splitInfoGame_infoMismatchAttack_eq_pure_true,
    splitInfoSwappedGame_infoMismatchAttack_eq_pure_false H g sk sc₀ sc₁ z₀ z₁ m₀ m₁ κ hsep,
    Game.advantage_pure_false] at hbound
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hbound
  exact absurd (hbound.trans_lt hlt) (lt_irrefl 1)

end InfoMismatchAttack

/-! ### Session verification soundness and challenge-split attack -/

section SessionVerificationSoundness

/-- Concrete single-session signer adversary choosing info tag `z`, message `m`, commitment `cm`,
and response function `S`. -/
structure SessionSignerAdversary (G M : ℕ → Type*) (q : ℕ → ℕ) where
  /-- Common info tag `z`. -/
  z : ∀ κ, G κ
  /-- Target message `m`. -/
  m : ∀ κ, M κ
  /-- Signer first-move commitment `cm`. -/
  cm : ∀ κ, CommitPair (G κ)
  /-- Signer third-move response function `S`. -/
  S : ∀ κ, ZMod (q κ) → SignerResp (q κ)

/-- Randomized failure experiment measuring the probability that uniform blinding produces a
non-verifying signature in `sessionDist`. -/
noncomputable def sessionVerifyFailureGame {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (adv : SessionSignerAdversary G M q) (κ : ℕ) : Game :=
  (sessionDist (H κ) (g κ) (pk κ) (adv.z κ) (adv.m κ) (adv.cm κ) (adv.S κ)).map fun o =>
    !decide (verify (H κ) (g κ) (pk κ) (adv.z κ) (adv.m κ) o.sig)

/-- Concrete `0`-error session verification soundness over arbitrary `Within` enforcing
`ViewValid`. -/
theorem sessionVerifyFailure_succWithin
    {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    {Resource : Type*}
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (Within : ℕ → Resource → SessionSignerAdversary G M q → Prop)
    (hValid : ∀ κ r adv, Within κ r adv →
      ∀ e, ViewValid (g κ) (pk κ) (adv.z κ) (adv.cm κ) e (adv.S κ e)) :
    Game.SuccWithin (sessionVerifyFailureGame H g pk) Within (fun _ _ => 0) := by
  intro κ r adv hW
  have hgame : sessionVerifyFailureGame H g pk adv κ = PMF.pure false := by
    rw [sessionVerifyFailureGame, sessionDist, PMF.map_comp]
    refine (Probability.PMF.map_congr_on_support _ _ (fun _ => false) fun bc _ => ?_).trans
      (PMF.map_const _ _)
    have hv := verify_userOutcome (H κ) (g κ) (pk κ) (adv.z κ) (adv.m κ) (adv.cm κ) (adv.S κ)
      (hValid κ r adv hW) bc
    simp [hv]
  rw [hgame]
  simp [Game.succProbability]

/-- Cheating signer committing to `⟨0, 0⟩` and returning an off-by-one real challenge
`c = e + 1` (breaking `ViewValid`). -/
def invalidChalSplitAttack {G M : ℕ → Type*} (q : ℕ → ℕ) [∀ κ, AddCommGroup (G κ)]
    (z : ∀ κ, G κ) (m : ∀ κ, M κ) : SessionSignerAdversary G M q where
  z := z
  m := m
  cm _ := ⟨0, 0⟩
  S _ e := ⟨0, e + 1, 0, 0⟩

/-- Whenever `pk κ` lies in the kernel of `H`'s first input (e.g. `pk κ = 0` or `H` ignores its
first commitment coordinate) and `(1 : ZMod (q κ)) ≠ 0`, `invalidChalSplitAttack` causes
verification failure with exact probability `1`. -/
theorem sessionVerifyFailureGame_invalidChalSplitAttack_eq_pure_true
    {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (z : ∀ κ, G κ) (m : ∀ κ, M κ) (κ : ℕ)
    (hone : (1 : ZMod (q κ)) ≠ 0)
    (hinv : ∀ a₁ a₂ b, H κ a₁ b (z κ) (m κ) = H κ a₂ b (z κ) (m κ)) :
    sessionVerifyFailureGame H g pk (invalidChalSplitAttack q z m) κ = PMF.pure true := by
  rw [sessionVerifyFailureGame, sessionDist, PMF.map_comp]
  refine (Probability.PMF.map_congr_on_support _ _ (fun _ => true) fun bc _ => ?_).trans
    (PMF.map_const _ _)
  have hlhs : (userOutcome (H κ) (g κ) (pk κ) (z κ) (m κ)
      (⟨0, 0⟩ : CommitPair (G κ)) (fun e => ⟨0, e + 1, 0, 0⟩) bc).sig.omega +
      (userOutcome (H κ) (g κ) (pk κ) (z κ) (m κ)
      (⟨0, 0⟩ : CommitPair (G κ)) (fun e => ⟨0, e + 1, 0, 0⟩) bc).sig.delta =
      H κ (blindCommit (g κ) (pk κ) (z κ) ⟨0, 0⟩ bc).a
        (blindCommit (g κ) (pk κ) (z κ) ⟨0, 0⟩ bc).b (z κ) (m κ) + 1 := by
    simp only [userOutcome, unblind, blindChallenge]
    ring
  have hhash : H κ (reconCommit (g κ) (pk κ) (z κ)
      (userOutcome (H κ) (g κ) (pk κ) (z κ) (m κ) ⟨0, 0⟩
        (fun e => ⟨0, e + 1, 0, 0⟩) bc).sig).a
      (reconCommit (g κ) (pk κ) (z κ)
      (userOutcome (H κ) (g κ) (pk κ) (z κ) (m κ) ⟨0, 0⟩
        (fun e => ⟨0, e + 1, 0, 0⟩) bc).sig).b (z κ) (m κ) =
      H κ (blindCommit (g κ) (pk κ) (z κ) ⟨0, 0⟩ bc).a
        (blindCommit (g κ) (pk κ) (z κ) ⟨0, 0⟩ bc).b (z κ) (m κ) := by
    have hb : (reconCommit (g κ) (pk κ) (z κ)
        (userOutcome (H κ) (g κ) (pk κ) (z κ) (m κ) ⟨0, 0⟩
          (fun e => ⟨0, e + 1, 0, 0⟩) bc).sig).b =
        (blindCommit (g κ) (pk κ) (z κ) ⟨0, 0⟩ bc).b := by
      simp [reconCommit, blindCommit, userOutcome, unblind]
    rw [hb]
    exact hinv _ _ _
  have hnot : ¬ verify (H κ) (g κ) (pk κ) (z κ) (m κ)
      (userOutcome (H κ) (g κ) (pk κ) (z κ) (m κ) ⟨0, 0⟩
        (fun e => ⟨0, e + 1, 0, 0⟩) bc).sig := by
    change _ ≠ _
    rw [hlhs, hhash]
    intro heq
    exact hone (by simpa [zero_add, add_zero] using heq)
  simp [invalidChalSplitAttack, hnot]

/-- Concrete verification-failure refutation for `invalidChalSplitAttack` below `1`. -/
theorem not_sessionVerify_succWithin_of_invalidChalSplit
    {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    {Resource : Type*}
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (z : ∀ κ, G κ) (m : ∀ κ, M κ)
    (Within : ℕ → Resource → SessionSignerAdversary G M q → Prop)
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hone : (1 : ZMod (q κ)) ≠ 0)
    (hinv : ∀ a₁ a₂ b, H κ a₁ b (z κ) (m κ) = H κ a₂ b (z κ) (m κ))
    (hA : Within κ r (invalidChalSplitAttack q z m)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (sessionVerifyFailureGame H g pk) Within ε := by
  intro h
  have hbound := h κ r (invalidChalSplitAttack q z m) hA
  rw [sessionVerifyFailureGame_invalidChalSplitAttack_eq_pure_true H g pk z m κ hone hinv]
    at hbound
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hbound
  exact absurd (hbound.trans_lt hlt) (lt_irrefl 1)

end SessionVerificationSoundness

/-! ### Parallel OR-branch special soundness and trapdoor-info fork attack -/

section SpecialSoundnessConcrete

/-- Randomized fork adversary emitting pairs of candidate signatures `(sig₁, sig₂)`. -/
structure ForkAdversary (q : ℕ → ℕ) where
  /-- Sampling distribution over signature pairs `(sig₁, sig₂)`. -/
  fork : ∀ κ, PMF (Signature (q κ) × Signature (q κ))

/-- Game checking whether `(sig₁, sig₂)` shares reconstructed commitments under `(g, pk, z)` with
distinct total challenges `sig₁.omega + sig₁.delta ≠ sig₂.omega + sig₂.delta`. -/
noncomputable def forkGame {G : ℕ → Type*} {q : ℕ → ℕ}
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (g pk z : ∀ κ, G κ) (adv : ForkAdversary q) (κ : ℕ) : Game :=
  let _ := Classical.propDecidable
  (adv.fork κ).map fun p =>
    decide (reconCommit (g κ) (pk κ) (z κ) p.1 = reconCommit (g κ) (pk κ) (z κ) p.2 ∧
      p.1.omega + p.1.delta ≠ p.2.omega + p.2.delta)

/-- Reprogrammed-oracle fork game checking both `verify H₁` and `verify H₂`, matching
reconstructed commitments, and distinct hash outputs at the shared commitments. -/
noncomputable def verifyForkGame {G M : ℕ → Type*} {q : ℕ → ℕ}
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H₁ H₂ : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ))
    (g pk z : ∀ κ, G κ) (m₁ m₂ : ∀ κ, M κ) (adv : ForkAdversary q) (κ : ℕ) : Game :=
  let _ := Classical.propDecidable
  (adv.fork κ).map fun p =>
    decide (verify (H₁ κ) (g κ) (pk κ) (z κ) (m₁ κ) p.1 ∧
      verify (H₂ κ) (g κ) (pk κ) (z κ) (m₂ κ) p.2 ∧
      reconCommit (g κ) (pk κ) (z κ) p.1 = reconCommit (g κ) (pk κ) (z κ) p.2 ∧
      H₁ κ (reconCommit (g κ) (pk κ) (z κ) p.1).a (reconCommit (g κ) (pk κ) (z κ) p.1).b
          (z κ) (m₁ κ) ≠
        H₂ κ (reconCommit (g κ) (pk κ) (z κ) p.1).a (reconCommit (g κ) (pk κ) (z κ) p.1).b
          (z κ) (m₂ κ))

/-- Real-branch discrete-log extraction success game induced by `extractDlog` on `(sig₁, sig₂)`. -/
noncomputable def extractedPkDlogGame {G : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (g pk : ∀ κ, G κ) (adv : ForkAdversary q) (κ : ℕ) : Game :=
  let _ := Classical.propDecidable
  (adv.fork κ).map fun p =>
    decide (p.1.omega ≠ p.2.omega ∧
      extractDlog p.1.rho p.1.omega p.2.rho p.2.omega • g κ = pk κ)

/-- Info-branch discrete-log extraction success game induced by `extractDlog` on
`(sig₁, sig₂)`. -/
noncomputable def extractedZDlogGame {G : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (g z : ∀ κ, G κ) (adv : ForkAdversary q) (κ : ℕ) : Game :=
  let _ := Classical.propDecidable
  (adv.fork κ).map fun p =>
    decide (p.1.delta ≠ p.2.delta ∧
      extractDlog p.1.sigma p.1.delta p.2.sigma p.2.delta • g κ = z κ)

private theorem succProbability_map_le_add {α : Type*} (μ : PMF α) (f g₁ g₂ : α → Bool)
    (hf : ∀ a, f a = true → g₁ a = true ∨ g₂ a = true) :
    Game.succProbability (μ.map f) ≤
      Game.succProbability (μ.map g₁) + Game.succProbability (μ.map g₂) := by
  have hpoint (a : α) :
      μ a * (PMF.pure (f a)) true ≤
        μ a * (PMF.pure (g₁ a)) true + μ a * (PMF.pure (g₂ a)) true := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases hfa : f a = true
    · rcases hf a hfa with hg₁ | hg₂
      · simp [hfa, hg₁]
      · simp [hfa, hg₂]
    · simp [hfa]
  have hcoe : (μ.map f) true ≤ (μ.map g₁) true + (μ.map g₂) true := by
    simp only [PMF.map, Function.comp_def, PMF.bind_apply]
    rw [← tsum_add]
    exact tsum_le_tsum hpoint
  have hmono := ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hcoe
  simpa only [Game.succProbability, ENNReal.toNNReal_add (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)] using hmono

/-- Concrete fork-to-OR-dlog bound: every valid fork solves either the real-branch discrete log
`pk` or the info-branch discrete log `z` via `extractDlog`. -/
theorem succProbability_forkGame_le
    {G : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (g pk z : ∀ κ, G κ) (adv : ForkAdversary q) (κ : ℕ) :
    Game.succProbability (forkGame g pk z adv κ) ≤
      Game.succProbability (extractedPkDlogGame g pk adv κ) +
        Game.succProbability (extractedZDlogGame g z adv κ) := by
  dsimp only [forkGame, extractedPkDlogGame, extractedZDlogGame]
  refine succProbability_map_le_add (adv.fork κ) _ _ _ fun p hp => ?_
  simp only [decide_eq_true_eq] at hp ⊢
  exact extract_witness_of_fork hp.1 hp.2

/-- Concrete reprogrammed-oracle fork bound into `extractedPkDlogGame` and
`extractedZDlogGame`. -/
theorem succProbability_verifyForkGame_le
    {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H₁ H₂ : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ))
    (g pk z : ∀ κ, G κ) (m₁ m₂ : ∀ κ, M κ) (adv : ForkAdversary q) (κ : ℕ) :
    Game.succProbability (verifyForkGame H₁ H₂ g pk z m₁ m₂ adv κ) ≤
      Game.succProbability (extractedPkDlogGame g pk adv κ) +
        Game.succProbability (extractedZDlogGame g z adv κ) := by
  dsimp only [verifyForkGame, extractedPkDlogGame, extractedZDlogGame]
  refine succProbability_map_le_add (adv.fork κ) _ _ _ fun p hp => ?_
  simp only [decide_eq_true_eq] at hp ⊢
  exact extract_witness_of_verify_fork hp.1 hp.2.1 hp.2.2.1 hp.2.2.2

/-- Concrete `Game.SuccWithin` transfer for `forkGame` from concrete bounds `εPk` and `εZ` on
real-branch vs info-branch `extractDlog` extraction. -/
theorem forkGame_succWithin_of_dlog
    {G : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    {Resource : Type*}
    (g pk z : ∀ κ, G κ) (Within : ℕ → Resource → ForkAdversary q → Prop)
    (εPk εZ : ℕ → Resource → ℝ≥0)
    (hPk : Game.SuccWithin (extractedPkDlogGame g pk) Within εPk)
    (hZ : Game.SuccWithin (extractedZDlogGame g z) Within εZ) :
    Game.SuccWithin (forkGame g pk z) Within (fun κ r => εPk κ r + εZ κ r) := fun κ r adv hW =>
  (succProbability_forkGame_le g pk z adv κ).trans
    (add_le_add (hPk κ r adv hW) (hZ κ r adv hW))

/-- Concrete `Game.SuccWithin` transfer for `verifyForkGame` from concrete bounds `εPk` and `εZ`
on real-branch vs info-branch `extractDlog` extraction. -/
theorem verifyForkGame_succWithin_of_dlog
    {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    {Resource : Type*}
    (H₁ H₂ : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ))
    (g pk z : ∀ κ, G κ) (m₁ m₂ : ∀ κ, M κ)
    (Within : ℕ → Resource → ForkAdversary q → Prop)
    (εPk εZ : ℕ → Resource → ℝ≥0)
    (hPk : Game.SuccWithin (extractedPkDlogGame g pk) Within εPk)
    (hZ : Game.SuccWithin (extractedZDlogGame g z) Within εZ) :
    Game.SuccWithin (verifyForkGame H₁ H₂ g pk z m₁ m₂) Within
      (fun κ r => εPk κ r + εZ κ r) := fun κ r adv hW =>
  (succProbability_verifyForkGame_le H₁ H₂ g pk z m₁ m₂ adv κ).trans
    (add_le_add (hPk κ r adv hW) (hZ κ r adv hW))

/-- Trapdoor-info deterministic fork adversary emitting `(⟨0, 0, d κ, 0⟩, ⟨0, 0, 0, 1⟩)`,
requiring no discrete logarithm of `pk κ`. -/
noncomputable def knownInfoTrapdoorFork (q : ℕ → ℕ) (d : ∀ κ, ZMod (q κ)) : ForkAdversary q where
  fork κ := PMF.pure (⟨0, 0, d κ, 0⟩, ⟨0, 0, 0, 1⟩)

/-- Whenever `z κ = d κ • g κ`, `knownInfoTrapdoorFork q d` produces a valid OR-branch fork with
exact probability `1` for every `pk κ`, and `extractDlog` recovers `d κ` on the info branch. -/
theorem forkGame_knownInfoTrapdoorFork_eq_pure_true
    {G : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (g pk z : ∀ κ, G κ) (d : ∀ κ, ZMod (q κ)) {κ : ℕ} (hz : z κ = d κ • g κ) :
    forkGame g pk z (knownInfoTrapdoorFork q d) κ = PMF.pure true ∧
      extractedZDlogGame g z (knownInfoTrapdoorFork q d) κ = PMF.pure true ∧
      extractDlog (d κ) (0 : ZMod (q κ)) 0 1 = d κ := by
  have hne : (0 : ZMod (q κ)) ≠ 1 := zero_ne_one
  have hrecon : reconCommit (g κ) (pk κ) (z κ) (⟨0, 0, d κ, 0⟩ : Signature (q κ)) =
      reconCommit (g κ) (pk κ) (z κ) (⟨0, 0, 0, 1⟩ : Signature (q κ)) := by
    ext <;> simp [reconCommit, hz]
  have hex : extractDlog (d κ) (0 : ZMod (q κ)) 0 1 = d κ := by
    simp [extractDlog]
  refine ⟨?_, ?_, hex⟩
  · simp [forkGame, knownInfoTrapdoorFork, hrecon]
  · simp [extractedZDlogGame, knownInfoTrapdoorFork, hne, hex, hz]

/-- Sharp trapdoor-info refutation: when `z κ = d κ • g κ`, `knownInfoTrapdoorFork q d` achieves
success probability `1` in both `forkGame` and `extractedZDlogGame`, refuting `Game.SuccWithin`
below `1` over arbitrary `{Within}` predicates. -/
theorem not_forkGame_succWithin_of_trapdoorInfo
    {G : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    {Resource : Type*}
    (g pk z : ∀ κ, G κ) (d : ∀ κ, ZMod (q κ))
    (Within : ℕ → Resource → ForkAdversary q → Prop)
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hz : z κ = d κ • g κ) (hA : Within κ r (knownInfoTrapdoorFork q d)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (forkGame g pk z) Within ε := by
  intro h
  have hbound := h κ r (knownInfoTrapdoorFork q d) hA
  rw [(forkGame_knownInfoTrapdoorFork_eq_pure_true g pk z d hz).1] at hbound
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hbound
  exact absurd (hbound.trans_lt hlt) (lt_irrefl 1)

end SpecialSoundnessConcrete

end Cslib.Crypto.Protocols.PartiallyBlindSig
