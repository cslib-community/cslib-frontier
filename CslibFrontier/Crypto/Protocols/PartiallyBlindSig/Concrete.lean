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
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Security Bounds and Sharpness Attacks for Abe–Okamoto Partially Blind Signatures

This module lifts the algebraic transcript completeness, sequential two-session partial
blindness, and parallel OR-branch special soundness of
`CslibFrontier/Crypto/Protocols/PartiallyBlindSig.lean` into resource-indexed concrete security
statements (`Game.IndistinguishableWithin` and `Game.SuccWithin`) together with matching
concrete tightness attacks:

## Scope

* **Non-aborting `ViewValid` signers:** `partialBlindness_indistinguishableWithin` and
  `sessionVerifyFailure_succWithin` assume signer strategies that complete without aborting and
  produce `ViewValid` transcripts.
* **Deterministic two-fork extraction (not full ROM OMUF):** `succProbability_forkGame_le`,
  `forkGame_succWithin_of_extractedDlog_le`, and `verifyForkGame_succWithin_of_extractedDlog_le`
  package the deterministic parallel OR-branch extraction `extract_witness_of_fork` /
  `extract_witness_of_verify_fork` as an algebraic union bound over the same adversary's
  `extractedPkDlogGame` and `extractedZDlogGame` events; interactive ROM programming and
  Abe–Okamoto one-more unforgeability (ROS / forking lemma / discrete-log assumption) are out of
  scope here.
* **Arbitrary `{Within}` predicates:** theorems parameterized by `{Resource : Type*}` and
  `Within : ℕ → Resource → Adversary → Prop` carry no machine-cost certificates (`PMF`-level
  adversary bundles).

## Main definitions

* `Cslib.Crypto.Protocols.PartiallyBlindSig.PartialBlindnessAdversary`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.partialBlindnessGame`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.partialBlindnessSwappedGame`: unified sequential
  adversary and games parameterized by session info tags `(z₀, z₁)`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.infoMismatchAttack`: concrete honest-signer linking
  adversary exploiting mismatched info tags `(z₀, z₁)`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.SessionSignerAdversary`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.sessionVerifyFailureGame`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.invalidChalSplitAttack`: concrete randomized session
  verification-failure experiment and commitment-valid challenge-splitting attack.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.ForkAdversary`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.forkGame`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.verifyForkGame`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.extractedPkDlogGame`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.extractedZDlogGame`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.knownInfoTrapdoorFork`: parallel OR-branch fork games,
  branch discrete-log extraction games, and trapdoor-info fork attack.

## Main results

* `Cslib.Crypto.Protocols.PartiallyBlindSig.partialBlindness_indistinguishableWithin`: concrete
  `0`-error `Game.IndistinguishableWithin` partial blindness for matching common info (`z₀ = z₁`)
  against `ViewValid` signers over arbitrary `{Within}` predicates.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.advantage_partialBlindnessGame_infoMismatchAttack`:
  exact advantage-`1` info-mismatch linking attack for honest signers when `(z₀, z₁)` separate
  verification on `m₀`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.sessionVerifyFailure_succWithin`,
  `PartiallyBlindSig.succProbability_sessionVerifyFailureGame_invalidChalSplitAttack`:
  `0`-error session verification soundness against `ViewValid` signers vs exact probability-`1`
  failure for `invalidChalSplitAttack` across any hash oracle `H` when `(1 : ZMod (q κ)) ≠ 0`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.succProbability_forkGame_le`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.succProbability_verifyForkGame_le`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.forkGame_succWithin_of_extractedDlog_le`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.verifyForkGame_succWithin_of_extractedDlog_le`:
  algebraic `εPk + εZ` union-bound transfers into `extractedPkDlogGame` and `extractedZDlogGame`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.succProbability_forkGame_knownInfoTrapdoorFork`,
  `PartiallyBlindSig.succProbability_extractedZDlogGame_knownInfoTrapdoorFork`:
  exact probability-`1` trapdoor-info fork and `extractedZDlogGame` witness when `z = d • g`.
-/

public section

namespace Cslib.Crypto.Protocols.PartiallyBlindSig

open Cslib Cslib.Crypto
open scoped ENNReal NNReal

/-! ### Unified two-session experiment, partial blindness, and info-mismatch attack -/

section PartialBlindnessConcrete

/-- Concrete sequential adaptive two-session adversary choosing session info tags `(z₀, z₁)`. -/
structure PartialBlindnessAdversary (G M : ℕ → Type*) (q : ℕ → ℕ) where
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

/-- Boolean experiment running `twoSessionDist` followed by `adv.distinguish`. -/
noncomputable def partialBlindnessGame {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (adv : PartialBlindnessAdversary G M q) (κ : ℕ) : Game :=
  (twoSessionDist (H κ) (g κ) (pk κ) (adv.z₀ κ) (adv.z₁ κ) (adv.m₀ κ) (adv.m₁ κ)
    (adv.cm₀ κ) (adv.S₀ κ) (adv.cm₁ κ) (adv.S₁ κ)).bind (adv.distinguish κ)

/-- Equation lemma unfolding `partialBlindnessGame`. -/
@[simp] theorem partialBlindnessGame_eq {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (adv : PartialBlindnessAdversary G M q) (κ : ℕ) :
    partialBlindnessGame H g pk adv κ =
      (twoSessionDist (H κ) (g κ) (pk κ) (adv.z₀ κ) (adv.z₁ κ) (adv.m₀ κ) (adv.m₁ κ)
        (adv.cm₀ κ) (adv.S₀ κ) (adv.cm₁ κ) (adv.S₁ κ)).bind (adv.distinguish κ) := by
  rfl

/-- Swapped Boolean experiment running `twoSessionDistSwapped` followed by `adv.distinguish`. -/
noncomputable def partialBlindnessSwappedGame {G M : ℕ → Type*} {q : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (adv : PartialBlindnessAdversary G M q) (κ : ℕ) : Game :=
  (twoSessionDistSwapped (H κ) (g κ) (pk κ) (adv.z₀ κ) (adv.z₁ κ) (adv.m₀ κ) (adv.m₁ κ)
    (adv.cm₀ κ) (adv.S₀ κ) (adv.cm₁ κ) (adv.S₁ κ)).bind (adv.distinguish κ)

/-- Equation lemma unfolding `partialBlindnessSwappedGame`. -/
@[simp] theorem partialBlindnessSwappedGame_eq {G M : ℕ → Type*} {q : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (adv : PartialBlindnessAdversary G M q) (κ : ℕ) :
    partialBlindnessSwappedGame H g pk adv κ =
      (twoSessionDistSwapped (H κ) (g κ) (pk κ) (adv.z₀ κ) (adv.z₁ κ) (adv.m₀ κ) (adv.m₁ κ)
        (adv.cm₀ κ) (adv.S₀ κ) (adv.cm₁ κ) (adv.S₁ κ)).bind (adv.distinguish κ) := by
  rfl

/-- Unconditional `0`-error concrete two-session partial blindness over any resource predicate
`Within` enforcing matching info tags `z₀ = z₁` and `ViewValid` on the adversary's first- and
second-session responses. -/
theorem partialBlindness_indistinguishableWithin
    {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    {Resource : Type*}
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (Within : ℕ → Resource → PartialBlindnessAdversary G M q → Prop)
    (hValid : ∀ κ r adv, Within κ r adv → adv.z₀ κ = adv.z₁ κ ∧
      (∀ e, ViewValid (g κ) (pk κ) (adv.z₀ κ) (adv.cm₀ κ) e (adv.S₀ κ e)) ∧
      (∀ e₀ e₁, ViewValid (g κ) (pk κ) (adv.z₀ κ) (adv.cm₁ κ e₀) e₁ (adv.S₁ κ e₀ e₁))) :
    Game.IndistinguishableWithin
      (partialBlindnessGame H g pk) (partialBlindnessSwappedGame H g pk)
      Within (fun _ _ => 0) := by
  intro κ r adv hW
  obtain ⟨hz, hS₀, hS₁⟩ := hValid κ r adv hW
  simp only [partialBlindnessGame, partialBlindnessSwappedGame]
  rw [hz, twoSessionDist_eq_swapped (H κ) (g κ) (pk κ) (adv.z₁ κ) (adv.m₀ κ) (adv.m₁ κ)
    (adv.cm₀ κ) (adv.S₀ κ) (adv.cm₁ κ) (adv.S₁ κ)
    (by simpa [hz] using hS₀) (by simpa [hz] using hS₁),
    Game.advantage_self]

/-- Honest-signer concrete adversary on two info tags `(z₀, z₁)` that checks whether `sig₀`
verifies under `z₀` on message `m₀`. -/
@[expose] noncomputable def infoMismatchAttack {G M : ℕ → Type*} {q : ℕ → ℕ}
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g : ∀ κ, G κ)
    (sk : ∀ κ, ZMod (q κ)) (sc₀ sc₁ : ∀ κ, SignerCoins (q κ))
    (z₀ z₁ : ∀ κ, G κ) (m₀ m₁ : ∀ κ, M κ) : PartialBlindnessAdversary G M q where
  z₀ := z₀
  z₁ := z₁
  m₀ := m₀
  m₁ := m₁
  cm₀ κ := signerCommit (g κ) (z₀ κ) (sc₀ κ)
  S₀ κ := signerRespond (sk κ) (sc₀ κ)
  cm₁ κ _ := signerCommit (g κ) (z₁ κ) (sc₁ κ)
  S₁ κ _ := signerRespond (sk κ) (sc₁ κ)
  distinguish κ o := PMF.pure (decide (verify (H κ) (g κ) (sk κ • g κ) (z₀ κ) (m₀ κ) o.sig₀))

private theorem verify_sessionDist_support {G M : Type*} {q : ℕ} [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G]
    (H : G → G → G → M → ZMod q) (g z : G) (sk : ZMod q) (sc : SignerCoins q) (m : M)
    {o : SessionOutcome q}
    (ho : o ∈ (sessionDist H g (sk • g) z m (signerCommit g z sc) (signerRespond sk sc)).support) :
    verify H g (sk • g) z m o.sig := by
  rcases (PMF.mem_support_map_iff _ _ _).mp ho with ⟨bc, -, rfl⟩
  exact verify_userOutcome H g (sk • g) z m _ _ (viewValid_honest g z sk sc) bc

/-- In `partialBlindnessGame`, `infoMismatchAttack` always obtains `sig₀` under `(z₀, m₀)` and
outputs `true` with probability `1`; in `partialBlindnessSwappedGame`, if no `z₁`-valid signature
on `m₀` also verifies under `z₀`, it outputs `false` with probability `1`. -/
theorem partialBlindnessGame_infoMismatchAttack_eq
    {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g : ∀ κ, G κ)
    (sk : ∀ κ, ZMod (q κ)) (sc₀ sc₁ : ∀ κ, SignerCoins (q κ))
    (z₀ z₁ : ∀ κ, G κ) (m₀ m₁ : ∀ κ, M κ) (κ : ℕ)
    (hsep : ∀ sig : Signature (q κ),
      verify (H κ) (g κ) (sk κ • g κ) (z₁ κ) (m₀ κ) sig →
      ¬ verify (H κ) (g κ) (sk κ • g κ) (z₀ κ) (m₀ κ) sig) :
    partialBlindnessGame H g (fun κ => sk κ • g κ)
        (infoMismatchAttack H g sk sc₀ sc₁ z₀ z₁ m₀ m₁) κ = PMF.pure true ∧
      partialBlindnessSwappedGame H g (fun κ => sk κ • g κ)
        (infoMismatchAttack H g sk sc₀ sc₁ z₀ z₁ m₀ m₁) κ = PMF.pure false := by
  constructor
  · simp only [partialBlindnessGame, twoSessionDist, infoMismatchAttack, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun o₀ ho₀ => ?_
    exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
      congrArg PMF.pure (decide_eq_true
        (verify_sessionDist_support (H κ) (g κ) (z₀ κ) (sk κ) (sc₀ κ) (m₀ κ) ho₀))
  · simp only [partialBlindnessSwappedGame, twoSessionDistSwapped, infoMismatchAttack, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun o₀ _ => ?_
    exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun o₁ ho₁ =>
      congrArg PMF.pure (decide_eq_false (hsep _
        (verify_sessionDist_support (H κ) (g κ) (z₁ κ) (sk κ) (sc₁ κ) (m₀ κ) ho₁)))

/-- Exact advantage-`1` info-mismatch linking attack: whenever `(z₀ κ, z₁ κ)` separate verification
on `m₀ κ`, even honest signing attains distinguishing advantage `1` in `partialBlindnessGame`. -/
theorem advantage_partialBlindnessGame_infoMismatchAttack
    {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g : ∀ κ, G κ)
    (sk : ∀ κ, ZMod (q κ)) (sc₀ sc₁ : ∀ κ, SignerCoins (q κ))
    (z₀ z₁ : ∀ κ, G κ) (m₀ m₁ : ∀ κ, M κ) (κ : ℕ)
    (hsep : ∀ sig : Signature (q κ),
      verify (H κ) (g κ) (sk κ • g κ) (z₁ κ) (m₀ κ) sig →
      ¬ verify (H κ) (g κ) (sk κ • g κ) (z₀ κ) (m₀ κ) sig) :
    Game.advantage
      (partialBlindnessGame H g (fun κ => sk κ • g κ)
        (infoMismatchAttack H g sk sc₀ sc₁ z₀ z₁ m₀ m₁) κ)
      (partialBlindnessSwappedGame H g (fun κ => sk κ • g κ)
        (infoMismatchAttack H g sk sc₀ sc₁ z₀ z₁ m₀ m₁) κ) = 1 := by
  obtain ⟨ht, hf⟩ :=
    partialBlindnessGame_infoMismatchAttack_eq H g sk sc₀ sc₁ z₀ z₁ m₀ m₁ κ hsep
  rw [ht, hf, Game.advantage_pure_false]
  simp [Game.succProbability]

end PartialBlindnessConcrete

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

/-- Equation lemma unfolding `sessionVerifyFailureGame`. -/
@[simp] theorem sessionVerifyFailureGame_eq {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g pk : ∀ κ, G κ)
    (adv : SessionSignerAdversary G M q) (κ : ℕ) :
    sessionVerifyFailureGame H g pk adv κ =
      (sessionDist (H κ) (g κ) (pk κ) (adv.z κ) (adv.m κ) (adv.cm κ) (adv.S κ)).map fun o =>
        !decide (verify (H κ) (g κ) (pk κ) (adv.z κ) (adv.m κ) o.sig) := by
  rfl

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
    rw [sessionVerifyFailureGame, sessionDist, PMF.map_comp, Probability.PMF.map_eq_pure_iff]
    intro bc _
    simp [verify_userOutcome (H κ) (g κ) (pk κ) (adv.z κ) (adv.m κ) (adv.cm κ) (adv.S κ)
      (hValid κ r adv hW) bc]
  rw [hgame]
  simp [Game.succProbability]

/-- Cheating signer committing to `⟨0, 0⟩` and returning `⟨-(e + 1) * sk κ, e + 1, 0, 0⟩`,
preserving `commitA_eq` and `commitB_eq` under `pk = sk • g` while violating `chal_eq` by `+ 1`. -/
@[expose] def invalidChalSplitAttack {G M : ℕ → Type*} (q : ℕ → ℕ)
    [∀ κ, AddCommGroup (G κ)] (sk : ∀ κ, ZMod (q κ)) (z : ∀ κ, G κ) (m : ∀ κ, M κ) :
    SessionSignerAdversary G M q where
  z := z
  m := m
  cm _ := ⟨0, 0⟩
  S κ e := ⟨-(e + 1) * sk κ, e + 1, 0, 0⟩

/-- For every hash oracle `H`, group element `g`, secret scalar `sk`, tag `z`, and message `m`,
`invalidChalSplitAttack` satisfies `reconCommit = blindCommit` identically while shifting the
reconstructed challenge by `+ 1`, causing verification failure with probability `1` whenever
`(1 : ZMod (q κ)) ≠ 0`. -/
theorem sessionVerifyFailureGame_invalidChalSplitAttack_eq_pure_true
    {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g : ∀ κ, G κ)
    (sk : ∀ κ, ZMod (q κ)) (z : ∀ κ, G κ) (m : ∀ κ, M κ) (κ : ℕ)
    (hone : (1 : ZMod (q κ)) ≠ 0) :
    sessionVerifyFailureGame H g (fun κ => sk κ • g κ)
      (invalidChalSplitAttack q sk z m) κ = PMF.pure true := by
  rw [sessionVerifyFailureGame, sessionDist, PMF.map_comp, Probability.PMF.map_eq_pure_iff]
  intro bc _
  simp only [Function.comp_def, Bool.not_eq_true', decide_eq_false_iff_not]
  dsimp only [invalidChalSplitAttack]
  have hrec : reconCommit (g κ) (sk κ • g κ) (z κ)
      (userOutcome (H κ) (g κ) (sk κ • g κ) (z κ) (m κ) ⟨0, 0⟩
        (fun e => ⟨-(e + 1) * sk κ, e + 1, 0, 0⟩) bc).sig =
      blindCommit (g κ) (sk κ • g κ) (z κ) ⟨0, 0⟩ bc := by
    ext
    · simp only [reconCommit, blindCommit, userOutcome, unblind, zero_add, add_smul,
        smul_smul, add_mul, neg_mul, neg_smul, one_mul]
      abel
    · simp only [reconCommit, blindCommit, userOutcome, unblind, zero_add, add_smul,
        smul_smul, add_mul, neg_mul, neg_smul, one_mul]
  change _ ≠ _
  rw [hrec]
  simp only [userOutcome, unblind, blindChallenge]
  intro heq
  let hval := H κ (blindCommit (g κ) (sk κ • g κ) (z κ) ⟨0, 0⟩ bc).a
    (blindCommit (g κ) (sk κ • g κ) (z κ) ⟨0, 0⟩ bc).b (z κ) (m κ)
  change hval - bc.t₂ - bc.t₄ + 1 + bc.t₂ + (0 + bc.t₄) = hval at heq
  exact hone (calc (1 : ZMod (q κ))
      = (hval - bc.t₂ - bc.t₄ + 1 + bc.t₂ + (0 + bc.t₄)) - hval := by ring
    _ = hval - hval := by rw [heq]
    _ = 0 := sub_self hval)

/-- Exact probability-`1` session verification failure for `invalidChalSplitAttack` across any hash
oracle `H` whenever `(1 : ZMod (q κ)) ≠ 0`. -/
theorem succProbability_sessionVerifyFailureGame_invalidChalSplitAttack
    {G M : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ)) (g : ∀ κ, G κ)
    (sk : ∀ κ, ZMod (q κ)) (z : ∀ κ, G κ) (m : ∀ κ, M κ) (κ : ℕ)
    (hone : (1 : ZMod (q κ)) ≠ 0) :
    Game.succProbability (sessionVerifyFailureGame H g (fun κ => sk κ • g κ)
      (invalidChalSplitAttack q sk z m) κ) = 1 := by
  rw [sessionVerifyFailureGame_invalidChalSplitAttack_eq_pure_true H g sk z m κ hone]
  simp [Game.succProbability]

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

/-- Equation lemma unfolding `forkGame`. -/
@[simp] theorem forkGame_eq {G : ℕ → Type*} {q : ℕ → ℕ}
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (g pk z : ∀ κ, G κ) (adv : ForkAdversary q) (κ : ℕ) :
    forkGame g pk z adv κ =
      let _ := Classical.propDecidable
      (adv.fork κ).map fun p =>
        decide (reconCommit (g κ) (pk κ) (z κ) p.1 = reconCommit (g κ) (pk κ) (z κ) p.2 ∧
          p.1.omega + p.1.delta ≠ p.2.omega + p.2.delta) := by
  rfl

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

/-- Equation lemma unfolding `verifyForkGame`. -/
@[simp] theorem verifyForkGame_eq {G M : ℕ → Type*} {q : ℕ → ℕ}
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (H₁ H₂ : ∀ κ, G κ → G κ → G κ → M κ → ZMod (q κ))
    (g pk z : ∀ κ, G κ) (m₁ m₂ : ∀ κ, M κ) (adv : ForkAdversary q) (κ : ℕ) :
    verifyForkGame H₁ H₂ g pk z m₁ m₂ adv κ =
      let _ := Classical.propDecidable
      (adv.fork κ).map fun p =>
        decide (verify (H₁ κ) (g κ) (pk κ) (z κ) (m₁ κ) p.1 ∧
          verify (H₂ κ) (g κ) (pk κ) (z κ) (m₂ κ) p.2 ∧
          reconCommit (g κ) (pk κ) (z κ) p.1 = reconCommit (g κ) (pk κ) (z κ) p.2 ∧
          H₁ κ (reconCommit (g κ) (pk κ) (z κ) p.1).a (reconCommit (g κ) (pk κ) (z κ) p.1).b
              (z κ) (m₁ κ) ≠
            H₂ κ (reconCommit (g κ) (pk κ) (z κ) p.1).a (reconCommit (g κ) (pk κ) (z κ) p.1).b
              (z κ) (m₂ κ)) := by
  rfl

/-- Real-branch discrete-log extraction success game induced by `extractDlog` on `(sig₁, sig₂)`. -/
noncomputable def extractedPkDlogGame {G : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (g pk : ∀ κ, G κ) (adv : ForkAdversary q) (κ : ℕ) : Game :=
  let _ := Classical.propDecidable
  (adv.fork κ).map fun p =>
    decide (p.1.omega ≠ p.2.omega ∧
      extractDlog p.1.rho p.1.omega p.2.rho p.2.omega • g κ = pk κ)

/-- Equation lemma unfolding `extractedPkDlogGame`. -/
@[simp] theorem extractedPkDlogGame_eq {G : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (g pk : ∀ κ, G κ) (adv : ForkAdversary q) (κ : ℕ) :
    extractedPkDlogGame g pk adv κ =
      let _ := Classical.propDecidable
      (adv.fork κ).map fun p =>
        decide (p.1.omega ≠ p.2.omega ∧
          extractDlog p.1.rho p.1.omega p.2.rho p.2.omega • g κ = pk κ) := by
  rfl

/-- Info-branch discrete-log extraction success game induced by `extractDlog` on
`(sig₁, sig₂)`. -/
noncomputable def extractedZDlogGame {G : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (g z : ∀ κ, G κ) (adv : ForkAdversary q) (κ : ℕ) : Game :=
  let _ := Classical.propDecidable
  (adv.fork κ).map fun p =>
    decide (p.1.delta ≠ p.2.delta ∧
      extractDlog p.1.sigma p.1.delta p.2.sigma p.2.delta • g κ = z κ)

/-- Equation lemma unfolding `extractedZDlogGame`. -/
@[simp] theorem extractedZDlogGame_eq {G : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (g z : ∀ κ, G κ) (adv : ForkAdversary q) (κ : ℕ) :
    extractedZDlogGame g z adv κ =
      let _ := Classical.propDecidable
      (adv.fork κ).map fun p =>
        decide (p.1.delta ≠ p.2.delta ∧
          extractDlog p.1.sigma p.1.delta p.2.sigma p.2.delta • g κ = z κ) := by
  rfl

/-- Concrete fork-to-OR-dlog bound: every valid fork solves either the real-branch discrete log
`pk` or the info-branch discrete log `z` via `extractDlog`. -/
theorem succProbability_forkGame_le
    {G : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (g pk z : ∀ κ, G κ) (adv : ForkAdversary q) (κ : ℕ) :
    Game.succProbability (forkGame g pk z adv κ) ≤
      Game.succProbability (extractedPkDlogGame g pk adv κ) +
        Game.succProbability (extractedZDlogGame g z adv κ) := by
  have hcoe : (forkGame g pk z adv κ) true ≤
      (extractedPkDlogGame g pk adv κ) true + (extractedZDlogGame g z adv κ) true := by
    simp only [forkGame, extractedPkDlogGame, extractedZDlogGame, PMF.map]
    refine Probability.PMF.bind_apply_le_add_on_support (adv.fork κ) true fun p _ => ?_
    by_cases hp : reconCommit (g κ) (pk κ) (z κ) p.1 = reconCommit (g κ) (pk κ) (z κ) p.2 ∧
        p.1.omega + p.1.delta ≠ p.2.omega + p.2.delta
    · rcases extract_witness_of_fork hp.1 hp.2 with ⟨hω, hpk⟩ | ⟨hδ, hz⟩
      · simp [hp, hω, hpk]
      · simp [hp, hδ, hz]
    · simp [hp]
  have hmono := ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hcoe
  simpa only [Game.succProbability,
    ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] using hmono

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
  have hle : Game.succProbability (verifyForkGame H₁ H₂ g pk z m₁ m₂ adv κ) ≤
      Game.succProbability (forkGame g pk z adv κ) := by
    refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
    simp only [verifyForkGame, forkGame, PMF.map]
    refine Probability.PMF.bind_apply_mono_on_support (adv.fork κ) true fun p _ => ?_
    by_cases hp : verify (H₁ κ) (g κ) (pk κ) (z κ) (m₁ κ) p.1 ∧
        verify (H₂ κ) (g κ) (pk κ) (z κ) (m₂ κ) p.2 ∧
        reconCommit (g κ) (pk κ) (z κ) p.1 = reconCommit (g κ) (pk κ) (z κ) p.2 ∧
        H₁ κ (reconCommit (g κ) (pk κ) (z κ) p.1).a
            (reconCommit (g κ) (pk κ) (z κ) p.1).b (z κ) (m₁ κ) ≠
          H₂ κ (reconCommit (g κ) (pk κ) (z κ) p.1).a
            (reconCommit (g κ) (pk κ) (z κ) p.1).b (z κ) (m₂ κ)
    · have hfork : reconCommit (g κ) (pk κ) (z κ) p.1 = reconCommit (g κ) (pk κ) (z κ) p.2 ∧
          p.1.omega + p.1.delta ≠ p.2.omega + p.2.delta := by
        refine ⟨hp.2.2.1, ?_⟩
        rw [hp.1, hp.2.1, ← hp.2.2.1]
        exact hp.2.2.2
      dsimp only [Function.comp_def]
      rw [@decide_eq_true _ (Classical.propDecidable _) hp,
        @decide_eq_true _ (Classical.propDecidable _) hfork]
    · simp [hp]
  exact hle.trans (succProbability_forkGame_le g pk z adv κ)

/-- Algebraic `Game.SuccWithin` union-bound transfer for `forkGame` from concrete upper bounds
`εPk` and `εZ` on the same adversary's `extractedPkDlogGame` and `extractedZDlogGame` events. -/
theorem forkGame_succWithin_of_extractedDlog_le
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

/-- Algebraic `Game.SuccWithin` union-bound transfer for `verifyForkGame` from concrete upper
bounds `εPk` and `εZ` on the same adversary's `extractedPkDlogGame` and `extractedZDlogGame`
events. -/
theorem verifyForkGame_succWithin_of_extractedDlog_le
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
@[expose] noncomputable def knownInfoTrapdoorFork (q : ℕ → ℕ) (d : ∀ κ, ZMod (q κ)) :
    ForkAdversary q where
  fork κ := PMF.pure (⟨0, 0, d κ, 0⟩, ⟨0, 0, 0, 1⟩)

/-- Whenever `z κ = d κ • g κ` and `(1 : ZMod (q κ)) ≠ 0`, `knownInfoTrapdoorFork q d` produces a
valid OR-branch fork in `forkGame` with exact probability `1` for every `pk κ` (no primality of
`q κ` required). -/
theorem forkGame_knownInfoTrapdoorFork_eq_pure_true
    {G : ℕ → Type*} {q : ℕ → ℕ}
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (g pk z : ∀ κ, G κ) (d : ∀ κ, ZMod (q κ)) {κ : ℕ}
    (hone : (1 : ZMod (q κ)) ≠ 0) (hz : z κ = d κ • g κ) :
    forkGame g pk z (knownInfoTrapdoorFork q d) κ = PMF.pure true := by
  have hne : (0 : ZMod (q κ)) ≠ 1 := hone.symm
  have hrecon : reconCommit (g κ) (pk κ) (z κ) (⟨0, 0, d κ, 0⟩ : Signature (q κ)) =
      reconCommit (g κ) (pk κ) (z κ) (⟨0, 0, 0, 1⟩ : Signature (q κ)) := by
    ext <;> simp [reconCommit, hz]
  simp [forkGame, knownInfoTrapdoorFork, hrecon, hne]

/-- Exact probability-`1` trapdoor-info fork success in `forkGame` whenever `(1 : ZMod (q κ)) ≠ 0`
and `z κ = d κ • g κ`. -/
theorem succProbability_forkGame_knownInfoTrapdoorFork
    {G : ℕ → Type*} {q : ℕ → ℕ}
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (g pk z : ∀ κ, G κ) (d : ∀ κ, ZMod (q κ)) {κ : ℕ}
    (hone : (1 : ZMod (q κ)) ≠ 0) (hz : z κ = d κ • g κ) :
    Game.succProbability (forkGame g pk z (knownInfoTrapdoorFork q d) κ) = 1 := by
  rw [forkGame_knownInfoTrapdoorFork_eq_pure_true g pk z d hone hz]
  simp [Game.succProbability]

/-- Under `[∀ κ, Fact (q κ).Prime]` and `z κ = d κ • g κ`, `knownInfoTrapdoorFork q d` succeeds in
`extractedZDlogGame` with probability `1` and `extractDlog` recovers `d κ`. -/
theorem extractedZDlogGame_knownInfoTrapdoorFork_eq_pure_true
    {G : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (g z : ∀ κ, G κ) (d : ∀ κ, ZMod (q κ)) {κ : ℕ} (hz : z κ = d κ • g κ) :
    extractedZDlogGame g z (knownInfoTrapdoorFork q d) κ = PMF.pure true ∧
      extractDlog (d κ) (0 : ZMod (q κ)) 0 1 = d κ := by
  have hne : (0 : ZMod (q κ)) ≠ 1 := zero_ne_one
  have hex : extractDlog (d κ) (0 : ZMod (q κ)) 0 1 = d κ := by simp [extractDlog]
  refine ⟨?_, hex⟩
  simp [extractedZDlogGame, knownInfoTrapdoorFork, hne, hex, hz]

/-- Exact probability-`1` info-branch extraction in `extractedZDlogGame` for
`knownInfoTrapdoorFork q d` when `z κ = d κ • g κ`. -/
theorem succProbability_extractedZDlogGame_knownInfoTrapdoorFork
    {G : ℕ → Type*} {q : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    (g z : ∀ κ, G κ) (d : ∀ κ, ZMod (q κ)) {κ : ℕ} (hz : z κ = d κ • g κ) :
    Game.succProbability (extractedZDlogGame g z (knownInfoTrapdoorFork q d) κ) = 1 := by
  rw [(extractedZDlogGame_knownInfoTrapdoorFork_eq_pure_true g z d hz).1]
  simp [Game.succProbability]

end SpecialSoundnessConcrete

end Cslib.Crypto.Protocols.PartiallyBlindSig
