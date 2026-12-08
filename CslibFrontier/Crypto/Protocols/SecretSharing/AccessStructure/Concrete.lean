/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete View Indistinguishability for Access-Structure Secret Sharing

Resource-indexed concrete `Game.IndistinguishableWithin` games and distinguishing bounds for
families of `Cslib.Crypto.Protocols.SecretSharing.AccessScheme`s (Part of #4088).

Given a family of schemes `S`, key-source distributions `P`, observed party coalitions `I`, and a
secret pair `(m₀, m₁)`, `accessSchemeViewGame S P I m₀ m₁ b D κ` samples a view under challenge bit
`b` (`m₁ κ` when `true`, `m₀ κ` when `false`) and passes it to a Boolean distinguisher
`D κ : ((i : I κ) → Share κ i.val) → Game` (`PMF Bool`), aligning directly with
`Cslib.Crypto.StatisticallyIndistinguishable.indistinguishable` and `Cslib.Crypto.Distributional`.

Because view privacy of an `AccessScheme` is information-theoretic
(`AccessScheme.viewDist_eq_of_not_authorized`), `accessSchemeView_indistinguishableWithin` gives a
zero concrete advantage bound uniformly over every adversary admissibility predicate `Within`
without encoded machine-cost certificates. Conversely, the negative advantage bounds
`advantage_accessSchemeViewGame_reconstruct` and `advantage_accessSchemeViewGame_authorized`
evaluate the explicit distinguisher `accessSchemeReconstructDistinguisher` using a supplied
reconstruction map `rec` (or `(S κ).reconstruct` on an authorized coalition); callers refuting
`Game.IndistinguishableWithin` via `Game.IndistinguishableWithin.not_of_lt` must supply a
`Within κ r D` admissibility witness and receive no encoded Turing-machine or Word-RAM running-time
certificate (note also that individual schemes' `reconstruct` maps, such as `linearReconstruct` or
`blakleyReconstruct`, may themselves be `noncomputable`).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.accessSchemeViewGame`: concrete Boolean view game for
  families of `AccessScheme`s.
* `Cslib.Crypto.Protocols.SecretSharing.accessSchemeReconstructDistinguisher`: computable
  `ProbComp Bool` distinguisher running a supplied coalition reconstructor `rec`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.accessSchemeView_indistinguishableWithin`: unauthorized
  coalitions under allowed key sources have zero concrete `Game.IndistinguishableWithin` advantage
  for arbitrary `Within`.
* `Cslib.Crypto.Protocols.SecretSharing.advantage_accessSchemeViewGame_reconstruct`: any
  reconstructor recovering distinct secrets `m₀ κ ≠ m₁ κ` across `(P κ).support` yields concrete
  distinguishing advantage `1`.
* `Cslib.Crypto.Protocols.SecretSharing.advantage_accessSchemeViewGame_authorized`: specialization
  to authorized coalitions via `(S κ).reconstruct` and `AccessScheme.reconstruct_view_eq_secret`.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Probability
open scoped ENNReal NNReal

section ConcreteViewGame

/-- Concrete Boolean view-distinguishing experiment for a family of `AccessScheme`s `S`, key
distributions `P`, observed coalitions `I`, challenge secret pair `(m₀, m₁)`, and challenge bit
`b`. -/
@[expose] noncomputable def accessSchemeViewGame
    {Secret Key Party : ℕ → Type*} {Share : ∀ κ, Party κ → Type*}
    (S : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party κ) (Share κ))
    (P : ∀ κ, PMF (Key κ))
    (I : ∀ κ, Finset (Party κ))
    (m₀ m₁ : ∀ κ, Secret κ) (b : Bool)
    (D : ∀ κ, ((i : I κ) → Share κ i.val) → Game) (κ : ℕ) : Game :=
  ((S κ).viewDist (P κ) (I κ) (if b then m₁ κ else m₀ κ)).bind (D κ)

/-- Unauthorized coalitions `I` under allowed key distributions `P` achieve zero concrete
`Game.IndistinguishableWithin` advantage in `accessSchemeViewGame` for every adversary predicate
`Within`. -/
theorem accessSchemeView_indistinguishableWithin
    {Secret Key Party : ℕ → Type*} {Share : ∀ κ, Party κ → Type*} {Resource : Type*}
    (S : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party κ) (Share κ))
    (P : ∀ κ, PMF (Key κ))
    (I : ∀ κ, Finset (Party κ))
    (hP : ∀ κ, P κ ∈ (S κ).sources)
    (hI : ∀ κ, ¬ (S κ).access.authorized (I κ))
    (m₀ m₁ : ∀ κ, Secret κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → Share κ i.val) → Game) → Prop) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame S P I m₀ m₁ false)
      (accessSchemeViewGame S P I m₀ m₁ true)
      Within (fun _ _ => 0) := by
  intro κ _ D _
  simp only [accessSchemeViewGame, Bool.false_eq_true, ↓reduceIte,
    (S κ).viewDist_eq_of_not_authorized (hP κ) (hI κ) (m₀ κ) (m₁ κ),
    Game.advantage_self, le_refl]

/-- Distinguishing `ProbComp Bool` test running a reconstructor `rec` on a view `v` and checking
whether the recovered secret equals `m₁`. Computability depends on `rec` and `[DecidableEq Secret]`,
and no machine-cost certificate is attached. -/
@[expose] def accessSchemeReconstructDistinguisher {View Secret : Type*} [DecidableEq Secret]
    (rec : View → Secret) (m₁ : Secret) (v : View) : ProbComp Bool :=
  pure (decide (rec v = m₁))

/-- If `D κ` implements `accessSchemeReconstructDistinguisher rec (m₁ κ)` at parameter `κ`,
`m₀ κ ≠ m₁ κ`, and `rec` recovers `m₀ κ` and `m₁ κ` on all keys in `(P κ).support`, then `D`
attains concrete distinguishing advantage `1` in `accessSchemeViewGame` at `κ`. -/
theorem advantage_accessSchemeViewGame_reconstruct
    {Secret Key Party : ℕ → Type*} {Share : ∀ κ, Party κ → Type*}
    (S : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party κ) (Share κ))
    (P : ∀ κ, PMF (Key κ))
    (I : ∀ κ, Finset (Party κ))
    (m₀ m₁ : ∀ κ, Secret κ) (κ : ℕ)
    [DecidableEq (Secret κ)]
    (rec : ((i : I κ) → Share κ i.val) → Secret κ)
    (D : ∀ k, ((i : I k) → Share k i.val) → Game)
    (hD : ∀ v, D κ v = ProbComp.eval (accessSchemeReconstructDistinguisher rec (m₁ κ) v))
    (hm : m₀ κ ≠ m₁ κ)
    (hrec₀ : ∀ key ∈ (P κ).support, rec ((S κ).view (I κ) key (m₀ κ)) = m₀ κ)
    (hrec₁ : ∀ key ∈ (P κ).support, rec ((S κ).view (I κ) key (m₁ κ)) = m₁ κ) :
    Game.advantage (accessSchemeViewGame S P I m₀ m₁ false D κ)
      (accessSchemeViewGame S P I m₀ m₁ true D κ) = 1 := by
  have heval (b : Bool) (hrec : ∀ key ∈ (P κ).support,
      rec ((S κ).view (I κ) key (if b then m₁ κ else m₀ κ)) = if b then m₁ κ else m₀ κ) :
      accessSchemeViewGame S P I m₀ m₁ b D κ =
        PMF.pure (decide ((if b then m₁ κ else m₀ κ) = m₁ κ)) := by
    simp only [accessSchemeViewGame, AccessScheme.viewDist, AccessStructure.viewDistOf,
      PMF.bind_map]
    refine PMF.bind_eq_pure_of_forall_mem_support fun key hkey => ?_
    change D κ ((S κ).view (I κ) key (if b then m₁ κ else m₀ κ)) = _
    rw [hD, accessSchemeReconstructDistinguisher, ProbComp.eval_pure, hrec key hkey]
  have hfalse : accessSchemeViewGame S P I m₀ m₁ false D κ = PMF.pure false := by
    simpa [hm] using heval false (by simpa using hrec₀)
  have htrue : accessSchemeViewGame S P I m₀ m₁ true D κ = PMF.pure true := by
    simpa using heval true (by simpa using hrec₁)
  rw [hfalse, htrue, Game.advantage_pure_false_left]
  simp [Game.succProbability]

/-- Authorized-coalition specialization of `advantage_accessSchemeViewGame_reconstruct` using
`(S κ).reconstruct (I κ)` and `AccessScheme.reconstruct_view_eq_secret`. -/
theorem advantage_accessSchemeViewGame_authorized
    {Secret Key Party : ℕ → Type*} {Share : ∀ κ, Party κ → Type*}
    (S : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party κ) (Share κ))
    (P : ∀ κ, PMF (Key κ))
    (I : ∀ κ, Finset (Party κ))
    (m₀ m₁ : ∀ κ, Secret κ) (κ : ℕ)
    [DecidableEq (Secret κ)]
    (D : ∀ k, ((i : I k) → Share k i.val) → Game)
    (hD : ∀ v, D κ v =
      ProbComp.eval (accessSchemeReconstructDistinguisher ((S κ).reconstruct (I κ)) (m₁ κ) v))
    (hm : m₀ κ ≠ m₁ κ)
    (hauth : (S κ).access.authorized (I κ)) :
    Game.advantage (accessSchemeViewGame S P I m₀ m₁ false D κ)
      (accessSchemeViewGame S P I m₀ m₁ true D κ) = 1 :=
  advantage_accessSchemeViewGame_reconstruct S P I m₀ m₁ κ ((S κ).reconstruct (I κ)) D hD hm
    (fun key _ => (S κ).reconstruct_view_eq_secret key (m₀ κ) hauth)
    (fun key _ => (S κ).reconstruct_view_eq_secret key (m₁ κ) hauth)

end ConcreteViewGame

end Cslib.Crypto.Protocols.SecretSharing
