/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Designs
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete View-Game Lifts and Separations for Distribution Designs

This module provides original library infrastructure connecting the distribution-design composition
formalization of `CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Designs.lean` to
concrete `Game.IndistinguishableWithin` games from
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Concrete.lean` (Part of #4088):

* `Cslib.Crypto.Protocols.SecretSharing.projectViewDistinguisher` and
  `Cslib.Crypto.Protocols.SecretSharing.shareViewGame_composeDesign_eq` (original concrete view-game
  commutation along `DistributionDesign.projectView`);
* `Cslib.Crypto.Protocols.SecretSharing.threshold_two_two_candidate_separation` (an original
  operational concrete `Game.IndistinguishableWithin` / reconstruction dichotomy for `(t, n) →
  (2, 2)` candidate share assignments lifting `no_thresholdDesign_two_two`).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.projectViewDistinguisher`: pullback of a view
  distinguisher along `DistributionDesign.projectView`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.shareViewGame_composeDesign_eq`: view-game commutation
  along `DistributionDesign.projectView` and `projectViewDistinguisher`.
* `Cslib.Crypto.Protocols.SecretSharing.threshold_two_two_candidate_separation`: operational
  `(t, n) → (2, 2)` candidate-assignment dichotomy over coalition `s`'s composed view, lifting
  `no_thresholdDesign_two_two`.

## References

* [D. Aggarwal, *Secret Sharing Despite Non-Extractable Randomness*][Aggarwal2026], Section 5
  (checked locator for threshold designs and `(t', n') → (2, 2)` reductions whose generalized
  impossibility theorem `no_thresholdDesign_two_two` is lifted here).
* [D. Aggarwal, E. Chung, M. Obremski, J. Ribeiro, *On Secret Sharing, Randomness, and
  Random-less Reductions for Secret Sharing*][ACOR22] (unverified directly; attributed via
  [Aggarwal2026], Section 5).
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

section DesignViewGames

/-- Pullback of a distinguisher family `D` along `DistributionDesign.projectView`. -/
@[expose] def projectViewDistinguisher
    {Party Party' : ℕ → Type*} {Share' : ∀ κ, Party' κ → Type*}
    [∀ κ, DecidableEq (Party' κ)]
    (assign : ∀ κ, Party κ → Finset (Party' κ))
    (I : ∀ κ, Finset (Party κ))
    (D : ∀ κ, ((i : I κ) → (j : assign κ i.val) → Share' κ j.val) → Game) :
    ∀ κ, ((j : (I κ).biUnion (assign κ)) → Share' κ j.val) → Game :=
  fun κ v' => D κ (DistributionDesign.projectView (assign κ) (I κ) v')

/-- Evaluating a design-composed view under `D` equals evaluating the underlying base view under
`projectViewDistinguisher`. -/
theorem shareViewGame_composeDesign_eq
    {Secret Key Party Party' : ℕ → Type*} {Share' : ∀ κ, Party' κ → Type*}
    [∀ κ, DecidableEq (Party' κ)]
    (share' : ∀ κ, Key κ → Secret κ → (j : Party' κ) → Share' κ j)
    (assign : ∀ κ, Party κ → Finset (Party' κ))
    (P : ∀ κ, PMF (Key κ)) (I : ∀ κ, Finset (Party κ))
    (m₀ m₁ : ∀ κ, Secret κ) (b : Bool)
    (D : ∀ κ, ((i : I κ) → (j : assign κ i.val) → Share' κ j.val) → Game) (κ : ℕ) :
    shareViewGame (fun k key m (i : Party k) (j : assign k i) => share' k key m j.val)
        P I m₀ m₁ b D κ =
      shareViewGame share' P (fun k => (I k).biUnion (assign k)) m₀ m₁ b
        (projectViewDistinguisher assign I D) κ := by
  simp only [shareViewGame, viewDistOf_composeDesign_eq_map, PMF.bind_map]
  rfl

private theorem threshold_two_two_unauth_composed
    {Secret Key Resource : Type*} {Share' : Fin 2 → Type*}
    {n : ℕ} (assign : Fin n → Finset (Fin 2))
    (scheme' : AccessScheme Secret Key (Fin 2) Share')
    (P : PMF Key) (hP : P ∈ scheme'.sources) {m₀ m₁ : Secret} (hm : m₀ ≠ m₁)
    (Within : ∀ s : Finset (Fin n), ℕ → Resource →
      (∀ _κ, ((i : s) → (j : assign i.val) → Share' j.val) → Game) → Prop)
    (s : Finset (Fin n)) (hnot : ¬ scheme'.access.authorized (s.biUnion assign)) :
    Game.IndistinguishableWithin
        (shareViewGame (fun _ k m (i : Fin n) (j : assign i) => scheme'.share k m j.val)
          (fun _ => P) (fun _ => s) (fun _ => m₀) (fun _ => m₁) false)
        (shareViewGame (fun _ k m (i : Fin n) (j : assign i) => scheme'.share k m j.val)
          (fun _ => P) (fun _ => s) (fun _ => m₀) (fun _ => m₁) true)
        (Within s) (fun _ _ => 0) ∧
      ∀ rec : ((i : s) → (j : assign i.val) → Share' j.val) → Secret,
        ¬ ((∀ k ∈ P.support,
              rec (fun (i : s) (j : assign i.val) => scheme'.share k m₀ j.val) = m₀) ∧
            (∀ k ∈ P.support,
              rec (fun (i : s) (j : assign i.val) => scheme'.share k m₁ j.val) = m₁)) := by
  refine ⟨fun κ _ D _ => ?_, fun rec ⟨h0, h1⟩ => ?_⟩
  · simp only [shareViewGame, Bool.false_eq_true, ↓reduceIte, viewDistOf_composeDesign_eq_map,
      scheme'.view_indist P hP (s.biUnion assign) hnot m₀ m₁, Game.advantage_self, le_rfl]
  · have hview : AccessStructure.viewDistOf P
        (fun k m (i : Fin n) (j : assign i) => scheme'.share k m j.val) s m₀ =
        AccessStructure.viewDistOf P
          (fun k m (i : Fin n) (j : assign i) => scheme'.share k m j.val) s m₁ := by
      rw [viewDistOf_composeDesign_eq_map, viewDistOf_composeDesign_eq_map,
        scheme'.view_indist P hP (s.biUnion assign) hnot m₀ m₁]
    exact PMF.ne_of_map_eq_pure
      (by rw [AccessStructure.viewDistOf, PMF.map_comp]; exact PMF.map_eq_pure_iff.mpr h0)
      (by rw [AccessStructure.viewDistOf, PMF.map_comp]; exact PMF.map_eq_pure_iff.mpr h1)
      hm hview

/-- **Operational impossibility separation for `(t, n) → (2, 2)` reductions**
  (`no_thresholdDesign_two_two`): for any `2 ≤ t ≤ n` with `3 ≤ n`, any candidate assignment
`assign : Fin n → Finset (Fin 2)` into a `(2, 2)` scheme `scheme'` with `m₀ ≠ m₁` and allowed
source `P ∈ scheme'.sources`, both branches refer to coalition `s`'s composed view:
- **either** an unauthorized coalition `s` (`s.card = t - 1`) authorizes `s.biUnion assign`, so the
  pullback distinguisher `D` using `scheme'.reconstruct (s.biUnion assign)` on `s`'s composed view
  attains concrete `Game.advantage = 1` at every `κ` (callers refuting a
  `Game.IndistinguishableWithin` bound `< 1` apply `Game.IndistinguishableWithin.not_of_lt`
  directly),
- **or** an authorized coalition `s` (`s.card = t`) maps to an unauthorized `(2, 2)` set,
  giving `0`-advantage view indistinguishability for every distinguisher class `Within s` and
  precluding any correct reconstruction of `{m₀, m₁}` across `P.support`. -/
theorem threshold_two_two_candidate_separation
    {Secret Key Resource : Type*} {Share' : Fin 2 → Type*}
    [DecidableEq Secret]
    {t n : ℕ} (ht : 2 ≤ t) (htn : t ≤ n) (hn : 3 ≤ n)
    (assign : Fin n → Finset (Fin 2))
    (scheme' : AccessScheme Secret Key (Fin 2) Share')
    (haccess : scheme'.access = AccessStructure.threshold (Fin 2) 2)
    (P : PMF Key) (hP : P ∈ scheme'.sources) {m₀ m₁ : Secret} (hm : m₀ ≠ m₁)
    (Within : ∀ s : Finset (Fin n), ℕ → Resource →
      (∀ _κ, ((i : s) → (j : assign i.val) → Share' j.val) → Game) → Prop) :
    (∃ s : Finset (Fin n), s.card = t - 1 ∧
        let recOf : ((i : s) → (j : assign i.val) → Share' j.val) → Secret := fun v =>
          scheme'.reconstruct (s.biUnion assign) fun j =>
            let h := Finset.mem_biUnion.mp j.property
            let i := Classical.choose h
            let hi := Classical.choose_spec h
            v ⟨i, hi.1⟩ ⟨j.val, hi.2⟩
        let D : ∀ _κ : ℕ, ((i : s) → (j : assign i.val) → Share' j.val) → Game := fun _ v =>
          ProbComp.eval (accessSchemeReconstructDistinguisher recOf m₁ v)
        ∀ κ : ℕ,
          Game.advantage
            (shareViewGame (fun _ k m (i : Fin n) (j : assign i) => scheme'.share k m j.val)
              (fun _ => P) (fun _ => s) (fun _ => m₀) (fun _ => m₁) false D κ)
            (shareViewGame (fun _ k m (i : Fin n) (j : assign i) => scheme'.share k m j.val)
              (fun _ => P) (fun _ => s) (fun _ => m₀) (fun _ => m₁) true D κ) = 1) ∨
      (∃ s : Finset (Fin n), s.card = t ∧
        Game.IndistinguishableWithin
          (shareViewGame (fun _ k m (i : Fin n) (j : assign i) => scheme'.share k m j.val)
            (fun _ => P) (fun _ => s) (fun _ => m₀) (fun _ => m₁) false)
          (shareViewGame (fun _ k m (i : Fin n) (j : assign i) => scheme'.share k m j.val)
            (fun _ => P) (fun _ => s) (fun _ => m₀) (fun _ => m₁) true)
          (Within s) (fun _ _ => 0) ∧
        ∀ rec : ((i : s) → (j : assign i.val) → Share' j.val) → Secret,
          ¬ ((∀ k ∈ P.support,
                rec (fun (i : s) (j : assign i.val) => scheme'.share k m₀ j.val) = m₀) ∧
              (∀ k ∈ P.support,
                rec (fun (i : s) (j : assign i.val) => scheme'.share k m₁ j.val) = m₁))) := by
  by_cases hpriv : ∃ s : Finset (Fin n), s.card = t - 1 ∧ 2 ≤ (s.biUnion assign).card
  · obtain ⟨s, hs, hbi⟩ := hpriv
    have hauth : scheme'.access.authorized (s.biUnion assign) := by
      rw [haccess, AccessStructure.threshold_authorized_iff]
      exact hbi
    let recOf : ((i : s) → (j : assign i.val) → Share' j.val) → Secret := fun v =>
      scheme'.reconstruct (s.biUnion assign) fun j =>
        let h := Finset.mem_biUnion.mp j.property
        let i := Classical.choose h
        let hi := Classical.choose_spec h
        v ⟨i, hi.1⟩ ⟨j.val, hi.2⟩
    let D : ∀ _κ : ℕ, ((i : s) → (j : assign i.val) → Share' j.val) → Game := fun _ v =>
      ProbComp.eval (accessSchemeReconstructDistinguisher recOf m₁ v)
    refine Or.inl ⟨s, hs, fun κ => ?_⟩
    rw [shareViewGame_composeDesign_eq (fun _ => scheme'.share) (fun _ => assign) (fun _ => P)
      (fun _ => s) (fun _ => m₀) (fun _ => m₁) false D κ,
      shareViewGame_composeDesign_eq (fun _ => scheme'.share) (fun _ => assign) (fun _ => P)
      (fun _ => s) (fun _ => m₀) (fun _ => m₁) true D κ]
    exact advantage_accessSchemeViewGame_authorized (fun _ => scheme') (fun _ => P)
      (fun _ => s.biUnion assign) (fun _ => m₀) (fun _ => m₁) κ
      (projectViewDistinguisher (fun _ => assign) (fun _ => s) D) (fun _ => rfl) hm hauth
  · have hunauth : ∀ s : Finset (Fin n), s.card = t - 1 → (s.biUnion assign).card < 2 :=
      fun s hs => lt_of_not_ge fun hge => hpriv ⟨s, hs, hge⟩
    have hcorr : ∃ s : Finset (Fin n), s.card = t ∧ (s.biUnion assign).card < 2 := by
      by_contra hno
      have hauth : ∀ s : Finset (Fin n), s.card = t → 2 ≤ (s.biUnion assign).card :=
        fun s hs => le_of_not_gt fun hlt => hno ⟨s, hs, hlt⟩
      exact (no_thresholdDesign_two_two ht htn hn).false
        (ThresholdDesignOn.ofCardEq (by omega) (by simpa using htn) assign hauth hunauth)
    obtain ⟨s, hs, hlt⟩ := hcorr
    have hnot : ¬ scheme'.access.authorized (s.biUnion assign) := by
      rw [haccess, AccessStructure.threshold_authorized_iff]
      omega
    exact Or.inr ⟨s, hs,
      threshold_two_two_unauth_composed assign scheme' P hP hm Within s hnot⟩

end DesignViewGames

end Cslib.Crypto.Protocols.SecretSharing
