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
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Recognition
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-!
# Concrete Resource-Indexed Transfers and Separations for Distribution Designs

This module lifts the information-theoretic distribution-design machinery of
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Designs.lean` into finite-resource
concrete security (`Game.IndistinguishableWithin` and `Game.SuccWithin`), reusing
`AccessScheme.composeDesign`, `StatisticallyPrivate`, `ThresholdDesignOn.ofCardEq`,
`no_thresholdDesign_two_two`, `accessSchemeReconstructDistinguisher`,
`advantage_accessSchemeViewGame_authorized`, and
`AccessScheme.bind_viewDist_map_decide_eq_true_of_not_authorized`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.shareViewGame`: concrete Boolean view-distinguishing game
  for an unbundled sharing family `share`.
* `Cslib.Crypto.Protocols.SecretSharing.projectViewDistinguisher`: pullback of a view
  distinguisher along `DistributionDesign.projectView`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.viewDistOf_composeDesign_eq_map`: pushforward law for
  `AccessStructure.viewDistOf` under `DistributionDesign.projectView`.
* `Cslib.Crypto.Protocols.SecretSharing.shareViewGame_composeDesign_eq`: view-game commutation
  along `DistributionDesign.projectView` and `projectViewDistinguisher`.
* `Cslib.Crypto.Protocols.SecretSharing.statisticallyPrivate_indistinguishableWithin`: concrete
  `δ`-advantage privacy from `StatisticallyPrivate`.
* `Cslib.Crypto.Protocols.SecretSharing.composeDesign_guess_succWithin`: `|Secret κ|⁻¹`
  uniform-secret guessing bounds on unauthorized `composeDesign` coalitions.
* `Cslib.Crypto.Protocols.SecretSharing.threshold_two_two_candidate_separation`: operational
  `(t, n) → (2, 2)` candidate-assignment dichotomy lifting `no_thresholdDesign_two_two`.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

section ConcreteIndistinguishability

/-- Coalition view distributions under raw design postprocessing equal
`DistributionDesign.projectView` pushed forward from `s.biUnion assign`. -/
theorem viewDistOf_composeDesign_eq_map
    {Secret Key Party Party' : Type*} {Share' : Party' → Type*} [DecidableEq Party']
    (P : PMF Key) (share' : Key → Secret → (j : Party') → Share' j)
    (assign : Party → Finset Party') (s : Finset Party) (secret : Secret) :
    AccessStructure.viewDistOf P
        (fun k m (i : Party) (j : assign i) => share' k m j.val) s secret =
      (AccessStructure.viewDistOf P share' (s.biUnion assign) secret).map
        (DistributionDesign.projectView assign s) := by
  simp only [AccessStructure.viewDistOf, PMF.map_comp]
  rfl

/-- Concrete Boolean view-distinguishing experiment for an unbundled sharing family `share`, key
distributions `P`, observed coalitions `I`, secrets `(m₀, m₁)`, and challenge bit `b`.
Definitional with `accessSchemeViewGame S` when `share κ = (S κ).share`. -/
@[expose] noncomputable def shareViewGame
    {Secret Key Party : ℕ → Type*} {Share : ∀ κ, Party κ → Type*}
    (share : ∀ κ, Key κ → Secret κ → (i : Party κ) → Share κ i)
    (P : ∀ κ, PMF (Key κ))
    (I : ∀ κ, Finset (Party κ))
    (m₀ m₁ : ∀ κ, Secret κ) (b : Bool)
    (D : ∀ κ, ((i : I κ) → Share κ i.val) → Game) (κ : ℕ) : Game :=
  (AccessStructure.viewDistOf (P κ) (share κ) (I κ) (if b then m₁ κ else m₀ κ)).bind (D κ)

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

/-- **`StatisticallyPrivate` implies concrete `Game.IndistinguishableWithin` with bound `δ κ`**
across every resource type `Resource` and predicate `Within`. -/
theorem statisticallyPrivate_indistinguishableWithin
    {Secret Key Party : ℕ → Type} {Share : ∀ κ, Party κ → Type} {Resource : Type*}
    [∀ κ, DecidableEq (Party κ)] [∀ κ i, Fintype (Share κ i)]
    {A : ∀ κ, AccessStructure (Party κ)} {sources : ∀ κ, SourceClass (Key κ)}
    {share : ∀ κ, Key κ → Secret κ → (i : Party κ) → Share κ i} {δ : ℕ → ℝ≥0}
    (h : ∀ κ, StatisticallyPrivate (A κ) (sources κ) (share κ) (δ κ))
    (P : ∀ κ, PMF (Key κ)) (hP : ∀ κ, P κ ∈ sources κ)
    (I : ∀ κ, Finset (Party κ)) (hI : ∀ κ, ¬ (A κ).authorized (I κ))
    (m₀ m₁ : ∀ κ, Secret κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → Share κ i.val) → Game) → Prop) :
    Game.IndistinguishableWithin
      (shareViewGame share P I m₀ m₁ false)
      (shareViewGame share P I m₀ m₁ true)
      Within (fun κ _ => δ κ) := fun κ _ D _ => by
  have hle := Game.advantage_bind_le_of_closeTo
    (Probability.closeTo_of_dist_le (h κ (P κ) (hP κ) (I κ) (hI κ) (m₀ κ) (m₁ κ))) (D κ)
  simpa only [shareViewGame, Bool.false_eq_true, ↓reduceIte] using hle

end ConcreteIndistinguishability

section GuessingAndSeparations

/-- On unauthorized coalitions under `AccessScheme.composeDesign`, every guessing strategy `guess`
recovers a uniform secret with success probability at most `|Secret κ|⁻¹` (`Game.SuccWithin`). -/
theorem composeDesign_guess_succWithin
    {Secret Key Party Party' : ℕ → Type*} {Share' : ∀ κ, Party' κ → Type*}
    {Resource : Type*} [∀ κ, DecidableEq (Party' κ)]
    [∀ κ, Fintype (Secret κ)] [∀ κ, Nonempty (Secret κ)] [∀ κ, DecidableEq (Secret κ)]
    (scheme' : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party' κ) (Share' κ))
    {A : ∀ κ, AccessStructure (Party κ)}
    (d : ∀ κ, DistributionDesign (A κ) (scheme' κ).access)
    (P : ∀ κ, PMF (Key κ)) (hP : ∀ κ, P κ ∈ (scheme' κ).sources)
    (I : ∀ κ, Finset (Party κ)) (hI : ∀ κ, ¬ (A κ).authorized (I κ))
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → (j : (d κ).assign i.val) → Share' κ j.val) → Secret κ) → Prop) :
    Game.SuccWithin
      (fun guess κ => (PMF.uniformOfFintype (Secret κ)).bind fun secret =>
        (((scheme' κ).composeDesign (d κ)).viewDist (P κ) (I κ) secret).map fun v =>
          decide (guess κ v = secret))
      Within (fun κ _ => (Fintype.card (Secret κ) : ℝ≥0)⁻¹) := by
  intro κ _ guess _
  have hprob := ((scheme' κ).composeDesign (d κ)).bind_viewDist_map_decide_eq_true_of_not_authorized
    (P := P κ) (by simpa [AccessScheme.composeDesign_sources] using hP κ)
    (by simpa [AccessScheme.composeDesign_access] using hI κ) (guess κ)
  change Game.succProbability _ ≤ _
  rw [Game.succProbability, hprob]
  exact le_of_eq (by rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast])

/-- **Operational impossibility separation for `(t, n) → (2, 2)` reductions**
(`no_thresholdDesign_two_two`): for any `2 ≤ t ≤ n` with `3 ≤ n`, any candidate share assignment
`assign : Fin n → Finset (Fin 2)` into a `(2, 2)` scheme `scheme'` with `m₀ ≠ m₁` and allowed
source `P ∈ scheme'.sources`:
- **either** an unauthorized coalition `s` (`s.card = t - 1`) learns enough shares to authorize
  `s.biUnion assign`, so `accessSchemeReconstructDistinguisher` on
  `scheme'.reconstruct (s.biUnion assign)` attains concrete `Game.advantage = 1` (callers refuting
  a `Game.IndistinguishableWithin` bound `< 1` apply `Game.IndistinguishableWithin.not_of_lt`
  directly),
- **or** an authorized coalition `s` (`s.card = t`) maps to an unauthorized `(2, 2)` set, giving
  `0`-advantage view indistinguishability for every distinguisher class `Within` and precluding any
  correct reconstruction of `{m₀, m₁}` across `P.support`. -/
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
        let D : ∀ _κ : ℕ, ((j : s.biUnion assign) → Share' j.val) → Game := fun _ v =>
          ProbComp.eval (accessSchemeReconstructDistinguisher
            (scheme'.reconstruct (s.biUnion assign)) m₁ v)
        Game.advantage
            (shareViewGame (fun _ => scheme'.share) (fun _ => P) (fun _ => s.biUnion assign)
              (fun _ => m₀) (fun _ => m₁) false D 0)
            (shareViewGame (fun _ => scheme'.share) (fun _ => P) (fun _ => s.biUnion assign)
              (fun _ => m₀) (fun _ => m₁) true D 0) = 1) ∨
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
    let D : ∀ _κ : ℕ, ((j : s.biUnion assign) → Share' j.val) → Game := fun _ v =>
      ProbComp.eval (accessSchemeReconstructDistinguisher
        (scheme'.reconstruct (s.biUnion assign)) m₁ v)
    have hadv :
        Game.advantage
          (shareViewGame (fun _ => scheme'.share) (fun _ => P) (fun _ => s.biUnion assign)
            (fun _ => m₀) (fun _ => m₁) false D 0)
          (shareViewGame (fun _ => scheme'.share) (fun _ => P) (fun _ => s.biUnion assign)
            (fun _ => m₀) (fun _ => m₁) true D 0) = 1 :=
      advantage_accessSchemeViewGame_authorized (fun _ => scheme') (fun _ => P)
        (fun _ => s.biUnion assign) (fun _ => m₀) (fun _ => m₁) 0 D (fun _ => rfl) hm hauth
    exact Or.inl ⟨s, hs, hadv⟩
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
    have heq : ∀ a b : Secret,
        AccessStructure.viewDistOf P scheme'.share (s.biUnion assign) a =
          AccessStructure.viewDistOf P scheme'.share (s.biUnion assign) b :=
      fun a b => scheme'.view_indist P hP (s.biUnion assign) hnot a b
    refine Or.inr ⟨s, hs, fun κ _ D _ => ?_, fun rec ⟨h0, h1⟩ => ?_⟩
    · rw [shareViewGame_composeDesign_eq (fun _ => scheme'.share) (fun _ => assign) (fun _ => P)
        (fun _ => s) (fun _ => m₀) (fun _ => m₁) false D κ,
        shareViewGame_composeDesign_eq (fun _ => scheme'.share) (fun _ => assign) (fun _ => P)
        (fun _ => s) (fun _ => m₀) (fun _ => m₁) true D κ]
      have hEq : shareViewGame (fun _ => scheme'.share) (fun _ => P) (fun _ => s.biUnion assign)
            (fun _ => m₀) (fun _ => m₁) false
            (projectViewDistinguisher (fun _ => assign) (fun _ => s) D) κ =
          shareViewGame (fun _ => scheme'.share) (fun _ => P) (fun _ => s.biUnion assign)
            (fun _ => m₀) (fun _ => m₁) true
            (projectViewDistinguisher (fun _ => assign) (fun _ => s) D) κ := by
        simp only [shareViewGame, Bool.false_eq_true, ↓reduceIte, heq m₀ m₁]
      rw [hEq, Game.advantage_self]
    · have hview : AccessStructure.viewDistOf P
          (fun k m (i : Fin n) (j : assign i) => scheme'.share k m j.val) s m₀ =
          AccessStructure.viewDistOf P
            (fun k m (i : Fin n) (j : assign i) => scheme'.share k m j.val) s m₁ := by
        rw [viewDistOf_composeDesign_eq_map, viewDistOf_composeDesign_eq_map, heq m₀ m₁]
      exact PMF.ne_of_map_eq_pure
        (by rw [AccessStructure.viewDistOf, PMF.map_comp]; exact PMF.map_eq_pure_iff.mpr h0)
        (by rw [AccessStructure.viewDistOf, PMF.map_comp]; exact PMF.map_eq_pure_iff.mpr h1)
        hm hview

end GuessingAndSeparations

end Cslib.Crypto.Protocols.SecretSharing
