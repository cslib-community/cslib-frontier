/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.Blakley
public import CslibFrontier.Crypto.Protocols.SecretSharing.Massey
public import CslibFrontier.Crypto.Protocols.SecretSharing.BenalohLeichter
public import CslibFrontier.Crypto.Protocols.SecretSharing.Compartment

/-!
# Concrete privacy bounds and reconstruction attacks for linear and access-structure secret sharing

This module lifts the exact `PMF` coalition-view indistinguishability and authorized-coalition
reconstruction theorems of four secret-sharing constructions into `Game.IndistinguishableWithin`
privacy bounds and matching `advantage = 1` / `¬ Game.IndistinguishableWithin` refutations:

1. **Generic `AccessScheme` concrete view game (`accessSchemeViewGame`):**
   - `accessSchemeView_indistinguishableWithin`: `0`-advantage privacy for unauthorized coalitions
     under any allowed key source and arbitrary distinguisher class `Within`.
   - `advantage_accessSchemeViewGame_reconstruct`,
     `not_indistinguishableWithin_accessSchemeView`: explicit reconstruction refutations below `1`.
2. **Blakley `(t + 1, n)` hyperplane threshold sharing (`Blakley.lean`):**
   - `blakleyView_indistinguishableWithin`: `0`-error privacy for `|I| ≤ t` under finite-field
     uniform randomness.
   - `blakleyReconstructDistinguisher` and `not_blakleyView_indistinguishableWithin`: explicit
     `(t + 1)`-share linear-system reconstruction (`blakleyReconstructPointOn`) attains advantage
     `1` and refutes privacy below `1`.
3. **Massey linear-code secret sharing (`Massey.lean`):**
   - `masseyView_indistinguishableWithin` and
     `masseyView_indistinguishableWithin_of_no_dualCodeword`: `0`-error privacy for unauthorized
     coalitions (no normalized dual codeword `c ∈ ker G` has party support inside `I`).
   - `masseyReconstructDistinguisher` and `not_masseyView_indistinguishableWithin`: explicit
     linear-combination reconstruction from party-column weights `w` (`massey_codeword_reconstruct`)
     attains advantage `1` and refutes privacy below `1`.
4. **Benaloh–Leichter formula sharing (`BenalohLeichter.lean`) and Compartment sharing
   (`Compartment.lean`):**
   - Concrete `0`-error privacy on unauthorized coalitions and `advantage = 1` reconstruction
     refutations on authorized coalitions for `BenalohLeichter.uniformScheme`,
     `Compartment.conjUniformAccessScheme`, and `Compartment.disjUniformAccessScheme`.

## Scope

All results are information-theoretic and lift the exact finite-key distributions of the imported
modules without claiming computational hardness assumptions or PPT algorithms; as in
`CslibFrontier/Crypto/Protocols/SecretSharing/Blakley.lean`,
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Linear.lean`,
`CslibFrontier/Crypto/Protocols/SecretSharing/BenalohLeichter.lean`, and
`CslibFrontier/Crypto/Protocols/SecretSharing/Compartment.lean`, privacy is instantiated over
finite fields/groups (`[Fintype _]`) where `uniformOfFintype` lies in `sources`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.accessSchemeViewGame`,
  `Cslib.Crypto.Protocols.SecretSharing.accessSchemeReconstructDistinguisher`: generic coalition
  view game and reconstruction distinguisher for an `AccessScheme`.
* `Cslib.Crypto.Protocols.SecretSharing.blakleyViewGame`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyReconstructDistinguisher`: Blakley coalition game
  and explicit `(t + 1)`-share linear-system distinguisher.
* `Cslib.Crypto.Protocols.SecretSharing.masseyViewGame`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyReconstructDistinguisher`: Massey linear-code game
  and explicit weight-combination distinguisher.
* `Cslib.Crypto.Protocols.SecretSharing.benalohLeichterViewGame`,
  `Cslib.Crypto.Protocols.SecretSharing.benalohLeichterReconstructDistinguisher`: Benaloh–Leichter
  game and formula-reconstruction distinguisher.
* `Cslib.Crypto.Protocols.SecretSharing.conjCompartmentViewGame`,
  `Cslib.Crypto.Protocols.SecretSharing.conjCompartmentReconstructDistinguisher`,
  `Cslib.Crypto.Protocols.SecretSharing.disjCompartmentViewGame`,
  `Cslib.Crypto.Protocols.SecretSharing.disjCompartmentReconstructDistinguisher`: conjunctive and
  disjunctive compartment games and reconstruction distinguishers.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.accessSchemeView_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.advantage_accessSchemeViewGame_reconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.not_indistinguishableWithin_of_advantage_eq_one`,
  `Cslib.Crypto.Protocols.SecretSharing.not_indistinguishableWithin_accessSchemeView`: generic
  privacy and reconstruction-refutation lemmas.
* `Cslib.Crypto.Protocols.SecretSharing.blakleyView_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.advantage_blakleyViewGame_reconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.not_blakleyView_indistinguishableWithin`: concrete Blakley
  threshold privacy (`|I| ≤ t`) and `(t + 1)`-share refutation.
* `Cslib.Crypto.Protocols.SecretSharing.masseyView_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyView_indistinguishableWithin_of_no_dualCodeword`,
  `Cslib.Crypto.Protocols.SecretSharing.advantage_masseyViewGame_reconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.not_masseyView_indistinguishableWithin`: concrete Massey
  dual-code privacy and codeword-reconstruction refutation.
* `Cslib.Crypto.Protocols.SecretSharing.benalohLeichterView_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.advantage_benalohLeichterViewGame_reconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.not_benalohLeichterView_indistinguishableWithin`:
  concrete Benaloh–Leichter privacy and formula-reconstruction refutation.
* `Cslib.Crypto.Protocols.SecretSharing.conjCompartmentView_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.advantage_conjCompartmentViewGame_reconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.not_conjCompartmentView_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.disjCompartmentView_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.advantage_disjCompartmentViewGame_reconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.not_disjCompartmentView_indistinguishableWithin`:
  concrete conjunctive and disjunctive compartment privacy and refutations.

## References

These statements lift the coalition view distributions and reconstruction identities of
`CslibFrontier/Crypto/Protocols/SecretSharing/Blakley.lean`,
`CslibFrontier/Crypto/Protocols/SecretSharing/Massey.lean`,
`CslibFrontier/Crypto/Protocols/SecretSharing/BenalohLeichter.lean`, and
`CslibFrontier/Crypto/Protocols/SecretSharing/Compartment.lean` into `Game.IndistinguishableWithin`
from `CslibFrontier/Crypto/Game/Concrete.lean`, and are otherwise original.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability
open scoped Matrix NNReal

section AccessSchemeGeneric

variable {Resource : Type*} {Secret Key Party : ℕ → Type*} {Share : ∀ κ, Party κ → Type*}

/-- Coalition view game for an indexed family of `AccessScheme`s: sample key randomness from `P κ`,
extract the shares of coalition `I κ` for `secret κ`, and run distinguisher `D κ`. -/
@[expose] noncomputable def accessSchemeViewGame
    (S : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party κ) (Share κ))
    (P : ∀ κ, PMF (Key κ)) (I : ∀ κ, Finset (Party κ)) (secret : ∀ κ, Secret κ)
    (D : ∀ κ, ((i : ↥(I κ)) → Share κ i.val) → ProbComp Bool) (κ : ℕ) : Game :=
  ((S κ).viewDist (P κ) (I κ) (secret κ)).bind fun v => (D κ v).eval

/-- Any unauthorized coalition under an allowed key source is concretely indistinguishable with
error `0`, for every distinguisher class `Within`. -/
theorem accessSchemeView_indistinguishableWithin
    (S : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party κ) (Share κ))
    (P : ∀ κ, PMF (Key κ)) (I : ∀ κ, Finset (Party κ))
    (hP : ∀ κ, P κ ∈ (S κ).sources) (hI : ∀ κ, ¬ (S κ).access.authorized (I κ))
    (s₀ s₁ : ∀ κ, Secret κ)
    (Within : ℕ → Resource → (∀ κ, ((i : ↥(I κ)) → Share κ i.val) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (accessSchemeViewGame S P I s₀)
      (accessSchemeViewGame S P I s₁) Within (fun _ _ => 0) :=
  fun κ _ D _ => le_of_eq (by
    rw [accessSchemeViewGame, accessSchemeViewGame,
      (S κ).viewDist_eq_of_not_authorized (hP κ) (hI κ) (s₀ κ) (s₁ κ)]
    exact Game.advantage_self _)

/-- Distinguisher that applies an explicit reconstructor `rec κ` to coalition `I κ`'s view and
tests equality against `target κ`. -/
@[expose] noncomputable def accessSchemeReconstructDistinguisher
    {Secret Party : ℕ → Type*} {Share : ∀ κ, Party κ → Type*}
    [∀ κ, DecidableEq (Secret κ)] {I : ∀ κ, Finset (Party κ)}
    (rec : ∀ κ, ((i : ↥(I κ)) → Share κ i.val) → Secret κ) (target : ∀ κ, Secret κ) (κ : ℕ)
    (v : (i : ↥(I κ)) → Share κ i.val) : ProbComp Bool :=
  pure (decide (rec κ v = target κ))

/-- Any reconstructor that recovers `s₀ κ` and `s₁ κ` from `I κ`'s shares distinguishes `s₀ κ`
from `s₁ κ ≠ s₀ κ` with advantage `1`. -/
theorem advantage_accessSchemeViewGame_reconstruct [∀ κ, DecidableEq (Secret κ)]
    (S : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party κ) (Share κ))
    (P : ∀ κ, PMF (Key κ)) (I : ∀ κ, Finset (Party κ))
    (rec : ∀ κ, ((i : ↥(I κ)) → Share κ i.val) → Secret κ) (s₀ s₁ : ∀ κ, Secret κ) (κ : ℕ)
    (hrec₀ : ∀ k : Key κ, rec κ ((S κ).view (I κ) k (s₀ κ)) = s₀ κ)
    (hrec₁ : ∀ k : Key κ, rec κ ((S κ).view (I κ) k (s₁ κ)) = s₁ κ)
    (hne : s₁ κ ≠ s₀ κ) :
    Game.advantage (accessSchemeViewGame S P I s₀ (accessSchemeReconstructDistinguisher rec s₀) κ)
      (accessSchemeViewGame S P I s₁ (accessSchemeReconstructDistinguisher rec s₀) κ) = 1 := by
  have hpure : ∀ s : ∀ κ, Secret κ,
      (∀ k : Key κ, rec κ ((S κ).view (I κ) k (s κ)) = s κ) →
      accessSchemeViewGame S P I s (accessSchemeReconstructDistinguisher rec s₀) κ =
        PMF.pure (decide (s κ = s₀ κ)) := by
    intro s hrec
    simp only [accessSchemeViewGame, AccessScheme.viewDist, AccessStructure.viewDistOf,
      accessSchemeReconstructDistinguisher, PMF.bind_map, Function.comp_def]
    have hfun : (fun k : Key κ =>
        (pure (decide (rec κ (fun i => (S κ).share k (s κ) i.val) = s₀ κ)) :
          ProbComp Bool).eval) = fun _ => PMF.pure (decide (s κ = s₀ κ)) := by
      funext k
      rw [show (fun i : ↥(I κ) => (S κ).share k (s κ) i.val) = (S κ).view (I κ) k (s κ) from rfl,
        hrec k]
      rfl
    rw [hfun, PMF.bind_const]
  rw [hpure s₀ hrec₀, hpure s₁ hrec₁]
  simp [Game.advantage, Game.succProbability, hne]

/-- Any distinguisher `D` achieving advantage `1` at `κ₀` refutes `(Within, ε)`-indistinguishability
whenever `Within κ₀ r₀ D` and `ε κ₀ r₀ < 1`. -/
theorem not_indistinguishableWithin_of_advantage_eq_one {Adversary : Type*}
    {G₁ G₂ : Adversary → ℕ → Game} {Within : ℕ → Resource → Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {D : Adversary} {κ₀ : ℕ} {r₀ : Resource}
    (hD : Within κ₀ r₀ D) (hadv : Game.advantage (G₁ D κ₀) (G₂ D κ₀) = 1)
    (hε : ε κ₀ r₀ < 1) : ¬ Game.IndistinguishableWithin G₁ G₂ Within ε :=
  fun hind => not_le_of_gt hε (hadv ▸ hind κ₀ r₀ D hD)

/-- An `AccessScheme` coalition view fails `(Within, ε)`-indistinguishability at `(κ₀, r₀)`
whenever `Within κ₀ r₀` admits `accessSchemeReconstructDistinguisher rec s₀`, `ε κ₀ r₀ < 1`, and
`rec κ₀` recovers distinct secrets `s₀ κ₀ ≠ s₁ κ₀`. -/
theorem not_indistinguishableWithin_accessSchemeView [∀ κ, DecidableEq (Secret κ)]
    (S : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party κ) (Share κ))
    (P : ∀ κ, PMF (Key κ)) (I : ∀ κ, Finset (Party κ))
    (rec : ∀ κ, ((i : ↥(I κ)) → Share κ i.val) → Secret κ) (s₀ s₁ : ∀ κ, Secret κ)
    (Within : ℕ → Resource → (∀ κ, ((i : ↥(I κ)) → Share κ i.val) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource}
    (hD : Within κ₀ r₀ (accessSchemeReconstructDistinguisher rec s₀))
    (hrec₀ : ∀ k : Key κ₀, rec κ₀ ((S κ₀).view (I κ₀) k (s₀ κ₀)) = s₀ κ₀)
    (hrec₁ : ∀ k : Key κ₀, rec κ₀ ((S κ₀).view (I κ₀) k (s₁ κ₀)) = s₁ κ₀)
    (hne : s₁ κ₀ ≠ s₀ κ₀) (hε : ε κ₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin (accessSchemeViewGame S P I s₀)
        (accessSchemeViewGame S P I s₁) Within ε :=
  not_indistinguishableWithin_of_advantage_eq_one hD
    (advantage_accessSchemeViewGame_reconstruct S P I rec s₀ s₁ κ₀ hrec₀ hrec₁ hne) hε

end AccessSchemeGeneric

/-! ### 1. Blakley hyperplane threshold secret sharing -/

section BlakleyConcrete

variable {Resource : Type*} {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
  {t n : ℕ → ℕ}

/-- Coalition view game for uniform finite-field `(t κ + 1, n κ)` Blakley sharing. -/
@[expose] noncomputable def blakleyViewGame (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (I : ∀ κ, Finset (Fin (n κ))) (secret : ∀ κ, F κ)
    (D : ∀ κ, (↥(I κ) → F κ) → ProbComp Bool) (κ : ℕ) : Game :=
  accessSchemeViewGame (fun κ => blakleyUniformAccessScheme (params κ))
    (fun κ => PMF.uniformOfFintype (Fin (t κ) → F κ)) I secret D κ

/-- **Blakley threshold privacy, concretely:** any coalition with at most `t κ` shares has `0`
distinguishing advantage between arbitrary secrets, for every distinguisher class `Within`. -/
theorem blakleyView_indistinguishableWithin (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (I : ∀ κ, Finset (Fin (n κ))) (hI : ∀ κ, (I κ).card ≤ t κ) (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource → (∀ κ, (↥(I κ) → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (blakleyViewGame params I s₀) (blakleyViewGame params I s₁)
      Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin (fun κ => blakleyUniformAccessScheme (params κ))
    (fun κ => PMF.uniformOfFintype (Fin (t κ) → F κ)) I
    (fun _ => rfl) (fun κ => not_le.mpr (Nat.lt_succ_of_le (hI κ))) s₀ s₁ Within

/-- Explicit `(t κ + 1)`-share linear-system distinguisher for Blakley sharing via
`blakleyReconstructPointOn`. -/
@[expose] noncomputable def blakleyReconstructDistinguisher
    [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ)) (I : ∀ κ, Finset (Fin (n κ)))
    (hI : ∀ κ, (I κ).card = t κ + 1) (target : ∀ κ, F κ) (κ : ℕ)
    (v : ↥(I κ) → F κ) : ProbComp Bool :=
  accessSchemeReconstructDistinguisher (Share := fun κ _ => F κ)
    (fun κ v => blakleyReconstructPointOn (params κ) (I κ) (hI κ) v 0) target κ v

/-- On an exact `(t κ + 1)`-party coalition, `blakleyReconstructDistinguisher` achieves advantage
`1` between any two distinct secrets. -/
theorem advantage_blakleyViewGame_reconstruct [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (I : ∀ κ, Finset (Fin (n κ))) (hI : ∀ κ, (I κ).card = t κ + 1) (s₀ s₁ : ∀ κ, F κ) (κ : ℕ)
    (hne : s₁ κ ≠ s₀ κ) :
    Game.advantage (blakleyViewGame params I s₀ (blakleyReconstructDistinguisher params I hI s₀) κ)
      (blakleyViewGame params I s₁ (blakleyReconstructDistinguisher params I hI s₀) κ) = 1 :=
  advantage_accessSchemeViewGame_reconstruct (fun κ => blakleyUniformAccessScheme (params κ))
    (fun κ => PMF.uniformOfFintype (Fin (t κ) → F κ)) I
    (fun κ v => blakleyReconstructPointOn (params κ) (I κ) (hI κ) v 0) s₀ s₁ κ
    (fun r => congrFun (blakleyReconstructPointOn_share_eq (params κ) (I κ) (hI κ) r (s₀ κ)) 0)
    (fun r => congrFun (blakleyReconstructPointOn_share_eq (params κ) (I κ) (hI κ) r (s₁ κ)) 0)
    hne

/-- Concrete Blakley privacy fails below `1` for every resource predicate `Within` admitting the
`(t + 1)`-share linear-system reconstructor at `(κ₀, r₀)`. -/
theorem not_blakleyView_indistinguishableWithin [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (I : ∀ κ, Finset (Fin (n κ))) (hI : ∀ κ, (I κ).card = t κ + 1) (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource → (∀ κ, (↥(I κ) → F κ) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource}
    (hD : Within κ₀ r₀ (blakleyReconstructDistinguisher params I hI s₀))
    (hne : s₁ κ₀ ≠ s₀ κ₀) (hε : ε κ₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin (blakleyViewGame params I s₀) (blakleyViewGame params I s₁)
        Within ε :=
  not_indistinguishableWithin_of_advantage_eq_one hD
    (advantage_blakleyViewGame_reconstruct params I hI s₀ s₁ κ₀ hne) hε

end BlakleyConcrete

/-! ### 2. Massey linear-code secret sharing -/

section MasseyConcrete

variable {Resource : Type*} {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
  {k n : ℕ → ℕ}

/-- Coalition view game for finite-field Massey linear-code secret sharing induced by generator
matrix `G κ` (via `linearUniformAccessScheme (masseyMSP (G κ) (htarget κ))`). -/
@[expose] noncomputable def masseyViewGame (G : ∀ κ, Matrix (Fin (k κ)) (Fin (n κ + 1)) (F κ))
    (htarget : ∀ κ, masseyTargetCol (G κ) ≠ 0) (I : ∀ κ, Finset (Fin (n κ))) (secret : ∀ κ, F κ)
    (D : ∀ κ, ((i : ↥(I κ)) → LinearShare (masseyMSP (G κ) (htarget κ)) i.val) → ProbComp Bool)
    (κ : ℕ) : Game :=
  accessSchemeViewGame (fun κ => linearUniformAccessScheme (masseyMSP (G κ) (htarget κ)))
    (fun κ => PMF.uniformOfFintype (LinearKey (masseyMSP (G κ) (htarget κ)))) I secret D κ

/-- **Massey unauthorized privacy, concretely:** any coalition `I κ` outside
`masseyAccessStructure (G κ)` has `0` distinguishing advantage for every distinguisher class. -/
theorem masseyView_indistinguishableWithin (G : ∀ κ, Matrix (Fin (k κ)) (Fin (n κ + 1)) (F κ))
    (htarget : ∀ κ, masseyTargetCol (G κ) ≠ 0) (I : ∀ κ, Finset (Fin (n κ)))
    (hI : ∀ κ, ¬ (masseyAccessStructure (G κ)).authorized (I κ)) (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : ↥(I κ)) → LinearShare (masseyMSP (G κ) (htarget κ)) i.val) → ProbComp Bool) →
      Prop) :
    Game.IndistinguishableWithin (masseyViewGame G htarget I s₀) (masseyViewGame G htarget I s₁)
      Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin
    (fun κ => linearUniformAccessScheme (masseyMSP (G κ) (htarget κ)))
    (fun κ => PMF.uniformOfFintype (LinearKey (masseyMSP (G κ) (htarget κ)))) I
    (fun _ => rfl)
    (fun κ hacc => hI κ ((masseyMSP_accepts_iff (G κ) (htarget κ) (I κ)).mp hacc))
    s₀ s₁ Within

/-- **Massey dual-code privacy, concretely:** if no normalized dual codeword `c ∈ ker (G κ)`
(`c 0 = 1`) has party support inside `I κ`, then `I κ` has `0` distinguishing advantage. -/
theorem masseyView_indistinguishableWithin_of_no_dualCodeword [∀ κ, DecidableEq (F κ)]
    (G : ∀ κ, Matrix (Fin (k κ)) (Fin (n κ + 1)) (F κ))
    (htarget : ∀ κ, masseyTargetCol (G κ) ≠ 0) (I : ∀ κ, Finset (Fin (n κ)))
    (hdual : ∀ κ (c : Fin (n κ + 1) → F κ),
      IsMasseyDualCodeword (G κ) c → ¬ masseyDualSupport c ⊆ I κ)
    (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : ↥(I κ)) → LinearShare (masseyMSP (G κ) (htarget κ)) i.val) → ProbComp Bool) →
      Prop) :
    Game.IndistinguishableWithin (masseyViewGame G htarget I s₀) (masseyViewGame G htarget I s₁)
      Within (fun _ _ => 0) :=
  masseyView_indistinguishableWithin G htarget I
    (fun κ hauth => by
      obtain ⟨c, hc, hsub⟩ := (massey_authorized_iff_exists_dualCodeword (G κ) (I κ)).mp hauth
      exact hdual κ c hc hsub)
    s₀ s₁ Within

/-- Explicit Massey codeword-weight reconstructor distinguisher: takes party weights `w κ` and
checks whether `∑ i, w κ i * share_i = target κ`. -/
@[expose] noncomputable def masseyReconstructDistinguisher [∀ κ, DecidableEq (F κ)]
    (G : ∀ κ, Matrix (Fin (k κ)) (Fin (n κ + 1)) (F κ))
    (htarget : ∀ κ, masseyTargetCol (G κ) ≠ 0) (I : ∀ κ, Finset (Fin (n κ)))
    (w : ∀ κ, ↥(I κ) → F κ) (target : ∀ κ, F κ) (κ : ℕ)
    (v : (i : ↥(I κ)) → LinearShare (masseyMSP (G κ) (htarget κ)) i.val) : ProbComp Bool :=
  accessSchemeReconstructDistinguisher (Share := fun κ => LinearShare (masseyMSP (G κ) (htarget κ)))
    (fun κ v => ∑ i : ↥(I κ), w κ i * v i ⟨0, Nat.zero_lt_one⟩) target κ v

private theorem massey_weight_sum_eq {k n : ℕ} {F : Type*} [Field F]
    (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) {A : Finset (Fin n)} (w : ↥A → F)
    (hw : ∑ i : ↥A, w i • masseyPartyCol G i.val = masseyTargetCol G)
    (ρ : LinearKey (masseyMSP G htarget)) (secret : F) :
    ∑ i : ↥A, w i * linearShare (masseyMSP G htarget) ρ secret i.val ⟨0, Nat.zero_lt_one⟩ =
      secret := by
  obtain ⟨u, hu0, hui⟩ := masseyCodeword_of_linearShare G htarget ρ secret
  have hsum :
      ∑ i : ↥A, w i * linearShare (masseyMSP G htarget) ρ secret i.val ⟨0, Nat.zero_lt_one⟩ =
      ∑ i : ↥A, w i * (u ᵥ* G) i.val.succ :=
    Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (hui i.val).symm
  exact hsum.trans ((massey_codeword_reconstruct G w hw u).trans hu0)

/-- Any party-column weight vector `w κ` summing to `masseyTargetCol (G κ)` gives advantage `1`
between distinct secrets. -/
theorem advantage_masseyViewGame_reconstruct [∀ κ, DecidableEq (F κ)]
    (G : ∀ κ, Matrix (Fin (k κ)) (Fin (n κ + 1)) (F κ))
    (htarget : ∀ κ, masseyTargetCol (G κ) ≠ 0) (I : ∀ κ, Finset (Fin (n κ)))
    (w : ∀ κ, ↥(I κ) → F κ)
    (hw : ∀ κ, ∑ i : ↥(I κ), w κ i • masseyPartyCol (G κ) i.val = masseyTargetCol (G κ))
    (s₀ s₁ : ∀ κ, F κ) (κ : ℕ) (hne : s₁ κ ≠ s₀ κ) :
    Game.advantage
      (masseyViewGame G htarget I s₀ (masseyReconstructDistinguisher G htarget I w s₀) κ)
      (masseyViewGame G htarget I s₁ (masseyReconstructDistinguisher G htarget I w s₀) κ) =
      1 :=
  advantage_accessSchemeViewGame_reconstruct
    (fun κ => linearUniformAccessScheme (masseyMSP (G κ) (htarget κ)))
    (fun κ => PMF.uniformOfFintype (LinearKey (masseyMSP (G κ) (htarget κ)))) I
    (fun κ v => ∑ i : ↥(I κ), w κ i * v i ⟨0, Nat.zero_lt_one⟩) s₀ s₁ κ
    (fun ρ => massey_weight_sum_eq (G κ) (htarget κ) (w κ) (hw κ) ρ (s₀ κ))
    (fun ρ => massey_weight_sum_eq (G κ) (htarget κ) (w κ) (hw κ) ρ (s₁ κ))
    hne

/-- Concrete Massey privacy fails below `1` for every resource predicate `Within` admitting the
explicit linear-combination reconstructor at `(κ₀, r₀)`. -/
theorem not_masseyView_indistinguishableWithin [∀ κ, DecidableEq (F κ)]
    (G : ∀ κ, Matrix (Fin (k κ)) (Fin (n κ + 1)) (F κ))
    (htarget : ∀ κ, masseyTargetCol (G κ) ≠ 0) (I : ∀ κ, Finset (Fin (n κ)))
    (w : ∀ κ, ↥(I κ) → F κ)
    (hw : ∀ κ, ∑ i : ↥(I κ), w κ i • masseyPartyCol (G κ) i.val = masseyTargetCol (G κ))
    (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : ↥(I κ)) → LinearShare (masseyMSP (G κ) (htarget κ)) i.val) → ProbComp Bool) →
      Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource}
    (hD : Within κ₀ r₀ (masseyReconstructDistinguisher G htarget I w s₀))
    (hne : s₁ κ₀ ≠ s₀ κ₀) (hε : ε κ₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin (masseyViewGame G htarget I s₀)
        (masseyViewGame G htarget I s₁) Within ε :=
  not_indistinguishableWithin_of_advantage_eq_one hD
    (advantage_masseyViewGame_reconstruct G htarget I w hw s₀ s₁ κ₀ hne) hε

end MasseyConcrete

/-! ### 3. Benaloh–Leichter monotone Boolean formula secret sharing -/

section BenalohLeichterConcrete

variable {Resource : Type*} {G : ℕ → Type} [∀ κ, AddCommGroup (G κ)] [∀ κ, Fintype (G κ)]
  {n : ℕ → ℕ}

/-- Coalition view game for uniform finite-group Benaloh–Leichter sharing of formula `F κ`. -/
@[expose] noncomputable def benalohLeichterViewGame
    (F : ∀ κ, PosFormula (n κ)) (I : ∀ κ, Finset (Fin (n κ))) (secret : ∀ κ, G κ)
    (D : ∀ κ, ((p : ↥(I κ)) → BenalohLeichter.Share (G κ) p.val (F κ)) → ProbComp Bool)
    (κ : ℕ) : Game :=
  accessSchemeViewGame (fun κ => BenalohLeichter.uniformScheme (F κ) (G κ))
    (fun κ => PMF.uniformOfFintype (BenalohLeichter.Randomness (G κ) (F κ))) I secret D κ

/-- **Benaloh–Leichter unauthorized privacy, concretely:** any coalition `I κ` falsifying formula
`F κ` has `0` distinguishing advantage across arbitrary secrets, for every `Within`. -/
theorem benalohLeichterView_indistinguishableWithin
    (F : ∀ κ, PosFormula (n κ)) (I : ∀ κ, Finset (Fin (n κ)))
    (hI : ∀ κ, (F κ).eval (fun i => decide (i ∈ I κ)) = false) (s₀ s₁ : ∀ κ, G κ)
    (Within : ℕ → Resource →
      (∀ κ, ((p : ↥(I κ)) → BenalohLeichter.Share (G κ) p.val (F κ)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (benalohLeichterViewGame F I s₀)
      (benalohLeichterViewGame F I s₁) Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin (fun κ => BenalohLeichter.uniformScheme (F κ) (G κ))
    (fun κ => PMF.uniformOfFintype (BenalohLeichter.Randomness (G κ) (F κ))) I
    (fun _ => rfl)
    (fun κ hauth => Bool.false_ne_true
      ((hI κ).symm.trans ((PosFormula.authorized_accessStructure_iff (F κ) (I κ)).mp hauth)))
    s₀ s₁ Within

/-- Explicit Benaloh–Leichter recursive formula-reconstruction distinguisher. -/
@[expose] noncomputable def benalohLeichterReconstructDistinguisher [∀ κ, DecidableEq (G κ)]
    (F : ∀ κ, PosFormula (n κ)) (I : ∀ κ, Finset (Fin (n κ))) (target : ∀ κ, G κ) (κ : ℕ)
    (v : (p : ↥(I κ)) → BenalohLeichter.Share (G κ) p.val (F κ)) : ProbComp Bool :=
  accessSchemeReconstructDistinguisher
    (Share := fun κ p => BenalohLeichter.Share (G κ) p (F κ))
    (fun κ => BenalohLeichter.reconstruct (F κ) (I κ)) target κ v

/-- On an authorized coalition satisfying `F κ`, `benalohLeichterReconstructDistinguisher` achieves
advantage `1` between distinct secrets. -/
theorem advantage_benalohLeichterViewGame_reconstruct [∀ κ, DecidableEq (G κ)]
    (F : ∀ κ, PosFormula (n κ)) (I : ∀ κ, Finset (Fin (n κ)))
    (hI : ∀ κ, (F κ).eval (fun i => decide (i ∈ I κ)) = true) (s₀ s₁ : ∀ κ, G κ) (κ : ℕ)
    (hne : s₁ κ ≠ s₀ κ) :
    Game.advantage
      (benalohLeichterViewGame F I s₀ (benalohLeichterReconstructDistinguisher F I s₀) κ)
      (benalohLeichterViewGame F I s₁ (benalohLeichterReconstructDistinguisher F I s₀) κ) = 1 :=
  advantage_accessSchemeViewGame_reconstruct
    (fun κ => BenalohLeichter.uniformScheme (F κ) (G κ))
    (fun κ => PMF.uniformOfFintype (BenalohLeichter.Randomness (G κ) (F κ))) I
    (fun κ => BenalohLeichter.reconstruct (F κ) (I κ)) s₀ s₁ κ
    (fun r => BenalohLeichter.reconstruct_share
      ((PosFormula.authorized_accessStructure_iff (F κ) (I κ)).mpr (hI κ)) r (s₀ κ))
    (fun r => BenalohLeichter.reconstruct_share
      ((PosFormula.authorized_accessStructure_iff (F κ) (I κ)).mpr (hI κ)) r (s₁ κ))
    hne

/-- Concrete Benaloh–Leichter privacy fails below `1` for every `Within` admitting the recursive
formula reconstructor at `(κ₀, r₀)`. -/
theorem not_benalohLeichterView_indistinguishableWithin [∀ κ, DecidableEq (G κ)]
    (F : ∀ κ, PosFormula (n κ)) (I : ∀ κ, Finset (Fin (n κ)))
    (hI : ∀ κ, (F κ).eval (fun i => decide (i ∈ I κ)) = true) (s₀ s₁ : ∀ κ, G κ)
    (Within : ℕ → Resource →
      (∀ κ, ((p : ↥(I κ)) → BenalohLeichter.Share (G κ) p.val (F κ)) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource}
    (hD : Within κ₀ r₀ (benalohLeichterReconstructDistinguisher F I s₀))
    (hne : s₁ κ₀ ≠ s₀ κ₀) (hε : ε κ₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin (benalohLeichterViewGame F I s₀)
        (benalohLeichterViewGame F I s₁) Within ε :=
  not_indistinguishableWithin_of_advantage_eq_one hD
    (advantage_benalohLeichterViewGame_reconstruct F I hI s₀ s₁ κ₀ hne) hε

end BenalohLeichterConcrete

/-! ### 4. Conjunctive and Disjunctive Shamir compartment secret sharing -/

section CompartmentConcrete

variable {Resource : Type*} {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
  {m : ℕ → ℕ} {n : ∀ κ, Fin (m κ) → ℕ}

/-- Coalition view game for uniform finite-field conjunctive compartment secret sharing. -/
@[expose] noncomputable def conjCompartmentViewGame [∀ κ, NeZero (m κ)]
    (comp : ∀ κ (j : Fin (m κ)), Shamir.Params (F κ) (Fin (n κ j)))
    (I : ∀ κ, Finset (Compartment.Member (n κ))) (secret : ∀ κ, F κ)
    (D : ∀ κ, (↥(I κ) → F κ) → ProbComp Bool) (κ : ℕ) : Game :=
  accessSchemeViewGame (fun κ => Compartment.conjUniformAccessScheme (comp κ))
    (fun κ => PMF.uniformOfFintype (Compartment.ConjKey (F κ) (n κ) (comp κ))) I secret D κ

/-- **Conjunctive compartment privacy, concretely:** missing the threshold in some
compartment `j₀` yields `0` distinguishing advantage across arbitrary secrets, for every
`Within`. -/
theorem conjCompartmentView_indistinguishableWithin [∀ κ, NeZero (m κ)]
    (comp : ∀ κ (j : Fin (m κ)), Shamir.Params (F κ) (Fin (n κ j)))
    (I : ∀ κ, Finset (Compartment.Member (n κ)))
    (hI : ∀ κ, ∃ j₀ : Fin (m κ),
      (Compartment.compSlice (I κ) j₀).card ≤ (comp κ j₀).threshold)
    (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource → (∀ κ, (↥(I κ) → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (conjCompartmentViewGame comp I s₀)
      (conjCompartmentViewGame comp I s₁) Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin (fun κ => Compartment.conjUniformAccessScheme (comp κ))
    (fun κ => PMF.uniformOfFintype (Compartment.ConjKey (F κ) (n κ) (comp κ))) I
    (fun _ => rfl)
    (fun κ hauth => by
      obtain ⟨j₀, hj₀⟩ := hI κ
      exact Nat.not_le.mpr (Nat.lt_succ_of_le hj₀)
        ((Compartment.conjAccess_authorized_iff (n κ) (comp κ) (I κ)).mp hauth j₀))
    s₀ s₁ Within

/-- Conjunctive compartment reconstruction distinguisher via `Compartment.conjReconstruct`. -/
@[expose] noncomputable def conjCompartmentReconstructDistinguisher [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ (j : Fin (m κ)), Shamir.Params (F κ) (Fin (n κ j)))
    (I : ∀ κ, Finset (Compartment.Member (n κ))) (target : ∀ κ, F κ) (κ : ℕ)
    (v : ↥(I κ) → F κ) : ProbComp Bool :=
  accessSchemeReconstructDistinguisher (Share := fun κ _ => F κ)
    (fun κ => Compartment.conjReconstruct (comp κ) (I κ)) target κ v

/-- When every compartment meets its threshold, `conjCompartmentReconstructDistinguisher` achieves
advantage `1` between distinct secrets. -/
theorem advantage_conjCompartmentViewGame_reconstruct
    [∀ κ, DecidableEq (F κ)] [∀ κ, NeZero (m κ)]
    (comp : ∀ κ (j : Fin (m κ)), Shamir.Params (F κ) (Fin (n κ j)))
    (I : ∀ κ, Finset (Compartment.Member (n κ)))
    (hI : ∀ κ (j : Fin (m κ)),
      (comp κ j).threshold + 1 ≤ (Compartment.compSlice (I κ) j).card)
    (s₀ s₁ : ∀ κ, F κ) (κ : ℕ) (hne : s₁ κ ≠ s₀ κ) :
    Game.advantage
      (conjCompartmentViewGame comp I s₀ (conjCompartmentReconstructDistinguisher comp I s₀) κ)
      (conjCompartmentViewGame comp I s₁ (conjCompartmentReconstructDistinguisher comp I s₀) κ) =
      1 :=
  advantage_accessSchemeViewGame_reconstruct
    (fun κ => Compartment.conjUniformAccessScheme (comp κ))
    (fun κ => PMF.uniformOfFintype (Compartment.ConjKey (F κ) (n κ) (comp κ))) I
    (fun κ => Compartment.conjReconstruct (comp κ) (I κ)) s₀ s₁ κ
    (fun k => Compartment.conjReconstruct_conjShare (comp κ) k (s₀ κ) (hI κ))
    (fun k => Compartment.conjReconstruct_conjShare (comp κ) k (s₁ κ) (hI κ))
    hne

/-- Concrete conjunctive compartment privacy fails below `1` for every `Within` admitting
`conjCompartmentReconstructDistinguisher` at `(κ₀, r₀)`. -/
theorem not_conjCompartmentView_indistinguishableWithin
    [∀ κ, DecidableEq (F κ)] [∀ κ, NeZero (m κ)]
    (comp : ∀ κ (j : Fin (m κ)), Shamir.Params (F κ) (Fin (n κ j)))
    (I : ∀ κ, Finset (Compartment.Member (n κ)))
    (hI : ∀ κ (j : Fin (m κ)),
      (comp κ j).threshold + 1 ≤ (Compartment.compSlice (I κ) j).card)
    (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource → (∀ κ, (↥(I κ) → F κ) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource}
    (hD : Within κ₀ r₀ (conjCompartmentReconstructDistinguisher comp I s₀))
    (hne : s₁ κ₀ ≠ s₀ κ₀) (hε : ε κ₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin (conjCompartmentViewGame comp I s₀)
        (conjCompartmentViewGame comp I s₁) Within ε :=
  not_indistinguishableWithin_of_advantage_eq_one hD
    (advantage_conjCompartmentViewGame_reconstruct comp I hI s₀ s₁ κ₀ hne) hε

/-- Coalition view game for uniform finite-field disjunctive compartment secret sharing. -/
@[expose] noncomputable def disjCompartmentViewGame
    (comp : ∀ κ (j : Fin (m κ)), Shamir.Params (F κ) (Fin (n κ j)))
    (I : ∀ κ, Finset (Compartment.Member (n κ))) (secret : ∀ κ, F κ)
    (D : ∀ κ, (↥(I κ) → F κ) → ProbComp Bool) (κ : ℕ) : Game :=
  accessSchemeViewGame (fun κ => Compartment.disjUniformAccessScheme (comp κ))
    (fun κ => PMF.uniformOfFintype (Compartment.DisjKey (F κ) (n κ) (comp κ))) I secret D κ

/-- **Disjunctive compartment privacy, concretely:** staying at or below threshold in every
compartment simultaneously yields `0` distinguishing advantage across arbitrary secrets, for every
`Within`. -/
theorem disjCompartmentView_indistinguishableWithin
    (comp : ∀ κ (j : Fin (m κ)), Shamir.Params (F κ) (Fin (n κ j)))
    (I : ∀ κ, Finset (Compartment.Member (n κ)))
    (hI : ∀ κ (j : Fin (m κ)),
      (Compartment.compSlice (I κ) j).card ≤ (comp κ j).threshold)
    (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource → (∀ κ, (↥(I κ) → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (disjCompartmentViewGame comp I s₀)
      (disjCompartmentViewGame comp I s₁) Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin (fun κ => Compartment.disjUniformAccessScheme (comp κ))
    (fun κ => PMF.uniformOfFintype (Compartment.DisjKey (F κ) (n κ) (comp κ))) I
    (fun _ => rfl)
    (fun κ hauth => by
      obtain ⟨j, hj⟩ := (Compartment.disjAccess_authorized_iff (n κ) (comp κ) (I κ)).mp hauth
      exact Nat.not_le.mpr (Nat.lt_succ_of_le (hI κ j)) hj)
    s₀ s₁ Within

/-- Disjunctive compartment reconstruction distinguisher via `Compartment.disjReconstruct`. -/
@[expose] noncomputable def disjCompartmentReconstructDistinguisher [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ (j : Fin (m κ)), Shamir.Params (F κ) (Fin (n κ j)))
    (I : ∀ κ, Finset (Compartment.Member (n κ))) (target : ∀ κ, F κ) (κ : ℕ)
    (v : ↥(I κ) → F κ) : ProbComp Bool :=
  accessSchemeReconstructDistinguisher (Share := fun κ _ => F κ)
    (fun κ => Compartment.disjReconstruct (comp κ) (I κ)) target κ v

/-- When some compartment meets its threshold, `disjCompartmentReconstructDistinguisher` achieves
advantage `1` between distinct secrets. -/
theorem advantage_disjCompartmentViewGame_reconstruct [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ (j : Fin (m κ)), Shamir.Params (F κ) (Fin (n κ j)))
    (I : ∀ κ, Finset (Compartment.Member (n κ)))
    (hI : ∀ κ, ∃ j : Fin (m κ),
      (comp κ j).threshold + 1 ≤ (Compartment.compSlice (I κ) j).card)
    (s₀ s₁ : ∀ κ, F κ) (κ : ℕ) (hne : s₁ κ ≠ s₀ κ) :
    Game.advantage
      (disjCompartmentViewGame comp I s₀ (disjCompartmentReconstructDistinguisher comp I s₀) κ)
      (disjCompartmentViewGame comp I s₁ (disjCompartmentReconstructDistinguisher comp I s₀) κ) =
      1 :=
  advantage_accessSchemeViewGame_reconstruct
    (fun κ => Compartment.disjUniformAccessScheme (comp κ))
    (fun κ => PMF.uniformOfFintype (Compartment.DisjKey (F κ) (n κ) (comp κ))) I
    (fun κ => Compartment.disjReconstruct (comp κ) (I κ)) s₀ s₁ κ
    (fun k => Compartment.disjReconstruct_disjShare (comp κ) k (s₀ κ) (hI κ))
    (fun k => Compartment.disjReconstruct_disjShare (comp κ) k (s₁ κ) (hI κ))
    hne

/-- Concrete disjunctive compartment privacy fails below `1` for every `Within` admitting
`disjCompartmentReconstructDistinguisher` at `(κ₀, r₀)`. -/
theorem not_disjCompartmentView_indistinguishableWithin [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ (j : Fin (m κ)), Shamir.Params (F κ) (Fin (n κ j)))
    (I : ∀ κ, Finset (Compartment.Member (n κ)))
    (hI : ∀ κ, ∃ j : Fin (m κ),
      (comp κ j).threshold + 1 ≤ (Compartment.compSlice (I κ) j).card)
    (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource → (∀ κ, (↥(I κ) → F κ) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource}
    (hD : Within κ₀ r₀ (disjCompartmentReconstructDistinguisher comp I s₀))
    (hne : s₁ κ₀ ≠ s₀ κ₀) (hε : ε κ₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin (disjCompartmentViewGame comp I s₀)
        (disjCompartmentViewGame comp I s₁) Within ε :=
  not_indistinguishableWithin_of_advantage_eq_one hD
    (advantage_disjCompartmentViewGame_reconstruct comp I hI s₀ s₁ κ₀ hne) hε

end CompartmentConcrete

end Cslib.Crypto.Protocols.SecretSharing
