/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear

/-!
# Concrete threshold privacy of Shamir sharing, and its failure one share above the threshold

`uniformOfFintype_map_restrict_share` shows that the shares of a coalition of at most
`params.threshold` parties are uniform, whatever the secret. This module states that fact in the
vocabulary of `Game.IndistinguishableWithin`: every distinguisher of the coalition's shares, of any
resource class, has advantage `0` between two secrets.

The bound on the coalition is sharp. A coalition with `params.threshold + 1` parties reconstructs
the secret, so the test "do the shares reconstruct to `s₀`?" distinguishes `s₀` from any other
secret with advantage `1`.

Both statements are information-theoretic: they use no computational assumption.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.coalitionViewGame`: a distinguisher run on the
  shares of a coalition.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.reconstructTest`: the distinguisher that compares
  the reconstructed value with a target.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.coalitionView_indistinguishableWithin`: privacy with
  error `0` against coalitions of at most `threshold` parties.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.advantage_coalitionViewGame_reconstructTest`:
  advantage `1` for an authorized coalition.

## References

The statements repackage `uniformOfFintype_map_restrict_share` and `reconstruct_share_eq_secret`
and are otherwise original.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

open Cslib Cslib.Probability
open scoped NNReal

variable {Resource : Type*} {F Party : ℕ → Type*} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
  [∀ κ, Fintype (Party κ)]

/-- The shares that the coalition `I κ` receives in a Shamir sharing of `secret κ` with uniform
coefficients, judged by the distinguisher `D κ`. -/
@[expose] noncomputable def coalitionViewGame (params : ∀ κ, Params (F κ) (Party κ))
    (I : ∀ κ, Finset (Party κ)) (secret : ∀ κ, F κ)
    (D : ∀ κ, (I κ → F κ) → ProbComp Bool) (κ : ℕ) : Game :=
  ((PMF.uniformOfFintype (Randomness (params κ))).map fun coeffs (i : I κ) =>
    share (params κ) coeffs (secret κ) i).bind fun v => (D κ v).eval

/-- **Threshold privacy, concretely.** The shares of a coalition of at most `threshold` parties
for any two secrets are indistinguishable with error `0`, for every class of distinguishers. -/
theorem coalitionView_indistinguishableWithin (params : ∀ κ, Params (F κ) (Party κ))
    (I : ∀ κ, Finset (Party κ)) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold) (s₀ s₁ : ∀ κ, F κ)
    (Within : ℕ → Resource → (∀ κ, (I κ → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (coalitionViewGame params I s₀) (coalitionViewGame params I s₁)
      Within (fun _ _ => 0) := fun κ _ D _ => le_of_eq (by
  classical
  rw [coalitionViewGame, coalitionViewGame,
    uniformOfFintype_map_restrict_share (params κ) (I κ) (hI κ),
    uniformOfFintype_map_restrict_share (params κ) (I κ) (hI κ)]
  exact Game.advantage_self _)

/-- The distinguisher that reconstructs from the coalition's shares and outputs `true` exactly
when the result is `target κ`. -/
@[expose] noncomputable def reconstructTest [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Params (F κ) (Party κ)) (I : ∀ κ, Finset (Party κ)) (target : ∀ κ, F κ)
    (κ : ℕ) (v : I κ → F κ) : ProbComp Bool :=
  pure (decide (reconstruct (params κ) (I κ) v = target κ))

/-- **Privacy fails one share above the threshold.** For an authorized coalition, the
reconstruction test for `s₀` distinguishes sharings of `s₀` from sharings of any other secret with
advantage `1`. -/
theorem advantage_coalitionViewGame_reconstructTest [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Params (F κ) (Party κ)) (I : ∀ κ, Finset (Party κ)) (s₀ s₁ : ∀ κ, F κ)
    (κ : ℕ) (hI : authorized (params κ) (I κ)) (hne : s₁ κ ≠ s₀ κ) :
    Game.advantage (coalitionViewGame params I s₀ (reconstructTest params I s₀) κ)
      (coalitionViewGame params I s₁ (reconstructTest params I s₀) κ) = 1 := by
  have key : ∀ s : ∀ κ, F κ, coalitionViewGame params I s (reconstructTest params I s₀) κ =
      PMF.pure (decide (s κ = s₀ κ)) := fun s => by
    simp [coalitionViewGame, reconstructTest, PMF.bind_map, Function.comp_def,
      reconstruct_share_eq_secret (params κ) _ (s κ) hI]
  rw [key s₀, key s₁]
  simp [Game.advantage, Game.succProbability, hne]

end Cslib.Crypto.Protocols.SecretSharing.Shamir
