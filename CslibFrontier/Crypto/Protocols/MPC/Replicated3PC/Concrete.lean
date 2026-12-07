/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete-Security Bounds and 2-of-3 Threshold Sharpness for Replicated 3PC

This module lifts the exact `1`-privacy of 3-party replicated additive sharings and the
share-to-share simulation of `rss3MulProtocol` from
`CslibFrontier.Crypto.Protocols.MPC.Replicated3PC` into concrete `0`-error
`Game.IndistinguishableWithin` statements over arbitrary finite commutative rings `R` (including
composite integer rings `ZMod (2 ^ k)`), and pairs them with exact advantage-`1` secret recovery
when any two distinct parties `i ≠ j` pool their replicated share pairs (`rss3ReconstructTest`,
showing `t = 1` privacy is sharp).

## Scope and gaps

* **Share-to-share ideal functionality (`rss3MulFunctionality`):** `rss3Mul_indistinguishableWithin`
  holds for every static coalition `I : Finset (Fin 3)` only because `rss3MulFunctionality` is a
  share-to-share functionality taking replicated share pairs `RSS3MulHold` on consistent inputs (so
  coalitions with `|I| ≥ 2` already determine the secret inside `I`'s functionality inputs);
  secret-level `1`-privacy is separately captured by `rss3Share_indistinguishableWithin` and fails
  at `|I| ≥ 2` (`advantage_rss3Share_reconstructTwo_eq_one`).
* **Trusted setup and uncertified simulator (`#5293`):** `rss3Mul_indistinguishableWithin` assumes
  correlated zero-sharing setup `rss3ZeroSetup R`, and `rss3MulSetupSim` is a `noncomputable`
  simulator lacking a polynomial-time efficiency certificate (`#5293`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3ReconstructTest`: coalition distinguisher applying
  `reconstructTwo i j` to two parties' replicated share pairs `(partyHold x i, partyHold x j)`.

## Main results

* `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3Share_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` `1`-privacy of any single party `i : Fin 3`'s replicated share
  pair `(x i, x (i + 1))` against `PMF.uniformOfFintype (R × R)`.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3Mul_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` share-to-share simulation of `rss3MulProtocol` over
  `rss3ZeroSetup`.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.advantage_rss3Share_reconstructTwo_eq_one`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.not_rss3Share_indistinguishableWithin_of_two`: exact
  advantage-`1` recovery and `< 1` refutation once two distinct parties `i ≠ j` pool shares.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Replicated3PC

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open scoped NNReal

/-! ### Positive `0`-error concrete `1`-privacy and `rss3MulProtocol` simulation -/

/-- **Concrete `0`-error `1`-privacy of `RSS3Share`:** for any ring family `R : ℕ → Type`
(including composite rings `ZMod (2 ^ k)`), any secret schedule `s`, and any single party
`i : Fin 3`, distinguishing party `i`'s held share pair `(x i, x (i + 1))` from fresh uniform
`R × R` has advantage `0`. -/
theorem rss3Share_indistinguishableWithin {Resource : Type*} {R : ℕ → Type}
    [∀ κ, AddCommGroup (R κ)] [∀ κ, Fintype (R κ)]
    (s : ∀ κ, R κ) (i : Fin 3)
    (Within : ℕ → Resource → (∀ κ, R κ × R κ → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((ProbComp.eval (ProbComp.sampleAdditiveShares 3 (s κ))).map
          (fun x => partyHold x i)).bind fun p => ProbComp.eval (D κ p))
      (fun D κ =>
        ProbComp.eval (ProbComp.uniform (R κ × R κ) >>= D κ))
      Within (fun _ _ => 0) := by
  intro κ _ D _
  dsimp only
  rw [ProbComp.eval_bind, eval_partyHold_sampleAdditiveShares (s κ) i, ProbComp.eval_uniform]
  exact (Game.advantage_self _).le

/-- **Concrete `0`-error share-to-share simulation of `rss3MulProtocol`:** for any finite
commutative ring family `R : ℕ → Type`, any coalition `I : Finset (Fin 3)`, and any consistent
replicated input sharings `(x, y)`, the ideal joint execution under share-to-share
`rss3MulFunctionality (R κ)` and uncertified `noncomputable` simulator `rss3MulSetupSim (R κ) I`
is concretely `0`-indistinguishable from `rss3MulProtocol (R κ)` over trusted zero-sharing setup
`rss3ZeroSetup (R κ)` (`#5293`). (For `|I| ≥ 2`, `rss3MulFunctionality` already exposes the secret
through `I`'s input share pairs; secret-level `1`-privacy is `rss3Share_indistinguishableWithin`.)
-/
theorem rss3Mul_indistinguishableWithin {Resource : Type*} {R : ℕ → Type}
    [∀ κ, CommRing (R κ)] [∀ κ, Fintype (R κ)]
    (I : Finset (Fin 3)) (x y : ∀ κ, RSS3Share (R κ))
    (Within : ℕ → Resource →
      (∀ κ, ((i : I) → PartyView (fun _ => RSS3MulPartyInput (R κ)) (fun _ => Unit)
        (rss3MulSchedule (R κ)) i) × (Fin 3 → R κ × R κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (rss3MulFunctionality (R κ)) I (rss3MulSetupSim (R κ) I)
          (fun i => ⟨partyHold (x κ) i, partyHold (y κ) i⟩) >>= D κ))
      (fun D κ =>
        ((ProbComp.eval (rss3ZeroSetup (R κ) (x κ, y κ))).bind
          ((rss3MulProtocol (R κ)).realJoint noOracleWorld I)).bind
          fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => 0) := by
  intro κ _ D _
  dsimp only
  rw [ProbComp.eval_bind, perfectSemiHonestPrivateWithSetup_rss3Mul (R κ) I (x κ) (y κ)]
  exact (Game.advantage_self _).le

/-! ### `t = 1` sharpness (`2`-of-`3` coalition) and zero-mask `rss3NoMaskSetup` leakage -/

/-- Explicit distinguisher for two parties `i ≠ j` testing whether `reconstructTwo i j` on their
held share pairs `(partyHold x i, partyHold x j)` equals `target`. -/
@[expose] noncomputable def rss3ReconstructTest (R : Type) [AddCommMonoid R] [DecidableEq R]
    (i j : Fin 3) (target : R) : (R × R) × (R × R) → ProbComp Bool :=
  fun p => pure (decide (reconstructTwo i j p.1 p.2 = target))

private theorem bind_rss3ReconstructTest {R : Type} [AddCommGroup R] [Fintype R] [DecidableEq R]
    (s target : R) {i j : Fin 3} (hij : i ≠ j) :
    ((ProbComp.eval (ProbComp.sampleAdditiveShares 3 s)).map
        fun x => (partyHold x i, partyHold x j)).bind
        (fun p => ProbComp.eval (rss3ReconstructTest R i j target p)) =
      PMF.pure (decide (s = target)) := by
  simp only [PMF.bind_map, Function.comp_def, rss3ReconstructTest, ProbComp.eval_pure]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun x hx => ?_
  have hsum : reconstruct x = s :=
    (reconstruct_eq_sum x).trans ((ProbComp.mem_support_sampleAdditiveShares_iff _ _).mp hx)
  rw [reconstructTwo_partyHold x hij, hsum]

/-- **Exact advantage-`1` recovery for `2`-of-`3` coalitions (`t = 1` sharpness):** for any two
distinct parties `i ≠ j` and distinct secrets `s₀ ≠ s₁`, `rss3ReconstructTest` distinguishes
`sampleAdditiveShares 3 s₀` from `sampleAdditiveShares 3 s₁` with exact advantage `1`. -/
theorem advantage_rss3Share_reconstructTwo_eq_one {R : Type} [AddCommGroup R] [Fintype R]
    [DecidableEq R] {i j : Fin 3} (hij : i ≠ j) (s₀ s₁ : R) (hne : s₀ ≠ s₁) :
    Game.advantage
      (((ProbComp.eval (ProbComp.sampleAdditiveShares 3 s₀)).map
          fun x => (partyHold x i, partyHold x j)).bind
        fun p => ProbComp.eval (rss3ReconstructTest R i j s₀ p))
      (((ProbComp.eval (ProbComp.sampleAdditiveShares 3 s₁)).map
          fun x => (partyHold x i, partyHold x j)).bind
        fun p => ProbComp.eval (rss3ReconstructTest R i j s₀ p)) = 1 := by
  rw [bind_rss3ReconstructTest s₀ s₀ hij, bind_rss3ReconstructTest s₁ s₀ hij]
  simp [Game.advantage, Game.succProbability, hne.symm]

/-- **Concrete `2`-of-`3` privacy refutation:** over arbitrary `{Resource, Within, ε}`, no concrete
error `ε κ₀ r₀ < 1` holds on two distinct parties' combined replicated share pairs. -/
theorem not_rss3Share_indistinguishableWithin_of_two {Resource : Type*} {R : ℕ → Type}
    [∀ κ, AddCommGroup (R κ)] [∀ κ, Fintype (R κ)] [∀ κ, DecidableEq (R κ)]
    (s₀ s₁ : ∀ κ, R κ) {i j : Fin 3} (hij : i ≠ j)
    (Within : ℕ → Resource → (∀ κ, (R κ × R κ) × (R κ × R κ) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ₀ : ℕ) (r₀ : Resource) (hne : s₀ κ₀ ≠ s₁ κ₀)
    (hD : Within κ₀ r₀ fun κ => rss3ReconstructTest (R κ) i j (s₀ κ))
    (hε : ε κ₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (fun D κ =>
        ((ProbComp.eval (ProbComp.sampleAdditiveShares 3 (s₀ κ))).map
          fun x => (partyHold x i, partyHold x j)).bind fun p => ProbComp.eval (D κ p))
      (fun D κ =>
        ((ProbComp.eval (ProbComp.sampleAdditiveShares 3 (s₁ κ))).map
          fun x => (partyHold x i, partyHold x j)).bind fun p => ProbComp.eval (D κ p))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ₀ r₀ _ hD (by
    simpa only [advantage_rss3Share_reconstructTwo_eq_one hij _ _ hne] using hε)

end Cslib.Crypto.Protocols.MPC.Replicated3PC
