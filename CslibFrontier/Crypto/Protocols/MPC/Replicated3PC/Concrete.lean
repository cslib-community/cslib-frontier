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
# Concrete-Security Bounds and 2-of-3 / Zero-Mask Separations for Replicated 3PC

This module lifts the exact `1`-privacy of 3-party replicated additive sharings and the
share-to-share simulation of `rss3MulProtocol` from
`CslibFrontier.Crypto.Protocols.MPC.Replicated3PC` into concrete `0`-error
`Game.IndistinguishableWithin` statements over arbitrary finite commutative rings `R` (including
composite integer rings `ZMod (2 ^ k)`), and pairs them with:

1. exact advantage-`1` secret recovery when any two distinct parties `i ≠ j` pool their replicated
   share pairs (`rss3ReconstructTest`, showing `t = 1` privacy is sharp), and
2. exact advantage-`1` input leakage and `< 1 / 2` arbitrary-simulator impossibility for
   `rss3MulProtocol` when the correlated zero-sharing setup `rss3ZeroSetup` is replaced by zero
   masks `rss3NoMaskSetup`.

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
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3NoMaskSetup`: degenerate zero-mask setup
  omitting `rss3ZeroSetup`'s correlated `sampleAdditiveShares 3 0`.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3NextMsgDistinguisher`: single-party `{0}`
  distinguisher inspecting the Round-1 incoming message `z 1` of `rss3MulProtocol`.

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
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.advantage_rss3Mul_noMask_eq_one`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.not_rss3Mul_noMask_indistinguishableWithin`: exact
  advantage-`1` leakage and `< 1 / 2` impossibility against arbitrary simulators when
  `rss3ZeroSetup` is replaced by `rss3NoMaskSetup`.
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

/-- Degenerate zero-mask setup for `rss3MulProtocol` omitting `rss3ZeroSetup`'s correlated
zero-sharing (`α = 0`). -/
@[expose] noncomputable def rss3NoMaskSetup (R : Type) [Zero R]
    (xy : RSS3Share R × RSS3Share R) : ProbComp (Fin 3 → RSS3MulPartyInput R) :=
  pure fun i => ⟨partyHold xy.fst i, partyHold xy.snd i, 0⟩

/-- Single-party `{0}` distinguisher reading party `0`'s Round-1 incoming message `z 1` from
party `1` in `rss3MulProtocol` and testing equality with `target`. -/
@[expose] def rss3NextMsgDistinguisher (R : Type) [DecidableEq R] (target : R) :
    ((i : ({0} : Finset (Fin 3))) → PartyView (fun _ => RSS3MulPartyInput R) (fun _ => Unit)
      (rss3MulSchedule R) i) × (Fin 3 → R × R) → ProbComp Bool :=
  fun r => pure (decide ((r.1 ⟨0, Finset.mem_singleton_self 0⟩).received.1 rfl = target))

private theorem bind_rss3NoMaskSetup_nextMsg (R : Type) [CommRing R] [DecidableEq R]
    (x y : RSS3Share R) (target : R) :
    ((ProbComp.eval (rss3NoMaskSetup R (x, y))).bind
        ((rss3MulProtocol R).realJoint noOracleWorld {0})).bind
        (fun r => ProbComp.eval (rss3NextMsgDistinguisher R target r)) =
      PMF.pure (decide (rss3MulLocal x y 0 1 = target)) := by
  simp only [rss3NoMaskSetup, Protocol.realJoint, evalWith_rss3MulProtocol,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq,
    rss3NextMsgDistinguisher, rss3MulViewOf, rss3MulLocal, rss3MulLocalOfHold, Pi.zero_apply]
  rfl

/-- **Exact advantage-`1` input leakage without `rss3ZeroSetup`:** when `α = 0` (`rss3NoMaskSetup`),
party `0`'s incoming message leaks honest component `x 2` deterministically (taking
`x₀ = ![0, 0, 0]`, `x₁ = ![0, 0, 1]`, `y = ![-1, 1, 0]` so `{0}`'s input shares and the output
product `0` remain identical across both runs). -/
theorem advantage_rss3Mul_noMask_eq_one (R : Type) [CommRing R] [DecidableEq R] [Nontrivial R] :
    let x₀ : RSS3Share R := ![0, 0, 0]
    let x₁ : RSS3Share R := ![0, 0, 1]
    let y : RSS3Share R := ![-1, 1, 0]
    Game.advantage
      (((ProbComp.eval (rss3NoMaskSetup R (x₀, y))).bind
          ((rss3MulProtocol R).realJoint noOracleWorld {0})).bind
        fun r => ProbComp.eval (rss3NextMsgDistinguisher R 0 r))
      (((ProbComp.eval (rss3NoMaskSetup R (x₁, y))).bind
          ((rss3MulProtocol R).realJoint noOracleWorld {0})).bind
        fun r => ProbComp.eval (rss3NextMsgDistinguisher R 0 r)) = 1 := by
  intro x₀ x₁ y
  rw [bind_rss3NoMaskSetup_nextMsg, bind_rss3NoMaskSetup_nextMsg]
  have hx0 : rss3MulLocal x₀ y 0 1 = 0 := by
    simp [rss3MulLocal, rss3MulLocalOfHold, partyHold, x₀, y]
  have hx1 : rss3MulLocal x₁ y 0 1 = 1 := by
    simp [rss3MulLocal, rss3MulLocalOfHold, partyHold, x₁, y]
  rw [hx0, hx1]
  simp [Game.advantage, Game.succProbability, (zero_ne_one : (0 : R) ≠ 1).symm]

/-- **Simulation impossibility without `rss3ZeroSetup` for arbitrary simulators:** over any finite
nontrivial commutative ring family `R` and arbitrary simulator `S`, replacing `rss3ZeroSetup` with
`rss3NoMaskSetup` makes simultaneous `ε`-indistinguishability on `(![0, 0, 0], ![-1, 1, 0])` and
`(![0, 0, 1], ![-1, 1, 0])` impossible at any `ε κ₀ r₀ < 1 / 2`. -/
theorem not_rss3Mul_noMask_indistinguishableWithin {Resource : Type*} {R : ℕ → Type}
    [∀ κ, CommRing (R κ)] [∀ κ, Fintype (R κ)] [∀ κ, DecidableEq (R κ)]
    (S : ∀ κ, SetupSimulator (rss3MulSchedule (R κ)) (fun _ => RSS3MulHold (R κ))
      (fun _ => RSS3MulPartyInput (R κ)) (fun _ => Unit) (fun _ => R κ × R κ) {0})
    (Within : ℕ → Resource →
      (∀ κ, ((i : ({0} : Finset (Fin 3))) → PartyView (fun _ => RSS3MulPartyInput (R κ))
        (fun _ => Unit) (rss3MulSchedule (R κ)) i) × (Fin 3 → R κ × R κ) → ProbComp Bool) →
        Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ₀ : ℕ) (r₀ : Resource) [Nontrivial (R κ₀)]
    (hD : Within κ₀ r₀ fun κ => rss3NextMsgDistinguisher (R κ) 0)
    (hε : ε κ₀ r₀ < 1 / 2) :
    let x₀ : ∀ κ, RSS3Share (R κ) := fun _ => ![0, 0, 0]
    let x₁ : ∀ κ, RSS3Share (R κ) := fun _ => ![0, 0, 1]
    let y : ∀ κ, RSS3Share (R κ) := fun _ => ![-1, 1, 0]
    ¬ (Game.IndistinguishableWithin
        (fun D κ =>
          ProbComp.eval (idealJoint (rss3MulFunctionality (R κ)) {0} (S κ)
            (fun i => ⟨partyHold (x₀ κ) i, partyHold (y κ) i⟩) >>= D κ))
        (fun D κ =>
          ((ProbComp.eval (rss3NoMaskSetup (R κ) (x₀ κ, y κ))).bind
            ((rss3MulProtocol (R κ)).realJoint noOracleWorld {0})).bind
            fun r => ProbComp.eval (D κ r))
        Within ε ∧
      Game.IndistinguishableWithin
        (fun D κ =>
          ProbComp.eval (idealJoint (rss3MulFunctionality (R κ)) {0} (S κ)
            (fun i => ⟨partyHold (x₁ κ) i, partyHold (y κ) i⟩) >>= D κ))
        (fun D κ =>
          ((ProbComp.eval (rss3NoMaskSetup (R κ) (x₁ κ, y κ))).bind
            ((rss3MulProtocol (R κ)).realJoint noOracleWorld {0})).bind
            fun r => ProbComp.eval (D κ r))
        Within ε) := by
  intro x₀ x₁ y ⟨h0, h1⟩
  let D : ∀ κ, ((i : ({0} : Finset (Fin 3))) → PartyView (fun _ => RSS3MulPartyInput (R κ))
      (fun _ => Unit) (rss3MulSchedule (R κ)) i) × (Fin 3 → R κ × R κ) → ProbComp Bool :=
    fun κ => rss3NextMsgDistinguisher (R κ) 0
  have hid :
      idealJoint (rss3MulFunctionality (R κ₀)) {0} (S κ₀)
          (fun i => ⟨partyHold (x₀ κ₀) i, partyHold (y κ₀) i⟩) =
        idealJoint (rss3MulFunctionality (R κ₀)) {0} (S κ₀)
          (fun i => ⟨partyHold (x₁ κ₀) i, partyHold (y κ₀) i⟩) := by
    have hinp :
        (({0} : Finset (Fin 3)).restrict fun i =>
            RSS3MulHold.mk (partyHold (x₀ κ₀) i) (partyHold (y κ₀) i)) =
          ({0} : Finset (Fin 3)).restrict fun i =>
            RSS3MulHold.mk (partyHold (x₁ κ₀) i) (partyHold (y κ₀) i) := by
      ext ⟨i, hi⟩
      obtain rfl := Finset.mem_singleton.mp hi
      simp [Finset.restrict, partyHold, x₀, x₁]
    have hrec :
        reconstruct (fun i => (partyHold (x₀ κ₀) i).fst) *
          reconstruct (fun i => (partyHold (y κ₀) i).fst) =
        reconstruct (fun i => (partyHold (x₁ κ₀) i).fst) *
          reconstruct (fun i => (partyHold (y κ₀) i).fst) := by
      simp [reconstruct, partyHold, y]
    simp only [idealJoint, rss3MulFunctionality, hinp, hrec]
  have htri :
      Game.advantage
        (((ProbComp.eval (rss3NoMaskSetup (R κ₀) (x₀ κ₀, y κ₀))).bind
            ((rss3MulProtocol (R κ₀)).realJoint noOracleWorld {0})).bind
          fun r => ProbComp.eval (D κ₀ r))
        (((ProbComp.eval (rss3NoMaskSetup (R κ₀) (x₁ κ₀, y κ₀))).bind
            ((rss3MulProtocol (R κ₀)).realJoint noOracleWorld {0})).bind
          fun r => ProbComp.eval (D κ₀ r)) ≤
        ε κ₀ r₀ + ε κ₀ r₀ := by
    refine (Game.advantage_triangle _
      (ProbComp.eval (idealJoint (rss3MulFunctionality (R κ₀)) {0} (S κ₀)
        (fun i => ⟨partyHold (x₀ κ₀) i, partyHold (y κ₀) i⟩) >>= D κ₀))
      _).trans (add_le_add ?_ ?_)
    · exact (Game.advantage_comm _ _).trans_le (h0 κ₀ r₀ D hD)
    · rw [hid]
      exact h1 κ₀ r₀ D hD
  rw [advantage_rss3Mul_noMask_eq_one (R κ₀)] at htri
  have hsum_lt : ε κ₀ r₀ + ε κ₀ r₀ < 1 := by
    have h2 := add_lt_add hε hε
    norm_num at h2
    exact h2
  exact lt_irrefl _ (htri.trans_lt hsum_lt)

end Cslib.Crypto.Protocols.MPC.Replicated3PC
