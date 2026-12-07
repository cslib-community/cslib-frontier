/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Beaver

/-!
# Concrete-Security Bounds and Zero-Triple Insecurity for Beaver Multiplication

This module lifts the dishonest-majority (`I ≠ Finset.univ`) semi-honest privacy theorem of
`CslibFrontier.Crypto.Protocols.MPC.Beaver` into a canonical `0`-error
`Game.IndistinguishableWithin` statement for `beaverMulProtocol` in `beaverTripleWorld`, and
pairs it with a protocol-level separation showing that removing fresh triple randomness
(`detZeroBeaverTripleWorld`) leaks honest masked inputs with distinguishing advantage `1` and makes
simulation below `1 / 2` impossible for every simulator.

## Scope and gaps

* **Ideal-oracle hybrid model and uncertified simulator (`#5293`):**
  `beaverMul_indistinguishableWithin` holds in the ideal `beaverTripleWorld` oracle-hybrid model
  with the unrestricted `noncomputable` `ProbComp` simulator `beaverMulSim` lacking a
  polynomial-time efficiency certificate (`#5293`).
* **Standalone tampered-opening toy illustration (`Beaver.lean`):**
  `Beaver.le_advantage_tamperedOpeningBitGame` in the base module is a standalone 2-party toy
  hidden-bit experiment (with `tamperedOpeningReal`) rather than an active attack inside
  `beaverMulProtocol`, and is not wrapped into a `Unit`-adversary `IndistinguishableWithin` theorem.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Beaver.detZeroBeaverTripleWorld`: degenerate zero-triple oracle world
  returning `fun _ => ⟨0, 0, 0⟩`.
* `Cslib.Crypto.Protocols.MPC.Beaver.beaverMulOpeningDistinguisher`: explicit coalition
  distinguisher extracting party `j₀`'s broadcast masked opening from `i₀`'s `PartyView` in
  `beaverMulProtocol`.

## Main results

* `Cslib.Crypto.Protocols.MPC.Beaver.beaverMul_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` security of `beaverMulProtocol` in `beaverTripleWorld` for any
  proper coalition `I ≠ Finset.univ`.
* `Cslib.Crypto.Protocols.MPC.Beaver.advantage_beaverMul_detZero_eq_one`,
  `Cslib.Crypto.Protocols.MPC.Beaver.not_beaverMul_detZero_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.Beaver.not_beaverMul_detZero_sim_indistinguishableWithin`: exact
  advantage-`1` real-execution separation and `< 1 / 2` arbitrary-simulator impossibility when
  `beaverTripleWorld` is replaced by `detZeroBeaverTripleWorld`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Beaver

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open scoped NNReal

/-! ### Positive `0`-error concrete privacy in `beaverTripleWorld` -/

/-- **Concrete `0`-error `Game.IndistinguishableWithin` security of `beaverMulProtocol`:** for
modulus family `p : ℕ → ℕ` (`NeZero (p κ)`), any proper coalition `I ≠ Finset.univ`, and any
distinguisher predicate `Within`, the ideal joint execution with uncertified `noncomputable`
simulator `beaverMulSim` and the real joint execution in `beaverTripleWorld` are concretely
`0`-indistinguishable (`#5293`). -/
theorem beaverMul_indistinguishableWithin {Resource : Type*} {p : ℕ → ℕ} [∀ κ, NeZero (p κ)]
    {m : ℕ} (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (xy : ∀ κ, Fin m → ZMod (p κ) × ZMod (p κ))
    (Within : ℕ → Resource →
      (∀ κ, ((i : I) → PartyView (fun _ => ZMod (p κ) × ZMod (p κ)) (fun _ => Unit)
        (beaverMulSchedule (p κ) m) i) × (Fin m → ZMod (p κ)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (sharedMulFunctionality m) I (beaverMulSim (p κ) m I) (xy κ)
          >>= D κ))
      (fun D κ =>
        ((beaverMulProtocol (p κ) m).realJoint (beaverTripleWorld (p κ) m) I (xy κ)).bind
          fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    rw [ProbComp.eval_bind, perfectSemiHonestPrivateProper_beaverMul (p κ) m I hI (xy κ)]
    exact (Game.advantage_self _).le

/-! ### Protocol-level separation under degenerate zero triples (`detZeroBeaverTripleWorld`) -/

/-- Degenerate deterministic triple-oracle world supplying zero shares `⟨0, 0, 0⟩` to every
party. -/
@[expose] def detZeroBeaverTripleWorld (p m : ℕ) : MultiOracleWorld (beaverTripleSpec p m) :=
  fun _ _ => pure (fun _ => ⟨0, 0, 0⟩)

/-- Explicit coalition distinguisher extracting sender `j₀`'s broadcast masked opening from
coalition member `i₀`'s Round-2 broadcast inbox in `beaverMulProtocol` and testing equality with
`target`. -/
@[expose] noncomputable def beaverMulOpeningDistinguisher (p m : ℕ) (I : Finset (Fin m))
    (i₀ : I) (j₀ : Fin m) (target : ZMod p × ZMod p) :
    ((i : I) → PartyView (fun _ => ZMod p × ZMod p) (fun _ => Unit)
      (beaverMulSchedule p m) i) × (Fin m → ZMod p) → ProbComp Bool :=
  fun r =>
    let msgs := (broadcastSteps m (spec := beaverTripleSpec p m) (Msg := ZMod p × ZMod p)
      (State := fun _ => Unit) (Out := fun _ => Fin m → ZMod p × ZMod p)
      (fun _ _ => 0) (fun _ _ msgs => msgs)).outputAt i₀.val () (r.1 i₀).received.2
    pure (decide (msgs j₀ = target))

private theorem bind_beaverMulOpeningDistinguisher_detZero (p m : ℕ)
    (I : Finset (Fin m)) (i₀ : I) (j₀ : Fin m) (target : ZMod p × ZMod p)
    (xy : Fin m → ZMod p × ZMod p) :
    ((beaverMulProtocol p m).realJoint (detZeroBeaverTripleWorld p m) I xy).bind
        (fun r => ProbComp.eval (beaverMulOpeningDistinguisher p m I i₀ j₀ target r)) =
      PMF.pure (decide (xy j₀ = target)) := by
  simp only [Protocol.realJoint, evalWith_beaverMulProtocol, detZeroBeaverTripleWorld,
    ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq,
    beaverMulOpeningDistinguisher, oracleBroadcastView, outputAt_broadcastSteps, Finset.restrict]
  simp [localMaskedOpening]

/-- **Exact advantage-`1` input-opening separation without triple masks:** in
`detZeroBeaverTripleWorld p m`, `beaverMulOpeningDistinguisher` distinguishes any two input tuples
`xy₀, xy₁` with `xy₀ j₀ ≠ xy₁ j₀` with exact advantage `1`. -/
theorem advantage_beaverMul_detZero_eq_one (p m : ℕ)
    (I : Finset (Fin m)) (i₀ : I) (j₀ : Fin m) (xy₀ xy₁ : Fin m → ZMod p × ZMod p)
    (hne : xy₀ j₀ ≠ xy₁ j₀) :
    Game.advantage
      (((beaverMulProtocol p m).realJoint (detZeroBeaverTripleWorld p m) I xy₀).bind
        fun r => ProbComp.eval (beaverMulOpeningDistinguisher p m I i₀ j₀ (xy₀ j₀) r))
      (((beaverMulProtocol p m).realJoint (detZeroBeaverTripleWorld p m) I xy₁).bind
        fun r => ProbComp.eval (beaverMulOpeningDistinguisher p m I i₀ j₀ (xy₀ j₀) r)) = 1 := by
  rw [bind_beaverMulOpeningDistinguisher_detZero, bind_beaverMulOpeningDistinguisher_detZero]
  simp [Game.advantage, Game.succProbability, hne.symm]

/-- **Refutation of real-execution indistinguishability under `detZeroBeaverTripleWorld`:** over
arbitrary `{Resource, Within, ε}`, no concrete error `ε κ₀ r₀ < 1` can hold between two input
tuples differing at `j₀`. -/
theorem not_beaverMul_detZero_indistinguishableWithin {Resource : Type*} {p : ℕ → ℕ}
    {m : ℕ} (I : Finset (Fin m)) (i₀ : I) (j₀ : Fin m)
    (xy₀ xy₁ : ∀ κ, Fin m → ZMod (p κ) × ZMod (p κ))
    (Within : ℕ → Resource →
      (∀ κ, ((i : I) → PartyView (fun _ => ZMod (p κ) × ZMod (p κ)) (fun _ => Unit)
        (beaverMulSchedule (p κ) m) i) × (Fin m → ZMod (p κ)) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ₀ : ℕ) (r₀ : Resource) (hne : xy₀ κ₀ j₀ ≠ xy₁ κ₀ j₀)
    (hD : Within κ₀ r₀ fun κ =>
      beaverMulOpeningDistinguisher (p κ) m I i₀ j₀ (xy₀ κ j₀))
    (hε : ε κ₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (fun D κ =>
        ((beaverMulProtocol (p κ) m).realJoint (detZeroBeaverTripleWorld (p κ) m) I
          (xy₀ κ)).bind fun r => ProbComp.eval (D κ r))
      (fun D κ =>
        ((beaverMulProtocol (p κ) m).realJoint (detZeroBeaverTripleWorld (p κ) m) I
          (xy₁ κ)).bind fun r => ProbComp.eval (D κ r))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ₀ r₀ _ hD (by
    simpa only [advantage_beaverMul_detZero_eq_one (p κ₀) m I i₀ j₀ _ _ hne] using hε)

/-- **Simulation impossibility under zero triples for arbitrary simulators:** if `j₀ ∉ I` and
`xy₀ κ₀, xy₁ κ₀` agree on `I` and share the same ideal sum product `(∑ i, (xy i).1) * (∑ i,
(xy i).2)` while `xy₀ κ₀ j₀ ≠ xy₁ κ₀ j₀`, then under `detZeroBeaverTripleWorld` no simulator `S`
achieves error `< 1 / 2` on both `xy₀` and `xy₁`. -/
theorem not_beaverMul_detZero_sim_indistinguishableWithin {Resource : Type*} {p : ℕ → ℕ}
    [∀ κ, NeZero (p κ)] {m : ℕ} (I : Finset (Fin m)) (i₀ : I) (j₀ : Fin m)
    (S : ∀ κ, CoalitionSimulator (beaverMulSchedule (p κ) m)
      (fun _ => ZMod (p κ) × ZMod (p κ)) (fun _ => Unit) (fun _ => ZMod (p κ)) I)
    (xy₀ xy₁ : ∀ κ, Fin m → ZMod (p κ) × ZMod (p κ))
    (Within : ℕ → Resource →
      (∀ κ, ((i : I) → PartyView (fun _ => ZMod (p κ) × ZMod (p κ)) (fun _ => Unit)
        (beaverMulSchedule (p κ) m) i) × (Fin m → ZMod (p κ)) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ₀ : ℕ) (r₀ : Resource)
    (hres : I.restrict (xy₀ κ₀) = I.restrict (xy₁ κ₀))
    (hprod :
      (∑ i : Fin m, (xy₀ κ₀ i).1) * (∑ i : Fin m, (xy₀ κ₀ i).2) =
        (∑ i : Fin m, (xy₁ κ₀ i).1) * (∑ i : Fin m, (xy₁ κ₀ i).2))
    (hne : xy₀ κ₀ j₀ ≠ xy₁ κ₀ j₀)
    (hD : Within κ₀ r₀ fun κ =>
      beaverMulOpeningDistinguisher (p κ) m I i₀ j₀ (xy₀ κ j₀))
    (hε : ε κ₀ r₀ < 1 / 2) :
    ¬ (Game.IndistinguishableWithin
        (fun D κ =>
          ProbComp.eval (idealJoint (sharedMulFunctionality m) I (S κ) (xy₀ κ) >>= D κ))
        (fun D κ =>
          ((beaverMulProtocol (p κ) m).realJoint (detZeroBeaverTripleWorld (p κ) m) I
            (xy₀ κ)).bind fun r => ProbComp.eval (D κ r))
        Within ε ∧
      Game.IndistinguishableWithin
        (fun D κ =>
          ProbComp.eval (idealJoint (sharedMulFunctionality m) I (S κ) (xy₁ κ) >>= D κ))
        (fun D κ =>
          ((beaverMulProtocol (p κ) m).realJoint (detZeroBeaverTripleWorld (p κ) m) I
            (xy₁ κ)).bind fun r => ProbComp.eval (D κ r))
        Within ε) := by
  rintro ⟨h0, h1⟩
  let D : ∀ κ, ((i : I) → PartyView (fun _ => ZMod (p κ) × ZMod (p κ)) (fun _ => Unit)
      (beaverMulSchedule (p κ) m) i) × (Fin m → ZMod (p κ)) → ProbComp Bool :=
    fun κ => beaverMulOpeningDistinguisher (p κ) m I i₀ j₀ (xy₀ κ j₀)
  have hid :
      idealJoint (sharedMulFunctionality m) I (S κ₀) (xy₀ κ₀) =
        idealJoint (sharedMulFunctionality m) I (S κ₀) (xy₁ κ₀) := by
    simp [idealJoint, sharedMulFunctionality, hres, hprod]
  have htri :
      Game.advantage
        (((beaverMulProtocol (p κ₀) m).realJoint (detZeroBeaverTripleWorld (p κ₀) m) I
          (xy₀ κ₀)).bind fun r => ProbComp.eval (D κ₀ r))
        (((beaverMulProtocol (p κ₀) m).realJoint (detZeroBeaverTripleWorld (p κ₀) m) I
          (xy₁ κ₀)).bind fun r => ProbComp.eval (D κ₀ r)) ≤
        ε κ₀ r₀ + ε κ₀ r₀ := by
    refine (Game.advantage_triangle _
      (ProbComp.eval (idealJoint (sharedMulFunctionality m) I (S κ₀) (xy₀ κ₀) >>= D κ₀))
      _).trans (add_le_add ?_ ?_)
    · exact (Game.advantage_comm _ _).trans_le (h0 κ₀ r₀ D hD)
    · rw [hid]
      exact h1 κ₀ r₀ D hD
  rw [advantage_beaverMul_detZero_eq_one (p κ₀) m I i₀ j₀ _ _ hne] at htri
  have hsum_lt : ε κ₀ r₀ + ε κ₀ r₀ < 1 := by
    have h2 := add_lt_add hε hε
    norm_num at h2
    exact h2
  exact lt_irrefl _ (htri.trans_lt hsum_lt)

end Cslib.Crypto.Protocols.MPC.Beaver
