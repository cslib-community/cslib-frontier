/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Hiding
public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Security
public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.FullyHomomorphic

/-!
# Concrete security bounds for GSW and leveled GSW homomorphic encryption

This module lifts the GSW statistical hiding bound
(`CslibFrontier/Crypto/Computational/Homomorphic/GSW/Hiding.lean`), the LWE-to-GSW IND-CPA
reduction (`CslibFrontier/Crypto/Computational/Homomorphic/GSW/Security.lean`), and the
leveled GSW depth-budgeted reduction
(`CslibFrontier/Crypto/Computational/Homomorphic/GSW/FullyHomomorphic.lean`) into the concrete
`Game.IndistinguishableWithin` framework (`CslibFrontier/Crypto/Game/Concrete.lean`):

* **Unconditional GSW statistical hiding under uniform matrices**:
  - `gswUniformPublicGame_indistinguishableWithin`: concrete `hidingError (n k) (m k) (w k)` bound
    for typed adaptive two-stage adversaries over any `{Resource, Within}`.
  - `gswUniformEnsemble_indistinguishableWithin`: concrete `hidingError (n k) (m k) (w k)` bound
    for serialized `Encryption.Adversary` over any `{Resource, Within}`, yielding unconditional
    asymptotic `gswUniformEnsemble_indistinguishable` when `(n k + 1) * w k + 2 * k ≤ m k` and
    `n`, `w` are `PolynomiallyBounded`.
* **Conditional concrete GSW and leveled-GSW IND-CPA step helpers** (`#5285` / `#11120`
  finite-transfer scope):
  - `gswINDCPA_indistinguishableWithin_of_reduction_le` lifts `GSW.advantage_game_le`
    (`2 * εLWE + hidingError`).
  - `gswLeveledINDCPA_indistinguishableWithin_of_reduction_le` lifts
    `DepthParameters.advantage_leveled_le` (`4 * dyadicSize (2 * budget k) *
    dyadicSize (secretWidth k) * (2 * εLWE + hidingError)`).
  Uniform strict PPT IND-CPA security remains in `GSW.indCPA_of_decisionLWE` and
  `GSW.DepthParameters.exists_leveled_of_decisionLWE`.
-/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.GSW

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Unconditional concrete statistical hiding under uniform public matrices -/

section UniformHiding

/-- Adaptive two-stage adversary family against `uniformPublicGame` at parameter `k`. -/
abbrev UniformHidingAdv (n m w : ℕ → ℕ) (State : ℕ → Type) : Type :=
  ∀ k, (Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k)) →
      PMF ((Bool × Bool) × State k)) ×
    (State k → Ciphertext (n k) (w k) → PMF Bool)

/-- Concrete `Game.IndistinguishableWithin` statistical hiding bound `hidingError (n k) (m k)
(w k)` for typed two-stage GSW adversaries under a uniform public matrix, over arbitrary resource
budgets `{Resource, Within}`. -/
theorem gswUniformPublicGame_indistinguishableWithin
    (n m w : ℕ → ℕ) (State : ℕ → Type) {Resource : Type*}
    (Within : ℕ → Resource → UniformHidingAdv n m w State → Prop) :
    Game.IndistinguishableWithin
      (fun adv k => uniformPublicGame (adv k).1 (adv k).2 false)
      (fun adv k => uniformPublicGame (adv k).1 (adv k).2 true)
      Within (fun k _ => hidingError (n k) (m k) (w k)) := by
  intro k _ adv _
  apply NNReal.coe_le_coe.mp
  rw [Game.coe_advantage]
  simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, hidingError,
    NNReal.coe_mul, NNReal.coe_natCast, Real.coe_sqrt, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_ofNat, Nat.mul_comm] using
    uniformPublicGame_advantage_le (adv k).1 (adv k).2

/-- Concrete `Game.IndistinguishableWithin` statistical hiding bound `hidingError (n k) (m k)
(w k)` for serialized `Encryption.Adversary` against `LWE.uniformEnsemble n m w k`, over
arbitrary `{Resource, Within}`. -/
theorem gswUniformEnsemble_indistinguishableWithin
    (n m w : ℕ → ℕ) {Resource : Type*}
    (Within : ℕ → Resource → Encryption.Adversary → Prop) :
    Game.IndistinguishableWithin
      (fun adv k => Encryption.publicKeyGame (LWE.uniformEnsemble n m w k)
        (fun j => encryptSerialized (n j) (m j) (w j)) adv false k)
      (fun adv k => Encryption.publicKeyGame (LWE.uniformEnsemble n m w k)
        (fun j => encryptSerialized (n j) (m j) (w j)) adv true k)
      Within (fun k _ => hidingError (n k) (m k) (w k)) :=
  fun k _ adv _ => advantage_uniformEnsemble_le n m w adv k

/-- Unconditional asymptotic statistical IND-CPA under uniform public matrices whenever
`(n k + 1) * w k + 2 * k ≤ m k` eventually holds and `n`, `w` are polynomially bounded. -/
theorem gswUniformEnsemble_indistinguishable
    (n m w : ℕ → ℕ)
    (hn : PolynomiallyBounded n) (hw : PolynomiallyBounded w)
    (hmargin : ∀ᶠ k in Filter.atTop, (n k + 1) * w k + 2 * k ≤ m k)
    (Admissible : Encryption.Adversary → Prop) :
    Game.Indistinguishable
      (fun adv k => Encryption.publicKeyGame (LWE.uniformEnsemble n m w k)
        (fun j => encryptSerialized (n j) (m j) (w j)) adv false k)
      (fun adv k => Encryption.publicKeyGame (LWE.uniformEnsemble n m w k)
        (fun j => encryptSerialized (n j) (m j) (w j)) adv true k)
      Admissible := by
  refine Game.IndistinguishableWithin.indistinguishable (fun _ : ℕ → Unit => True)
    (gswUniformEnsemble_indistinguishableWithin n m w fun _ _ adv => Admissible adv)
    (fun adv hadm => ⟨fun _ => (), trivial, fun _ => hadm⟩)
    (fun _ _ => ?_)
  have hneg := negligible_sqrt_pow_two_div_pow_two hmargin
  have hpoly : PolynomiallyBounded (fun k => (n k + 1) * w k) :=
    (hn.add (.const 1)).mul hw
  simpa only [hidingError] using hneg.polynomiallyBounded_mul hpoly

end UniformHiding

/-! ### Conditional concrete reduction step helpers (`GSW` and `GSW.DepthParameters`) -/

section ConcreteReductionSteps

/-- Conditional concrete reduction step helper (explicitly documenting `#5285` / `#11120`
finite-transfer scope): lifts `GSW.advantage_game_le` into `Game.IndistinguishableWithin` for
serialized GSW encryption `LWE.keyGenSerialized` / `encryptSerialized`, relative to a
caller-supplied concrete decision-LWE bound `hLWE` on `lweDistinguisher`. Uniform strict PPT
IND-CPA security is `GSW.indCPA_of_decisionLWE`
(`CslibFrontier/Crypto/Computational/Homomorphic/GSW/Security.lean`). -/
theorem gswINDCPA_indistinguishableWithin_of_reduction_le
    (n m w η : ℕ → ℕ) {Resource : Type*}
    (Within : ℕ → Resource → Encryption.Adversary → Prop)
    (εLWE : ℕ → Resource → ℝ≥0)
    (hLWE : ∀ k r adv, Within k r adv →
      Game.advantage
        (distinguishingGame (LWE.realEnsemble n m w (fun j => LWE.noiseLaw (w j) (η j)) k)
          (lweDistinguisher n m w adv k))
        (distinguishingGame (LWE.uniformEnsemble n m w k)
          (lweDistinguisher n m w adv k)) ≤ εLWE k r) :
    Game.IndistinguishableWithin
      (fun adv k => ProbComp.eval (Encryption.game
        (fun j => LWE.keyGenSerialized (n j) (m j) (w j) (η j))
        (fun j => encryptSerialized (n j) (m j) (w j)) adv false k))
      (fun adv k => ProbComp.eval (Encryption.game
        (fun j => LWE.keyGenSerialized (n j) (m j) (w j) (η j))
        (fun j => encryptSerialized (n j) (m j) (w j)) adv true k))
      Within (fun k r => 2 * εLWE k r + hidingError (n k) (m k) (w k)) := by
  intro k r adv hW
  have h1 := advantage_game_le n m w η adv k
  have h2 := hLWE k r adv hW
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 zero_le) le_rfl)

/-- Conditional concrete reduction step helper (explicitly documenting `#5285` / `#11120`
finite-transfer scope): lifts `DepthParameters.advantage_leveled_le` into
`Game.IndistinguishableWithin` for the depth-budgeted GSW scheme
`Leveled.scheme DepthParameters.decryptionCircuits budget`, relative to a caller-supplied concrete
decision-LWE bound `hLWE` on `lweDistinguisher ... (leveledAdversary ...)`. Uniform strict PPT
leveled security is `DepthParameters.exists_leveled_of_decisionLWE`
(`CslibFrontier/Crypto/Computational/Homomorphic/GSW/FullyHomomorphic.lean`). -/
theorem gswLeveledINDCPA_indistinguishableWithin_of_reduction_le
    (budget : ℕ → ℕ) {Resource : Type*}
    (Within : ℕ → Resource → Encryption.Adversary → Prop)
    (εLWE : ℕ → Resource → ℝ≥0)
    (hLWE : ∀ k r adv, Within k r adv →
      Game.advantage
        (distinguishingGame
          (LWE.realEnsemble Parameters.dimension DepthParameters.samples DepthParameters.width
            (fun j => LWE.noiseLaw (DepthParameters.width j) (Parameters.noise j)) k)
          (lweDistinguisher Parameters.dimension DepthParameters.samples DepthParameters.width
            (Leveled.leveledAdversary DepthParameters.scheme (fun j => 2 * budget j)
              DepthParameters.secretWidth adv) k))
        (distinguishingGame
          (LWE.uniformEnsemble Parameters.dimension DepthParameters.samples DepthParameters.width k)
          (lweDistinguisher Parameters.dimension DepthParameters.samples DepthParameters.width
            (Leveled.leveledAdversary DepthParameters.scheme (fun j => 2 * budget j)
              DepthParameters.secretWidth adv) k)) ≤ εLWE k r) :
    Game.IndistinguishableWithin
      (fun adv k => ProbComp.eval (Encryption.game
        (Leveled.scheme DepthParameters.decryptionCircuits budget).keyGen
        (Leveled.scheme DepthParameters.decryptionCircuits budget).encrypt adv false k))
      (fun adv k => ProbComp.eval (Encryption.game
        (Leveled.scheme DepthParameters.decryptionCircuits budget).keyGen
        (Leveled.scheme DepthParameters.decryptionCircuits budget).encrypt adv true k))
      Within (fun k r => 4 * (dyadicSize (2 * budget k) : ℝ≥0) *
        dyadicSize (DepthParameters.secretWidth k) *
        (2 * εLWE k r + hidingError (Parameters.dimension k)
          (DepthParameters.samples k) (DepthParameters.width k))) := by
  intro k r adv hW
  dsimp only
  have h1 := DepthParameters.advantage_leveled_le budget adv k
  dsimp only [Encryption.advantage] at h1
  have h2 := hLWE k r adv hW
  exact h1.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h2 zero_le) le_rfl) zero_le)

end ConcreteReductionSteps

end Cslib.Crypto.Homomorphic.GSW
