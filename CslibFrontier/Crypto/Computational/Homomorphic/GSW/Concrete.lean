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

/-!
# Concrete statistical hiding bounds for GSW homomorphic encryption

This module lifts the GSW statistical hiding bounds
(`CslibFrontier/Crypto/Computational/Homomorphic/GSW/Hiding.lean` and
`CslibFrontier/Crypto/Computational/Homomorphic/GSW/Security.lean`) into the concrete
`Game.IndistinguishableWithin` framework (`CslibFrontier/Crypto/Game/Concrete.lean`):

* `UniformHidingAdv`: named two-stage adaptive adversary family against `uniformPublicGame`.
* `gswUniformPublicGame_indistinguishableWithin`: concrete `hidingError (n k) (m k) (w k)` bound
  for typed adaptive two-stage adversaries over any `{Resource, Within}`.
* `gswUniformEnsemble_indistinguishableWithin`: concrete `hidingError (n k) (m k) (w k)` bound
  for serialized `Encryption.Adversary` over any `{Resource, Within}`, yielding unconditional
  asymptotic `gswUniformEnsemble_indistinguishable` when `(n k + 1) * w k + 2 * k ≤ m k` and
  `n`, `w` are `PolynomiallyBounded`.
-/

public section

namespace Cslib.Crypto.Homomorphic.GSW

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Unconditional concrete statistical hiding under uniform public matrices -/

section UniformHiding

/-- Adaptive two-stage adversary family against `uniformPublicGame` at parameter `k`. -/
structure UniformHidingAdv (n m w : ℕ → ℕ) (State : ℕ → Type) : Type where
  /-- First-stage message-choosing adversary given the uniform public matrix. -/
  choose : ∀ k,
    Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k)) → PMF ((Bool × Bool) × State k)
  /-- Second-stage distinguisher given saved state and the challenge ciphertext. -/
  guess : ∀ k, State k → Ciphertext (n k) (w k) → PMF Bool

/-- Concrete `Game.IndistinguishableWithin` statistical hiding bound `hidingError (n k) (m k)
(w k)` for arbitrary adaptive two-stage adversaries against `uniformPublicGame`, over any
`{Resource, Within}`. -/
theorem gswUniformPublicGame_indistinguishableWithin
    (n m w : ℕ → ℕ) (State : ℕ → Type) {Resource : Type*}
    (Within : ℕ → Resource → UniformHidingAdv n m w State → Prop) :
    Game.IndistinguishableWithin
      (fun adv k => uniformPublicGame (adv.choose k) (adv.guess k) false)
      (fun adv k => uniformPublicGame (adv.choose k) (adv.guess k) true)
      Within (fun k _ => hidingError (n k) (m k) (w k)) :=
  fun k _ adv _ => advantage_uniformPublicGame_le (adv.choose k) (adv.guess k)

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
  intro adv _
  have hneg := negligible_sqrt_pow_two_div_pow_two hmargin
  have hpoly : PolynomiallyBounded (fun k => (n k + 1) * w k) :=
    (hn.add (.const 1)).mul hw
  exact negligible_of_le (by simpa only [hidingError] using hneg.polynomiallyBounded_mul hpoly)
    (advantage_uniformEnsemble_le n m w adv)

end UniformHiding

end Cslib.Crypto.Homomorphic.GSW
