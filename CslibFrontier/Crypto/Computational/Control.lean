/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Negligible.Basic

/-!
# Finite-control bounds for computational distinguishers

Specializes `ControlTime.WithinControlProfile`
(`CslibFrontier.Computability.Probabilistic.ControlTime.Composition`) to
`Cslib.Crypto.Distinguisher` over `encProd encUnary encBits` (`WithinDistinguisherControl`), and
provides asymptotic recovery of `Cslib.Crypto.ComputationallyIndistinguishable` when the concrete
advantage bound is negligible along every polynomially bounded step profile
(`indistinguishable_of_controlWithin`).

Both `WithinDistinguisherControl` and `indistinguishable_of_controlWithin` are original library
infrastructure bridging `ControlTime` finite-control resources to the uniform `Distinguisher` /
`ComputationallyIndistinguishable` definitions ([BonehShoup2023], Section 3.11, Definition 3.4,
p. 82).

## Main definitions

* `Cslib.Crypto.WithinDistinguisherControl`: finite-control `ControlProfile` admissibility predicate
  for `Cslib.Crypto.Distinguisher`.

## Main results

* `Cslib.Crypto.indistinguishable_of_controlWithin`: recover uniform strict-PPT
  `ComputationallyIndistinguishable` from negligible finite-control `WithinDistinguisherControl`
  bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 3.11 (Definition 3.4, p. 82) for the underlying uniform indistinguishability notion
  (`WithinDistinguisherControl` and `indistinguishable_of_controlWithin` are original formalization
  infrastructure).
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- A `Distinguisher` runs within the finite-control profile `B` (`B.tapes`, `B.states`,
`B.profile`) on `encProd encUnary encBits (n, word)`. -/
abbrev WithinDistinguisherControl (_n : ℕ) (B : ControlProfile)
    (adversary : Distinguisher) : Prop :=
  WithinControlProfile (encProd encUnary encBits) encBool _n B fun x => adversary x.1 x.2

/-- Recover uniform strict-PPT `ComputationallyIndistinguishable` from finite-control concrete
`WithinDistinguisherControl` bounds whose error surface is negligible for every polynomially
bounded step profile (`#11120`). -/
theorem indistinguishable_of_controlWithin {left right : ℕ → PMF (List Bool)}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame (left n) (adversary n))
      (fun adversary n => distinguishingGame (right n) (adversary n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    ComputationallyIndistinguishable left right := by
  intro adversary hadversary
  obtain ⟨B, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hadversary
  exact negligible_of_le (hneg B hb) fun n => hconc n B adversary (hw n)

end Cslib.Crypto
