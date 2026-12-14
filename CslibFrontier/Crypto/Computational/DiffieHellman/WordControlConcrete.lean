/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Finite-control concrete bounds for word-level CDH

Provides finite-control `ControlProfile` admissibility `WithinWordCDHControl` over
`PrimeOrderGroupFamily` and asymptotic recovery `wordCDH_of_controlWithin` of
`PrimeOrderGroupFamily.WordCDH`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WithinWordCDHControl`: finite-control `ControlProfile`
  admissibility predicate for word-level CDH solvers.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.wordCDH_of_controlWithin`: asymptotic recovery of
  `PrimeOrderGroupFamily.WordCDH` from `WithinWordCDHControl` bounds negligible on polynomial step
  profiles.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

variable (F : PrimeOrderGroupFamily)

/-- A word-level CDH adversary over `F` runs within `ControlProfile` `B` on
`PrimeOrderGroupFamily.encWordCDHInput`. -/
abbrev WithinWordCDHControl (n : ℕ) (B : ControlProfile)
    (adv : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)) : Prop :=
  WithinControlProfile F.encWordCDHInput encBits n B fun x => adv x.1 x.2

/-- Recover asymptotic `PrimeOrderGroupFamily.WordCDH` from finite-control `WithinWordCDHControl`
bounds that are negligible along every polynomially bounded step profile. -/
theorem wordCDH_of_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.cdhWordGame setup) (WithinWordCDHControl F) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    F.WordCDH setup := by
  intro adv hA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg B hB) fun n => hCDH n B adv (hw n)

-- Checked input-reading non-vacuity witness for `WithinWordCDHControl`: adds the two input
-- group element words under group parameters `d`, reading all encoded inputs across every `n`.
private example :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, F.WithinWordCDHControl n B fun _ input =>
        pure (F.add (input.1, input.2.1, input.2.2)) := by
  have h : ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool × List Bool => x.2)
      F.encWordCDHInput (encProd F.encDesc (encProd encBits encBits)) := by fun_prop
  exact exists_withinControlProfile_of_isPPTOn
    (F.computableInPolyTime_add_comp h.fst' h.snd'.fst' h.snd'.snd').isPPTOn

end Cslib.Crypto.PrimeOrderGroupFamily
