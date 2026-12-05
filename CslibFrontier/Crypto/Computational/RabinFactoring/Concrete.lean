/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Factoring.Concrete
public import CslibFrontier.Crypto.Computational.RabinFactoring
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.EncLen

/-!
# Concrete conditional `(t, ε)` steps for Rabin squaring and Blum integer factoring

This module packages the bidirectional reductions `Cslib.Crypto.rabinToFactor` and
`Cslib.Crypto.factorToRabin` (`CslibFrontier/Crypto/Computational/RabinFactoring.lean`) into
conditional `Game.SuccWithin` reduction steps (`Game.SuccWithin.of_reduction`) together with
encoded Rabin challenge length bounds and fixed-modulus non-vacuity checks.

Resource model and source conventions:
* **No asymptotic recovery from halting steps alone (`#5285`):** `WithinRabinTimeUpTo` and
  `WithinFactoringTimeUpTo` (`CslibFrontier/Crypto/Computational/Factoring/Concrete.lean`) bound
  transitions of a finite-control machine without bounding its installed control-table size. All
  concrete transfers below are therefore conditional reduction steps (`…_of_reduction_le`), while
  uniform strict-PPT equivalence lives in `Cslib.Crypto.rabinOneWay_of_factoringHard` and
  `Cslib.Crypto.factoringHard_of_rabinOneWay` (`RabinFactoring.lean`).
* **Native dyadic loss `3` vs. quadratic-residue loss `2`:** Katz–Lindell Definition 15.34 and
  Theorem 15.36 sample uniform quadratic residues / units and achieve loss `2`, whereas
  `rabinInversionGame` draws uniform `2 * N.bits.length`-bit words allowing nonunits and achieves
  exact loss `3` (`succProbability_rabinInversionGame_le`); Katz–Lindell Theorem 15.38 constructs a
  trapdoor permutation on quadratic residues, which is distinct.

## Main definitions

* `Cslib.Crypto.RabinFactoring.WithinRabinTimeUpTo`: scalar halting-step predicate on Rabin
  inverters up to encoded challenge length `maxLen n`.
* `Cslib.Crypto.RabinFactoring.rabinInputLenBound`: explicit non-degenerate upper bound on
  `(encModulusChallengeInput (n, (N, y))).length`.

## Main results

* `Cslib.Crypto.RabinFactoring.length_encModulusChallengeInput_le`: encoded challenge bound.
* `Cslib.Crypto.RabinFactoring.succWithin_rabinInversion_of_reduction_le`,
  `Cslib.Crypto.RabinFactoring.succWithin_factoring_of_reduction_le`: conditional concrete
  `Game.SuccWithin` reduction steps between Blum factoring and Rabin squaring inversion.
* `Cslib.Crypto.RabinFactoring.succProbability_factoringGame_constFactorizer`,
  `Cslib.Crypto.RabinFactoring.not_factoringHard_pure`: fixed-modulus non-vacuity checks.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Sections 15.5.1–15.5.2 (Definition 15.34, Theorem 15.36, Theorem 15.38).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 3.11 and Exercise 16.9(a), p. 709.
-/

public section

namespace Cslib.Crypto.RabinFactoring

open Probability Turing.MultiTapeTM Cslib.Crypto.FactoringConcrete
open scoped NNReal

/-- Scalar halting-step predicate on a Rabin inverter `A` up to encoded input bit length
`maxLen n`. Bounds transitions only, without bounding finite-control code size (`#5285`). -/
abbrev WithinRabinTimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ)
    (A : ℕ → ℕ × ℕ → ProbComp ℕ) : Prop :=
  Game.WithinTimeOnUpTo encModulusChallengeInput encNat maxLen n t
    (fun input => A input.1 input.2)

/-- Explicit non-zero upper bound on `(encModulusChallengeInput (n, (N, y))).length` when `N` and
`y` each have at most `modBits n` binary digits. -/
@[expose] def rabinInputLenBound (modBits : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * n + 3 * modBits n + 2

/-- Every `(n, (N, y))` with `N.size ≤ modBits n` and `y.size ≤ modBits n` (in particular any
residue `y < N` with `N.size ≤ modBits n`) has encoded Rabin-input length at most
`rabinInputLenBound modBits n`. -/
theorem length_encModulusChallengeInput_le (modBits : ℕ → ℕ) {n N y : ℕ}
    (hN : N.size ≤ modBits n) (hy : y.size ≤ modBits n) :
    (encModulusChallengeInput (n, (N, y))).length ≤ rabinInputLenBound modBits n := by
  unfold rabinInputLenBound
  have hlenN : (encNat N).length ≤ modBits n := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using hN
  have hleny : (encNat y).length ≤ modBits n := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using hy
  simp only [encModulusChallengeInput, length_encProd, encUnary_apply, List.length_replicate]
  omega

/-- Helper step (conditional Rabin-to-factoring reduction): given factoring security
`Game.SuccWithin (factoringGame gen) WithinFac ε_fac` and any target predicate `WithinTarget`
ensuring `WithinFac n (rFac n r) (rabinToFactor A)`, Rabin inversion succeeds with probability
at most `3 * ε_fac n (rFac n r)`. Notice that `rabinInversionGame` draws uniform
`2 * N.bits.length`-bit words (factor `3`, vs. uniform quadratic-residue loss `2` in Katz–Lindell
Theorem 15.36); for uniform strict-PPT asymptotic security see `RabinOneWay.of_factoringHard`. -/
theorem succWithin_rabinInversion_of_reduction_le
    {Res ResFac : Type*} (gen : BlumGen)
    (WithinFac : ℕ → ResFac → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop)
    {ε_fac : ℕ → ResFac → ℝ≥0}
    (hfac : Game.SuccWithin (factoringGame gen) WithinFac ε_fac)
    (rFac : ℕ → Res → ResFac)
    (WithinTarget : ℕ → Res → (ℕ → ℕ × ℕ → ProbComp ℕ) → Prop)
    (hred : ∀ n r A, WithinTarget n r A → WithinFac n (rFac n r) (rabinToFactor A)) :
    Game.SuccWithin (rabinInversionGame gen) WithinTarget
      (fun n r => 3 * ε_fac n (rFac n r)) := by
  simpa only [add_zero] using Game.SuccWithin.of_reduction hfac rabinToFactor rFac
    (fun _ _ => 3) (fun _ _ => 0) hred
    (fun n _ A _ => by simpa only [add_zero] using succProbability_rabinInversionGame_le gen A n)

/-- Helper step (conditional factoring-to-Rabin reduction): given Rabin security
`Game.SuccWithin (rabinInversionGame gen) WithinRabin ε_rabin` and any target predicate
`WithinTarget` ensuring `WithinRabin n (rRabin n r) (factorToRabin F)`, factoring succeeds with
probability at most `ε_rabin n (rRabin n r)`. For uniform strict-PPT asymptotic security see
`FactoringHard.of_rabinOneWay`. -/
theorem succWithin_factoring_of_reduction_le
    {Res ResRabin : Type*} (gen : BlumGen)
    (WithinRabin : ℕ → ResRabin → (ℕ → ℕ × ℕ → ProbComp ℕ) → Prop)
    {ε_rabin : ℕ → ResRabin → ℝ≥0}
    (hrabin : Game.SuccWithin (rabinInversionGame gen) WithinRabin ε_rabin)
    (rRabin : ℕ → Res → ResRabin)
    (WithinTarget : ℕ → Res → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop)
    (hred : ∀ n r F, WithinTarget n r F → WithinRabin n (rRabin n r) (factorToRabin F)) :
    Game.SuccWithin (factoringGame gen) WithinTarget
      (fun n r => ε_rabin n (rRabin n r)) := by
  simpa only [one_mul, add_zero] using Game.SuccWithin.of_reduction hrabin factorToRabin rRabin
    (fun _ _ => 1) (fun _ _ => 0) hred
    (fun n _ F _ => by
      simpa only [one_mul, add_zero] using succProbability_factoringGame_le gen F n)

/-- On the point-mass Blum generator `fun _ => PMF.pure desc`, `constFactorizer desc.p desc.q`
wins `factoringGame` with exact probability `1`. -/
theorem succProbability_factoringGame_constFactorizer (desc : BlumDesc) (n : ℕ) :
    Game.succProbability
      (factoringGame (fun _ => PMF.pure desc) (constFactorizer desc.p desc.q) n) = 1 := by
  rw [factoringGame_eq_modulusFactoringGame, PMF.pure_map]
  exact succProbability_modulusFactoringGame_constFactorizer desc.hp.one_lt desc.hq.one_lt n

/-- Uniform strict-PPT non-vacuity: `FactoringHard` fails on any point-mass Blum generator
`fun _ => PMF.pure desc`. -/
theorem not_factoringHard_pure (desc : BlumDesc) :
    ¬ FactoringHard (fun _ => PMF.pure desc) := by
  rw [factoringHard_iff_modulusFactoringHard, PMF.pure_map]
  exact not_modulusFactoringHard_pure desc.hp.one_lt desc.hq.one_lt

end Cslib.Crypto.RabinFactoring
