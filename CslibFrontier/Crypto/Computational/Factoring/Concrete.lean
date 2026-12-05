/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Factoring
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# Concrete `(t, ε)` predicates and input bounds for integer factoring

This module provides shared concrete halting-step resource predicates (`Game.WithinTimeOnUpTo`)
and encoded input length bounds for integer factoring (`Cslib.Crypto.modulusFactoringGame` and
`Cslib.Crypto.ModulusFactoringHard` in `CslibFrontier/Crypto/Computational/Factoring.lean`),
together with a fixed-factor non-vacuity witness refuting `ModulusFactoringHard` on point-mass
composite distributions.

Resource model note (`#5285`): `WithinFactoringTimeUpTo` bounds halting steps of a realizing
finite-control machine without bounding its installed control table size, so asymptotic hardness
(`ModulusFactoringHard`) continues to quantify uniformly over `IsPPTOn`.

## Main definitions

* `Cslib.Crypto.FactoringConcrete.encFactoringInput`,
  `Cslib.Crypto.FactoringConcrete.encFactorPair`: canonical encodings for factoring inputs
  `(1^n, N)` and factor pairs `(a, b)`.
* `Cslib.Crypto.FactoringConcrete.WithinFactoringTimeUpTo`: scalar halting-step predicate on
  factoring algorithms up to encoded input bit length `maxLen n`.
* `Cslib.Crypto.FactoringConcrete.factoringInputLenBound`: non-degenerate upper bound on
  `(encFactoringInput (n, N)).length` from a modulus bit-length bound `modBits n`.
* `Cslib.Crypto.FactoringConcrete.constFactorizer`: constant factorizer returning `(p, q)`.

## Main results

* `Cslib.Crypto.FactoringConcrete.length_encFactoringInput_le`: encoded factoring input bound.
* `Cslib.Crypto.FactoringConcrete.isPPTOn_constFactorizer`,
  `Cslib.Crypto.FactoringConcrete.succProbability_modulusFactoringGame_constFactorizer`,
  `Cslib.Crypto.FactoringConcrete.not_modulusFactoringHard_pure`: uniform PPT refutation on
  fixed composite moduli.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 9.2.3, Definition 9.45.
-/

public section

namespace Cslib.Crypto.FactoringConcrete

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- Canonical encoding for a factoring adversary input `(1^n, N)`. -/
abbrev encFactoringInput : (ℕ × ℕ) ↪ List Bool :=
  encProd encUnary encNat

/-- Canonical encoding for a factoring adversary output pair `(a, b)` in binary. -/
abbrev encFactorPair : (ℕ × ℕ) ↪ List Bool :=
  encProd encNat encNat

/-- Scalar halting-step predicate on a factoring adversary `F` up to encoded input bit length
`maxLen n`. Bounds transitions only, without bounding finite-control code size (`#5285`). -/
abbrev WithinFactoringTimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) : Prop :=
  Game.WithinTimeOnUpTo encFactoringInput encFactorPair maxLen n t
    (fun input => F input.1 input.2)

/-- Explicit non-zero upper bound on `(encFactoringInput (n, N)).length` when `N` has at most
`modBits n` binary digits (`N.size ≤ modBits n`). -/
@[expose] def factoringInputLenBound (modBits : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * n + modBits n + 1

/-- Every `(n, N)` with `N.size ≤ modBits n` has encoded factoring-input length at most
`factoringInputLenBound modBits n`. -/
theorem length_encFactoringInput_le (modBits : ℕ → ℕ) {n N : ℕ}
    (hN : N.size ≤ modBits n) :
    (encFactoringInput (n, N)).length ≤ factoringInputLenBound modBits n := by
  unfold factoringInputLenBound
  have hlen : (encNat N).length ≤ modBits n := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using hN
  simp only [encFactoringInput, length_encProd, encUnary_apply, List.length_replicate]
  omega

/-- Constant non-vacuity factorizer returning `(p, q)` directly. -/
@[expose] def constFactorizer (p q : ℕ) : ℕ → ℕ → ProbComp (ℕ × ℕ) :=
  fun _ _ => pure (p, q)

/-- `constFactorizer p q` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_constFactorizer (p q : ℕ) :
    IsPPTOn encFactoringInput encFactorPair
      (fun input => constFactorizer p q input.1 input.2) := by
  unfold constFactorizer
  exact (ComputableInPolyTime.const (p, q)).isPPTOn

/-- On the point-mass modulus distribution `fun _ => PMF.pure (p * q)` with `1 < p` and `1 < q`,
`constFactorizer p q` wins `modulusFactoringGame` with exact probability `1`. -/
theorem succProbability_modulusFactoringGame_constFactorizer {p q : ℕ}
    (hp : 1 < p) (hq : 1 < q) (n : ℕ) :
    Game.succProbability
      (modulusFactoringGame (fun _ => PMF.pure (p * q)) (constFactorizer p q) n) = 1 := by
  have hgame : modulusFactoringGame (fun _ => PMF.pure (p * q)) (constFactorizer p q) n =
      PMF.pure true := by
    simp [modulusFactoringGame, constFactorizer, hp, hq]
  rw [hgame]
  simp [Game.succProbability]

/-- Uniform strict-PPT non-vacuity: `ModulusFactoringHard` fails on any point-mass composite
distribution `fun _ => PMF.pure (p * q)` (`1 < p`, `1 < q`). -/
theorem not_modulusFactoringHard_pure {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    ¬ ModulusFactoringHard (fun _ => PMF.pure (p * q)) := by
  intro hhard
  have hneg := hhard (constFactorizer p q) (isPPTOn_constFactorizer p q)
  have h1 : ∀ n, (1 : ℝ≥0) ≤
      Game.succProbability
        (modulusFactoringGame (fun _ => PMF.pure (p * q)) (constFactorizer p q) n) :=
    fun n => (succProbability_modulusFactoringGame_constFactorizer hp hq n).ge
  exact not_negligible_const one_ne_zero (negligible_of_le hneg h1)

end Cslib.Crypto.FactoringConcrete
