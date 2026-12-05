/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.Game
public import CslibFrontier.Crypto.Primitives.PRG.ReadOnceBias

/-!
# Concrete space-bounded PRG and small-bias bounds in `Game.IndistinguishableWithin`

This module lifts the read-once branching-program results of
`CslibFrontier.Crypto.Primitives.PRG.ReadOnceBias` into `Cslib.Crypto.Game.IndistinguishableWithin`,
without modifying existing library modules:

* `Cslib.Crypto.PRG.secure_isReadOnceTest_iff_indistinguishableWithin`: identifies width-`w`
  read-once PRG security with `Game.IndistinguishableWithin`.
* `Cslib.Crypto.PRG.isSmallBias_of_indistinguishableWithin_readOnce`: any generator that is
  `ε`-indistinguishable from uniform against width-`2 ^ s` (`1 ≤ s`) read-once branching programs
  is `2 * ε`-biased (`Goldreich`, Exercise 8.38, corrected).
* `Cslib.Crypto.PRG.lt_two_pow_of_indistinguishableWithin_readOnce`: width-`2 ^ s`
  `Game.IndistinguishableWithin` with error `< 1 / 2` forces stretch `ℓ < 2 ^ k`
  (`Exercise 8.25(2)`, corrected).

## Scope

* Unlike TM transition-only predicates (`#5285` / `#11120`), `IsReadOnceTest w` restricts the
  adversary directly to read-once branching programs of width `w` (a non-uniform space-bounded
  computational model), so `isSmallBias_of_indistinguishableWithin_readOnce` and
  `lt_two_pow_of_indistinguishableWithin_readOnce` rely on that unconditional branching-program
  resource restriction rather than a TM runtime assumption.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, draft of March 2007,
  Definition 8.20, Exercises 8.25 and 8.38][Goldreich2007DraftR4].
-/

public section

namespace Cslib.Crypto.PRG

open Cslib.BitString Cslib.Crypto Cslib.Probability.PMF
open scoped NNReal

/-- Width-`w` read-once branching-program security (`Generator.Secure (IsReadOnceTest w) ε`) is
literally `Game.IndistinguishableWithin` for the width predicate `IsReadOnceTest w`. -/
theorem secure_isReadOnceTest_iff_indistinguishableWithin {Seed : Type*} [Fintype Seed]
    [Nonempty Seed] {ℓ w : ℕ} (G : Generator Seed (Fin ℓ → Bool)) (ε : ℝ≥0) :
    G.Secure (IsReadOnceTest w) ε ↔
      Game.IndistinguishableWithin (fun A (_ : ℕ) => G.realExperiment A)
        (fun A (_ : ℕ) => Generator.idealExperiment A)
        (fun _ (_ : Unit) A => IsReadOnceTest w A) (fun _ _ => ε) := by
  constructor
  · intro h _ _ A hA
    rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game]
    exact h A hA
  · intro h A hA
    rw [Generator.advantage_eq_game, NNReal.coe_le_coe]
    exact h 0 () A hA

private theorem secure_of_indistinguishableWithin_readOnce {k ℓ w : ℕ}
    {G : Generator (Fin k → Bool) (Fin ℓ → Bool)} {ε : ℕ → Unit → ℝ≥0}
    (hG : Game.IndistinguishableWithin (fun A (_ : ℕ) => G.realExperiment A)
      (fun A (_ : ℕ) => Generator.idealExperiment A)
      (fun _ (_ : Unit) A => IsReadOnceTest w A) ε) (n : ℕ) :
    G.Secure (IsReadOnceTest w) (ε n ()) := by
  intro A hA
  rw [Generator.advantage_eq_game, NNReal.coe_le_coe]
  exact hG n () A hA

/-- **Corrected Goldreich Exercise 8.38 in `Game.IndistinguishableWithin`**: if `G` is
`ε`-indistinguishable from uniform against width-`2 ^ s` (`1 ≤ s`) read-once branching programs,
then `G.outputDist` is `(2 * ε n ())`-biased for every `n`. -/
theorem isSmallBias_of_indistinguishableWithin_readOnce {k ℓ s : ℕ}
    {G : Generator (Fin k → Bool) (Fin ℓ → Bool)} {ε : ℕ → Unit → ℝ≥0} (hs : 1 ≤ s)
    (hG : Game.IndistinguishableWithin (fun A (_ : ℕ) => G.realExperiment A)
      (fun A (_ : ℕ) => Generator.idealExperiment A)
      (fun _ (_ : Unit) A => IsReadOnceTest (2 ^ s) A) ε) (n : ℕ) :
    IsSmallBias (2 * (ε n () : ℝ)) G.outputDist := by
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using
    (secure_of_indistinguishableWithin_readOnce hG n).isSmallBias hs

/-- **Corrected Goldreich Exercise 8.25(2) in `Game.IndistinguishableWithin`**: if `G` is
`ε`-indistinguishable against width-`2 ^ s` (`1 ≤ s`) read-once branching programs with
`(ε n () : ℝ) < 1 / 2` at some `n`, then `ℓ < 2 ^ k`. -/
theorem lt_two_pow_of_indistinguishableWithin_readOnce {k ℓ s : ℕ}
    {G : Generator (Fin k → Bool) (Fin ℓ → Bool)} {ε : ℕ → Unit → ℝ≥0} (hs : 1 ≤ s)
    (n : ℕ) (hε : (ε n () : ℝ) < 1 / 2)
    (hG : Game.IndistinguishableWithin (fun A (_ : ℕ) => G.realExperiment A)
      (fun A (_ : ℕ) => Generator.idealExperiment A)
      (fun _ (_ : Unit) A => IsReadOnceTest (2 ^ s) A) ε) :
    ℓ < 2 ^ k :=
  (secure_of_indistinguishableWithin_readOnce hG n).lt_two_pow hs hε

end Cslib.Crypto.PRG
