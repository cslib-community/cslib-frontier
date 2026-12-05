/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.Game
public import CslibFrontier.Crypto.Primitives.PRG.ModThreeBias

/-!
# Concrete read-once distinguisher refutations for `modThreeGenerator`

This module lifts the mod-3 weight small-bias separation of
`CslibFrontier.Crypto.Primitives.PRG.ModThreeBias` into `Cslib.Crypto.Game.IndistinguishableWithin`,
without modifying existing library modules:

* `Cslib.Crypto.PRG.not_indistinguishableWithin_modThreeGenerator_of_lt`: at any length `n`,
  `modThreeTest n` (width `2 ^ 2`) refutes `Game.IndistinguishableWithin` for any error below
  `2 / 3 - 2 / (3 * 2 ^ n)`.
* `Cslib.Crypto.PRG.not_indistinguishableWithin_modThreeGenerator_family`: family-indexed
  (`n`-parameterized) concrete Goldreich Exercise 8.39 separation pairing `4 * (√3 / 2) ^ n`
  exponential small-bias with a `> 666 / 1000` width-`4` read-once break for all `n ≥ 10`.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, draft of March 2007,
  Definition 8.20, Exercise 8.39][Goldreich2007DraftR4].
-/

public section

namespace Cslib.Crypto.PRG

open Cslib.BitString Cslib.Crypto
open scoped NNReal

/-- **Sharp mod-3 read-once refutation in `Game.IndistinguishableWithin`**: at length `n`, the
width-`4` (`2 ^ 2`) read-once test `modThreeTest n` achieves advantage at least
`2 / 3 - 2 / (3 * 2 ^ n)`, refuting any smaller `Game.IndistinguishableWithin` bound at `m`. -/
theorem not_indistinguishableWithin_modThreeGenerator_of_lt (n m : ℕ) {ε : ℕ → Unit → ℝ≥0}
    (hlt : (ε m () : ℝ) < 2 / 3 - 2 / (3 * 2 ^ n)) :
    ¬ Game.IndistinguishableWithin
        (fun A (_ : ℕ) => (modThreeGenerator n).realExperiment A)
        (fun A (_ : ℕ) => Generator.idealExperiment A)
        (fun _ (_ : Unit) A => IsReadOnceTest (2 ^ 2) A) ε := by
  intro h
  have hle := h m () (modThreeTest n) (isReadOnceTest_modThreeTest n)
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game] at hle
  linarith [two_div_three_sub_le_advantage_modThreeTest n]

/-- **Family-indexed exponential small-bias vs. width-`4` read-once separation**:
`modThreeGenerator n` has exponentially decaying bias `4 * (√3 / 2) ^ n`, yet any family-level
`Game.IndistinguishableWithin` claim against width-`4` read-once programs is refuted at every
`n ≥ 10` whenever `ε n () ≤ 666 / 1000`. -/
theorem not_indistinguishableWithin_modThreeGenerator_family {n : ℕ} (hn : 10 ≤ n)
    {ε : ℕ → Unit → ℝ≥0} (hle : ε n () ≤ 666 / 1000) :
    IsSmallBias (4 * (√3 / 2) ^ n) (modThreeGenerator n).outputDist ∧
      ¬ Game.IndistinguishableWithin
          (fun (A : ∀ k, Adversary (BitString k)) k => (modThreeGenerator k).realExperiment (A k))
          (fun (A : ∀ k, Adversary (BitString k)) k => Generator.idealExperiment (A k))
          (fun k (_ : Unit) (A : ∀ m, Adversary (BitString m)) => IsReadOnceTest (2 ^ 2) (A k))
          ε := by
  refine ⟨isSmallBias_modThreeGenerator n, fun h => ?_⟩
  apply not_secure_modThreeGenerator hn
  intro A hA
  let fam : ∀ k, Adversary (BitString k) := fun k =>
    if hk : k = n then hk ▸ A else fun _ => PMF.pure false
  have hfam : IsReadOnceTest (2 ^ 2) (fam n) := by
    simpa only [fam, ↓reduceDIte] using hA
  have hadv := (h n () fam hfam).trans hle
  simpa only [fam, ↓reduceDIte, Generator.advantage_eq_game, NNReal.coe_le_coe] using hadv

end Cslib.Crypto.PRG
