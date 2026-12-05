/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.Game
public import CslibFrontier.Crypto.Primitives.PRG.NextBit

/-!
# Concrete next-bit and Yao reduction bounds in `Game.IndistinguishableWithin`

This module lifts the finite-type hybrid and predictor reductions of
`CslibFrontier.Crypto.Primitives.PRG.NextBit` into `Cslib.Crypto.Game.IndistinguishableWithin`,
without modifying existing library modules:

* `Cslib.Crypto.PRG.Generator.guessingAdvantage_predictionExperiment_eq`: identifies Attack Game
  3.2's `predictionAdvantage` with `Game.guessingAdvantage`.
* `Cslib.Crypto.PRG.Generator.unpredictable_iff_indistinguishableWithin`: equates fixed-generator
  `Generator.Unpredictable` with `Game.IndistinguishableWithin` against `PMF.uniformOfFintype Bool`.
* `Cslib.Crypto.PRG.indistinguishableWithin_nextBitPredGame_of_prg`: conditional concrete Yao
  reduction with `1 * ε` prediction loss.

## Scope

* Per `#5285` and `#11120`, the conditional step helper
  `indistinguishableWithin_nextBitPredGame_of_prg` transfers `Game.IndistinguishableWithin` across
  the finite-type `predictionTest` map for arbitrary resource predicates `TestWithin` and
  `PredWithin`; meaningful computational security requires callers to instantiate resource
  predicates that charge adversary descriptions / runtime rather than transitions alone.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 3.5 (Attack Game 3.2, Theorems 3.4 and 3.6).
-/

public section

namespace Cslib.Crypto.PRG

open Cslib.Crypto Cslib.Probability.PMF
open scoped NNReal

/-- Attack Game 3.2's real-valued `predictionAdvantage` equals `Game.guessingAdvantage` on
`G.predictionExperiment i predictor`. -/
theorem Generator.guessingAdvantage_predictionExperiment_eq {Seed : Type*} [Fintype Seed]
    [Nonempty Seed] {m : ℕ} (G : Generator Seed (Fin m → Bool)) (i : Fin m)
    (predictor : Adversary (Fin i → Bool)) :
    (Game.guessingAdvantage (G.predictionExperiment i predictor) : ℝ) =
      G.predictionAdvantage i predictor := by
  rw [Game.coe_guessingAdvantage]
  dsimp only [Game.succProbability]
  rw [ENNReal.coe_toNNReal_eq_toReal, Generator.predictionAdvantage]

/-- Fixed-type `Generator.Unpredictable` at error `δ` is concrete `Game.IndistinguishableWithin`
between `G.predictionExperiment i` and a fair coin for every position `i`. -/
theorem Generator.unpredictable_iff_indistinguishableWithin {Seed : Type*} [Fintype Seed]
    [Nonempty Seed] {m : ℕ} (G : Generator Seed (Fin m → Bool))
    (Admissible : (i : Fin m) → Adversary (Fin i → Bool) → Prop) (δ : ℝ≥0) :
    G.Unpredictable Admissible δ ↔
      ∀ i : Fin m,
        Game.IndistinguishableWithin (fun pred (_ : ℕ) => G.predictionExperiment i pred)
          (fun _ _ => uniformOfFintype Bool)
          (fun _ (_ : Unit) pred => Admissible i pred) (fun _ _ => δ) := by
  constructor
  · intro h i _ _ pred hadm
    rw [← NNReal.coe_le_coe]
    change (Game.guessingAdvantage (G.predictionExperiment i pred) : ℝ) ≤ (δ : ℝ)
    rw [G.guessingAdvantage_predictionExperiment_eq]
    exact h i pred hadm
  · intro h i pred hadm
    have hle := h i 0 () pred hadm
    rw [← NNReal.coe_le_coe] at hle
    change (Game.guessingAdvantage (G.predictionExperiment i pred) : ℝ) ≤ (δ : ℝ) at hle
    rwa [G.guessingAdvantage_predictionExperiment_eq] at hle

/-- Position-indexed next-bit prediction game for a family of finite bit-string generators `G`. -/
@[expose] noncomputable def nextBitPredGame {Seed : ℕ → Type*}
    [∀ n, Fintype (Seed n)] [∀ n, Nonempty (Seed n)] {m : ℕ → ℕ}
    (G : ∀ n, Generator (Seed n) (Fin (m n) → Bool))
    (P : ∀ n, Σ i : Fin (m n), Adversary (Fin i → Bool)) (n : ℕ) : Game :=
  (G n).predictionExperiment (P n).1 (P n).2

/-- Step helper (explicitly documenting `#5285` / `#11120` finite-transfer scope): lifts concrete
PRG indistinguishability under `(TestWithin, ε)` along `mapRes` certifying `predictionTest` to
concrete next-bit unpredictability of `nextBitPredGame G` under `(PredWithin, fun n r => ε n
(mapRes n r))`. Meaningful computational security requires `TestWithin` and `PredWithin` to charge
adversary descriptions / runtime rather than transitions alone. -/
theorem indistinguishableWithin_nextBitPredGame_of_prg {Seed : ℕ → Type*}
    [∀ n, Fintype (Seed n)] [∀ n, Nonempty (Seed n)] {m : ℕ → ℕ}
    (G : ∀ n, Generator (Seed n) (Fin (m n) → Bool))
    {ResourceTest ResourcePred : Type*}
    {TestWithin : ℕ → ResourceTest → (∀ n, Adversary (Fin (m n) → Bool)) → Prop}
    {PredWithin : ℕ → ResourcePred → (∀ n, Σ i : Fin (m n), Adversary (Fin i → Bool)) → Prop}
    {ε : ℕ → ResourceTest → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun A n => (G n).realExperiment (A n))
      (fun A n => Generator.idealExperiment (A n))
      TestWithin ε)
    (mapRes : ℕ → ResourcePred → ResourceTest)
    (hwithin : ∀ n r P, PredWithin n r P →
      TestWithin n (mapRes n r) fun k => predictionTest (P k).1 (P k).2) :
    Game.IndistinguishableWithin (nextBitPredGame G)
      (fun _ _ => uniformOfFintype Bool) PredWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using
    hprg.of_reduction (fun P k => predictionTest (P k).1 (P k).2) mapRes
      (fun _ _ => 1) (fun _ _ => 0) hwithin fun n r P _ => by
        rw [← NNReal.coe_le_coe, one_mul, add_zero, ← Generator.advantage_eq_game,
          Generator.advantage_predictionTest,
          ← (G n).guessingAdvantage_predictionExperiment_eq]
        rfl

end Cslib.Crypto.PRG
