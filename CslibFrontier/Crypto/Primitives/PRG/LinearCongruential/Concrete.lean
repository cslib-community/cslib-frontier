/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.Game
public import CslibFrontier.Crypto.Primitives.PRG.LinearCongruential

/-!
# Concrete distinguishing and seed-recovery refutations for `LinearCongruential`

This module lifts the distinguishing test and exhaustive seed recovery of
`CslibFrontier.Crypto.Primitives.PRG.LinearCongruential` into `Game.IndistinguishableWithin` and
`Game.SuccWithin`, without modifying existing library modules:

* `Cslib.Crypto.PRG.LinearCongruential.not_indistinguishableWithin_of_lt`: for any resource class
  `Within` admitting `P.test` at `(n, r)` when `a.Coprime q`, `P.test` achieves exact advantage
  `1 - 1 / (⌊(q - 1) / w⌋ + 1)`, refuting any smaller `Game.IndistinguishableWithin` error.
* `Cslib.Crypto.PRG.LinearCongruential.seedRecoveryGame`,
  `Cslib.Crypto.PRG.LinearCongruential.succProbability_seedRecoveryGame_seedSearch`, and
  `Cslib.Crypto.PRG.LinearCongruential.not_succWithin_seedRecoveryGame`: concrete `Game.SuccWithin`
  refutations (`ε n r < 1`) via `P.seedSearch` for any resource class `Within` admitting
  `P.seedSearch` at `(n, r)`.

## Scope

* `computableInPolyTime_test` and `computableInPolyTime_seedSearch` in `LinearCongruential.lean`
  certify `P.test` (polynomial time in binary) and `P.seedSearch` (polynomial in `w` unary and the
  other inputs binary); here we package the resulting finite-type distinguishing and seed-recovery
  experiments into `Game.IndistinguishableWithin` and `Game.SuccWithin`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 3.7.1, pp. 70–71.
-/

public section

namespace Cslib.Crypto.PRG.LinearCongruential

open Cslib.Crypto Cslib.Probability.PMF
open scoped NNReal

/-- **Sharp LCG distinguishing refutation in `Game.IndistinguishableWithin`**: for any resource
class `Within` admitting `P.test` at `(n, r)`, when `P.a` is coprime to `P.q`, `P.test` refutes
`Game.IndistinguishableWithin` for any error below `1 - 1 / (⌊(P.q - 1) / P.w⌋ + 1)`. -/
theorem not_indistinguishableWithin_of_lt (P : LinearCongruential) [NeZero P.q]
    (ha : P.a.Coprime P.q) {Resource : Type*}
    {Within : ℕ → Resource → Adversary (Fin ((P.q - 1) / P.w + 1) × Fin P.q) → Prop}
    {n : ℕ} {r : Resource} (hA : Within n r (fun y => PMF.pure (P.test y.1 y.2)))
    {ε : ℕ → Resource → ℝ≥0}
    (hlt : (ε n r : ℝ) < 1 - 1 / (((P.q - 1) / P.w + 1 : ℕ) : ℝ)) :
    ¬ Game.IndistinguishableWithin
        (fun A (_ : ℕ) => P.generator.realExperiment A)
        (fun A (_ : ℕ) => Generator.idealExperiment A)
        Within ε := by
  intro h
  have hle := h n r (fun y => PMF.pure (P.test y.1 y.2)) hA
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game, P.advantage_generator_test ha] at hle
  linarith

/-- Seed-recovery experiment for a linear congruential generator `P`: draw a uniform seed `s < P.q`,
give the adversary three consecutive outputs `(s / w, next s / w, next (next s) / w)`, and output
`true` iff it recovers `s`. -/
@[expose] noncomputable def seedRecoveryGame (P : LinearCongruential) [NeZero P.q]
    (A : ℕ × ℕ × ℕ → ℕ) (_ : ℕ) : Game :=
  (uniformOfFintype (Fin P.q)).map fun s : Fin P.q =>
    decide (A (s.val / P.w, P.next s.val / P.w, P.next (P.next s.val) / P.w) = s.val)

/-- Under `0 < P.w` and `hshort`, `P.seedSearch` recovers every uniform seed `s < P.q` with
probability `1`. -/
theorem succProbability_seedRecoveryGame_seedSearch (P : LinearCongruential) [NeZero P.q]
    (hw : 0 < P.w)
    (hshort : ∀ d d' : ℤ, |d| < P.w → |d'| < P.w → (P.q : ℤ) ∣ P.a * d - d' → d = 0)
    (n : ℕ) :
    Game.succProbability
      (seedRecoveryGame P (fun (r₁, r₂, r₃) => P.seedSearch r₁ r₂ r₃) n) = 1 := by
  have hconst :
      (fun s : Fin P.q =>
          decide (P.seedSearch (s.val / P.w) (P.next s.val / P.w)
            (P.next (P.next s.val) / P.w) = s.val)) =
        Function.const _ true := by
    funext s
    simp only [Function.const_apply, decide_eq_true_eq]
    exact P.seedSearch_eq hw hshort s.isLt
  rw [seedRecoveryGame, hconst, PMF.map_const]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **Concrete seed-recovery `Game.SuccWithin` refutation**: under `0 < P.w` and `hshort`, for
any resource class `Within` admitting `P.seedSearch` at `(n, r)`, `P.seedSearch` succeeds with
probability `1`, refuting any `Game.SuccWithin` claim with `ε n r < 1`. -/
theorem not_succWithin_seedRecoveryGame (P : LinearCongruential) [NeZero P.q] (hw : 0 < P.w)
    (hshort : ∀ d d' : ℤ, |d| < P.w → |d'| < P.w → (P.q : ℤ) ∣ P.a * d - d' → d = 0)
    {Resource : Type*} {Within : ℕ → Resource → (ℕ × ℕ × ℕ → ℕ) → Prop}
    {n : ℕ} {r : Resource} (hA : Within n r (fun (r₁, r₂, r₃) => P.seedSearch r₁ r₂ r₃))
    {ε : ℕ → Resource → ℝ≥0} (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (seedRecoveryGame P) Within ε := by
  intro h
  have hle := h n r (fun (r₁, r₂, r₃) => P.seedSearch r₁ r₂ r₃) hA
  rw [succProbability_seedRecoveryGame_seedSearch P hw hshort n] at hle
  exact absurd hlt (not_lt.mpr hle)

end Cslib.Crypto.PRG.LinearCongruential
