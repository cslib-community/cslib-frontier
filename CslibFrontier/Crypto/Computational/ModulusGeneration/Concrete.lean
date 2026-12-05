/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ModulusGeneration
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Retry
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.NormNum

/-!
# Concrete Security, Soundness Bounds, and Small-Bitwidth Boundaries for Modulus Generation

Resource-indexed concrete soundness and uniformity games (`Game.SuccWithin`,
`Game.IndistinguishableWithin`), asymptotic bridges, and exact finite-parameter boundary witnesses
for `CslibFrontier/Crypto/Computational/ModulusGeneration.lean`:

1. **Concrete soundness bounds**: `randomPrimeCompositeGame` achieves `Game.SuccWithin` error
   `3 * n ^ 2 / 2 ^ n` over arbitrary `{Within}` (`toOuterMeasure_randomPrime_not_prime_le`);
   `randomPrimeFailGame` achieves `nonPrimeRate n ^ (3 * n ^ 2)` globally and `2⁻ⁿ` for `n > 1`
   (`eval_randomPrime_none_le`, `eval_randomPrime_none_le_inv_two_pow`); `genModulusInvalidGame`
   achieves `2 * (nonPrimeRate n ^ (3 * n ^ 2) + 3 * n ^ 2 / 2 ^ n)` globally and
   `(6 * n ^ 2 + 2) / 2 ^ n` for `n > 1`. Each shifted family bridges cleanly to asymptotic
   `Game.Indistinguishable` (`PMF.pure false`) via `Game.SuccWithin.indistinguishable_pure_false`.
2. **Prime-output symmetry (`0` error)**: `eval_randomPrime_some_eq` gives exact `0`-advantage
   `Game.IndistinguishableWithin` between `randomPrime n` and `swapOpt p q <$> randomPrime n` for
   any `n`-bit primes `p, q` (`indistinguishableWithin_randomPrimeSwapGame`).
3. **Small-bitwidth boundary sharpness (`n = 0, 1, 2, 3`)**: at `n = 0` and `n = 1`, `randomPrime`
   and `genModulus` fail with exact probability `1` (`eval_randomPrime_zero`,
   `eval_randomPrime_one`, `eval_genModulus_one`), strictly refuting the `1 < n` bound
   `(2 ^ 1 : ℝ≥0)⁻¹ = 1 / 2` at `n = 1` over arbitrary `{Within}`; at `n = 2` every candidate is in
   `{2, 3}`, yielding exact `0`-error generation; and at `n = 3` (`{4, 5, 6, 7}`) exact
   `nonPrimeRate 3 = 2⁻¹`.

## Main definitions

* `Cslib.Crypto.nonPrimeRate`: probability in `ℝ≥0` that `primeCandidate n` is composite.
* `Cslib.Crypto.randomPrimeCompositeGame`, `Cslib.Crypto.randomPrimeFailGame`,
  `Cslib.Crypto.ValidGenModulusOut`, `Cslib.Crypto.genModulusInvalidGame`: concrete prime and
  modulus generation soundness games.
* `Cslib.Crypto.swapOpt`, `Cslib.Crypto.randomPrimeIdGame`, `Cslib.Crypto.randomPrimeSwapGame`:
  concrete conditional-uniformity symmetry games.
* `Cslib.Crypto.alwaysTrueDetector`: trivial strict PPT detector achieving exact boundary rates.

## Main results

* `Cslib.Crypto.succWithin_randomPrimeCompositeGame`,
  `Cslib.Crypto.succWithin_randomPrimeFailGame`,
  `Cslib.Crypto.succWithin_randomPrimeFailGame_shifted`,
  `Cslib.Crypto.succWithin_genModulusInvalidGame`,
  `Cslib.Crypto.succWithin_genModulusInvalidGame_shifted`: concrete `Game.SuccWithin` soundness
  bounds over arbitrary `{Within}`.
* `Cslib.Crypto.indistinguishable_randomPrimeCompositeGame`,
  `Cslib.Crypto.indistinguishable_randomPrimeFailGame_shifted`,
  `Cslib.Crypto.indistinguishable_genModulusInvalidGame_shifted`: asymptotic bridges via
  `Game.SuccWithin.indistinguishable_pure_false`.
* `Cslib.Crypto.indistinguishableWithin_randomPrimeSwapGame`: `0`-error prime-output symmetry.
* `Cslib.Crypto.eval_randomPrime_one`,
  `Cslib.Crypto.not_succWithin_randomPrimeFailGame_one_inv_two`,
  `Cslib.Crypto.nonPrimeRate_three`: small-bitwidth sharpness refutations and exact finite
  evaluations.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section Helpers

/-- Probability in `ℝ≥0` that a uniform `n`-bit candidate from `primeCandidate n` is not prime.
-/
@[expose] noncomputable def nonPrimeRate (n : ℕ) : ℝ≥0 :=
  ((ProbComp.eval (primeCandidate n)).toOuterMeasure {p | ¬ p.Prime}).toNNReal

theorem coe_nonPrimeRate (n : ℕ) :
    (nonPrimeRate n : ℝ≥0∞) = (ProbComp.eval (primeCandidate n)).toOuterMeasure {p | ¬ p.Prime} :=
  ENNReal.coe_toNNReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
        (by simp [PMF.toOuterMeasure_apply])))

private theorem negligible_poly_mul_inv_two_pow (c : ℕ) :
    Negligible fun n => (c : ℝ≥0) * n ^ 2 / 2 ^ n := by
  have hbase : Negligible fun n : ℕ => (2 ^ n : ℝ≥0)⁻¹ := by
    simpa only [one_div, inv_pow] using negligible_geometric (ratio := 2⁻¹) (by norm_num)
  have hpoly : PolynomiallyBounded fun n : ℕ => c * n ^ 2 :=
    (PolynomiallyBounded.const c).mul (PolynomiallyBounded.id.pow 2)
  simpa only [div_eq_mul_inv, Nat.cast_mul, Nat.cast_pow] using hbase.polynomiallyBounded_mul hpoly

end Helpers

section SoundnessGames

/-- Concrete composite-output game for `randomPrime`: succeeds only if `randomPrime n` returns
`some p` that is not prime and `A` accepts `some p`. -/
@[expose] noncomputable def randomPrimeCompositeGame
    (A : Option ℕ → ProbComp Bool) (n : ℕ) : Game := do
  let found ← ProbComp.eval (randomPrime n)
  match found with
  | some p => if p.Prime then pure false else ProbComp.eval (A (some p))
  | none => pure false

/-- Concrete failure-event game for `randomPrime`: succeeds only if `randomPrime n` returns `none`
and `A n` returns `true`. -/
@[expose] noncomputable def randomPrimeFailGame (A : ℕ → ProbComp Bool) (n : ℕ) : Game := do
  let found ← ProbComp.eval (randomPrime n)
  match found with
  | none => ProbComp.eval (A n)
  | some _ => pure false

/-- Predicate characterizing valid `(p * q, p, q)` outputs for `n`-bit primes `p` and `q`. -/
@[expose] def ValidGenModulusOut (n : ℕ) : Option (ℕ × ℕ × ℕ) → Prop
  | some (N, p, q) =>
      N = p * q ∧ p.Prime ∧ q.Prime ∧
        2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n
  | none => False

/-- Concrete invalid-output game for `genModulus`: succeeds only if `genModulus n` fails to emit a
valid `n`-bit RSA triple and `A` returns `true`. -/
@[expose] noncomputable def genModulusInvalidGame
    (A : Option (ℕ × ℕ × ℕ) → ProbComp Bool) (n : ℕ) : Game := do
  let out ← ProbComp.eval (genModulus n)
  match out with
  | some (N, p, q) =>
      if N = p * q ∧ p.Prime ∧ q.Prime ∧
          2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n then
        pure false
      else
        ProbComp.eval (A (some (N, p, q)))
  | none => ProbComp.eval (A none)

private theorem succProbability_randomPrimeCompositeGame_le (A : Option ℕ → ProbComp Bool) (n : ℕ) :
    Game.succProbability (randomPrimeCompositeGame A n) ≤ (3 * n ^ 2 : ℝ≥0) / 2 ^ n := by
  have htrue : randomPrimeCompositeGame A n true ≤ (3 * n ^ 2 : ℝ≥0∞) * (2 ^ n)⁻¹ := by
    calc randomPrimeCompositeGame A n true
        ≤ (ProbComp.eval (randomPrime n)).toOuterMeasure
            {found | ∃ p, found = some p ∧ ¬ p.Prime} := by
          simp only [randomPrimeCompositeGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.bind_apply, PMF.toOuterMeasure_apply]
          refine tsum_le_tsum fun found => ?_
          rcases found with _ | p
          · simp
          · by_cases hp : p.Prime
            · simp [hp]
            · simp only [hp, ↓reduceIte, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
                not_false_eq_true, Set.indicator_of_mem]
              exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
      _ ≤ 3 * n ^ 2 * (2 ^ n)⁻¹ := toOuterMeasure_randomPrime_not_prime_le n
  have hcoe : randomPrimeCompositeGame A n true ≤ (((3 * n ^ 2 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    refine htrue.trans_eq ?_
    rw [ENNReal.coe_div (by positivity)]
    push_cast
    rw [div_eq_mul_inv]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hcoe).trans_eq (ENNReal.toNNReal_coe _)

/-- **Concrete composite-output soundness bound**: over any `Resource` and `Within`,
`randomPrimeCompositeGame` succeeds with probability at most `3 * n ^ 2 / 2 ^ n`. -/
theorem succWithin_randomPrimeCompositeGame {Resource : Type*}
    (Within : ℕ → Resource → (Option ℕ → ProbComp Bool) → Prop) :
    Game.SuccWithin randomPrimeCompositeGame Within
      (fun n _ => (3 * n ^ 2 : ℝ≥0) / 2 ^ n) :=
  fun n _ A _ => succProbability_randomPrimeCompositeGame_le A n

/-- **Asymptotic composite-output bridge**: via `Game.SuccWithin.indistinguishable_pure_false`,
`randomPrimeCompositeGame` is indistinguishable from `PMF.pure false` against arbitrary tests. -/
theorem indistinguishable_randomPrimeCompositeGame :
    Game.Indistinguishable randomPrimeCompositeGame (fun _ _ => PMF.pure false)
      (fun _ : Option ℕ → ProbComp Bool => True) :=
  Game.SuccWithin.indistinguishable_pure_false (Resource := Unit)
    (Within := fun _ _ _ => True) (fun _ => True)
    (succWithin_randomPrimeCompositeGame _)
    (fun _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩)
    (fun _ _ => by simpa only [Nat.cast_ofNat] using negligible_poly_mul_inv_two_pow 3)

private theorem succProbability_randomPrimeFailGame_le_of_none (A : ℕ → ProbComp Bool)
    {n : ℕ} {p : ℝ≥0} (h : ProbComp.eval (randomPrime n) none ≤ (p : ℝ≥0∞)) :
    Game.succProbability (randomPrimeFailGame A n) ≤ p := by
  have htrue : randomPrimeFailGame A n true ≤ (p : ℝ≥0∞) := by
    calc randomPrimeFailGame A n true
        ≤ ProbComp.eval (randomPrime n) none := by
          simp only [randomPrimeFailGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.bind_apply]
          rw [tsum_eq_single none]
          · exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
          · intro found hfound
            cases found
            · exact (hfound rfl).elim
            · simp
      _ ≤ (p : ℝ≥0∞) := h
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top htrue).trans_eq (ENNReal.toNNReal_coe _)

private theorem succProbability_randomPrimeFailGame_le (A : ℕ → ProbComp Bool) (n : ℕ) :
    Game.succProbability (randomPrimeFailGame A n) ≤ nonPrimeRate n ^ (3 * n ^ 2) :=
  succProbability_randomPrimeFailGame_le_of_none A <|
    (eval_randomPrime_none_le n).trans_eq <| by rw [ENNReal.coe_pow, coe_nonPrimeRate]

/-- **Concrete `randomPrime` failure bound**: over any `Resource` and `Within`,
`randomPrimeFailGame` succeeds with probability at most `nonPrimeRate n ^ (3 * n ^ 2)`. -/
theorem succWithin_randomPrimeFailGame {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ProbComp Bool) → Prop) :
    Game.SuccWithin randomPrimeFailGame Within
      (fun n _ => nonPrimeRate n ^ (3 * n ^ 2)) :=
  fun n _ A _ => succProbability_randomPrimeFailGame_le A n

/-- **Concrete `2⁻ⁿ` failure bound for `1 < n`**: `randomPrimeFailGame A n` succeeds with
probability at most `(2 ^ n : ℝ≥0)⁻¹`. -/
theorem succProbability_randomPrimeFailGame_le_inv_two_pow (A : ℕ → ProbComp Bool) {n : ℕ}
    (hn : 1 < n) :
    Game.succProbability (randomPrimeFailGame A n) ≤ (2 ^ n : ℝ≥0)⁻¹ :=
  succProbability_randomPrimeFailGame_le_of_none A <|
    (eval_randomPrime_none_le_inv_two_pow hn).trans_eq (by simp)

/-- **Shifted concrete `2⁻⁽ᵐ⁺²⁾` failure bound**: for all `m : ℕ` (`n = m + 2 > 1`) and any
`Within`, `randomPrimeFailGame A (m + 2)` succeeds with probability at most `(2 ^ (m + 2))⁻¹`. -/
theorem succWithin_randomPrimeFailGame_shifted {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ProbComp Bool) → Prop) :
    Game.SuccWithin (fun A m => randomPrimeFailGame A (m + 2)) Within
      (fun m _ => (2 ^ (m + 2) : ℝ≥0)⁻¹) :=
  fun m _ A _ => succProbability_randomPrimeFailGame_le_inv_two_pow A (by omega)

/-- **Asymptotic `randomPrime` failure bridge**: for `n = m + 2 > 1`, `randomPrimeFailGame` is
asymptotically indistinguishable from `PMF.pure false` via
`Game.SuccWithin.indistinguishable_pure_false`. -/
theorem indistinguishable_randomPrimeFailGame_shifted :
    Game.Indistinguishable (fun A m => randomPrimeFailGame A (m + 2))
      (fun _ _ => PMF.pure false) (fun _ : ℕ → ProbComp Bool => True) := by
  refine Game.SuccWithin.indistinguishable_pure_false (Resource := Unit)
    (Within := fun _ _ _ => True) (fun _ => True)
    (succWithin_randomPrimeFailGame_shifted _)
    (fun _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩) (fun _ _ => ?_)
  have hbase : Negligible fun m : ℕ => (2 ^ m : ℝ≥0)⁻¹ := by
    simpa only [one_div, inv_pow] using negligible_geometric (ratio := 2⁻¹) (by norm_num)
  exact negligible_of_le hbase fun m => by
    gcongr
    exacts [by norm_num, by omega]

private theorem succProbability_genModulusInvalidGame_le_of_outer
    (A : Option (ℕ × ℕ × ℕ) → ProbComp Bool) {n : ℕ} {p : ℝ≥0}
    (h : (ProbComp.eval (genModulus n)).toOuterMeasure
        {out | ¬ ∃ p q, out = some (p * q, p, q) ∧ p.Prime ∧ q.Prime ∧
          2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n} ≤ (p : ℝ≥0∞)) :
    Game.succProbability (genModulusInvalidGame A n) ≤ p := by
  have htrue : genModulusInvalidGame A n true ≤ (p : ℝ≥0∞) := by
    calc genModulusInvalidGame A n true
        ≤ (ProbComp.eval (genModulus n)).toOuterMeasure
            {out | ¬ ∃ p q, out = some (p * q, p, q) ∧ p.Prime ∧ q.Prime ∧
              2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n} := by
          simp only [genModulusInvalidGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.bind_apply, PMF.toOuterMeasure_apply]
          refine tsum_le_tsum fun out => ?_
          rcases out with _ | ⟨N, p, q⟩
          · simp [mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)]
          · by_cases hvalid : N = p * q ∧ p.Prime ∧ q.Prime ∧
                2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n
            · simp [hvalid]
            · have hnot : ¬ ∃ p' q', some (N, p, q) = some (p' * q', p', q') ∧
                  p'.Prime ∧ q'.Prime ∧ 2 ^ (n - 1) ≤ p' ∧ p' < 2 ^ n ∧
                  2 ^ (n - 1) ≤ q' ∧ q' < 2 ^ n := by
                rintro ⟨p', q', hEq, hrest⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hEq
                rcases hEq with ⟨rfl, rfl, rfl⟩
                exact hvalid ⟨rfl, hrest⟩
              simp only [hvalid, ↓reduceIte, Set.mem_ofPred_eq, hnot, not_false_eq_true,
                Set.indicator_of_mem]
              exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
      _ ≤ (p : ℝ≥0∞) := h
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top htrue).trans_eq (ENNReal.toNNReal_coe _)

private theorem succProbability_genModulusInvalidGame_le
    (A : Option (ℕ × ℕ × ℕ) → ProbComp Bool) (n : ℕ) :
    Game.succProbability (genModulusInvalidGame A n) ≤
      2 * (nonPrimeRate n ^ (3 * n ^ 2) + (3 * n ^ 2 : ℝ≥0) / 2 ^ n) :=
  succProbability_genModulusInvalidGame_le_of_outer A <|
    (toOuterMeasure_genModulus_invalid_le n).trans_eq <| by
      push_cast
      rw [coe_nonPrimeRate, div_eq_mul_inv]

/-- **Concrete `genModulus` soundness bound**: over any `Within`, `genModulusInvalidGame`
succeeds with probability at most `2 * (nonPrimeRate n ^ (3 * n ^ 2) + 3 * n ^ 2 / 2 ^ n)`. -/
theorem succWithin_genModulusInvalidGame {Resource : Type*}
    (Within : ℕ → Resource → (Option (ℕ × ℕ × ℕ) → ProbComp Bool) → Prop) :
    Game.SuccWithin genModulusInvalidGame Within
      (fun n _ => 2 * (nonPrimeRate n ^ (3 * n ^ 2) + (3 * n ^ 2 : ℝ≥0) / 2 ^ n)) :=
  fun n _ A _ => succProbability_genModulusInvalidGame_le A n

/-- **Concrete `(6 n² + 2) 2⁻ⁿ` invalid-modulus bound for `1 < n`**. -/
theorem succProbability_genModulusInvalidGame_le_inv_two_pow
    (A : Option (ℕ × ℕ × ℕ) → ProbComp Bool) {n : ℕ} (hn : 1 < n) :
    Game.succProbability (genModulusInvalidGame A n) ≤ (6 * n ^ 2 + 2 : ℝ≥0) / 2 ^ n :=
  succProbability_genModulusInvalidGame_le_of_outer A <|
    (toOuterMeasure_genModulus_invalid_le_inv_two_pow hn).trans_eq <| by
      rw [ENNReal.coe_div (by positivity)]
      push_cast
      rw [div_eq_mul_inv]

/-- **Shifted concrete `(6 * (m + 2)² + 2) 2⁻⁽ᵐ⁺²⁾` bound for `genModulusInvalidGame`**. -/
theorem succWithin_genModulusInvalidGame_shifted {Resource : Type*}
    (Within : ℕ → Resource → (Option (ℕ × ℕ × ℕ) → ProbComp Bool) → Prop) :
    Game.SuccWithin (fun A m => genModulusInvalidGame A (m + 2)) Within
      (fun m _ => (6 * (m + 2) ^ 2 + 2 : ℝ≥0) / 2 ^ (m + 2)) :=
  fun m _ A _ => (succProbability_genModulusInvalidGame_le_inv_two_pow A (n := m + 2)
    (by omega)).trans_eq (by push_cast; rfl)

/-- **Asymptotic `genModulus` soundness bridge**: for `n = m + 2 > 1`,
`genModulusInvalidGame` is asymptotically indistinguishable from `PMF.pure false`. -/
theorem indistinguishable_genModulusInvalidGame_shifted :
    Game.Indistinguishable (fun A m => genModulusInvalidGame A (m + 2))
      (fun _ _ => PMF.pure false) (fun _ : Option (ℕ × ℕ × ℕ) → ProbComp Bool => True) := by
  refine Game.SuccWithin.indistinguishable_pure_false (Resource := Unit)
    (Within := fun _ _ _ => True) (fun _ => True)
    (succWithin_genModulusInvalidGame_shifted _)
    (fun _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩) (fun _ _ => ?_)
  have hbase : Negligible fun m : ℕ => (2 ^ m : ℝ≥0)⁻¹ := by
    simpa only [one_div, inv_pow] using negligible_geometric (ratio := 2⁻¹) (by norm_num)
  have hpoly : PolynomiallyBounded fun m : ℕ => 6 * (m + 2) ^ 2 + 2 :=
    ((PolynomiallyBounded.const 6).mul
      ((PolynomiallyBounded.id.add (.const 2)).pow 2)).add (.const 2)
  refine negligible_of_le (hbase.polynomiallyBounded_mul hpoly) fun m => ?_
  rw [div_eq_mul_inv]
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

end SoundnessGames

section PrimeUniformitySymmetry

/-- Involution swapping `some p` and `some q` while leaving every other `Option ℕ` fixed. -/
@[expose] def swapOpt (p q : ℕ) : Option ℕ → Option ℕ
  | some r => if r = p then some q else if r = q then some p else some r
  | none => none

/-- Original `randomPrime` experiment for conditional-uniformity testing. -/
@[expose] noncomputable def randomPrimeIdGame (D : Option ℕ → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (randomPrime n) >>= fun found => ProbComp.eval (D found)

/-- Swapped `randomPrime` experiment exchanging `some p` and `some q`. -/
@[expose] noncomputable def randomPrimeSwapGame (p q : ℕ)
    (D : Option ℕ → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (randomPrime n) >>= fun found => ProbComp.eval (D (swapOpt p q found))

private theorem map_swapOpt_eval_randomPrime {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp_low : 2 ^ (n - 1) ≤ p) (hp_high : p < 2 ^ n)
    (hq_low : 2 ^ (n - 1) ≤ q) (hq_high : q < 2 ^ n) :
    (ProbComp.eval (randomPrime n)).map (swapOpt p q) = ProbComp.eval (randomPrime n) := by
  have hinv : Function.Involutive (swapOpt p q) := by
    intro x
    rcases x with _ | r
    · rfl
    · by_cases h1 : r = p
      · subst h1
        simp [swapOpt]
      · by_cases h2 : r = q
        · subst h2
          simp [swapOpt, h1]
        · simp [swapOpt, h1, h2]
  ext x
  rw [PMF.map_apply, tsum_eq_single (swapOpt p q x)]
  · rw [hinv x]
    simp only [↓reduceIte]
    rcases x with _ | r
    · rfl
    · dsimp only [swapOpt]
      by_cases hrp : r = p
      · subst hrp
        simp only [↓reduceIte]
        exact (eval_randomPrime_some_eq hp hq hp_low hp_high hq_low hq_high).symm
      · by_cases hrq : r = q
        · subst hrq
          simp only [hrp, ↓reduceIte]
          exact eval_randomPrime_some_eq hp hq hp_low hp_high hq_low hq_high
        · simp only [hrp, hrq, ↓reduceIte]
  · intro y hy
    rcases eq_or_ne (swapOpt p q y) x with rfl | hne
    · exact (hy (hinv y).symm).elim
    · simp [Ne.symm hne]

/-- **Exact `0`-error prime-output symmetry**: for any `n`-bit primes `p` and `q`, swapping
`some p` and `some q` yields `0` distinguishing advantage over arbitrary `{Within}`. -/
theorem indistinguishableWithin_randomPrimeSwapGame {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp_low : 2 ^ (n - 1) ≤ p) (hp_high : p < 2 ^ n)
    (hq_low : 2 ^ (n - 1) ≤ q) (hq_high : q < 2 ^ n)
    {Resource : Type*} (Within : ℕ → Resource → (Option ℕ → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (fun D _ => randomPrimeIdGame D n)
      (fun D _ => randomPrimeSwapGame p q D n) Within (fun _ _ => 0) := by
  intro _ _ D _
  have hswap : randomPrimeSwapGame p q D n = randomPrimeIdGame D n := by
    have hmap := congrArg (fun μ : PMF (Option ℕ) => μ.bind fun out => ProbComp.eval (D out))
      (map_swapOpt_eval_randomPrime hp hq hp_low hp_high hq_low hq_high)
    simpa only [randomPrimeSwapGame, randomPrimeIdGame, PMF.monad_bind_eq_bind, PMF.bind_map,
      Function.comp_def] using hmap
  change Game.advantage (randomPrimeIdGame D n) (randomPrimeSwapGame p q D n) ≤ 0
  rw [hswap, Game.advantage_self]

end PrimeUniformitySymmetry

section SmallBitwidthBoundaries

/-- Trivial deterministic strict PPT detector always outputting `true`. -/
@[expose] def alwaysTrueDetector {α : Type} (_ : α) : ProbComp Bool := pure true

/-- `alwaysTrueDetector` is uniform strict PPT on any polynomial encoding. -/
theorem isPPTOn_alwaysTrueDetector {α : Type} (enc : α ↪ List Bool) :
    IsPPTOn enc encBool (alwaysTrueDetector (α := α)) :=
  (ComputableInPolyTime.const true).isPPTOn

/-- At bitwidth `n = 0`, `randomPrime 0` performs `0` retries and returns `none` with certainty.
-/
theorem eval_randomPrime_zero : ProbComp.eval (randomPrime 0) = PMF.pure none := by
  simp [randomPrime, ProbComp.eval_pure]

/-- At bitwidth `n = 0`, `genModulus 0` returns `none` with certainty. -/
theorem eval_genModulus_zero : ProbComp.eval (genModulus 0) = PMF.pure none := by
  simp [genModulus, eval_randomPrime_zero, ProbComp.eval_bind]

/-- At bitwidth `n = 1`, `primeCandidate 1` puts mass `1` on `1` (which is not prime). -/
theorem eval_primeCandidate_one : ProbComp.eval (primeCandidate 1) = PMF.pure 1 := by
  simp only [primeCandidate, Nat.sub_self, BitString.eval_sampleList, BitString.uniformList_zero,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, List.nil_append]
  rfl

/-- At bitwidth `n = 1`, `nonPrimeRate 1 = 1` since `primeCandidate 1` only outputs `1`. -/
theorem nonPrimeRate_one : nonPrimeRate 1 = 1 := by
  rw [← ENNReal.coe_inj, coe_nonPrimeRate, eval_primeCandidate_one, PMF.toOuterMeasure_pure_apply]
  simp [Nat.not_prime_one]

/-- At bitwidth `n = 1`, Miller–Rabin rejects `1` with probability `1`. -/
theorem eval_millerRabinRound_one : ProbComp.eval (millerRabinRound 1) = PMF.pure false := by
  have hver (coins : List Bool) : Complexity.MillerRabin.verifier (1, coins) = true := by
    simp [Complexity.MillerRabin.verifier]
  simp only [millerRabinRound, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
  have hconst :
      (fun coins : List Bool => PMF.pure (!Complexity.MillerRabin.verifier (1, coins))) =
        fun _ => PMF.pure false := funext fun coins => by simp [hver coins]
  rw [hconst, PMF.bind_const]

/-- At bitwidth `n = 1`, `primeAttempt 1` outputs `(1, false)` with probability `1`. -/
private theorem eval_primeAttempt_one : ProbComp.eval (primeAttempt 1) = PMF.pure (1, false) := by
  have hrep : ProbComp.eval (OracleComp.replicate 1 (millerRabinRound 1)) = PMF.pure [false] := by
    simp only [OracleComp.replicate_succ, OracleComp.replicate_zero, ProbComp.eval_bind,
      eval_millerRabinRound_one, PMF.pure_bind]
    rfl
  simp only [primeAttempt, millerRabinTest, ProbComp.eval_bind, ProbComp.eval_pure,
    eval_primeCandidate_one, hrep, PMF.pure_bind]
  rfl

/-- **Exact `n = 1` failure witness**: `randomPrime 1` returns `none` with probability `1`,
showing the `1 < n` hypothesis of `eval_randomPrime_none_le_inv_two_pow` is sharp. -/
theorem eval_randomPrime_one : ProbComp.eval (randomPrime 1) = PMF.pure none := by
  have hnone : ProbComp.eval (randomPrime 1) none = 1 := by
    have hpre : (fun found : Option (ℕ × Bool) => found.map Prod.fst) ⁻¹' {none} = {none} := by
      ext found
      cases found <;> simp
    have hretry :
        ProbComp.eval (OracleComp.retry (fun attempt : ℕ × Bool => attempt.2 = true)
            (primeAttempt 1) (3 * 1 ^ 2)) none = 1 := by
      rw [ProbComp.eval_eq_evalWith, OracleComp.evalWith_retry_none, ← ProbComp.eval_eq_evalWith,
        eval_primeAttempt_one, PMF.toOuterMeasure_pure_apply]
      simp
    have hmap : ProbComp.eval (randomPrime 1) =
        (ProbComp.eval (OracleComp.retry (fun attempt : ℕ × Bool => attempt.2 = true)
          (primeAttempt 1) (3 * 1 ^ 2))).map fun found => found.map Prod.fst := by
      simp only [randomPrime, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
    rw [← PMF.toOuterMeasure_apply_singleton, hmap, PMF.toOuterMeasure_map_apply, hpre,
      PMF.toOuterMeasure_apply_singleton, hretry]
  have hsupp : (ProbComp.eval (randomPrime 1)).support = {none} :=
    (PMF.apply_eq_one_iff _ _).mp hnone
  ext x
  cases x with
  | none => simp [hnone]
  | some q =>
    have hns : some q ∉ (ProbComp.eval (randomPrime 1)).support := by rw [hsupp]; simp
    exact ((PMF.apply_eq_zero_iff _ _).2 hns).trans (by simp)

/-- At bitwidth `n = 1`, `genModulus 1` returns `none` with probability `1`. -/
theorem eval_genModulus_one : ProbComp.eval (genModulus 1) = PMF.pure none := by
  simp [genModulus, eval_randomPrime_one, ProbComp.eval_bind]

/-- `alwaysTrueDetector` succeeds with exact probability `1` in `randomPrimeFailGame` at
`n = 0` and `n = 1`. -/
theorem succProbability_randomPrimeFailGame_zero_one :
    Game.succProbability (randomPrimeFailGame alwaysTrueDetector 0) = 1 ∧
    Game.succProbability (randomPrimeFailGame alwaysTrueDetector 1) = 1 := by
  have h0 : randomPrimeFailGame alwaysTrueDetector 0 = PMF.pure true := by
    simp [randomPrimeFailGame, eval_randomPrime_zero, alwaysTrueDetector, ProbComp.eval_pure]
  have h1 : randomPrimeFailGame alwaysTrueDetector 1 = PMF.pure true := by
    simp [randomPrimeFailGame, eval_randomPrime_one, alwaysTrueDetector, ProbComp.eval_pure]
  simp [h0, h1, Game.succProbability]

/-- **Sharpness of `1 < n` for `randomPrimeFailGame`**: at `n = 1`, `(2 ^ 1 : ℝ≥0)⁻¹ = 1 / 2`
(and every `ε 1 res < 1`) is refuted over any `Within` admitting `alwaysTrueDetector`. -/
theorem not_succWithin_randomPrimeFailGame_one_inv_two {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {res : Resource}
    (hA : Within 1 res alwaysTrueDetector) (hε : ε 1 res < 1) :
    ¬ Game.SuccWithin randomPrimeFailGame Within ε := by
  intro hsucc
  have hle := hsucc 1 res alwaysTrueDetector hA
  rw [succProbability_randomPrimeFailGame_zero_one.2] at hle
  exact not_lt_of_ge hle hε

/-- Corollary refuting `fun n _ => (2 ^ n : ℝ≥0)⁻¹` directly at `n = 1` for
`randomPrimeFailGame`. -/
theorem not_succWithin_randomPrimeFailGame_inv_two_pow {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp Bool) → Prop}
    {res : Resource} (hA : Within 1 res alwaysTrueDetector) :
    ¬ Game.SuccWithin randomPrimeFailGame Within (fun n _ => (2 ^ n : ℝ≥0)⁻¹) :=
  not_succWithin_randomPrimeFailGame_one_inv_two hA (by norm_num)

/-- **Sharp `n = 1` invalid-modulus refutation**: over any `Within` admitting
`alwaysTrueDetector`, `genModulusInvalidGame` achieves `1` at `n = 1` and refutes every
`ε 1 res < 1`. -/
theorem not_succWithin_genModulusInvalidGame_one {Resource : Type*}
    {Within : ℕ → Resource → (Option (ℕ × ℕ × ℕ) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {res : Resource}
    (hA : Within 1 res alwaysTrueDetector) (hε : ε 1 res < 1) :
    ¬ Game.SuccWithin genModulusInvalidGame Within ε := by
  intro hsucc
  have h1 : genModulusInvalidGame alwaysTrueDetector 1 = PMF.pure true := by
    simp [genModulusInvalidGame, eval_genModulus_one, alwaysTrueDetector, ProbComp.eval_pure]
  have hle := hsucc 1 res alwaysTrueDetector hA
  rw [h1] at hle
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle hε

/-- At bitwidth `n = 2`, every candidate in `(primeCandidate 2).support` is prime (`2` or `3`),
so `nonPrimeRate 2 = 0`. -/
theorem nonPrimeRate_two : nonPrimeRate 2 = 0 := by
  have hzero : (ProbComp.eval (primeCandidate 2)).toOuterMeasure {p | ¬ p.Prime} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro p hp_supp hp_not
    have hbits := mem_support_primeCandidate (by norm_num) hp_supp
    have hp23 : p = 2 ∨ p = 3 := by omega
    rcases hp23 with rfl | rfl
    · exact hp_not (by decide)
    · exact hp_not (by decide)
  rw [nonPrimeRate, hzero, ENNReal.toNNReal_zero]

/-- At bitwidth `n = 2`, `randomPrime 2` fails with exact probability `0` and never emits a
composite number. -/
theorem eval_randomPrime_two_exact :
    ProbComp.eval (randomPrime 2) none = 0 ∧
    (ProbComp.eval (randomPrime 2)).toOuterMeasure
      {found | ∃ p, found = some p ∧ ¬ p.Prime} = 0 := by
  have hnone : ProbComp.eval (randomPrime 2) none = 0 := by
    have hle := eval_randomPrime_none_le 2
    have hrate : (ProbComp.eval (primeCandidate 2)).toOuterMeasure {p | ¬ p.Prime} = 0 := by
      rw [← coe_nonPrimeRate, nonPrimeRate_two, ENNReal.coe_zero]
    rw [hrate, zero_pow (by norm_num)] at hle
    exact le_antisymm hle zero_le
  have hcomp :
      (ProbComp.eval (randomPrime 2)).toOuterMeasure
        {found | ∃ p, found = some p ∧ ¬ p.Prime} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    rintro found hp_supp ⟨p, rfl, hp_not⟩
    have hbits := mem_support_randomPrime hp_supp
    have hp23 : p = 2 ∨ p = 3 := by omega
    rcases hp23 with rfl | rfl
    · exact hp_not (by decide)
    · exact hp_not (by decide)
  exact ⟨hnone, hcomp⟩

private theorem support_randomPrime_two {found : Option ℕ}
    (hsupp : found ∈ (ProbComp.eval (randomPrime 2)).support) :
    ∃ p, found = some p ∧ p.Prime ∧ 2 ^ (2 - 1) ≤ p ∧ p < 2 ^ 2 := by
  rcases found with _ | p
  · rw [PMF.mem_support_iff] at hsupp
    exact (hsupp eval_randomPrime_two_exact.1).elim
  · have hbits := mem_support_randomPrime hsupp
    have hp23 : p = 2 ∨ p = 3 := by omega
    rcases hp23 with rfl | rfl
    · exact ⟨2, rfl, by decide, hbits.1, hbits.2⟩
    · exact ⟨3, rfl, by decide, hbits.1, hbits.2⟩

private theorem genModulus_two_valid_on_support {out : Option (ℕ × ℕ × ℕ)}
    (hout : out ∈ (ProbComp.eval (genModulus 2)).support) : ValidGenModulusOut 2 out := by
  simp only [genModulus, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hout
  obtain ⟨first, hf, second, hs, rfl⟩ := hout
  obtain ⟨p, rfl, hp, hp1, hp2⟩ := support_randomPrime_two hf
  obtain ⟨q, rfl, hq, hq1, hq2⟩ := support_randomPrime_two hs
  exact ⟨rfl, hp, hq, hp1, hp2, hq1, hq2⟩

private theorem randomPrimeCompositeGame_two_eq_pure_false (A : Option ℕ → ProbComp Bool) :
    randomPrimeCompositeGame A 2 = PMF.pure false := by
  ext b
  simp only [randomPrimeCompositeGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_apply]
  have htsum :
      (∑' found : Option ℕ, ProbComp.eval (randomPrime 2) found *
          (match found with
          | some p => if p.Prime then PMF.pure false else ProbComp.eval (A (some p))
          | none => PMF.pure false) b) =
        ∑' found : Option ℕ, ProbComp.eval (randomPrime 2) found * PMF.pure false b := by
    refine tsum_congr fun found => ?_
    by_cases hsupp : found ∈ (ProbComp.eval (randomPrime 2)).support
    · obtain ⟨p, rfl, hp, _, _⟩ := support_randomPrime_two hsupp
      simp [hp]
    · have h0' : ProbComp.eval (randomPrime 2) found = 0 := (PMF.apply_eq_zero_iff _ _).2 hsupp
      simp [h0']
  rw [htsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem genModulusInvalidGame_two_eq_pure_false
    (A : Option (ℕ × ℕ × ℕ) → ProbComp Bool) :
    genModulusInvalidGame A 2 = PMF.pure false := by
  ext b
  simp only [genModulusInvalidGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_apply]
  have htsum :
      (∑' out : Option (ℕ × ℕ × ℕ), ProbComp.eval (genModulus 2) out *
          (match out with
          | some (N, p, q) =>
              if N = p * q ∧ p.Prime ∧ q.Prime ∧
                  2 ^ (2 - 1) ≤ p ∧ p < 2 ^ 2 ∧ 2 ^ (2 - 1) ≤ q ∧ q < 2 ^ 2 then
                PMF.pure false
              else
                ProbComp.eval (A (some (N, p, q)))
          | none => ProbComp.eval (A none)) b) =
        ∑' out : Option (ℕ × ℕ × ℕ), ProbComp.eval (genModulus 2) out * PMF.pure false b := by
    refine tsum_congr fun out => ?_
    by_cases hsupp : out ∈ (ProbComp.eval (genModulus 2)).support
    · obtain hvalid := genModulus_two_valid_on_support hsupp
      rcases out with _ | ⟨N, p, q⟩
      · exact hvalid.elim
      · simp only [ValidGenModulusOut] at hvalid
        norm_num at hvalid
        simp [hvalid]
    · have h0' : ProbComp.eval (genModulus 2) out = 0 := (PMF.apply_eq_zero_iff _ _).2 hsupp
      simp [h0']
  rw [htsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Exact `n = 2` zero-error soundness**: at bitwidth `n = 2`, `randomPrimeFailGame`,
`randomPrimeCompositeGame`, and `genModulusInvalidGame` satisfy `Game.SuccWithin` with exact `0`
error over arbitrary `{Within}`. -/
theorem succWithin_two_zero_error {Resource : Type*}
    (WithinFail : ℕ → Resource → (ℕ → ProbComp Bool) → Prop)
    (WithinComp : ℕ → Resource → (Option ℕ → ProbComp Bool) → Prop)
    (WithinMod : ℕ → Resource → (Option (ℕ × ℕ × ℕ) → ProbComp Bool) → Prop) :
    Game.SuccWithin (fun A _ => randomPrimeFailGame A 2) WithinFail (fun _ _ => 0) ∧
    Game.SuccWithin (fun A _ => randomPrimeCompositeGame A 2) WithinComp (fun _ _ => 0) ∧
    Game.SuccWithin (fun A _ => genModulusInvalidGame A 2) WithinMod (fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ A _
    exact (succProbability_randomPrimeFailGame_le A 2).trans_eq
      (by rw [nonPrimeRate_two, zero_pow (by norm_num)])
  · intro _ _ A _
    simp [randomPrimeCompositeGame_two_eq_pure_false, Game.succProbability]
  · intro _ _ A _
    simp [genModulusInvalidGame_two_eq_pure_false, Game.succProbability]

/-- At bitwidth `n = 3`, candidates are uniform over `{4, 5, 6, 7}`, giving exact composite
candidate density `nonPrimeRate 3 = 2⁻¹`. -/
theorem nonPrimeRate_three : nonPrimeRate 3 = (2 : ℝ≥0)⁻¹ := by
  have hpc : (ProbComp.eval (primeCandidate 3)).toOuterMeasure {p | ¬ p.Prime} = 2⁻¹ := by
    have hset : {p : ℕ | ¬ p.Prime} ∩ (ProbComp.eval (primeCandidate 3)).support = {4, 6} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hp_not, hp_supp⟩
        have hbits := mem_support_primeCandidate (by norm_num) hp_supp
        have hcases : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hp_not (by decide)).elim
        · exact Or.inr rfl
        · exact (hp_not (by decide)).elim
      · rintro (rfl | rfl)
        · refine ⟨by decide, (PMF.mem_support_iff _ _).2 ?_⟩
          rw [eval_primeCandidate_apply (by norm_num) (by norm_num) (by norm_num)]
          simp
        · refine ⟨by decide, (PMF.mem_support_iff _ _).2 ?_⟩
          rw [eval_primeCandidate_apply (by norm_num) (by norm_num) (by norm_num)]
          simp
    rw [← PMF.toOuterMeasure_apply_inter_support, hset,
      show ({4, 6} : Set ℕ) = ↑({4, 6} : Finset ℕ) by simp,
      PMF.toOuterMeasure_apply_finset, Finset.sum_pair (by decide),
      eval_primeCandidate_apply (by norm_num) (by norm_num) (by norm_num),
      eval_primeCandidate_apply (by norm_num) (by norm_num) (by norm_num)]
    norm_num
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [nonPrimeRate, hpc, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]

end SmallBitwidthBoundaries

section EfficiencySchedules

/-- Explicit polynomial-bounded halting realization for `randomPrime`. -/
theorem exists_polyBounded_computesInTimeOn_randomPrime :
    ∃ t : ℕ → ℕ, PolyBounded (fun n : ℕ => (encUnary n).length) t ∧
      ComputesInTimeOn encUnary (encSilentOption encNat) t randomPrime :=
  isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp isPPTOn_randomPrime

/-- Explicit polynomial-bounded halting realization for `genModulus`. -/
theorem exists_polyBounded_computesInTimeOn_genModulus :
    ∃ t : ℕ → ℕ, PolyBounded (fun n : ℕ => (encUnary n).length) t ∧
      ComputesInTimeOn encUnary
        (encSilentOption (encProd encNat (encProd encNat encNat))) t genModulus :=
  isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp isPPTOn_genModulus

end EfficiencySchedules

end Cslib.Crypto
