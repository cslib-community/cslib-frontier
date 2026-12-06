/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ModulusGeneration
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Event Games, Prime-Output Symmetry, and Small-Bitwidth Boundaries for Modulus Generation

Concrete `Game` error bounds, zero-error prime-output symmetry (`Game.IndistinguishableWithin`),
and exact finite-parameter boundary evaluations (`n = 0, 1, 2, 3`) for
`CslibFrontier/Crypto/Computational/ModulusGeneration.lean`:

1. **Concrete failure and invalid-output `Game` bounds**: plain event games `randomPrimeFailGame`,
   `randomPrimeCompositeGame`, and `genModulusInvalidGame` lift the `ENNReal` bounds of
   `ModulusGeneration.lean` (`nonPrimeRate n ^ (3 * n ^ 2)`, `2⁻ⁿ`, `3 * n ^ 2 / 2 ^ n`, and
   `(6 * n ^ 2 + 2) / 2 ^ n` for `1 < n`) to `ℝ≥0` `Game.succProbability` bounds.
2. **Prime-output symmetry (`0` error)**: `eval_randomPrime_some_eq` gives exact `0`-advantage
   `Game.IndistinguishableWithin` between `randomPrime n` and `Option.map (Equiv.swap p q)` over
   arbitrary `{Within}` for any `n`-bit primes `p, q`
   (`indistinguishableWithin_randomPrimeSwapGame`).
3. **Small-bitwidth boundaries (`n = 0, 1, 2, 3`)**: at `n = 0` and `n = 1`, `randomPrime` and
   `genModulus` fail with exact probability `1` (`eval_randomPrime_zero`, `eval_randomPrime_one`,
   `eval_genModulus_one`, showing the `1 < n` hypothesis is sharp); at `n = 2` every candidate lies
   in `{2, 3}`, yielding exact `0`-error generation; and at `n = 3` (`{4, 5, 6, 7}`) exact
   `nonPrimeRate 3 = 2⁻¹`.

## Main definitions

* `Cslib.Crypto.nonPrimeRate`: probability in `ℝ≥0` that `primeCandidate n` is composite.
* `Cslib.Crypto.randomPrimeCompositeGame`, `Cslib.Crypto.randomPrimeFailGame`,
  `Cslib.Crypto.genModulusInvalidGame`: plain event `Game`s for composite prime output, prime
  generation failure, and invalid modulus output.
* `Cslib.Crypto.randomPrimeIdGame`, `Cslib.Crypto.randomPrimeSwapGame`: concrete
  conditional-uniformity symmetry games.

## Main results

* `Cslib.Crypto.coe_nonPrimeRate`: coercion of `nonPrimeRate n` to `ENNReal`.
* `Cslib.Crypto.succProbability_randomPrimeCompositeGame_le`,
  `Cslib.Crypto.succProbability_randomPrimeFailGame_le`,
  `Cslib.Crypto.succProbability_randomPrimeFailGame_le_inv_two_pow`,
  `Cslib.Crypto.succProbability_genModulusInvalidGame_le`,
  `Cslib.Crypto.succProbability_genModulusInvalidGame_le_inv_two_pow`: `Game.succProbability` error
  bounds.
* `Cslib.Crypto.indistinguishableWithin_randomPrimeSwapGame`: `0`-error prime-output symmetry over
  arbitrary `{Within}`.
* `Cslib.Crypto.eval_randomPrime_zero`, `Cslib.Crypto.eval_randomPrime_one`,
  `Cslib.Crypto.eval_genModulus_one`, `Cslib.Crypto.eval_randomPrime_two_exact`,
  `Cslib.Crypto.nonPrimeRate_one`, `Cslib.Crypto.nonPrimeRate_two`,
  `Cslib.Crypto.nonPrimeRate_three`: exact finite-bitwidth boundary evaluations.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section Helpers

/-- Probability in `ℝ≥0` that a uniform `n`-bit candidate from `primeCandidate n` is not prime. -/
noncomputable def nonPrimeRate (n : ℕ) : ℝ≥0 :=
  ((ProbComp.eval (primeCandidate n)).toOuterMeasure {p | ¬ p.Prime}).toNNReal

/-- Coercion of `nonPrimeRate n` back to the `ENNReal` outer measure. -/
theorem coe_nonPrimeRate (n : ℕ) :
    (nonPrimeRate n : ℝ≥0∞) = (ProbComp.eval (primeCandidate n)).toOuterMeasure {p | ¬ p.Prime} :=
  ENNReal.coe_toNNReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
        (by simp [PMF.toOuterMeasure_apply])))

private def isValidGenModulusOut (n : ℕ) : Option (ℕ × ℕ × ℕ) → Bool
  | some (N, p, q) =>
      decide (N = p * q ∧ p.Prime ∧ q.Prime ∧
        2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n)
  | none => false

end Helpers

section EventGames

/-- Event `Game` outputting `true` iff `randomPrime n` returns `some p` with `¬ p.Prime`. -/
noncomputable def randomPrimeCompositeGame (n : ℕ) : Game :=
  (ProbComp.eval (randomPrime n)).map fun
    | some p => !p.Prime
    | none => false

/-- Event `Game` outputting `true` iff `randomPrime n` fails (`none`). -/
noncomputable def randomPrimeFailGame (n : ℕ) : Game :=
  (ProbComp.eval (randomPrime n)).map Option.isNone

/-- Event `Game` outputting `true` iff `genModulus n` fails to emit a valid `n`-bit RSA triple
`(p * q, p, q)` with primes `p, q`. -/
noncomputable def genModulusInvalidGame (n : ℕ) : Game :=
  (ProbComp.eval (genModulus n)).map fun out => !isValidGenModulusOut n out

/-- `randomPrime n` emits a composite number with probability at most `3 * n ^ 2 / 2 ^ n`. -/
theorem succProbability_randomPrimeCompositeGame_le (n : ℕ) :
    Game.succProbability (randomPrimeCompositeGame n) ≤ (3 * n ^ 2 : ℝ≥0) / 2 ^ n := by
  have heq :
      (randomPrimeCompositeGame n) true =
        (ProbComp.eval (randomPrime n)).toOuterMeasure
          {found | ∃ p, found = some p ∧ ¬ p.Prime} := by
    rw [← PMF.toOuterMeasure_apply_singleton, randomPrimeCompositeGame,
      PMF.toOuterMeasure_map_apply]
    congr 1
    ext found
    rcases found with _ | p <;> simp
  have hbound :
      (randomPrimeCompositeGame n) true ≤ (((3 * n ^ 2 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [heq]
    refine (toOuterMeasure_randomPrime_not_prime_le n).trans_eq ?_
    rw [ENNReal.coe_div (by positivity)]
    push_cast
    rw [div_eq_mul_inv]
  rw [Game.succProbability]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hbound).trans_eq (ENNReal.toNNReal_coe _)

private theorem succProbability_randomPrimeFailGame_le_of_none {n : ℕ} {p : ℝ≥0}
    (h : ProbComp.eval (randomPrime n) none ≤ (p : ℝ≥0∞)) :
    Game.succProbability (randomPrimeFailGame n) ≤ p := by
  have heq : (randomPrimeFailGame n) true = ProbComp.eval (randomPrime n) none := by
    rw [← PMF.toOuterMeasure_apply_singleton, randomPrimeFailGame, PMF.toOuterMeasure_map_apply,
      ← PMF.toOuterMeasure_apply_singleton]
    congr 1
    ext found
    cases found <;> simp
  rw [Game.succProbability, heq]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top h).trans_eq (ENNReal.toNNReal_coe _)

/-- `randomPrime n` returns `none` with probability at most `nonPrimeRate n ^ (3 * n ^ 2)`. -/
theorem succProbability_randomPrimeFailGame_le (n : ℕ) :
    Game.succProbability (randomPrimeFailGame n) ≤ nonPrimeRate n ^ (3 * n ^ 2) :=
  succProbability_randomPrimeFailGame_le_of_none <|
    (eval_randomPrime_none_le n).trans_eq <| by rw [ENNReal.coe_pow, coe_nonPrimeRate]

/-- For `1 < n`, `randomPrime n` returns `none` with probability at most `(2 ^ n : ℝ≥0)⁻¹`. -/
theorem succProbability_randomPrimeFailGame_le_inv_two_pow {n : ℕ} (hn : 1 < n) :
    Game.succProbability (randomPrimeFailGame n) ≤ (2 ^ n : ℝ≥0)⁻¹ :=
  succProbability_randomPrimeFailGame_le_of_none <|
    (eval_randomPrime_none_le_inv_two_pow hn).trans_eq (by simp)

private theorem succProbability_genModulusInvalidGame_le_of_outer {n : ℕ} {p : ℝ≥0}
    (h : (ProbComp.eval (genModulus n)).toOuterMeasure
        {out | ¬ ∃ p q, out = some (p * q, p, q) ∧ p.Prime ∧ q.Prime ∧
          2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n} ≤ (p : ℝ≥0∞)) :
    Game.succProbability (genModulusInvalidGame n) ≤ p := by
  have heq :
      (genModulusInvalidGame n) true =
        (ProbComp.eval (genModulus n)).toOuterMeasure
          {out | ¬ ∃ p q, out = some (p * q, p, q) ∧ p.Prime ∧ q.Prime ∧
            2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n} := by
    rw [← PMF.toOuterMeasure_apply_singleton, genModulusInvalidGame, PMF.toOuterMeasure_map_apply]
    congr 1
    ext out
    rcases out with _ | ⟨N, p', q'⟩
    · simp [isValidGenModulusOut]
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, isValidGenModulusOut, Bool.not_eq_true',
        decide_eq_false_iff_not, Set.mem_ofPred_eq, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro hnot ⟨p'', q'', ⟨rfl, rfl, rfl⟩, hrest⟩
        exact hnot ⟨rfl, hrest⟩
      · rintro hnot ⟨rfl, hrest⟩
        exact hnot ⟨p', q', ⟨rfl, rfl, rfl⟩, hrest⟩
  rw [Game.succProbability, heq]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top h).trans_eq (ENNReal.toNNReal_coe _)

/-- `genModulus n` fails to produce a valid RSA triple with probability at most
`2 * (nonPrimeRate n ^ (3 * n ^ 2) + 3 * n ^ 2 / 2 ^ n)`. -/
theorem succProbability_genModulusInvalidGame_le (n : ℕ) :
    Game.succProbability (genModulusInvalidGame n) ≤
      2 * (nonPrimeRate n ^ (3 * n ^ 2) + (3 * n ^ 2 : ℝ≥0) / 2 ^ n) :=
  succProbability_genModulusInvalidGame_le_of_outer <|
    (toOuterMeasure_genModulus_invalid_le n).trans_eq <| by
      push_cast
      rw [coe_nonPrimeRate, div_eq_mul_inv]

/-- For `1 < n`, `genModulus n` fails to produce a valid RSA triple with probability at most
`(6 * n ^ 2 + 2) / 2 ^ n`. -/
theorem succProbability_genModulusInvalidGame_le_inv_two_pow {n : ℕ} (hn : 1 < n) :
    Game.succProbability (genModulusInvalidGame n) ≤ (6 * n ^ 2 + 2 : ℝ≥0) / 2 ^ n :=
  succProbability_genModulusInvalidGame_le_of_outer <|
    (toOuterMeasure_genModulus_invalid_le_inv_two_pow hn).trans_eq <| by
      rw [ENNReal.coe_div (by positivity)]
      push_cast
      rw [div_eq_mul_inv]

end EventGames

section PrimeUniformitySymmetry

/-- Original `randomPrime` experiment for conditional-uniformity testing. -/
@[expose] noncomputable def randomPrimeIdGame (D : Option ℕ → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (randomPrime n) >>= fun found => ProbComp.eval (D found)

/-- Swapped `randomPrime` experiment exchanging `some p` and `some q` via `Equiv.swap p q`. -/
@[expose] noncomputable def randomPrimeSwapGame (p q : ℕ)
    (D : Option ℕ → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (randomPrime n) >>= fun found => ProbComp.eval (D (found.map (Equiv.swap p q)))

private theorem map_swap_eval_randomPrime {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp_low : 2 ^ (n - 1) ≤ p) (hp_high : p < 2 ^ n)
    (hq_low : 2 ^ (n - 1) ≤ q) (hq_high : q < 2 ^ n) :
    (ProbComp.eval (randomPrime n)).map (Option.map (Equiv.swap p q)) =
      ProbComp.eval (randomPrime n) := by
  have hinv : Function.Involutive (Option.map (Equiv.swap p q)) := fun x => by
    cases x with
    | none => rfl
    | some r => simp [Equiv.swap_apply_self]
  ext x
  rw [PMF.map_apply, tsum_eq_single (x.map (Equiv.swap p q))]
  · rw [hinv x]
    simp only [↓reduceIte]
    rcases x with _ | r
    · rfl
    · rw [Option.map_some]
      by_cases hrp : r = p
      · subst hrp
        rw [Equiv.swap_apply_left]
        exact (eval_randomPrime_some_eq hp hq hp_low hp_high hq_low hq_high).symm
      · by_cases hrq : r = q
        · subst hrq
          rw [Equiv.swap_apply_right]
          exact eval_randomPrime_some_eq hp hq hp_low hp_high hq_low hq_high
        · rw [Equiv.swap_apply_of_ne_of_ne hrp hrq]
  · intro y hy
    rcases eq_or_ne (y.map (Equiv.swap p q)) x with rfl | hne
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
      (map_swap_eval_randomPrime hp hq hp_low hp_high hq_low hq_high)
    simpa only [randomPrimeSwapGame, randomPrimeIdGame, PMF.monad_bind_eq_bind, PMF.bind_map,
      Function.comp_def] using hmap
  change Game.advantage (randomPrimeIdGame D n) (randomPrimeSwapGame p q D n) ≤ 0
  rw [hswap, Game.advantage_self]

end PrimeUniformitySymmetry

section SmallBitwidthBoundaries

/-- At bitwidth `n = 0`, `randomPrime 0` performs `0` retries and returns `none` with certainty. -/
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

/-- At `n = 0`, `randomPrimeFailGame 0` succeeds with exact probability `1`. -/
theorem succProbability_randomPrimeFailGame_zero :
    Game.succProbability (randomPrimeFailGame 0) = 1 := by
  simp [randomPrimeFailGame, eval_randomPrime_zero, Game.succProbability]

/-- At `n = 1`, `randomPrimeFailGame 1` succeeds with exact probability `1`, witnessing sharpness
of the `1 < n` hypothesis for `succProbability_randomPrimeFailGame_le_inv_two_pow`. -/
theorem succProbability_randomPrimeFailGame_one :
    Game.succProbability (randomPrimeFailGame 1) = 1 := by
  simp [randomPrimeFailGame, eval_randomPrime_one, Game.succProbability]

/-- At `n = 1`, `genModulusInvalidGame 1` succeeds with exact probability `1`. -/
theorem succProbability_genModulusInvalidGame_one :
    Game.succProbability (genModulusInvalidGame 1) = 1 := by
  simp [genModulusInvalidGame, eval_genModulus_one, isValidGenModulusOut, Game.succProbability]

/-- At bitwidth `n = 2`, every candidate in `(primeCandidate 2).support` is prime (`2` or `3`),
so `nonPrimeRate 2 = 0`. -/
theorem nonPrimeRate_two : nonPrimeRate 2 = 0 := by
  have hzero : (ProbComp.eval (primeCandidate 2)).toOuterMeasure {p | ¬ p.Prime} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro p hp_supp hp_not
    have hbits := mem_support_primeCandidate (by norm_num) hp_supp
    have hp23 : p = 2 ∨ p = 3 := by omega
    rcases hp23 with rfl | rfl <;> exact hp_not (by decide)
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
    rcases hp23 with rfl | rfl <;> exact hp_not (by decide)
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

/-- At `n = 2`, `randomPrimeFailGame 2` has exact probability `0`. -/
theorem succProbability_randomPrimeFailGame_two :
    Game.succProbability (randomPrimeFailGame 2) = 0 := by
  have h0 : randomPrimeFailGame 2 = PMF.pure false := by
    rw [randomPrimeFailGame, Probability.PMF.map_eq_pure_iff]
    intro found hsupp
    obtain ⟨p, rfl, _⟩ := support_randomPrime_two hsupp
    rfl
  simp [h0, Game.succProbability]

/-- At `n = 2`, `randomPrimeCompositeGame 2` has exact probability `0`. -/
theorem succProbability_randomPrimeCompositeGame_two :
    Game.succProbability (randomPrimeCompositeGame 2) = 0 := by
  have h0 : randomPrimeCompositeGame 2 = PMF.pure false := by
    rw [randomPrimeCompositeGame, Probability.PMF.map_eq_pure_iff]
    intro found hsupp
    obtain ⟨p, rfl, hp, _⟩ := support_randomPrime_two hsupp
    simp [hp]
  simp [h0, Game.succProbability]

/-- At `n = 2`, `genModulusInvalidGame 2` has exact probability `0`. -/
theorem succProbability_genModulusInvalidGame_two :
    Game.succProbability (genModulusInvalidGame 2) = 0 := by
  have h0 : genModulusInvalidGame 2 = PMF.pure false := by
    rw [genModulusInvalidGame, Probability.PMF.map_eq_pure_iff]
    intro out hout
    simp only [genModulus, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hout
    obtain ⟨first, hf, second, hs, rfl⟩ := hout
    obtain ⟨p, rfl, hp, hp1, hp2⟩ := support_randomPrime_two hf
    obtain ⟨q, rfl, hq, hq1, hq2⟩ := support_randomPrime_two hs
    norm_num at hp1 hp2 hq1 hq2
    simp [isValidGenModulusOut, hp, hq]
    omega
  simp [h0, Game.succProbability]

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

end Cslib.Crypto
