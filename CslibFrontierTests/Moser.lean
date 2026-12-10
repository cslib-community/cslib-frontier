/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Logics.Propositional.CNF.LocalLemma
import CslibFrontier.Logics.Propositional.CNF.Moser.Kolmogorov
import CslibFrontier.Logics.Propositional.CNF.Moser.Probability
import Mathlib.Analysis.Complex.ExponentialBounds
import CslibFrontier.Logics.Propositional.CNF.Moser.LocalLemma

/-! # Moser and Lovász Local Lemma concrete tests -/

namespace CslibFrontierTests.Moser

open Cslib.Logic.PL Cslib.Logic.PL.Moser Cslib.BitString MeasureTheory
open scoped ENNReal

/-- `(x₀ ∨ x₁ ∨ x₂) ∧ (¬x₃ ∨ x₄ ∨ x₅)`: two exact `3`-clauses on disjoint variables. -/
def φ : CNF (Fin 6) := [[(0, true), (1, true), (2, true)], [(3, false), (4, true), (5, true)]]

theorem φ_exact : φ.IsExactDistinct 3 := by decide

theorem φ_degree : ∀ i : Fin φ.length, degree φ i < 2 ^ (3 - 3) := by decide

example : ¬Shares [(0, true), (1, true), (2, true)] ([(3, false), (4, true), (5, true)] :
    Clause (Fin 6)) := by decide

/-! ### The hypotheses of the Local Lemma are satisfiable -/

example : φ.Satisfiable := satisfiable_of_degree_lt le_rfl φ_exact φ_degree

-- On fair coins the run uses up `t` resamplings with probability at most `2 ^ 3 2⁻ᵗ`, makes at
-- most `m + 2 = 4` resamplings in expectation, and stops with a satisfying assignment almost
-- surely.
example (t : ℕ) : coinFlips {x | Exhausts φ 3 t x} ≤ 2 ^ (2 + 1) * 2⁻¹ ^ t :=
  coinFlips_exhausts_le le_rfl φ_exact φ_degree t

example : ∫⁻ x, (resamplings φ 3 x : ℝ≥0∞) ∂coinFlips ≤ 4 := by
  refine (lintegral_resamplings_le le_rfl φ_exact φ_degree).trans (le_of_eq ?_)
  norm_num [φ]

example : ∀ᵐ x ∂coinFlips, ∃ R : ℕ, resamplings φ 3 x = R ∧
    ∀ t, R < t → φ.eval (final φ 3 t x).assignment = true :=
  ae_exists_eval_final le_rfl φ_exact φ_degree

/-- `(x₀ ∨ x₁ ∨ x₂ ∨ x₃) ∧ (¬x₀ ∨ x₄ ∨ x₅ ∨ x₆)`: two exact `4`-clauses sharing `x₀`, each of degree
`1 < 2 ^ (4 - 3)`. -/
def ψ : CNF (Fin 7) :=
  [[(0, true), (1, true), (2, true), (3, true)], [(0, false), (4, true), (5, true), (6, true)]]

example : Shares [(0, true), (1, true), (2, true), (3, true)]
    ([(0, false), (4, true), (5, true), (6, true)] : Clause (Fin 7)) := by decide

example : ∀ i : Fin ψ.length, degree ψ i = 1 := by decide

example : ψ.Satisfiable := satisfiable_of_degree_lt (k := 4) (by norm_num) (by decide) (by decide)

/-! ### A run that resamples once -/

/-- The tape: the initial assignment is all `false`, which violates the first clause of `φ`, and
every later bit is `true`. -/
def x (i : ℕ) : Bool := decide (6 ≤ i)

-- `Solve` calls `Fix` on the first clause, whose resampling reads the bits `6, 7, 8`. `Fix` then
-- finds no violated clause sharing a variable with it and returns, and `Solve` passes over the
-- second clause. With a budget of two resamplings the run makes one and stops with a satisfying
-- assignment; with a budget of one it uses it up.
example : (final φ 3 2 x).trace.map Fin.val = [0] := by decide

example : φ.eval (final φ 3 2 x).assignment = true := by decide

example : ¬Exhausts φ 3 2 x := by decide

example : Exhausts φ 3 1 x := by decide

-- The log (with `L = 0` position bits): the call of `Fix` by `Solve`, the return of `Fix`, and the
-- pass over the second clause. It has `3 ≤ m + t (L + 2) = 6` bits.
example : log φ 3 2 0 x (fuel φ 2) = [true, false, false] := by decide

-- The decoder recovers the `6 + 3` bits read from the final assignment and the log.
example : ∀ i < 9, decode φ 3 0 (final φ 3 2 x).assignment (log φ 3 2 0 x (fuel φ 2)) i = x i := by
  have h : (final φ 3 2 x).trace.length = 1 := by decide
  intro i hi
  exact decode_run φ_exact φ_degree 2 x (fuel φ 2) i (by rw [← final, h]; omega)

/-! ### The description method of the decoder -/

/-- The first `6 + 1 * 3` bits of the tape `x`. -/
def y : List Bool := List.ofFn fun i : Fin 9 => x i

-- With a budget of one resampling the run on `y` uses it up, and the description (final assignment
-- and log, `L = 0`) decodes to `y`. Its `6 + 3 = 9` bits are within `n + m + t (L + 2) = 10`.
example : Exhausts φ 3 1 fun i => y.getD i false := by decide

example : (description φ 3 1 0 fun i => y.getD i false).length = 9 := by decide

example : decodeWord φ 3 0 (description φ 3 1 0 fun i => y.getD i false) = y :=
  decodeWord_description φ_exact φ_degree rfl (by decide)

example : (descriptionMethod φ 3 0).Produces (description φ 3 1 0 fun i => y.getD i false) y :=
  descriptionMethod_produces φ_exact φ_degree rfl (by decide)

example : (descriptionMethod φ 3 0).ecomplexity y ≤ (6 + 2 + 1 * (0 + 2) : ℕ) :=
  ecomplexity_le_of_exhausts φ_exact φ_degree rfl (by decide)

-- Fortnow's argument: with a budget of `3 > m` resamplings, the run on some tape word of length
-- `6 + 3 * 3` succeeds.
example : ∃ y : List Bool, y.length = 6 + 3 * 3 ∧
    φ.eval (final φ 3 3 fun i => y.getD i false).assignment = true :=
  exists_eval_final_of_degree_lt le_rfl φ_exact φ_degree (by decide)

/-! ### The existential Local Lemma -/

/-- Five exact `4`-clauses sharing `x₀`, each of degree `4`. -/
def ρ : CNF (Fin 16) :=
  [[(0, true), (1, true), (2, true), (3, true)], [(0, true), (4, true), (5, true), (6, true)],
    [(0, false), (7, true), (8, true), (9, true)], [(0, false), (10, true), (11, true), (12, true)],
    [(0, true), (13, false), (14, true), (15, true)]]

example : ∀ i : Fin ρ.length, degree ρ i = 4 := by decide

-- The constructive bound `degree < 2 ^ (4 - 3)` fails ...
example : ¬∀ i : Fin ρ.length, degree ρ i < 2 ^ (4 - 3) := by decide

-- ... but `e (4 + 1) ≤ 2 ^ 4` holds, so the existential Local Lemma applies.
example : ρ.Satisfiable := by
  refine CNF.IsExactDistinct.satisfiable_of_exp_mul_le (k := 4) (d := 4) (by decide)
    (fun i => (by decide : ∀ i : Fin ρ.length, degree ρ i = 4) i ▸ le_rfl) ?_
  have := Real.exp_one_lt_d9
  norm_num at this ⊢
  linarith

-- The constructive hypothesis implies the existential one, since `e < 8`.
example {k d : ℕ} (hk : 3 ≤ k) (hd : d < 2 ^ (k - 3)) : Real.exp 1 * (d + 1) ≤ 2 ^ k := by
  have h1 : ((d : ℝ) + 1) ≤ 2 ^ (k - 3) := by exact_mod_cast Nat.succ_le_of_lt hd
  have h2 : Real.exp 1 ≤ 2 ^ 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  calc Real.exp 1 * (d + 1) ≤ 2 ^ 3 * 2 ^ (k - 3) := by gcongr
    _ = 2 ^ k := by
      rw [← pow_add]
      congr 1
      omega

/-! ### Instances where the hypotheses fail -/

-- A repeated variable, and a clause of the wrong length.
example : ¬CNF.IsExactDistinct 3 ([[(0, true), (0, false), (1, true)]] : CNF (Fin 2)) := by decide

example : ¬CNF.IsExactDistinct 3 ([[(0, true), (1, true)]] : CNF (Fin 2)) := by decide

/-- All eight exact `3`-clauses on three variables: unsatisfiable, and each clause shares a variable
with the seven others. -/
def χ : CNF (Fin 3) :=
  (List.finRange 8).map fun i =>
    [(0, i.val.testBit 0), (1, i.val.testBit 1), (2, i.val.testBit 2)]

example : χ.IsExactDistinct 3 := by decide

example : ∀ i : Fin χ.length, degree χ i = 7 := by decide

example : ¬χ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  revert hσ
  revert σ
  decide

-- The existential Local Lemma does not apply to `χ`: `e (7 + 1) > 2 ^ 3`.
example : ¬Real.exp 1 * (7 + 1) ≤ 2 ^ 3 := by
  have := Real.exp_one_gt_d9
  intro h
  linarith

end CslibFrontierTests.Moser

namespace CslibFrontierTests.MoserLocalLemma

open Cslib.Logic.PL Cslib.Logic.PL.Moser Cslib.Probability.MoserTardos
open scoped ENNReal

private theorem exp_one_le_eleven_quarters : Real.exp 1 ≤ 11 / 4 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 2) (by decide)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith [(abs_le.mp h).2]

/-! ### Standard constructive `k`-SAT (`e (d + 1) ≤ 2 ^ k`) beyond Moser's `r < 2 ^ (k - 3)` -/

/-- Exact `4`-CNF on `16` variables: `5` clauses all sharing variable `0`, giving `degree = 4`.
Moser's `degree < 2 ^ (4 - 3) = 2` fails, while constructive `e * (4 + 1) ≤ 16` holds. -/
private abbrev star4CNF : CNF (Fin 16) :=
  [ [(0, true), (1, true), (2, true), (3, true)],
    [(0, false), (4, true), (5, true), (6, true)],
    [(0, true), (7, true), (8, true), (9, true)],
    [(0, false), (10, true), (11, true), (12, true)],
    [(0, true), (13, true), (14, true), (15, true)] ]

private theorem star4_exact : star4CNF.IsExactDistinct 4 := by decide

private theorem star4_degree : ∀ i : Fin star4CNF.length, degree star4CNF i = 4 := by decide

example : ¬(∀ i : Fin star4CNF.length, degree star4CNF i < 2 ^ (4 - 3)) := by
  intro h
  have h0 := h 0
  have hd : degree star4CNF 0 = 4 := star4_degree 0
  omega

example {sel : (∀ p : Fin 16 × ℕ, (fun _ : Fin 16 => Bool) p.1) →
      List (Fin star4CNF.length) → Option (Fin star4CNF.length)}
    (hsel : ∀ T w i, sel T w = some i →
      current (clauseVbl star4CNF) T w ∈ violated star4CNF i)
    (i : Fin star4CNF.length) :
    ∫⁻ T, resamplings (α := fun _ : Fin 16 => Bool) sel i T ∂table fairCoin ≤
        ENNReal.ofReal (1 / 4) ∧
      ∫⁻ T, ∑ j : Fin star4CNF.length,
          resamplings (α := fun _ : Fin 16 => Bool) sel j T ∂table fairCoin ≤
        ENNReal.ofReal (5 / 4) := by
  have hlll : Real.exp 1 * ((4 : ℕ) + 1 : ℝ) ≤ 2 ^ 4 := by
    have := exp_one_le_eleven_quarters
    norm_num
    linarith
  refine ⟨?_, ?_⟩
  · refine (lintegral_resamplings_le_of_exp_mul_le star4_exact (d := 4) (by decide)
      (fun j => (star4_degree j).le) hlll hsel i).trans_eq ?_
    norm_num
  · refine (lintegral_sum_resamplings_le_of_exp_mul_le star4_exact (d := 4) (by decide)
      (fun j => (star4_degree j).le) hlll hsel).trans_eq ?_
    norm_num [star4CNF]

example :
    (∀ᵐ T ∂table (fairCoin (n := 16)), ∃ N,
      CNF.eval (current (clauseVbl star4CNF) T
        (run (α := fun _ : Fin 16 => Bool) (firstViolatedRule star4CNF) T N))
        star4CNF = true) ∧
      star4CNF.Satisfiable := by
  have hlll : Real.exp 1 * ((4 : ℕ) + 1 : ℝ) ≤ 2 ^ 4 := by
    have := exp_one_le_eleven_quarters
    norm_num
    linarith
  exact ⟨ae_exists_eval_run_firstViolated_of_exp_mul_le star4_exact
      (fun j => (star4_degree j).le) hlll,
    star4_exact.satisfiable_of_exp_mul_le (fun j => (star4_degree j).le) hlll⟩

/-! ### Deterministic `firstViolatedRule` execution and `d = 0` isolated exact `3`-CNF -/

private abbrev single3CNF : CNF (Fin 3) := [[(0, true), (1, true), (2, true)]]

private def stepTrueTable (p : Fin 3 × ℕ) : (fun _ : Fin 3 => Bool) p.1 :=
  decide (1 ≤ p.2)

example :
    firstViolatedRule single3CNF stepTrueTable [] = some 0 ∧
      run (α := fun _ : Fin 3 => Bool) (firstViolatedRule single3CNF) stepTrueTable 1 = [0] ∧
      firstViolatedRule single3CNF stepTrueTable
        (run (α := fun _ : Fin 3 => Bool) (firstViolatedRule single3CNF) stepTrueTable 1) =
          none ∧
      CNF.eval (current (clauseVbl single3CNF) stepTrueTable
        (run (α := fun _ : Fin 3 => Bool) (firstViolatedRule single3CNF) stepTrueTable 1))
        single3CNF = true := by
  decide

example :
    (∀ᵐ T ∂table (fairCoin (n := 3)), ∃ N,
      CNF.eval (current (clauseVbl single3CNF) T
        (run (α := fun _ : Fin 3 => Bool) (firstViolatedRule single3CNF) T N))
        single3CNF = true) ∧
      single3CNF.Satisfiable := by
  have hex : single3CNF.IsExactDistinct 3 := by decide
  have hdeg : ∀ i : Fin single3CNF.length, degree single3CNF i ≤ 0 := by decide
  have hlll : Real.exp 1 * ((0 : ℕ) + 1 : ℝ) ≤ 2 ^ 3 := by
    have := exp_one_le_eleven_quarters
    norm_num
    linarith
  exact ⟨ae_exists_eval_run_firstViolated_of_exp_mul_le hex hdeg hlll,
    hex.satisfiable_of_exp_mul_le hdeg hlll⟩

/-! ### Conflict-graph lopsided `k`-SAT (`d' = 0` and `d' = 1`, `degree = 3` fails) -/

/-- Monotone exact `3`-CNF of `4` clauses sharing `x₀`: `degree = 3` fails `e (d + 1) ≤ 8`,
while `conflictDegree = 0` succeeds via lopsided Moser–Tardos (`e (0 + 1) ≤ 8`). -/
private abbrev posStar3CNF : CNF (Fin 9) :=
  [ [(0, true), (1, true), (2, true)],
    [(0, true), (3, true), (4, true)],
    [(0, true), (5, true), (6, true)],
    [(0, true), (7, true), (8, true)] ]

private theorem posStar3_exact : posStar3CNF.IsExactDistinct 3 := by decide

private theorem posStar3_degree : ∀ i : Fin posStar3CNF.length, degree posStar3CNF i = 3 := by
  decide

private theorem posStar3_conflictDegree :
    ∀ i : Fin posStar3CNF.length, conflictDegree posStar3CNF i = 0 := by
  decide

example :
    ¬(Real.exp 1 * ((3 : ℕ) + 1 : ℝ) ≤ 2 ^ 3) ∧
      ¬Lopsidependent (clauseVbl posStar3CNF) (violated posStar3CNF) (0 : Fin 4) 1 ∧
      (∀ᵐ T ∂table (fairCoin (n := 9)), ∃ N,
        CNF.eval (current (clauseVbl posStar3CNF) T
          (run (α := fun _ : Fin 9 => Bool) (firstViolatedRule posStar3CNF) T N))
          posStar3CNF = true) ∧
      posStar3CNF.Satisfiable := by
  have hlll : Real.exp 1 * ((0 : ℕ) + 1 : ℝ) ≤ 2 ^ 3 := by
    have := exp_one_le_eleven_quarters
    norm_num
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h2 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    norm_num
    linarith
  · exact not_lopsidependent_of_not_conflicts posStar3CNF (i := 0) (j := 1) (by decide)
  · exact ae_exists_eval_run_firstViolated_of_conflict_exp_mul_le posStar3_exact
      (fun i => (posStar3_conflictDegree i).le) hlll
  · exact posStar3_exact.satisfiable_of_conflict_exp_mul_le
      (fun i => (posStar3_conflictDegree i).le) hlll

/-- Exact `3`-CNF of `4` clauses sharing `x₀` (`degree = 3` fails `e * 4 ≤ 8`), where only
clauses `0` and `1` conflict (opposing on `x₁`): `conflictDegree ≤ 1`, so `e * (1 + 1) ≤ 8`
holds constructively and yields expected resamplings `≤ 1` per clause and `≤ 4` total. -/
private abbrev oneConflict3CNF : CNF (Fin 8) :=
  [ [(0, true), (1, true), (2, true)],
    [(0, true), (1, false), (3, true)],
    [(0, true), (4, true), (5, true)],
    [(0, true), (6, true), (7, true)] ]

private theorem oneConflict3_exact : oneConflict3CNF.IsExactDistinct 3 := by decide

private theorem oneConflict3_degree :
    ∀ i : Fin oneConflict3CNF.length, degree oneConflict3CNF i = 3 := by
  decide

private theorem oneConflict3_conflictDegree :
    conflictDegree oneConflict3CNF 0 = 1 ∧
      ∀ i : Fin oneConflict3CNF.length, conflictDegree oneConflict3CNF i ≤ 1 := by
  decide

example {sel : (∀ p : Fin 8 × ℕ, (fun _ : Fin 8 => Bool) p.1) →
      List (Fin oneConflict3CNF.length) → Option (Fin oneConflict3CNF.length)}
    (hsel : ∀ T w i, sel T w = some i →
      current (clauseVbl oneConflict3CNF) T w ∈ violated oneConflict3CNF i)
    (i : Fin oneConflict3CNF.length) :
    ∫⁻ T, resamplings (α := fun _ : Fin 8 => Bool) sel i T ∂table fairCoin ≤ 1 ∧
      ∫⁻ T, ∑ j : Fin oneConflict3CNF.length,
          resamplings (α := fun _ : Fin 8 => Bool) sel j T ∂table fairCoin ≤ 4 ∧
      (∀ᵐ T ∂table (fairCoin (n := 8)), ∃ N,
        CNF.eval (current (clauseVbl oneConflict3CNF) T
          (run (α := fun _ : Fin 8 => Bool) (firstViolatedRule oneConflict3CNF) T N))
          oneConflict3CNF = true) ∧
      oneConflict3CNF.Satisfiable := by
  have hlll : Real.exp 1 * ((1 : ℕ) + 1 : ℝ) ≤ 2 ^ 3 := by
    have := exp_one_le_eleven_quarters
    norm_num
    linarith
  have hcd := oneConflict3_conflictDegree.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (lintegral_resamplings_le_of_conflict_exp_mul_le oneConflict3_exact (d' := 1)
      (by decide) hcd hlll hsel i).trans_eq ?_
    norm_num
  · refine (lintegral_sum_resamplings_le_of_conflict_exp_mul_le oneConflict3_exact (d' := 1)
      (by decide) hcd hlll hsel).trans_eq ?_
    norm_num [oneConflict3CNF]
  · exact ae_exists_eval_run_firstViolated_of_conflict_exp_mul_le oneConflict3_exact hcd hlll
  · exact oneConflict3_exact.satisfiable_of_conflict_exp_mul_le hcd hlll

/-! ### Parallel `k`-SAT (`greedyParallelCNF` and expected parallel rounds) -/

example {psel : (∀ p : Fin 16 × ℕ, (fun _ : Fin 16 => Bool) p.1) →
      List (Fin star4CNF.length) → List (Fin star4CNF.length)}
    (hrule : IsValidParallelRule (clauseVbl star4CNF) (violated star4CNF) psel) :
    ∫⁻ T, parallelRounds (α := fun _ : Fin 16 => Bool) psel T ∂table (fairCoin (n := 16)) ≤
        ENNReal.ofReal ((max 0 (Real.log ((5 : ℝ) / 4)) + 1) / (1 / 8 : ℝ)) ∧
      (∀ᵐ T ∂table (fairCoin (n := 16)), ∃ N,
        CNF.eval (current (clauseVbl star4CNF) T
          (parallelRun (α := fun _ : Fin 16 => Bool) (greedyParallelCNF star4CNF) T N))
          star4CNF = true) := by
  have hlll : Real.exp 1 * ((4 : ℕ) + 1 : ℝ) ≤ (1 - (1 / 8 : ℝ)) * 2 ^ 4 := by
    have := exp_one_le_eleven_quarters
    norm_num
    linarith
  refine ⟨?_, ?_⟩
  · simpa [star4CNF] using
      lintegral_parallelRounds_le_of_exp_mul_le_of_pos star4_exact (d := 4) (ε := 1 / 8)
        (by decide) (fun j => (star4_degree j).le) ⟨by norm_num, by norm_num⟩ hlll hrule
  · exact ae_exists_eval_parallelRun_greedy_of_exp_mul_le star4_exact (d := 4)
      (fun j => (star4_degree j).le) (hlll.trans (by norm_num))

-- Two disjoint exact `3`-clauses: `greedyParallelCNF` resamples both in round 0 simultaneously.
private abbrev disj3CNF : CNF (Fin 6) :=
  [ [(0, true), (1, true), (2, true)],
    [(3, true), (4, true), (5, true)] ]

private def stepTrue6Table (p : Fin 6 × ℕ) : (fun _ : Fin 6 => Bool) p.1 :=
  decide (1 ≤ p.2)

example :
    greedyParallelCNF disj3CNF stepTrue6Table [] = [0, 1] ∧
      parallelRun (α := fun _ : Fin 6 => Bool) (greedyParallelCNF disj3CNF) stepTrue6Table 1 =
        [0, 1] ∧
      greedyParallelCNF disj3CNF stepTrue6Table
          (parallelRun (α := fun _ : Fin 6 => Bool)
            (greedyParallelCNF disj3CNF) stepTrue6Table 1) = [] ∧
      CNF.eval (current (clauseVbl disj3CNF) stepTrue6Table
        (parallelRun (α := fun _ : Fin 6 => Bool)
          (greedyParallelCNF disj3CNF) stepTrue6Table 1)) disj3CNF = true := by
  decide

end CslibFrontierTests.MoserLocalLemma
