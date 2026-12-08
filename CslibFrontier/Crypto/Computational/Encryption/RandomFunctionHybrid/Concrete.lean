/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.RandomFunctionHybrid
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete `2`-query separation for the lazy-vs-fresh random function hybrid

Concrete query-count resource predicate `WithinRFQueries` and a certified `2`-query repeated-input
distinguisher `twoQueryRepeatDistinguisher` separating `PRF.idealExperiment` from `freshStep` with
exact advantage `1 - ((2 : ℝ≥0) ^ n)⁻¹`.

## Main definitions

* `Cslib.Crypto.WithinRFQueries`: query-count budget for `n`-indexed random-function
  distinguishers.
* `Cslib.Crypto.twoQueryRepeatDistinguisher`: `2`-query distinguisher querying `(0 : BitString n)`
  twice and checking reply equality.

## Main results

* `Cslib.Crypto.withinRFQueries_twoQueryRepeatDistinguisher`: query budget certificate
  `WithinRFQueries n 2`.
* `Cslib.Crypto.eval_idealExperiment_twoQueryRepeatDistinguisher`,
  `Cslib.Crypto.toOuterMeasure_repeated_freshStep_twoQueryRepeat`,
  `Cslib.Crypto.eval_freshStep_twoQueryRepeatDistinguisher_true`: exact output distributions and
  deterministic repetition-flag triggering under `PRF.idealExperiment` and `freshStep`.
* `Cslib.Crypto.advantage_twoQueryRepeatDistinguisher_eq`: exact distinguishing advantage
  `1 - ((2 : ℝ≥0) ^ n)⁻¹`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 3.6.3 (Definition 3.22, Theorem 3.33).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Chapter 4.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Query-count resource predicate and certified `2`-query distinguisher -/

/-- Query-count predicate at parameter `n` for indexed random-function distinguishers on
`BitString n`. -/
@[expose]
def WithinRFQueries (n q : ℕ)
    (A : ∀ k, PRF.Adversary (BitString k) (BitString k)) : Prop :=
  (A n).IsQueryBounded q

/-- Explicit `2`-query random-function distinguisher querying `(0 : BitString n)` twice and
checking whether the two replies coincide. -/
@[expose]
def twoQueryRepeatDistinguisher (n : ℕ) : PRF.Adversary (BitString n) (BitString n) :=
  show ProbOracleComp (fun _ : BitString n => BitString n) Bool from do
    let y₁ ← ProbOracleComp.query (0 : BitString n)
    let y₂ ← ProbOracleComp.query (0 : BitString n)
    return decide (y₁ = y₂)

/-- `twoQueryRepeatDistinguisher n` makes at most `2` oracle queries (`WithinRFQueries n 2`). -/
theorem withinRFQueries_twoQueryRepeatDistinguisher (n : ℕ) :
    WithinRFQueries n 2 twoQueryRepeatDistinguisher :=
  OracleComp.IsCostBounded.bind
    (ProbOracleComp.IsQueryBounded.query (spec := fun _ : BitString n => BitString n)
      (0 : BitString n))
    fun _ =>
      OracleComp.IsCostBounded.bind
        (ProbOracleComp.IsQueryBounded.query (spec := fun _ : BitString n => BitString n)
          (0 : BitString n))
        fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Under `PRF.idealExperiment`, `twoQueryRepeatDistinguisher n` always outputs `true`. -/
theorem eval_idealExperiment_twoQueryRepeatDistinguisher (n : ℕ) :
    ProbComp.eval (PRF.idealExperiment (twoQueryRepeatDistinguisher n)) = PMF.pure true := by
  rw [PRF.eval_idealExperiment, ← PMF.bind_const
    (PMF.uniformOfFintype (BitString n → BitString n)) (PMF.pure true)]
  refine PMF.bind_congr_on_support _ _ _ fun f _ => ?_
  simp [twoQueryRepeatDistinguisher, OracleComp.interpret_bind]

/-- Under fresh sampling `freshStep`, `twoQueryRepeatDistinguisher n` sets the repetition flag on
every execution (`toOuterMeasure {repeated = true} = 1`). -/
theorem toOuterMeasure_repeated_freshStep_twoQueryRepeat (n : ℕ) :
    (ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher n) ([], false)).toOuterMeasure
        {x | x.2.repeated = true} = 1 := by
  have hmap :
      ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher n) ([], false)).map
        (fun x => x.2.repeated)) = PMF.pure true := by
    simp only [twoQueryRepeatDistinguisher, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, freshStep, FlagState.repeated,
      PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def, List.lookup, beq_self_eq_true,
      Option.isSome_none, Bool.or_false, Option.isSome_some, Bool.or_true, PMF.bind_const]
  have hset : {x : Bool × FlagState n | x.2.repeated = true} =
      (fun x : Bool × FlagState n => x.2.repeated) ⁻¹' {true} := rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_pure_apply]
  simp

/-- Under fresh sampling `freshStep`, `twoQueryRepeatDistinguisher n` outputs `true` with exact
probability `(2 ^ n)⁻¹`. -/
theorem eval_freshStep_twoQueryRepeatDistinguisher_true (n : ℕ) :
    ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher n)
      ([], false)).map Prod.fst) true = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have hdist :
      ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher n) ([], false)).map
        Prod.fst) =
      (PMF.uniformOfFintype (BitString n)).bind fun y₁ =>
        (PMF.uniformOfFintype (BitString n)).map fun y₂ => decide (y₁ = y₂) := by
    simp only [twoQueryRepeatDistinguisher, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, freshStep, PMF.map_bind,
      PMF.pure_map, PMF.bind_map, Function.comp_def]
    rfl
  rw [hdist, PMF.bind_apply]
  have hinner (y₁ : BitString n) :
      ((PMF.uniformOfFintype (BitString n)).map fun y₂ => decide (y₁ = y₂)) true =
        ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_single y₁]
    · simp [PMF.uniformOfFintype_apply]
    · intro y₂ hy₂
      have hne : decide (y₁ = y₂) = false := decide_eq_false hy₂.symm
      simp [hne]
  simp only [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- `twoQueryRepeatDistinguisher n` achieves exact distinguishing advantage
`1 - ((2 : ℝ≥0) ^ n)⁻¹` between `PRF.idealExperiment` and `freshStep`. -/
theorem advantage_twoQueryRepeatDistinguisher_eq (n : ℕ) :
    Game.advantage (ProbComp.eval (PRF.idealExperiment (twoQueryRepeatDistinguisher n)))
        ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher n)
          ([], false)).map Prod.fst) =
      1 - ((2 : ℝ≥0) ^ n)⁻¹ := by
  apply NNReal.eq
  rw [Game.coe_advantage, eval_idealExperiment_twoQueryRepeatDistinguisher]
  have hideal : (Game.succProbability (PMF.pure true) : ℝ) = 1 := by
    simp [Game.succProbability]
  have hfresh : (Game.succProbability ((ProbOracleComp.runWith freshStep
      (twoQueryRepeatDistinguisher n) ([], false)).map Prod.fst) : ℝ) = ((2 : ℝ) ^ n)⁻¹ := by
    simp only [Game.succProbability, eval_freshStep_twoQueryRepeatDistinguisher_true,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat, NNReal.coe_inv,
      NNReal.coe_pow, NNReal.coe_ofNat]
  rw [hideal, hfresh]
  have hinv_le : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    exact inv_le_one_of_one_le₀ this
  rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by simpa using hinv_le)), NNReal.coe_one,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, abs_of_nonneg (sub_nonneg.mpr hinv_le)]

end Cslib.Crypto
