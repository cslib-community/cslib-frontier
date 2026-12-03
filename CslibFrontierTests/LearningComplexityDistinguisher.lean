/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.MachineLearning.UniformLearning.ComplexityDistinguisher

/-!
# Tests: non-trivial learners and complexity distinguishers

* A request word of the wrong length is truncated or padded with `false`.
* The class of the constant `false` has non-trivial learners: the machine writing the one-gate
  circuit for `false` halts in polynomial time. So the hypothesis of
  `HasNontrivialLearner.exists_isComplexityDistinguisher` is satisfiable.
* The class of all Boolean functions has no non-trivial learners, since no program can output
  `true` with probability at most `1 / 3` on every function and at least `2 / 3` on average.
-/

namespace CslibFrontierTests.LearningComplexityDistinguisher

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability
  Cslib.MachineLearning.UniformLearning Turing.MultiTapeTM Filter
open scoped BigOperators

/-- Short request words are padded with `false` and long ones truncated. -/
example (f : BooleanFunction 2) :
    membershipOracle f ((), [true]) = pure [f ![true, false]] ∧
      membershipOracle f ((), [false, true, true]) = pure [f ![false, true]] := by
  have short : BitString.ofList 2 [true] = ![true, false] := by decide
  have long : BitString.ofList 2 [false, true, true] = ![false, true] := by decide
  exact ⟨congrArg (fun x => (pure [f x] : ProbComp (List Bool))) short,
    congrArg (fun x => (pure [f x] : ProbComp (List Bool))) long⟩

/-- The one-gate circuit computing the constant `false`. -/
private def falseCircuit (n : ℕ) : Circuit signature n 1 :=
  Circuit.oneGate (σ := signature) (Op.const false) Fin.elim0

private theorem computableInPolyTime_word :
    ComputableInPolyTime (fun n => gatesOutputWord (falseCircuit n)) encUnary encBits := by
  have h : ComputableInPolyTime
      (fun n : ℕ => (([(Op.const false, [])] : List (Op × List ℕ)), n)) encUnary
      (encProd (encList encGate) encNat) :=
    (ComputableInPolyTime.const _).prod ComputableInPolyTime.unary_to_binary
  refine h.of_enc_eq fun n => ?_
  change encProd (encList encGate) encNat
    ((falseCircuit n).code.1, ((falseCircuit n).outputs 0).toNat) = _
  rw [falseCircuit, Circuit.code_oneGate]
  rfl

/-- **The hypothesis is satisfiable.** The constant `false` has non-trivial learners. -/
theorem hasNontrivialLearner_false :
    HasNontrivialLearner fun n => {fun _ : BitString n => false} := by
  obtain ⟨t, s, ht, -, h⟩ := computableInPolyTime_word.exists_bounds
  refine ⟨2, fun n => t (encUnary n).length, fun m => ?_,
    HasOracleLearner.of_computesOracleInTimeOn h.computesOracleInTimeOn ?_⟩
  · have hpoly : PolynomiallyBounded fun n => t n * n ^ m := by fun_prop
    filter_upwards [hpoly.eventually_lt_two_pow] with n hn
    simpa only [encUnary_apply, List.length_replicate] using hn.le
  · filter_upwards [eventually_ge_atTop 2] with n hn f hf
    rw [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
      ite_eq_right]
    · exact bot_le
    refine not_not_intro ⟨falseCircuit n, rfl, ?_⟩
    have hvalue : (fun x => (falseCircuit n).eval interpretation x 0) = f := by
      rw [Set.mem_singleton_iff.1 hf]
      rfl
    have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    rw [hvalue, uniformError_self, sub_nonneg, div_le_div_iff₀ (by positivity) two_pos]
    linarith

/-- The constant class therefore has a complexity distinguisher running in time `2 ^ O(n)`. -/
example : ∃ D : ℕ → WordOracleComp Unit Bool, IsOracleExpTimeOn encUnary encBool D ∧
    IsComplexityDistinguisher (fun n => {fun _ : BitString n => false}) D :=
  hasNontrivialLearner_false.exists_isComplexityDistinguisher

/-- **A class without non-trivial learners.** All Boolean functions cannot be learned with any
advantage `1 / n ^ k` in time `2 ^ n / n ^ ω(1)`. -/
example : ¬HasNontrivialLearner fun _ => Set.univ := by
  intro h
  obtain ⟨D, -, hD⟩ := h.exists_isComplexityDistinguisher
  obtain ⟨n, hclass, haverage⟩ := hD.exists
  have : 𝔼 g : BooleanFunction n, (ProbComp.eval ((D n).run (membershipOracle g)) true).toReal ≤
      1 / 3 :=
    Finset.expect_le Finset.univ_nonempty fun g _ => hclass g (Set.mem_univ g)
  linarith

end CslibFrontierTests.LearningComplexityDistinguisher
