/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource.Combined
import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource.Padding
import CslibFrontier.Crypto.Computational.UniformChoice
import CslibFrontier.Tactic.PPT

/-!
Common-length padding, arbitrary certified callbacks, and indexed entropy-grid clients.
-/

namespace CslibFrontierTests.GeneratorPadding

open Cslib Cslib.Probability Cslib.BitString Cslib.Crypto Cslib.Crypto.Pseudoentropy
  Turing.MultiTapeTM

-- A polynomial bound holds for every allowed index without computing an index selector.
example : ∃ c d : ℕ, ∀ n i, i < n + 1 → (n + i) ^ 2 ≤ c * (n + 1) ^ d :=
  ComputableInPolyTime.indexed_polynomial_bound (by polytime) (by fun_prop)

-- The grid parameters and entry index may all depend on the ordinary functional input.
example : ComputableInPolyTime (fun p : ℕ × ℕ =>
    (EntropyGrid.seedLength p.1 (p.1 + 1) (p.2 + 1) p.1 p.2,
      EntropyGrid.outputLength p.1 (p.1 + 1) (p.2 + 1) p.1 p.2))
    (encProd encUnary encUnary) (encProd encUnary encUnary) := by polytime

example : ComputableInPolyTime (fun p : ℕ × List Bool =>
    EntropyGrid.generate p.1 2 1 3 p.1 (fun seed => (seed.take 1, seed.getD 1 false)) p.2)
    (encProd encUnary encBits) encBits := by polytime

example (generator : ℕ → List Bool → List Bool)
    (hgenerator : ComputableInPolyTime (fun p => generator p.1 p.2)
      (encProd encUnary encBits) encBits) :
    ComputableInPolyTime (fun p : ℕ × List Bool =>
      GeneratorPadding.generate p.1 (p.1 + 3) (generator p.1) p.2)
      (encProd encUnary encBits) encBits := by
  fail_if_success (clear hgenerator; polytime)
  polytime

-- The same slicing program also works through the framed list encoding.
example : ComputableInPolyTime (fun seed : List Bool =>
    ((seed.take 2 ++ [true]) ++ seed.drop 2).take 5) (encList encBool) encBits := by polytime

example (adversary : ℕ → List Bool → ProbComp Bool)
    (hadversary : IsPPTOn (encProd encUnary encBits) encBool
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encBits) encBool (fun p : ℕ × List Bool =>
      GeneratorPadding.test p.1 (p.1 + 3) (adversary p.1) p.2) := by
  fail_if_success (clear hadversary; ppt)
  ppt

example (adversary : ℕ → List Bool → ProbComp Bool)
    (hadversary : IsPPTOn (encProd encUnary encBits) encBool
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encBits) encBool (fun p : ℕ × List Bool => do
      let padding ← sampleList ((p.1 + 3) - p.1)
      adversary p.1 ((p.2 ++ padding).take (p.1 + 4))) := by ppt

private def extend (seed : List Bool) : List Bool := seed ++ [true]

private theorem extend_expands (seed : List Bool) : seed.length < (extend seed).length := by
  simp [extend]

-- This concrete expanding function is for accounting tests, with no security assumption.
example (seed : List Bool) (hseed : seed.length = 4) :
    (GeneratorPadding.generate 2 4 extend seed).length = 5 :=
  GeneratorPadding.length_generate (by decide)
    (fun seed h => by simpa only [h] using extend_expands seed) hseed

example : GeneratorPadding.generate 2 4 extend [false, true, true, false] =
    [false, true, true, true, false] := by decide

example : GeneratorPadding.generate 2 2 extend [true, false] = [true, false, true] := by decide

example : GeneratorPadding.generate 0 0 extend [] = [true] := by decide

example : GeneratorPadding.generate 2 4 extend [] = [true] := by decide

-- Every entry of a concrete polynomial-size grid fits one increasing efficient schedule.
example : ∃ common : ℕ → ℕ, ComputableInPolyTime common encUnary encUnary ∧
    StrictMono common ∧ (∀ n, n + 1 ≤ common n) ∧
    ∀ n index, index < EntropyGrid.size (n + 1) (16 * (n + 7)) →
      EntropyGrid.seedLength n (n + 1) 2 (16 * (n + 7)) index ≤ common n := by
  obtain ⟨common, hcommon, hmono, hself, hbound⟩ :=
    EntropyGrid.exists_common_seedLength
      (sourceBits := fun n => n + 1) (observationBound := fun _ => 2)
      (densityBound := fun n => 16 * (n + 7)) (by polytime) (by polytime) (by polytime)
  exact ⟨common, hcommon, hmono, hself, hbound⟩

end CslibFrontierTests.GeneratorPadding

/-! ### Nonmonotone reindexing schedules and uniform calibration -/

namespace CslibFrontierTests.GeneratorReindex

open Cslib Cslib.Crypto Cslib.BitString Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def schedule (n : ℕ) : ℕ := if n % 2 = 0 then n + 3 else n + 1

example : schedule 1 < schedule 0 := by decide

example : ∀ n, n + 1 ≤ schedule n := by
  intro n
  unfold schedule
  split_ifs <;> lia

example : GeneratorReindex.parameter schedule 0 = 0 := by decide
example : GeneratorReindex.parameter schedule 3 = 1 := by decide
example : GeneratorReindex.parameter schedule 4 = 3 := by decide

example : ComputableInPolyTime (GeneratorReindex.parameter schedule) encUnary encUnary := by
  apply GeneratorReindex.isPolyTime_parameter
  · unfold schedule
    fun_prop
  · fun_prop

example : GeneratorReindex.generate schedule (fun _ seed => seed ++ [true]) [] =
    [false] := by decide

example : GeneratorReindex.generate schedule (fun _ seed => seed ++ [true]) [true, false] =
    [true, false, false] := by decide

example : GeneratorReindex.generate schedule (fun _ seed => seed ++ [true])
    [false, true, false] = [false, true, true, false] := by decide

example : ComputableInPolyTime
    (GeneratorReindex.generate schedule (fun _ seed => seed ++ [true])) encBits encBits := by
  apply GeneratorReindex.isPolyTime_generate
  · unfold schedule
    fun_prop
  · fun_prop

example (real ideal challenge : ℕ → ProbComp Bool)
    (hreal : IsPPTOn encUnary encBool real)
    (hideal : IsPPTOn encUnary encBool ideal)
    (hchallenge : IsPPTOn encUnary encBool challenge) :
    IsPPTOn encUnary encBool (fun n => calibratedTest (real n) (ideal n) (challenge n)) := by
  fail_if_success (clear hreal; ppt)
  fail_if_success (clear hideal; ppt)
  fail_if_success (clear hchallenge; ppt)
  ppt

private def signedTest (index : ℕ) (word : List Bool) : ProbComp Bool :=
  pure (if index = 0 then word.headD false else !word.headD false)

example : Game.advantage
    (ProbComp.eval (pure [true] >>=
      UniformChoice.test 1 (pure [true]) (pure [false]) signedTest))
    (ProbComp.eval (pure [false] >>=
      UniformChoice.test 1 (pure [true]) (pure [false]) signedTest)) =
    1 := by
  rw [UniformChoice.advantage_eq]
  change (∑ i : Fin 2, _) / 2 = 1
  norm_num [Fin.sum_univ_two, signedTest, Game.advantage, Game.succProbability,
    ProbComp.eval_bind, ProbComp.eval_pure]

example (adversary : ℕ → ℕ → List Bool → ProbComp Bool)
    (hadversary : IsPPTOn (encProd (encProd encUnary encUnary) encBits) encBool
      (fun p => adversary p.1.1 p.1.2 p.2)) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n index, index ≤ n + 2 →
      Game.advantage (ProbComp.eval (sampleList n >>= adversary n index))
        (ProbComp.eval (sampleList n >>= adversary n index)) ≤ ε n := by
  apply ComputationallyIndistinguishable.uniform_bound
    (ComputationallyIndistinguishable.refl _) (by ppt) (by ppt) (by fun_prop)
      adversary hadversary

example : IsPPTOn (encProd encUnary encBits) encBool (fun p =>
    UniformChoice.test (p.1 + p.2.length) (sampleList p.1) (pure p.2)
      (fun index word => pure (decide (index ≤ word.length))) p.2.reverse) := by
  ppt

end CslibFrontierTests.GeneratorReindex

/-! ### XOR combination with captured programs -/

namespace CslibFrontierTests.GeneratorXor

open Cslib Cslib.BitString Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

example : listXor 4 [[true, false], [true, true, true], []] =
    [false, true, true, false] := by decide
example : listXor 3 [] = [false, false, false] := by decide
example : listXor 0 [[true], [false, true]] = [] := by decide

example : ComputableInPolyTime (fun p : ℕ × List (List Bool) =>
    listXor (p.1 + 1) (p.2.reverse ++ [[true]]))
    (encProd encUnary (encList encBits)) encBits := by fun_prop

example : ComputableInPolyTime (fun p : ℕ × List (List Bool) =>
    listXor (p.1 + 1) (p.2.map fun row => row.reverse))
    (encProd encUnary (encList (encList encBool))) encBits := by polytime

private def candidate (index : ℕ) (seed : List Bool) : List Bool :=
  seed ++ [decide (index = 0)]

example : GeneratorXor.generate 2 2 3 candidate [true, false, false, true] =
    [true, true, true] := by decide
example : GeneratorXor.generate 2 2 3 candidate [] = [false, false, true] := by decide
example : GeneratorXor.generate 0 2 3 candidate [true, false] =
    [false, false, false] := by decide
example : GeneratorXor.generate 2 0 2 candidate [] = [true, false] := by decide
example : GeneratorXor.generate 2 2 0 candidate [true] = [] := by decide

example (generator : ℕ → ℕ → List Bool → List Bool)
    (hgenerator : ComputableInPolyTime (fun p => generator p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) encBits) :
    ComputableInPolyTime (fun p : ℕ × List Bool =>
      GeneratorXor.generate (p.1 + 1) (p.1 + 2) (p.1 + 3) (generator p.1) p.2.reverse)
      (encProd encUnary encBits) encBits := by
  fail_if_success (clear hgenerator; polytime)
  polytime

example : ComputableInPolyTime (fun p : ℕ × List Bool =>
    listXor (p.1 + 3) ((List.range (p.1 + 1)).map fun i =>
      listRow (p.1 + 2) i p.2 ++ [decide (i = 0)]))
    (encProd encUnary encBits) encBits := by fun_prop

example (generator : ℕ → ℕ → List Bool → List Bool)
    (adversary : ℕ → List Bool → ProbComp Bool)
    (hgenerator : ComputableInPolyTime (fun p => generator p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) encBits)
    (hadversary : IsPPTOn (encProd encUnary encBits) encBool
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encBits) encBool (fun p : ℕ × List Bool =>
      GeneratorXor.test (p.1 + 1) (p.1 + 2) (p.1 + 3) (generator p.1) p.1
        (adversary p.1) p.2.reverse) := by
  fail_if_success (clear hgenerator; ppt)
  fail_if_success (clear hadversary; ppt)
  ppt

example (adversary : ℕ → List Bool → ProbComp Bool)
    (hadversary : IsPPTOn (encProd encUnary encBits) encBool
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary (encList encBool)) encBool (fun p : ℕ × List Bool =>
      GeneratorXor.test (p.1 + 1) 2 3 (fun i seed => seed ++ [decide (i = p.1)]) 0
        (adversary p.1) (p.2.reverse ++ [false])) := by ppt

end CslibFrontierTests.GeneratorXor
