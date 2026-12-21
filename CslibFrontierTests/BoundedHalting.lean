/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.EXP.Separation
import CslibFrontier.Computability.Complexity.Classes.Immune.Complete
import CslibFrontier.Computability.Complexity.Problems.BoundedSTCON.Membership
import CslibFrontier.Computability.Complexity.Problems.BoundedTermination
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.BoundedPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partialize
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum

/-!
# Bounded halting, termination, STCON, prefix computation, and uniform sampling tests

Consolidated boundary, encoding-layout (`encBoundedSTCON`), and non-vacuity tests for bounded
halting/termination, bounded STCON, bounded-prefix TM computation, and bounded uniform
sampling.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.BoundedHalting

namespace CslibFrontierTests.BoundedHalting

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Cslib.BitString

/-- Halt at once, emitting the symbol `1` (`eBit true`), whatever the input head reads. -/
def acceptAct : Act := ⟨0, [], some 1, none⟩

/-- A machine with no work tapes that accepts every input in one step. -/
def acceptDesc : Desc :=
  ⟨0, 0, [(⟨0, none, []⟩, acceptAct), (⟨0, some 0, []⟩, acceptAct), (⟨0, some 1, []⟩, acceptAct)]⟩

/-- With one step, the accepting machine accepts the input `[true]`. -/
example : BoundedComputation.mk acceptDesc [true] [true] ∈ BoundedHalting := by
  rw [BoundedHalting.mk_mem_iff]
  decide

/-- The accepting machine also accepts the empty input with the step bound `2`, written `10`. -/
example : BoundedComputation.mk acceptDesc [] [true, false] ∈ BoundedHalting := by
  rw [BoundedHalting.mk_mem_iff]
  decide

/-- With the step bound zero, no machine accepts: it has not halted. -/
example (d : Desc) (x : List Bool) : BoundedComputation.mk d x [] ∉ BoundedHalting := by
  rw [BoundedHalting.mk_mem_iff]
  intro h
  exact Bool.false_ne_true (congrArg Prod.snd h)

/-- Bounded halting and its complement are nonempty, since `∅` and the universe are in `P`. -/
example : BoundedHalting.Nonempty ∧ BoundedHaltingᶜ.Nonempty := by
  constructor
  · by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact BoundedHalting.notMem_P (h ▸ ⟨fun _ => false, by fun_prop, fun _ => by simp⟩)
  · by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    exact BoundedHalting.notMem_P (h ▸ ⟨fun _ => true, by fun_prop, fun _ => by simp⟩)

/-- The diagonal problem of the time hierarchy, which is not in `P`, reduces to bounded halting. -/
example : PolyTimeReducible encBits encBits {x | diagonal x = true} BoundedHalting :=
  BoundedHalting.polyTimeHard_EXP encBits _ setOf_diagonal_mem_EXP

/-- Bounded halting strictly contains an infinite problem in `P`. -/
example : ∃ B ∈ P encBits, B.Infinite ∧ B ⊂ BoundedHalting :=
  let ⟨⟨B, hB, hinf, hsub⟩, _⟩ := BoundedHalting.exists_infinite_subset_mem_P
  ⟨B, hB, hinf, hsub.ssubset_of_ne fun h => BoundedHalting.notMem_P (h ▸ hB)⟩

/-- `E` is strictly between `P` and `EXP`, and is neither `NP` nor `PSPACE`. -/
example : P encBits ⊂ E encBits ∧ E encBits ⊂ EXP encBits ∧ E encBits ≠ NP encBits ∧
    E encBits ≠ PSPACE encBits :=
  ⟨P_ssubset_E, E_ssubset_EXP, E_ne_NP, E_ne_PSPACE⟩

end CslibFrontierTests.BoundedHalting

end CslibFrontierTests.Merged.BoundedHalting

namespace CslibFrontierTests.Merged.BoundedTermination

namespace CslibFrontierTests.BoundedTermination

open Cslib Cslib.Complexity Cslib.BitString Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.Universal BoundedComputation

private def haltAct (out : Option ℕ) : Act := ⟨0, [], out, none⟩
private def haltDesc (out : Option ℕ) : Desc :=
  ⟨0, 0, [(⟨0, none, []⟩, haltAct out), (⟨0, some 0, []⟩, haltAct out),
    (⟨0, some 1, []⟩, haltAct out)]⟩

-- Empty and false outputs both count as termination, but neither is accepting output [true].
example : mk (haltDesc none) [] [true] ∈ BoundedTermination := by
  rw [BoundedTermination.mk_mem_iff]
  decide
example : mk (haltDesc none) [] [true] ∉ BoundedHalting := by
  rw [BoundedHalting.mk_mem_iff]
  decide
example : mk (haltDesc (some 0)) [true] [true] ∈ BoundedTermination := by
  rw [BoundedTermination.mk_mem_iff]
  decide
example : mk (haltDesc (some 0)) [true] [true] ∉ BoundedHalting := by
  rw [BoundedHalting.mk_mem_iff]
  decide

-- The canonical-triple theorem also applies to a concrete native binary machine.
private def quietMachine : MultiTapeTM 0 Bool Unit :=
  ofTr () fun _ _ _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }

private def eUnit : Unit ↪ ℕ := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

example (x : List Bool) : mk (desc eUnit eBit quietMachine) x [true] ∈ BoundedTermination := by
  rw [BoundedTermination.mk_desc_mem_iff]
  have hc : binaryValue [true] = 1 := by
    have h := binaryValue_replicate_true 1
    simp only [List.replicate_succ, List.replicate_zero, pow_one] at h
    omega
  rw [hc]
  change (quietMachine.step (quietMachine.initCfg x)).Halted
  rw [step_of_state (q := ()) rfl]
  simp only [quietMachine, tr_ofTr]
  rfl

-- Clock zero excludes even a one-step halter; halting exactly at the bound is included above.
example (d : Desc) (x : List Bool) : mk d x [] ∉ BoundedTermination := by
  rw [BoundedTermination.mk_mem_iff]
  exact Bool.false_ne_true

private def loopAct : Act := ⟨0, [], some 1, some 0⟩
private def loopDesc : Desc :=
  ⟨0, 0, [(⟨0, none, []⟩, loopAct), (⟨0, some 0, []⟩, loopAct),
    (⟨0, some 1, []⟩, loopAct)]⟩

-- Emitting true while continuing to run does not count as termination.
example : mk loopDesc [] [true, true] ∉ BoundedTermination := by
  rw [BoundedTermination.mk_mem_iff]
  decide

-- Partialization diverges at every clock after a true verdict; reuse the native halting API.
example {k : ℕ} {State : Type} [Fintype State] (tm : MultiTapeTM k Bool State)
    (eS : (Option State × Option Bool) ↪ ℕ) (x c : List Bool)
    (h : tm.Computes x [true]) : mk (desc eS eBit tm.partialize) x c ∉ BoundedTermination := by
  rw [BoundedTermination.mk_desc_mem_iff]
  intro ht
  have hc : tm.Computes x (encPartial none) := by simpa using h
  have hn : ¬tm.partialize.Halts x := by simpa using hc.halts_partialize
  exact hn ⟨binaryValue c, ht⟩

example (w : List Bool) : mk (descOf w) (inputOf w) (clockOf w) ∈ BoundedTermination ↔
    w ∈ BoundedTermination := BoundedTermination.mem_reencode_iff w

example : BoundedTermination ∈ E encBits ∧ BoundedTermination ∉ P encBits ∧
    PolyTimeComplete @EXP encBits BoundedTermination :=
  ⟨BoundedTermination.mem_E, BoundedTermination.notMem_P, BoundedTermination.polyTimeComplete_EXP⟩

example : PolyTimeReducible encBits encBits BoundedHalting BoundedTermination :=
  BoundedTermination.boundedHalting_polyTimeReducible

end CslibFrontierTests.BoundedTermination

end CslibFrontierTests.Merged.BoundedTermination

namespace CslibFrontierTests.Merged.BoundedSTCON

open Cslib.Complexity Turing.MultiTapeTM

private def edge : STCONInstance where
  n := 2
  adj u v := decide (u.val = 0 ∧ v.val = 1)
  s := 0
  t := 1

-- The generated record encoding keeps the matrix graph framed and the bound binary.
example (I : BoundedSTCONInstance) :
    encBoundedSTCON I = delimit (encSTCON I.graph) ++ encNat I.bound := rfl

example : (⟨edge, 1⟩ : BoundedSTCONInstance) ∈ BoundedSTCON := by
  exact Relation.RelatesWithinSteps.single (by rfl)

example : (⟨edge, 0⟩ : BoundedSTCONInstance) ∉ BoundedSTCON := by
  intro h
  have := Relation.RelatesWithinSteps.zero h
  have := congrArg Fin.val this
  contradiction

example : (⟨{ edge with t := edge.s }, 0⟩ : BoundedSTCONInstance) ∈ BoundedSTCON :=
  Relation.RelatesWithinSteps.refl _

-- A bound exponentially larger than the graph does not enlarge the layered instance.
example : (⟨edge, 2 ^ 100⟩ : BoundedSTCONInstance).layered.n = 6 := by decide

example (I : BoundedSTCONInstance) : I.layered ∈ STCON ↔ I ∈ BoundedSTCON :=
  I.layered_mem_iff

example : BoundedSTCON ∈ NL encBoundedSTCON := BoundedSTCON.mem_NL

end CslibFrontierTests.Merged.BoundedSTCON

namespace CslibFrontierTests.Merged.BoundedPrefix

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.BoundedPrefix

open Cslib Turing.MultiTapeTM

def boundedPrefixMatch (p : List Bool × List Bool) : Bool :=
  decide (p.2.length ≤ p.1.length) && (p.2.take p.1.length == p.1)

theorem polyTime_boundedPrefixMatch :
    ComputableInPolyTime boundedPrefixMatch (encProd encBits encBits) encBool := by
  unfold boundedPrefixMatch
  fun_prop

theorem boundedPrefixMatch_take (a raw : List Bool) :
    boundedPrefixMatch (a, raw) = boundedPrefixMatch (a, raw.take (a.length + 1)) := by
  by_cases hle : raw.length ≤ a.length
  · rw [List.take_of_length_le (hle.trans (Nat.le_succ _))]
  · have hgt : a.length < raw.length := Nat.lt_of_not_ge hle
    have htakeLen : (raw.take (a.length + 1)).length = a.length + 1 := by
      simp [List.length_take, hgt]
    simp [boundedPrefixMatch, hle, htakeLen]

example :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State)
      (t s : ℕ → ℕ),
      PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      (∀ (a : List Bool) (N : ℕ),
        tm.ComputesInTimeAndSpace
          (encProd encBits encBits (a, List.replicate N true))
          (encBool (boundedPrefixMatch (a, List.replicate N true)))
          (t a.length) (s a.length)) ∧
      tm.ComputesInTimeAndSpace
        (encProd encBits encBits ([true, false], List.replicate 1000 true))
        (encBool false) (t 2) (s 2) := by
  obtain ⟨k, State, hfin, tm, t, s, ht, hs, hrun⟩ :=
    computableInTimeAndSpace_boundedPrefix
      (encA := encBits) (encB := encBool) (cap := List.length)
      ComputableInPolyTime.length_bits polyTime_boundedPrefixMatch boundedPrefixMatch_take
  refine ⟨k, State, hfin, tm, t, s, ht, hs, fun a N => hrun (a, List.replicate N true), ?_⟩
  have hfalse : boundedPrefixMatch ([true, false], List.replicate 1000 true) = false := by
    unfold boundedPrefixMatch
    rw [show decide ((List.replicate 1000 true).length ≤ [true, false].length) = false by
      rw [List.length_replicate]; decide]
    rfl
  have hgoal := hrun ([true, false], List.replicate 1000 true)
  rwa [hfalse] at hgoal

end CslibFrontierTests.BoundedPrefix

end CslibFrontierTests.Merged.BoundedPrefix

namespace CslibFrontierTests.Merged.BoundedUniform

namespace CslibFrontierTests.BoundedUniform

open Cslib Cslib.ProbComp Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

example (attempts bound : ℕ) :
    ProbComp.eval (sampleUniformInterval 0 attempts) = PMF.pure none ∧
    sampleUniformInterval bound 0 = pure none := by
  exact ⟨by simp, rfl⟩

-- Three accepted indices each have dyadic mass 1/4; the remaining 1/4 is explicit failure.
example :
    (ProbComp.eval (sampleUniformInterval 3 1) (some 0)).toReal = 1 / 4 ∧
    (ProbComp.eval (sampleUniformInterval 3 1) (some 2)).toReal = 1 / 4 ∧
    (ProbComp.eval (sampleUniformInterval 3 1) (some 3)) = 0 ∧
    (ProbComp.eval (sampleUniformInterval 3 3) none).toReal = 1 / 64 := by
  refine ⟨?_, ?_, by simp [eval_sampleUniformInterval_some], ?_⟩
  · rw [eval_sampleUniformInterval_some_toReal (by decide : 0 < 3)]
    norm_num [intervalFailure, dyadicSize, show Nat.log 2 3 = 1 by decide]
  · rw [eval_sampleUniformInterval_some_toReal (by decide : 0 < 3)]
    norm_num [intervalFailure, dyadicSize, show Nat.log 2 3 = 1 by decide]
  · rw [eval_sampleUniformInterval_none]
    norm_num [intervalFailure, dyadicSize, show Nat.log 2 3 = 1 by decide]

-- Conditional 1/3 is not asserted to be the unconditional mass or an exact PPT sampler.
example : (ProbComp.eval (sampleUniformInterval 3 1) (some 0)).toReal /
    (((ProbComp.eval (sampleUniformInterval 3 1)).map Option.isSome) true).toReal = 1 / 3 :=
  sampleUniformInterval_conditional (by decide) (by decide) (by decide)

-- Radius zero is a singleton reference box, but the generic finite-attempt sampler can fail.
example (radius : ℕ) :
    sampleIntegerBox radius 0 0 = pure (some []) ∧
    (ProbComp.eval (sampleIntegerBox 1 2 0) none).toReal = 1 ∧
    (ProbComp.eval (sampleIntegerBox 1 2 1) none).toReal = 7 / 16 ∧
    (ProbComp.eval (sampleIntegerBox 1 2 1) (some [-1, 1])).toReal = 1 / 16 ∧
    (ProbComp.eval (sampleIntegerBox 0 1 1) none).toReal = 1 / 2 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [eval_sampleIntegerBox_none]
    norm_num
  · rw [eval_sampleIntegerBox_none]
    norm_num [intervalFailure, dyadicSize, show Nat.log 2 3 = 1 by decide]
  · have href : integerBoxLaw 1 2 [-1, 1] = (3 : ℝ≥0∞)⁻¹ ^ 2 := by
      simpa using integerBoxLaw_apply_index 1 2 ![0, 2]
    rw [eval_sampleIntegerBox_some_toReal, href]
    norm_num [intervalFailure, dyadicSize, show Nat.log 2 3 = 1 by decide]
  · rw [eval_sampleIntegerBox_none]
    norm_num [intervalFailure, dyadicSize, show Nat.log 2 3 = 1 by decide]

-- Radius, dimension and attempts are all runtime parameters, not fixed Lean constants.
example : IsPPTOn (encProd encUnary (encProd encUnary encUnary))
  (encSilentOption (encList encIntUnary))
    (fun p : ℕ × ℕ × ℕ => sampleIntegerBox p.1 p.2.1 p.2.2) := by
  apply isPPTOn_sampleIntegerBox <;> polytime

-- The same sampler supports an exponentially large binary bound; no unary 2^width is charged.
example : IsPPTOn (encProd encUnary encUnary) (encSilentOption encNat)
    (fun p : ℕ × ℕ => sampleUniformInterval (2 ^ p.1) p.2) := by
  apply isPPTOn_sampleUniformInterval_binary
  · exact ComputableInPolyTime.binary_two_pow.comp (by fun_prop)
  · polytime

-- Every supported outcome of `sampleIntegerBox 1 2 1` has encoded length at most `2 * 5 + 1 = 11`.
example {out : Option (List ℤ)}
    (h : out ∈ (ProbComp.eval (sampleIntegerBox 1 2 1)).support) :
    (encSilentOption (encList encIntUnary) out).length ≤ 11 := by
  have := length_enc_sampleIntegerBox h
  omega

end CslibFrontierTests.BoundedUniform

end CslibFrontierTests.Merged.BoundedUniform
