/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Circuit.Boolean.Iteration.Batch
import CslibFrontier.Computability.Circuit.Boolean.Iteration.CounterBatch
import CslibFrontier.Computability.Circuit.Boolean.Iteration.DepthSearch
import CslibFrontier.Computability.Circuit.Boolean.Iteration.InPlace
import CslibFrontier.Computability.Circuit.Boolean.Iteration.LongTime
import CslibFrontier.Computability.Circuit.Boolean.Iteration.NavigationWord
import CslibFrontier.Computability.Circuit.Boolean.Iteration.PrimeCycles
import CslibFrontier.Computability.Circuit.Boolean.Iteration.SequentialSquaring
import CslibFrontier.Computability.Circuit.Boolean.Iteration.SparseDisplacement
import CslibFrontier.Computability.Circuit.Boolean.Iteration.SparseNavigation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Boolean circuit iteration: concrete executable and boundary witnesses

Consolidates concrete word-level `decide` checks and boundary/counterexample witnesses across
Boolean circuit iteration, batched/promised iteration, cycle dynamics, in-place machines,
sequential squaring, modular counters, and sparse-counter navigation.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Iteration

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Iteration
open Cslib.FunctionalGraph

/-! ### Word primitives, residues, and records -/

example :
    selectBits (BitVec.ofNat 2 1) ![![true, false], ![false, true]] = ![false, true] ∧
    selectBits (BitVec.ofNat 2 3) ![![true, false], ![false, true]] = ![false, false] ∧
    selectBits (BitVec.ofNat 1 0) ![![true, false], ![false, false], ![false, true]] =
      ![true, false] ∧
    (repeatWordIndex 10 5 (BitVec.ofNat 3 2) (BitVec.ofNat 3 5)).toNat = 4 ∧
    Record.collision (Record.query (n := 1) (w := 2) ![true] 0)
      (Record.stored ![true] ![false]) = true ∧
    Record.collision (Record.query (n := 1) (w := 2) ![true] 0)
      (Record.query ![true] 0) = false ∧
    Record.collision (Record.pad (n := 1) (w := 2)) Record.pad = false := by
  decide

/-! ### Input-time, shared lookup, and promised-batch boundaries -/

private def inc (x : BitString 2) : BitString 2 := ![!x 0, x 1 ^^ x 0]

example :
    inputTimeIterate inc 2 ![false, false, true, true] = ![true, true] ∧
    inputTimeIterate inc 2 ![true, false, false, true] = ![true, true] ∧
    inputTimeIterate inc 0 ![true, false] = ![true, false] ∧
    lookupOr ![![true, false], ![false, true]] ![![true], ![false]] ![true, false] = ![true] ∧
    lookupOr ![![true, false], ![false, true]] ![![true], ![false]] ![true, true] = ![false] ∧
    lookupOr ![![true, false], ![true, false]] ![![true, false], ![false, true]]
      ![true, false] = ![true, true] ∧
    finishHit (w := 2) inc 1 ![false, false] ![![true, true], ![true, false]]
      ![false, true] = ![false, true] :=
  ⟨by decide, by decide, (inputTimeIterate_zero inc ![true, false]).trans (by decide),
   by decide, by decide, by decide, by decide⟩

private def flipTail : Circuit signature 2 2 :=
  ⟨.gate .empty ⟨.not, fun _ => .input 1⟩, ![.input 0, .gate 0]⟩

private def leftHalf : Finset (BitString 2) := {![false, false], ![false, true]}

-- Proper promise boundary, strict batch-budget improvement, and non-invariant prefix witness.
example :
    batchBudget 2 1 leftHalf.card 1 1 = powerBudget 2 1 leftHalf.card 1 ∧
    (¬∀ member : Fin 3,
      BitString.block ![true, false, false, true, false, false] member ∈ leftHalf) ∧
    (batchBudget 2 1 leftHalf.card 3 1 = 165 ∧ batchBudget 2 1 4 3 1 = 219) ∧
    flipTail.eval interpretation ![false, false] ∉
      ({![false, false]} : Finset (BitString 2)) :=
  ⟨batchBudget_one 2 1 leftHalf.card 1, by decide, by decide, by decide⟩

/-! ### Dynamics word computations -/

example (d : BitVec 3) :
    (streamRemainder (BitVec.ofNat 4 5) ![true, false, true, true]).toNat = 3 ∧
    streamRemainder d (fun i : Fin 0 => i.elim0) = 0 ∧
    (subMod (BitVec.ofNat 4 2) (BitVec.ofNat 4 7) (BitVec.ofNat 4 5)).toNat = 0 ∧
    (subMod (BitVec.ofNat 4 1) (BitVec.ofNat 4 3) (BitVec.ofNat 4 5)).toNat = 3 ∧
    scanMin ![3, 1, 2] 5 3 = 1 ∧
    scanMin ![3, 1, 2] 5 0 = 5 ∧
    firstIndex (w := 3) ![false, true, true] = BitVec.ofNat 3 1 ∧
    firstIndex (w := 3) ![false, false] = 0 ∧
    (∀ μ < 8, (if μ = 0 then 0 else searchBelow 3 μ 3 + 1) = μ) ∧
    labelPhase (correctLabel (labelBits ![true] (BitVec.ofNat 3 3) (BitVec.ofNat 3 1)) 5) =
      BitVec.ofNat 3 2 ∧
    compressedTime 2 (BitVec.ofNat 5 3) ![true, false, true, false] = BitVec.ofNat 5 5 ∧
    compressedTime 2 (BitVec.ofNat 5 3) ![false, false, true, true] = BitVec.ofNat 5 6 :=
  ⟨by decide, rfl, by decide, by decide, by decide, rfl, by decide, by decide,
   by decide, by decide, by decide, by decide⟩

/-! ### Multi-head in-place machine tie-breaking & boundary clamping -/

private def boundaryTieMachine : InPlace.Machine Bool Bool 2 where
  δ q r _ last :=
    if q then (true, r, fun _ => .stay)
    else (last 1, ![false, true], ![.left, .right])
  start := false
  halting q := q = true
  embed := id

private theorem boundaryTieMachine_absorbing : boundaryTieMachine.HaltingAbsorbing := by
  intro q hq r _ _; subst hq; rfl

-- Simultaneous write tie broken in favor of head 1, `.left`/`.right` boundary clamping, and
-- halting absorption; halting-time bound `32` strictly beats config count `144`.
example :
    let z0 := boundaryTieMachine.init ![false, false, false]
    boundaryTieMachine.step^[1] z0 =
      { tape := ![true, false, false], heads := ![0, 1], state := false } ∧
    boundaryTieMachine.step^[2] z0 =
      { tape := ![false, true, false], heads := ![0, 2], state := false } ∧
    boundaryTieMachine.step^[3] z0 =
      { tape := ![false, true, true], heads := ![0, 2], state := true } ∧
    boundaryTieMachine.step^[4] z0 =
      { tape := ![false, true, true], heads := ![0, 2], state := true } := by
  decide

example :
    Fintype.card (InPlace.Config Bool Bool 3 2) = 144 ∧
    (InPlace.reach boundaryTieMachine 3).card ≤ 32 :=
  ⟨by rw [InPlace.card_config]; decide,
    InPlace.reach_card_le_time boundaryTieMachine boundaryTieMachine_absorbing 3 fun x =>
      ⟨3, le_rfl,
        show (boundaryTieMachine.step^[3] (boundaryTieMachine.init x)).state = true by
          revert x; decide⟩⟩

/-! ### Sequential squaring non-unit & non-squarefree boundaries -/

private theorem squarefree_15 : Squarefree (15 : ℕ) := by
  rintro (_ | _ | _ | _ | d) ⟨k, hk⟩
  · omega
  · exact isUnit_one
  · omega
  · omega
  · rcases k with _ | k
    · omega
    · nlinarith

-- Non-unit `3 : ZMod 15` still satisfies `pow_carmichael_succ`, whereas non-squarefree `M = 4`
-- fails at nilpotent `2 : ZMod 4`.
example (T : ℕ) :
    ¬ IsUnit (3 : ZMod 15) ∧
    (3 : ZMod 15) ^ (SequentialSquaring.carmichael 15 + 1) = (3 : ZMod 15) ∧
    (fun y : ZMod 1 => y ^ 2)^[T] (0 : ZMod 1) =
      (0 : ZMod 1) ^ SequentialSquaring.reducedExponent 1 T ∧
    ¬ Squarefree (4 : ℕ) ∧
    (2 : ZMod 4) ^ (SequentialSquaring.carmichael 4 + 1) ≠ (2 : ZMod 4) := by
  refine ⟨?_, SequentialSquaring.pow_carmichael_succ squarefree_15 3,
    SequentialSquaring.iterate_square_reduced squarefree_one T 0, fun h => ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have h := congrArg (fun z : ZMod 15 => (5 : ZMod 15) * z) hu
    have h0 : (5 : ZMod 15) * 3 = 0 := by decide
    have h5 : (5 : ZMod 15) ≠ 0 := by decide
    exact h5 ((Units.mul_left_eq_zero u).mp (h.trans h0))
  · have h2 := Nat.isUnit_iff.mp (h 2 ⟨1, by ring⟩); omega
  · obtain ⟨k, hk⟩ : ∃ k, SequentialSquaring.carmichael 4 + 1 = k + 2 :=
      ⟨SequentialSquaring.carmichael 4 - 1, by
        have := SequentialSquaring.carmichael_pos 4; omega⟩
    rw [hk, pow_add, show (2 : ZMod 4) ^ 2 = 0 by decide, mul_zero]; decide

/-! ### Batched modular counters and non-vacuous `PrimeCycleData` -/

private noncomputable def samplePrimeCycleData : PrimeCycleData 1 3 :=
  PrimeCycleData.ofHash 1 1 (fun _ => 0) (fun _ => by decide)

example : Function.Bijective samplePrimeCycleData.step :=
  samplePrimeCycleData.step_bijective

private def sampleTwoBlockState : BitString (2 * (2 + 2)) :=
  fun i =>
    if (finProdFinEquiv.symm i).1 = 0 then
      ModulusCounter.pack (3 : BitVec 2) (2 : BitVec 2) (finProdFinEquiv.symm i).2
    else
      ModulusCounter.pack (0 : BitVec 2) (1 : BitVec 2) (finProdFinEquiv.symm i).2

-- Active block advances mod 3 while zero-modulus block remains fixed; `power 1 ≠ id` at `k = 2`.
example :
    counterBlock (counterBatchPower (r := 2) (k := 2) 2 sampleTwoBlockState) 0 =
      ModulusCounter.pack (3 : BitVec 2) (1 : BitVec 2) ∧
    counterBlock (counterBatchPower (r := 2) (k := 2) 2 sampleTwoBlockState) 1 =
      ModulusCounter.pack (0 : BitVec 2) (1 : BitVec 2) ∧
    ModulusCounter.power (k := 2) 1 ≠ id := by
  refine ⟨by funext b; revert b; decide, by funext b; revert b; decide, fun h => ?_⟩
  have hbit := congrFun (congrFun h (ModulusCounter.pack (2 : BitVec 2) (0 : BitVec 2)))
    (Fin.natAdd 2 ⟨0, by decide⟩)
  revert hbit; decide

/-! ### Sparse displacement, non-injectivity counterexample, and interval chart -/

attribute [local instance] counterChartWordOrder

-- Width-0 boundary, wraparound cuts, widened modular addition/subtraction, and AP visit counts.
example :
    displacementCuts (id : BitVec 0 → BitVec 0) = ∅ ∧
    displacementCuts (fun x : BitVec 2 => -x) = {0, 1, 2, 3} ∧
    thresholdSum (displacementCuts (fun x : BitVec 2 => -x))
      (fun i => displacement (fun x : BitVec 2 => -x) (BitVec.ofNat 2 (i + 1)) -
        displacement (fun x : BitVec 2 => -x) (BitVec.ofNat 2 i))
      (displacement (fun x : BitVec 2 => -x) 0) 3 = 2 ∧
    addResidue (7 : BitVec 3) 6 6 = 5 ∧
    addResidue (0 : BitVec 0) 0 0 = 0 ∧
    (streamRemainder (4 : BitVec 4)
      (fun i : Fin 6 => (63 : BitVec 6).getLsbD i.val)).toNat = 3 ∧
    subtractResidues (5 : BitVec 3) 2 7 = 3 ∧
    subtractResidues (2 : BitVec 3) 5 7 = 4 ∧
    subtractResidues (0 : BitVec 3) 6 7 = 1 ∧
    subtractResidues (0 : BitVec 0) 0 0 = 0 ∧
    arithmeticProgressionCount 5 3 4 = 0 ∧
    arithmeticProgressionCount 2 0 10 = 1 ∧
    arithmeticProgressionCount 2 3 11 = 4 := by
  decide

-- Without injectivity, a single edited input creates four commutator defects.
private def edit (x : Fin 4) : Fin 4 := if x = 0 then 1 else x

example :
    Function.Commute (fun _ : Fin 4 => 0) id ∧
    disagreement id edit = {0} ∧
    disagreement ((fun _ : Fin 4 => 0) ∘ edit) (edit ∘ (fun _ => 0)) = Finset.univ := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · ext x; fin_cases x <;> simp [mem_disagreement, edit]
  · ext x; simp [mem_disagreement, edit]

-- Concrete `CounterIntervalChart` contract witness on a two-cycle permutation.
private def twoCycles : Equiv.Perm (BitVec 2) :=
  (Equiv.swap 1 3).trans (Equiv.addRight 1)

private def twoIntervalChart : CounterIntervalChart twoCycles 2 where
  start j := 2 * j.val
  stop j := 2 * j.val + 2
  start_lt_stop := by intro j; lia
  stop_le := by intro j; have := j.isLt; lia
  covers := by decide
  path := by
    intro j d hd
    have hd' : d < 2 := by lia
    interval_cases d <;> fin_cases j <;> decide

example (x : BitVec 2) :
    twoIntervalChart.encode x = wordCycleLabel twoCycles x ∧
    twoIntervalChart.decode (canonicalCycle twoCycles x)
      (BitVec.ofNat (chartWidth 2) (phase twoCycles x)) = (fun i => x.getLsbD i.val) :=
  ⟨twoIntervalChart.encode_spec twoCycles.injective x,
   twoIntervalChart.decode_spec twoCycles.injective x⟩

end CslibFrontierTests.Iteration
