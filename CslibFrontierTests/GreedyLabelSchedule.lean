/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

import CslibFrontier.Computability.PolyTime.GreedyLabelSchedule
import CslibFrontier.Computability.PolyTime.GreedySlotScore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for runtime balanced label schedules
-/

namespace CslibFrontierTests.GreedyLabelSchedule

open Finset Cslib.BalancedSchedules Cslib.GenericRAM Turing.MultiTapeTM

-- Outer index decoding, capping, no-op on assigned/out-of-range slots, and Q=0/r=0/r=1/E=0 regimes.
example : slotOfIndex 3 2 1 = some (false, 1) ∧ slotOfIndex 3 2 4 = some (true, 1) ∧
    slotOfIndex 3 2 5 = none ∧ slotOfIndex 3 2 99 = none ∧
    pendingSlotOfState
      (0, ⟨⟨⟨2, 1, 2⟩, ⟨2, 4⟩, [(0, 0)]⟩, ⟨[some [1, 0], none], [none]⟩⟩) = none := by
  decide +kernel
example : greedySlotStepBody
      (0, ⟨⟨⟨2, 1, 2⟩, ⟨2, 4⟩, [(0, 0)]⟩, ⟨[some [1, 0], none], [none]⟩⟩) =
    ⟨⟨⟨2, 1, 2⟩, ⟨2, 4⟩, [(0, 0)]⟩, ⟨[some [1, 0], none], [none]⟩⟩ := rfl
example : greedySlotStepBody
      (7, ⟨⟨⟨2, 1, 2⟩, ⟨2, 4⟩, [(0, 0)]⟩, ⟨[some [1, 0], none], [none]⟩⟩) =
    ⟨⟨⟨2, 1, 2⟩, ⟨2, 4⟩, [(0, 0)]⟩, ⟨[some [1, 0], none], [none]⟩⟩ := rfl
example : constructBalancedSchedules 2 3 0 2 4 [(0, 1)] = ([[], []], [[], [], []]) ∧
    constructBalancedSchedules 2 2 2 0 4 [(0, 1)] = ([[0, 0], [0, 0]], [[0, 0], [0, 0]]) ∧
    constructBalancedSchedules 2 2 3 1 2 [(0, 0)] =
      ([[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]) ∧
    constructBalancedSchedules 2 3 2 3 4 [] =
      ([[0, 0], [1, 1]], [[0, 0], [0, 0], [0, 0]]) := by decide +kernel

-- Nontrivial 2-variable, 4-factor hypergraph with non-empty factors 0, 2 and empty factors 1, 3.
private def testEdges : List (ℕ × ℕ) := [(0, 0), (0, 1), (2, 0), (2, 1)]
private def testEdge : Fin 4 → Fin 4 × Fin 2
  | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (0, 1) | ⟨2, _⟩ => (2, 0) | ⟨3, _⟩ => (2, 1)

example : edgesOfFin testEdge = testEdges ∧
    normalizeEmptyFactorSchedules 2 testEdges [[1, 1], [1, 0], [0, 1], [1, 1]] =
      [[1, 1], [0, 0], [0, 1], [0, 0]] ∧
    greedySchedulePass 2 4 2 2 4 testEdges =
      ⟨[some [0, 0], some [1, 1]], [some [0, 0], some [0, 0], some [1, 0], some [0, 0]]⟩ ∧
    constructBalancedSchedules 2 4 2 2 4 testEdges =
      ([[0, 0], [1, 1]], [[0, 0], [0, 0], [1, 0], [0, 0]]) := by decide +kernel
-- Exact evaluation of greedyLabelPass and concrete occupancy bounds on testEdge.
example : (let slots : List (Fin 2 ⊕ Fin 4) :=
      (List.ofFn fun v : Fin 2 => Sum.inl v) ++ (List.ofFn fun f : Fin 4 => Sum.inr f)
    let res := greedyLabelPass testEdge 4 (candidateScheduleList (by decide : 1 ≤ 2) 2) slots
      (fun _ => none, fun _ => none)
    (⟨partialScheduleListOfFin res.1, partialScheduleListOfFin res.2⟩ : PartialSchedules)) =
    ⟨[some [0, 0], some [1, 1]], [some [0, 0], some [0, 0], some [1, 0], some [0, 0]]⟩ := by
  rw [← greedySchedulePass_eq_greedyLabelPass (by decide : 1 ≤ 2) testEdge 4]
  change greedySchedulePass 2 4 2 2 4 testEdges = _; decide +kernel
example : let a := constructedVarSchedule (by decide : 1 ≤ 2) 2 4 2 4 (edgesOfFin testEdge)
    let d := constructedFactorSchedule (by decide : 1 ≤ 2) 2 4 2 4 (edgesOfFin testEdge)
    (∀ u : (Fin 2 → Fin 2) × (Fin 2 → Fin 2),
      occupancy (fun e => (a (testEdge e).2, d (testEdge e).1)) u ≤ 1) ∧
    (∀ t : Fin 2, ∀ g : Fin 2, occupancy (fun v => a v t) g ≤ 1) := by decide +kernel
-- Nonvacuous Lemma 4.5 instance (r=2, Q=1, n=96, m=50, E=96, b=1, w=2; empty factors 48, 49).
private def balancedEdge (e : Fin 96) : Fin 50 × Fin 96 := (⟨e.val / 2, by omega⟩, e)
private abbrev balA := constructedVarSchedule (by decide : 1 ≤ 2) 96 50 1 (1 + 2)
  (edgesOfFin balancedEdge)
private abbrev balD := constructedFactorSchedule (by decide : 1 ≤ 2) 96 50 1 (1 + 2)
  (edgesOfFin balancedEdge)
example : balD ⟨48, by decide⟩ 0 = 0 ∧ balD ⟨49, by decide⟩ 0 = 0 ∧
    (∀ u, occupancy (fun e => (balA (balancedEdge e).2, balD (balancedEdge e).1)) u ≤ 48) ∧
    (∀ g, occupancy (fun v => balA v 0) g ≤ 96) := by
  have hb : ∀ e : Fin 96, #{e' : Fin 96 | (balancedEdge e').2 = (balancedEdge e).2} ≤ 1 := fun e =>
    (Finset.card_le_card fun _ he' => Finset.mem_singleton.mpr (Finset.mem_filter.mp he').2).trans
      (by simp only [Finset.card_singleton, le_rfl])
  have hw : ∀ e : Fin 96, #{e' : Fin 96 | (balancedEdge e').1 = (balancedEdge e).1} ≤ 2 := fun e =>
    (Finset.card_le_card (t := {⟨2 * (e.val / 2), by omega⟩, ⟨2 * (e.val / 2) + 1, by omega⟩})
      fun _ he' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, balancedEdge, Fin.ext_iff] at he'
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega).trans
      Finset.card_le_two
  obtain ⟨hemp, hinc, hgrp⟩ := constructBalancedSchedules_balanced
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by decide : 1 ≤ 96) balancedEdge hb hw
    (by decide : 0 < 1 + 2) (by decide : 2 * (1 + 2) * ((2 ^ 1) ^ 2) ^ 2 ≤ 96)
    (by decide : 2 * 1 * 2 ^ 2 ≤ 96)
  have h48 := congrFun (hemp ⟨48, by decide⟩ fun ⟨_, he⟩ => by
    simp only [balancedEdge, Fin.ext_iff] at he; omega) 0
  have h49 := congrFun (hemp ⟨49, by decide⟩ fun ⟨_, he⟩ => by
    simp only [balancedEdge, Fin.ext_iff] at he; omega) 0
  exact ⟨h48, h49, fun u => by have := hinc u; dsimp only [balA, balD]; omega,
    fun g => by have := hgrp 0 g; dsimp only [balA]; omega⟩
-- All-prefix outer state bit-length bound, fun_prop, and concrete certificate bounds at testParams.
example : ∀ s ≤ 2 + 4, (encProd encNat encOuterAcc
      (IndexFold.run greedySlotStepBody s
        ⟨⟨⟨2, 4, 2⟩, ⟨2, 4⟩, testEdges⟩,
          ⟨List.replicate 2 none, List.replicate 4 none⟩⟩)).length ≤
      2100 :=
  fun _ hs => (length_encOuterState_run_valid_le (n := 2) (m := 4) (Q := 2) (r := 2) (C := 4)
    (edges := testEdges) hs (by decide +kernel)).trans (by decide +kernel)
example : ComputableInPolyTime (fun ((n, m), s) => (slotOfIndex n m s).isSome)
    (encProd (encProd encUnary encUnary) encNat) encBool := by fun_prop
private def testParams : ScheduleParams := ⟨⟨2, 4, 2⟩, ⟨2, 4⟩, testEdges⟩
/-- info: constructBalancedSchedulesCertificate.time testParams : ℕ -/
#guard_msgs in
#check constructBalancedSchedulesCertificate.time testParams
example : ∃ poly : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧
    greedySchedulePassCertificate.time testParams ≤ 5 * poly (encScheduleParams testParams).length ∧
    greedySchedulePassCertificate.space testParams ≤ poly (encScheduleParams testParams).length ∧
    constructBalancedSchedulesCertificate.time testParams ≤
      5 * poly (encScheduleParams testParams).length ∧
    constructBalancedSchedulesCertificate.space testParams ≤
      poly (encScheduleParams testParams).length := by
  obtain ⟨p1, hp1, _, hb1⟩ := greedySchedulePassCertificate_bounds
  obtain ⟨p2, hp2, _, hb2⟩ := constructBalancedSchedulesCertificate_bounds
  set L := (encScheduleParams testParams).length
  have h1t : greedySchedulePassCertificate.time testParams ≤ 5 * p1 L := (hb1 testParams).1
  have h2t : constructBalancedSchedulesCertificate.time testParams ≤ 5 * p2 L := (hb2 testParams).1
  refine ⟨fun n => p1 n + p2 n, by fun_prop, ?_, (hb1 testParams).2.trans (Nat.le_add_right _ _),
    ?_, (hb2 testParams).2.trans (Nat.le_add_left _ _)⟩ <;> dsimp only <;> omega

-- Checked `rfl` witnesses confirming exact encoded-word preservation (#4385, Rule 5).
example (n m Q : ℕ) :
    encScheduleDims ⟨n, m, Q⟩ = encProd encUnary (encProd encUnary encUnary) (n, (m, Q)) := rfl

example (n m Q r C : ℕ) (edges : List (ℕ × ℕ)) :
    encScheduleParams ⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩ =
      encProd (encProd encUnary (encProd encUnary encUnary))
        (encProd (encProd encNat encNat) (encList (encProd encNat encNat)))
        ((n, (m, Q)), ((r, C), edges)) := rfl

example (n m Q r C : ℕ) (edges : List (ℕ × ℕ)) (vs fs : List (Option (List ℕ))) :
    encOuterAcc ⟨⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩, ⟨vs, fs⟩⟩ =
      encProd
        (encProd (encProd encUnary (encProd encUnary encUnary))
          (encProd (encProd encNat encNat) (encList (encProd encNat encNat))))
        (encProd (encList (encSilentOption (encList encNat)))
          (encList (encSilentOption (encList encNat))))
        (((n, (m, Q)), ((r, C), edges)), (vs, fs)) := rfl

end CslibFrontierTests.GreedyLabelSchedule

/-! ### Greedy slot-score arithmetic and streaming candidate selection -/

namespace CslibFrontierTests.GreedySlotScore

open Finset Cslib.BalancedSchedules Cslib.GenericRAM Turing.MultiTapeTM

example :
    (decodeLabelWord 3 0 17 = [] ∧
      decodeLabelWord 1 4 29 = [0, 0, 0, 0] ∧
      streamBestSlotLabel 2 3 0 4 [(0, 1)] ⟨[none, none], [none]⟩ (false, 0) = [0, 0, 0] ∧
      clearedJointScore 0 2 3 4 [] [] [] = 0 ∧
      clearedJointScore 3 2 2 0 [(0, 1)] [some [1, 0], none, none] [none] =
        clearedGroupPotential 3 2 2 [some [1, 0], none, none] * (4 ^ 2 * 1) ∧
      scoreDenom 0 0 2 3 0 = 81 * 1 * 3 * 1) ∧
    (decodeLabelWord 3 3 19 = [1, 0, 2] ∧
      Nat.ofDigits 3 (decodeLabelWord 3 3 19) = 19 ∧
      ((List.range 9).map fun j => Nat.ofDigits 3 (decodeLabelWord 3 2 j)) = List.range 9 ∧
      (List.ofFn fun j : Fin (3 ^ 2) =>
        scheduleToWord (wordToSchedule (by decide : 1 ≤ 3) 2 (decodeLabelWord 3 2 j.val))) =
      (List.ofFn fun j : Fin (3 ^ 2) =>
        scheduleToWord ((finFunctionFinEquiv (m := 3) (n := 2)).symm j))) ∧
    scheduleToWord (wordToSchedule (by decide : 1 ≤ 3) 3 [2, 7, 1]) = [2, 0, 1] ∧
    (clearedPartialCollision 4 [some [1, 0], some [1, 1], none] 2 2 = 4 ∧
      clearedPartialCollision 4 [some [1, 0], some [1, 0], none] 0 1 = 4 ∧
      clearedPartialCollision 4 [some [1, 0], some [1, 1], none] 0 1 = 0 ∧
      clearedPartialCollision 4 [some [1, 0], some [1, 1], none] 0 2 = 1) := by
  refine ⟨by decide, ⟨by decide, by decide, by decide, ?_⟩, by decide, by decide⟩
  congr 1 with j : 1; rw [wordToSchedule_decodeLabelWord_eq_finFunctionFinEquiv_symm]

private def testEdge : Fin 3 → Fin 2 × Fin 2
  | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (0, 1) | ⟨2, _⟩ => (1, 0)
private def testVars : Fin 2 → Option (Fin 2 → Fin 2) | ⟨0, _⟩ => some ![0, 1] | ⟨1, _⟩ => none
private def testFacs : Fin 2 → Option (Fin 2 → Fin 2) | ⟨0, _⟩ => some ![1, 0] | ⟨1, _⟩ => none

example :
    edgesOfFin testEdge = [(0, 0), (0, 1), (1, 0)] ∧
    partialScheduleListOfFin testVars = [some [0, 1], none] ∧
    normalizedPartialScore testEdge testVars testFacs 4 = 51 / 64 ∧
    (decodeLabelWord 2 2 1 = [1, 0] ∧ decodeLabelWord 2 2 2 = [0, 1]) ∧
    (let scheds : PartialSchedules :=
        ⟨partialScheduleListOfFin testVars, partialScheduleListOfFin testFacs⟩;
      candidateSlotScore 2 2 2 4 (edgesOfFin testEdge) scheds (false, 1) 1 <
        candidateSlotScore 2 2 2 4 (edgesOfFin testEdge) scheds (false, 1) 2) ∧
    (let emptyScheds : PartialSchedules := ⟨[none, none], [none, none]⟩;
      candidateSlotScore 2 2 2 4 [(0, 0), (1, 1)] emptyScheds (false, 0) 0 =
        candidateSlotScore 2 2 2 4 [(0, 0), (1, 1)] emptyScheds (false, 0) 3 ∧
        streamBestSlotLabel 2 2 2 4 [(0, 0), (1, 1)] emptyScheds (false, 0) = [0, 0]) ∧
    bestVariableLabel testEdge testVars testFacs 4 ⟨1, by decide⟩
      (candidateScheduleList (by decide : 1 ≤ 2) 2) = some ![1, 0] ∧
    bestFactorLabel testEdge testVars testFacs 4 ⟨1, by decide⟩
      (candidateScheduleList (by decide : 1 ≤ 2) 2) = some ![0, 0] := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, ?_, ?_⟩
  · rw [normalizedPartialScore_eq_clearedJointScore_div (by decide) testEdge testVars testFacs 4,
      show clearedJointScore 2 2 2 4 (edgesOfFin testEdge)
        (partialScheduleListOfFin testVars) (partialScheduleListOfFin testFacs) = 1224 by decide,
      show scoreDenom 3 2 2 2 4 = 1536 by decide]; norm_num
  · rw [← streamBestSlotLabel_false_eq_bestVariableLabel (by decide) testEdge testVars testFacs 4
      ⟨1, by decide⟩, Option.some.injEq]
    apply scheduleToWord_inj (by decide : 1 ≤ 2)
    rw [scheduleToWord_wordToSchedule (by decide) (length_streamBestSlotLabel ..)
      (fun _ hx => mem_streamBestSlotLabel_lt (by decide) _ _ _ _ _ _ hx)]; decide
  · rw [← streamBestSlotLabel_true_eq_bestFactorLabel (by decide) testEdge testVars testFacs 4
      ⟨1, by decide⟩, Option.some.injEq]
    apply scheduleToWord_inj (by decide : 1 ≤ 2)
    rw [scheduleToWord_wordToSchedule (by decide) (length_streamBestSlotLabel ..)
      (fun _ hx => mem_streamBestSlotLabel_lt (by decide) _ _ _ _ _ _ hx)]; decide

example :
    (∀ j ≤ 2 ^ 2,
      (encProd encNat encSlotSelectAcc
        (IndexFold.run selectSlotStep j
          ⟨⟨⟨2, 2⟩, ⟨2, 4⟩, [(0, 0), (0, 1)]⟩, (false, 1),
            ⟨[some [0, 1], none], [none]⟩, none⟩)).length ≤
        2 * (encStreamSlotIn
          ⟨⟨⟨2, 2⟩, ⟨2, 4⟩, [(0, 0), (0, 1)]⟩, (false, 1),
            ⟨[some [0, 1], none], [none]⟩⟩).length + 96) ∧
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decodeLabelWord (p.1.1 + 1) p.1.2 p.2)
      (encProd (encProd encNat encUnary) encNat) (encList encNat) ∧
    ComputableInPolyTime (fun p : ((Bool × ℕ) × Option (List ℕ)) × PartialSchedules =>
        readSlotSchedule p.1.1 (updateSlotSchedules p.1.1 p.1.2 p.2))
      (encProd (encProd (encProd encBool encUnary) (encSilentOption (encList encNat)))
        encPartialSchedules) (encSilentOption (encList encNat)) ∧
    ComputableInPolySpace (fun p : StreamSlotIn × ℕ =>
        streamBestSlotLabel p.1.params.numVars p.1.params.wordLen p.1.params.alphabetSize
          p.1.params.degreeCap p.1.params.edges p.1.scheds p.1.slot)
      (encProd encStreamSlotIn encNat) (encList encNat) :=
  ⟨fun _ hj => (length_encSlotSelectState_run_le 2 2 2 4 [(0, 0), (0, 1)]
     ⟨[some [0, 1], none], [none]⟩ (false, 1) hj).trans (by
       simp only [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _),
   by fun_prop,
   by fun_prop,
   computableInPolySpace_streamBestSlotLabel.comp
     (.of_polyTime (ComputableInPolyTime.fst encStreamSlotIn encNat))⟩

-- Checked `rfl` witnesses confirming exact encoded-word preservation (#4385, Rule 5).
example (vs fs : List (Option (List ℕ))) :
    encPartialSchedules ⟨vs, fs⟩ =
      encProd (encList (encSilentOption (encList encNat)))
        (encList (encSilentOption (encList encNat))) (vs, fs) := rfl

example (n Q : ℕ) :
    encScoreDims ⟨n, Q⟩ = encProd encUnary encUnary (n, Q) := rfl

example (r C : ℕ) :
    encLabelBounds ⟨r, C⟩ = encProd encNat encNat (r, C) := rfl

example (n Q r C : ℕ) (edges : List (ℕ × ℕ)) :
    encScoreParams ⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩ =
      encProd (encProd encUnary encUnary)
        (encProd (encProd encNat encNat) (encList (encProd encNat encNat)))
        ((n, Q), ((r, C), edges)) := rfl

example (n Q r C : ℕ) (edges : List (ℕ × ℕ)) (slot : Bool × ℕ)
    (vs fs : List (Option (List ℕ))) (best : Option (List ℕ × ℕ)) :
    encSlotSelectAcc ⟨⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩, slot, ⟨vs, fs⟩, best⟩ =
      encProd
        (encProd (encProd encUnary encUnary)
          (encProd (encProd encNat encNat) (encList (encProd encNat encNat))))
        (encProd (encProd encBool encUnary)
          (encProd
            (encProd (encList (encSilentOption (encList encNat)))
              (encList (encSilentOption (encList encNat))))
            (encSilentOption (encProd (encList encNat) encNat))))
        (((n, Q), ((r, C), edges)), (slot, ((vs, fs), best))) := rfl

example (n Q r C : ℕ) (edges : List (ℕ × ℕ)) (slot : Bool × ℕ)
    (vs fs : List (Option (List ℕ))) :
    encStreamSlotIn ⟨⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩, slot, ⟨vs, fs⟩⟩ =
      encProd
        (encProd (encProd encUnary encUnary)
          (encProd (encProd encNat encNat) (encList (encProd encNat encNat))))
        (encProd (encProd encBool encUnary)
          (encProd (encList (encSilentOption (encList encNat)))
            (encList (encSilentOption (encList encNat)))))
        (((n, Q), ((r, C), edges)), (slot, (vs, fs))) := rfl

end CslibFrontierTests.GreedySlotScore
