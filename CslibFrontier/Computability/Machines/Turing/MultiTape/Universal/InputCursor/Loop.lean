/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Round
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WhileCond
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SpaceBudget

/-! # Output and confined work heads at each unclocked interpreter checkpoint -/

@[expose] public section

namespace Turing.MultiTapeTM.Universal.InputCursor

variable {K : ℕ} {S : Type}

/-- Read the continuing-state bit from the first cell of the flag word. -/
def continueTest (N : Fin K) (_ : Option Bool) (ws : Fin K → Option Bool) : Bool :=
  (ws N).getD false

private theorem continue_checkpoint (V N : Fin K) (d : Desc) (x : List ℕ) (j : ℕ)
    (p : Fin ((eCursorInput (d, x)).length + 2)) :
    condAt (continueTest N) _ p (checkpointWords V N d x j) = (run d x j).state.isSome := by
  simp [condAt, continueTest, checkpointWords, registers]

/-- Coordinate of an actual simulated checkpoint as a head position on the finite physical input. -/
def checkpointPos (d : Desc) (x : List ℕ) (j : ℕ) : Fin ((eCursorInput (d, x)).length + 2) :=
  ⟨physicalInputPos d x (run d x j).inputPos, physicalInputPos_lt d x _⟩

private theorem output_succ (d : Desc) (x : List ℕ) (j : ℕ) :
    encList encUnary (simulate d x (j + 1)).1 = encList encUnary (simulate d x j).1 ++
      (step d x (run d x j)).2.elim [] (fun n => delimit (encUnary n)) := by
  simp only [simulate, stepOut_iterate_succ, encList_append]
  cases (step d x (run d x j)).2 <;> simp

/-- The loop check at prefix `j`, including the source machine's exact framed output. -/
def checkpoint (V N : Fin K) (d : Desc) (x : List ℕ) (j : ℕ) (q : Option S) :=
  wordsCfgAt (eCursorInput (d, x)) (checkpointPos d x j) q (checkpointWords V N d x j)
    (encList encUnary (simulate d x j).1)

/-- A verified native round, repeated under the actual continuation bit, reaches every active
source prefix. Its confinement radius is the bound for that single prefix, for both finite and
infinite source runs. -/
theorem confined_loop (V N : Fin K) (tm : MultiTapeTM K Bool S) (c : ℕ)
    (hround : ∀ d x j, ∃ t, TransformsWordsAt tm (eCursorInput (d, x))
      (physicalInputPos d x (run d x j).inputPos) (physicalInputPos d x (run d x (j + 1)).inputPos)
      (checkpointWords V N d x j) (checkpointWords V N d x (j + 1))
      ((step d x (run d x j)).2.elim [] (fun n => delimit (encUnary n))) t
      (c * spaceWeight d x (j + 1)))
    (d : Desc) (x : List ℕ) (j : ℕ) (live : ∀ i < j, (run d x i).state.isSome) :
    ∃ t ≥ j, ConfinedRun (whileCond (continueTest N) tm)
      (checkpoint V N d x 0 (some (.inr ()))) (checkpoint V N d x j (some (.inr ()))) t
      (c * spaceWeight d x j) := by
  classical
  let I := eCursorInput (d, x)
  let words := checkpointWords V N d x
  let pos := checkpointPos d x
  let output := fun n => encList encUnary (simulate d x n).1
  let P (n : ℕ) (input : List Bool) (p : Fin (input.length + 2))
      (ws : Fin K → List Bool) (acc : List Bool) :=
    input = I ∧ p.val = (pos n).val ∧ ws = words n ∧ acc = output n
  choose t ht using hround d x
  have body (n : ℕ) (hn : n < j) (acc : List Bool) : TransformsTapesAt tm
      (fun input p ws => P n input p ws acc)
      (fun input _ _ p' ws' e => P (n + 1) input p' ws' (acc ++ e))
      (t n) (c * spaceWeight d x j) := by
    refine (ht n).imp (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) ?_ le_rfl ?_
    · rintro input p ws p' ws' e ⟨_, _, _, rfl⟩ ⟨hin, hp, hw, he⟩
      exact ⟨hin, hp, hw, he ▸ (output_succ d x n).symm⟩
    · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (simSpace_mono d x hn) 1))
  have go (n : ℕ) (hn : n < j) (input : List Bool) (p : Fin (input.length + 2)) ws acc
      (h : P n input p ws acc) : condAt (continueTest N) input p ws := by
    rcases h with ⟨rfl, _, rfl, _⟩
    exact (continue_checkpoint V N d x n p).trans (live n hn)
  obtain ⟨t', hlow, _, pf, wf, acc, hc, ⟨_, hp, rfl, rfl⟩⟩ :=
    confinedRun_combine_test_prefix (tm := tm) (WhileCond.step_check (c := continueTest N))
      body go (pos 0) (words 0) [] (show P 0 I (pos 0) (words 0) [] from ⟨rfl, rfl, rfl, rfl⟩)
  obtain rfl : pf = pos j := Fin.ext hp
  refine ⟨t', hlow, ?_⟩
  have hzero : encList encUnary (simulate d x 0).1 = [] := rfl
  simpa only [checkpoint, pos, words, output, hzero, List.nil_append, whileCond] using hc

end Turing.MultiTapeTM.Universal.InputCursor
