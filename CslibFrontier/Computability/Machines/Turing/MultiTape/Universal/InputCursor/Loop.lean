/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Round
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WhileCond
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SpaceBudget

/-! # Output and confined work heads at each unclocked interpreter checkpoint -/

@[expose] public section

namespace Turing.MultiTapeTM.Universal.InputCursor

variable {K : ℕ} {S : Type}

/-- Read the continuing-state bit from the first cell of the flag word. -/
def continueTest (N : Fin K) (_ : Option Bool) (ws : Fin K → Option Bool) : Bool :=
  (ws N).getD false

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

/-- General confined loop for a verified native simulation round on any physical input `I`,
checkpoint head schedule `pos`, and cumulative output encoding `output` satisfying `output 0 = []`
and `output (n + 1) = output n ++ emit n`. -/
theorem confined_loop_of_round (V N : Fin K) (tm : MultiTapeTM K Bool S) (c : ℕ)
    (d : Desc) (x : List ℕ) (I : List Bool) (pos : ℕ → Fin (I.length + 2))
    (output emit : ℕ → List Bool) (hzero : output 0 = [])
    (hstep : ∀ n, output (n + 1) = output n ++ emit n)
    (hround : ∀ n, ∃ t, TransformsWordsAt tm I (pos n).val (pos (n + 1)).val
      (checkpointWords V N d x n) (checkpointWords V N d x (n + 1)) (emit n) t
      (c * spaceWeight d x (n + 1)))
    (j : ℕ) (live : ∀ i < j, (run d x i).state.isSome) :
    ∃ t ≥ j, ConfinedRun (whileCond (continueTest N) tm)
      (wordsCfgAt I (pos 0) (some (.inr ())) (checkpointWords V N d x 0) [])
      (wordsCfgAt I (pos j) (some (.inr ())) (checkpointWords V N d x j) (output j)) t
      (c * spaceWeight d x j) := by
  classical
  let words := checkpointWords V N d x
  let P (n : ℕ) (input : List Bool) (p : Fin (input.length + 2))
      (ws : Fin K → List Bool) (acc : List Bool) :=
    input = I ∧ p.val = (pos n).val ∧ ws = words n ∧ acc = output n
  choose t ht using hround
  have body (n : ℕ) (hn : n < j) (acc : List Bool) : TransformsTapesAt tm
      (fun input p ws => P n input p ws acc)
      (fun input _ _ p' ws' e => P (n + 1) input p' ws' (acc ++ e))
      (t n) (c * spaceWeight d x j) := by
    refine (ht n).imp (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) ?_ le_rfl ?_
    · rintro input p ws p' ws' e ⟨_, _, _, rfl⟩ ⟨hin, hp, hw, he⟩
      exact ⟨hin, hp, hw, he ▸ (hstep n).symm⟩
    · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (simSpace_mono d x hn) 1))
  have go (n : ℕ) (hn : n < j) (input : List Bool) (p : Fin (input.length + 2)) ws acc
      (h : P n input p ws acc) : condAt (continueTest N) input p ws := by
    rcases h with ⟨rfl, _, rfl, _⟩
    simpa [condAt, continueTest, words, checkpointWords, registers] using live n hn
  obtain ⟨t', hlow, _, pf, wf, acc, hc, ⟨_, hp, rfl, rfl⟩⟩ :=
    confinedRun_combine_test_prefix (tm := tm) (WhileCond.step_check (c := continueTest N))
      body go (pos 0) (words 0) []
      (show P 0 I (pos 0) (words 0) [] from ⟨rfl, rfl, rfl, hzero.symm⟩)
  obtain rfl : pf = pos j := Fin.ext hp
  exact ⟨t', hlow, by simpa only [List.nil_append, whileCond] using hc⟩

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
      (c * spaceWeight d x j) :=
  confined_loop_of_round V N tm c d x (eCursorInput (d, x)) (checkpointPos d x)
    (fun n => encList encUnary (simulate d x n).1)
    (fun n => (step d x (run d x n)).2.elim [] fun m => delimit (encUnary m))
    rfl (output_succ d x) (hround d x) j live

end Turing.MultiTapeTM.Universal.InputCursor
