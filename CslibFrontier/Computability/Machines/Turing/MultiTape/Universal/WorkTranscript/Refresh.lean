/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Advance
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.WorkWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import Mathlib.Tactic.FinCases

/-!
# Refreshing the transcript controller's words

After a valid round, use the next-state word and the bounded output prefix as the next
lookup's inputs. The optional state word remains available as a separate halt signal.
Only the two old words are replaced.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib.Encoding

variable {K : ℕ} {input : List Bool}

private noncomputable def replaceStateWord (tapes : Fin 3 ↪ Fin K) :=
  (clearWorkTapes Bool [tapes 0]).seq
    (((Transducer.dropPrefix (Symbol := Bool) 1).projectWorkWord true
      (Function.Embedding.refl (Fin 3))).extendTapes tapes)

/-- Carry the next state and the output prefix into their old registers. In each embedding
the ports are the destination, the source, then a blank marker tape. -/
private noncomputable def refreshControlWords (state output : Fin 3 ↪ Fin K) :=
  (replaceStateWord state).seq (replaceWorkWord output true)

private theorem runsBetween_replaceStateWord (tapes : Fin 3 ↪ Fin K)
    (c : Cfg K Bool Unit input) (old : List Bool) (next : Option ℕ)
    (hwords : ∀ i, c.workTapes (tapes i) = tapeOfList (![old, eSym next, []] i))
    (hheads : ∀ i, c.workTapePos (tapes i) = 0) :
    let erased := 2 + 3 * (old.length + 1) + 1
    let size := (eSym next).length
    RunsBetween (replaceStateWord tapes) c
      { c with workTapes :=
          Function.update c.workTapes (tapes 0) (tapeOfList (encUnary (next.getD 0))) }
      (erased + (5 * size + 14)) (K * (erased + 1) + 4 * size + 18 + K) := by
  intro erased size
  let cleared := { c with
    workTapes := fun i => if i ∈ [tapes 0] then fun _ => none else c.workTapes i
    workTapePos := fun i => if i ∈ [tapes 0] then 0 else c.workTapePos i }
  have hc := runsBetween_clearWorkTapes [tapes 0] (List.nodup_singleton _) c
    (fun _ => old) (fun _ => 0) (fun _ => 0)
    (by simpa using hwords 0) (by simpa using hheads 0) (fun _ _ => Nat.zero_le _)
  let words : Fin 3 → List Bool := ![[], eSym next, []]
  let drop := Transducer.dropPrefix (Symbol := Bool) 1
  let small := drop.projectWorkWord true (Function.Embedding.refl (Fin 3))
  have hl := drop.transformsWordsAt_projectWorkWord true (Function.Embedding.refl (Fin 3))
    input c.inputPos.val words rfl rfl
  have hd : drop.run drop.q₀ (eSym next) = encUnary (next.getD 0) := by
    rw [Transducer.run_dropPrefix]
    cases next <;> rfl
  change TransformsWordsAt small input c.inputPos.val c.inputPos.val words
    (Function.update words 0 (drop.run drop.q₀ (eSym next))) []
    (4 * size + (drop.run drop.q₀ (eSym next)).length + 14)
    (2 * size + 2 * (drop.run drop.q₀ (eSym next)).length + 18 + (3 - 3)) at hl
  have hlen : (drop.run drop.q₀ (eSym next)).length ≤ size := by
    rw [Transducer.run_dropPrefix]
    exact (List.length_drop ..).trans_le (Nat.sub_le _ _)
  rw [hd] at hl hlen
  have hw (i) : cleared.workTapes (tapes i) = tapeOfList (words i) := by
    fin_cases i <;> simp [cleared, words, tapes.injective.eq_iff, hwords, tapeOfList_nil]
  have hp (i) : cleared.workTapePos (tapes i) = 0 := by
    fin_cases i <;> simp [cleared, hheads]
  have hstrip := TransformsWordsAt.runsBetween_update tapes cleared hl hw hp
  have hfull := hc.seq hstrip
  have hf :
      { cleared with workTapes :=
          Function.update cleared.workTapes (tapes 0) (tapeOfList (encUnary (next.getD 0))) } =
      { c with workTapes :=
          Function.update c.workTapes (tapes 0) (tapeOfList (encUnary (next.getD 0))) } := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext i
      by_cases hi : i = tapes 0
      · simp [hi]
      · simp [cleared, hi]
    · funext i
      by_cases hi : i = tapes 0
      · simpa [cleared, hi] using (hheads 0).symm
      · simp [cleared, hi]
  rw [hf] at hfull
  refine hfull.mono ?_ ?_
  · change erased + (4 * size + (encUnary (next.getD 0)).length + 14) ≤ _
    omega
  · change K * (erased + 1) + (2 * size + 2 * (encUnary (next.getD 0)).length + 18 +
      (3 - 3) + (K - 3)) ≤ _
    omega

/-- Refresh the lookup state and output prefix in time linear in the four local words.
The state source retains its tag, so a caller can distinguish state zero from a halt. -/
private theorem runsBetween_refreshControlWords (state output : Fin 3 ↪ Fin K)
    (hframe : state 0 ∉ Set.range output)
    (c : Cfg K Bool Unit input) (oldState oldOutput nextOutput : List Bool) (nextState : Option ℕ)
    (hstate : ∀ i, c.workTapes (state i) = tapeOfList (![oldState, eSym nextState, []] i))
    (hstateHead : ∀ i, c.workTapePos (state i) = 0)
    (hout : ∀ i, c.workTapes (output i) = tapeOfList (![oldOutput, nextOutput, []] i))
    (houtHead : ∀ i, c.workTapePos (output i) = 0) :
    let size := oldState.length + oldOutput.length + (eSym nextState).length + nextOutput.length
    RunsBetween (refreshControlWords state output) c
      { c with
        workTapes := Function.update (Function.update c.workTapes (state 0)
          (tapeOfList (encUnary (nextState.getD 0)))) (output 0) (tapeOfList nextOutput) }
      (5 * size + 36) (K * (3 * size + 26) + 4 * size + 18) := by
  intro size
  let mid := { c with
    workTapes := Function.update c.workTapes (state 0) (tapeOfList (encUnary (nextState.getD 0))) }
  have hmid (i) : mid.workTapes (output i) = tapeOfList (![oldOutput, nextOutput, []] i) :=
    (Function.update_of_ne (show output i ≠ state 0 from fun h => hframe ⟨i, h⟩) _ _).trans (hout i)
  have h₁ := runsBetween_replaceStateWord state c oldState nextState hstate hstateHead
  have h₂ := runsBetween_replaceWorkWord output true mid oldOutput nextOutput hmid houtHead
  refine (h₁.seq h₂).mono ?_ ?_
  · dsimp only [size]
    omega
  · have hb : (2 + 3 * (oldState.length + 1) + 1 + 1) +
        ((2 + 3 * (oldOutput.length + 1) + 1) + (3 * nextOutput.length + 10) + 1) + 1 ≤
          3 * size + 26 := by dsimp only [size]; omega
    have hm := Nat.mul_le_mul_left K hb
    dsimp only [size] at hm ⊢
    simp only [Nat.mul_add, Nat.mul_one] at hm ⊢
    omega

/-- Positions and bounded words on selected local tapes suffice for clearing at the end of
a round. The offset may be at the word's right frontier. -/
@[expose] public def ClearableWorkWords (selected : Set (Fin K)) (limit : ℕ)
    (c : Cfg K Bool Unit input) : Prop :=
  ∀ i ∈ selected, ∃ (word : List Bool) (offset : ℕ),
    c.workTapes i = tapeOfList word ∧ c.workTapePos i = (offset : ℤ) ∧
      offset ≤ word.length ∧ word.length ≤ limit

/-- Carry control data forward, then clear the designated local scratch tapes. -/
public noncomputable def refreshAndClearControl (state output : Fin 3 ↪ Fin K)
    (scratch : List (Fin K)) :=
  (refreshControlWords state output).seq (clearWorkTapes Bool scratch)

/-- The scratch reset costs only the lengths of its bounded words and the travel back from
their current cursors. The transcript and fuel can be outside the selected tapes. -/
public theorem runsBetween_refreshAndClearControl (state output : Fin 3 ↪ Fin K)
    (scratch : List (Fin K)) (hn : scratch.Nodup) (hs : state 0 ∉ scratch) (ho : output 0 ∉ scratch)
    (hframe : state 0 ∉ Set.range output)
    (c : Cfg K Bool Unit input) (oldState oldOutput nextOutput : List Bool) (nextState : Option ℕ)
    (hstate : ∀ i, c.workTapes (state i) = tapeOfList (![oldState, eSym nextState, []] i))
    (hstateHead : ∀ i, c.workTapePos (state i) = 0)
    (hout : ∀ i, c.workTapes (output i) = tapeOfList (![oldOutput, nextOutput, []] i))
    (houtHead : ∀ i, c.workTapePos (output i) = 0)
    (limit : ℕ)
    (hsize : oldState.length + oldOutput.length + (eSym nextState).length + nextOutput.length ≤
      limit)
    (hclearable : ClearableWorkWords {i | i ∈ scratch} limit c) :
    let localTapes := Function.update (Function.update c.workTapes (state 0)
      (tapeOfList (encUnary (nextState.getD 0)))) (output 0) (tapeOfList nextOutput)
    let clearTime := scratch.length * (4 * limit + 5) + 1
    RunsBetween (refreshAndClearControl state output scratch) c
      { c with
        workTapes := fun i => if i ∈ scratch then fun _ => none else localTapes i
        workTapePos := fun i => if i ∈ scratch then 0 else c.workTapePos i }
      (5 * limit + 36 + clearTime)
      (K * (3 * limit + 26) + 4 * limit + 18 + K * (clearTime + 1)) := by
  classical
  intro localTapes clearTime
  let words (i : Fin K) := if hi : i ∈ scratch then (hclearable i hi).choose else []
  let offsets (i : Fin K) := if hi : i ∈ scratch then
    (hclearable i hi).choose_spec.choose else 0
  have data (i) (hi : i ∈ scratch) :
      c.workTapes i = tapeOfList (words i) ∧ c.workTapePos i = (offsets i : ℤ) ∧
        offsets i ≤ (words i).length ∧ (words i).length ≤ limit := by
    simpa only [words, offsets, dite_eq_left hi] using (hclearable i hi).choose_spec.choose_spec
  let mid := { c with workTapes := localTapes }
  have hmid (i) (hi : i ∈ scratch) :
      mid.workTapes i = tapeOfList (words i) := by
    have hs' : i ≠ state 0 := fun h => hs (h ▸ hi)
    have ho' : i ≠ output 0 := fun h => ho (h ▸ hi)
    simp only [mid, localTapes, Function.update_of_ne hs', Function.update_of_ne ho', (data i hi).1]
  have hcarry := runsBetween_refreshControlWords state output hframe c oldState oldOutput
    nextOutput nextState hstate hstateHead hout houtHead
  have hclear := runsBetween_clearWorkTapes scratch hn mid words (fun _ => 0) offsets
    (by simpa only [sub_zero] using hmid)
    (fun i hi => by simpa only [add_zero] using (data i hi).2.1)
    (fun i hi => (data i hi).2.2.1)
  let localCost (i : Fin K) := offsets i + 2 + 3 * ((words i).length + 1)
  have hc : (scratch.map localCost).sum ≤ scratch.length * (4 * limit + 5) := by
    calc
      (scratch.map localCost).sum ≤ (scratch.map fun _ => 4 * limit + 5).sum := by
        apply List.sum_le_sum
        intro i hi
        have hw := (data i hi).2.2.2
        have hp := (data i hi).2.2.1.trans hw
        dsimp only [localCost]
        omega
      _ = _ := by simp
  have hc' : (scratch.map localCost).sum + 1 ≤ clearTime := Nat.add_le_add_right hc 1
  have hreset : K * ((scratch.map localCost).sum + 1 + 1) ≤ K * (clearTime + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hc' 1)
  have hcontrol := Nat.mul_le_mul_left K
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hsize) 26)
  dsimp only [localCost] at hc' hreset
  refine (hcarry.seq hclear).mono ?_ ?_ <;> omega

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
