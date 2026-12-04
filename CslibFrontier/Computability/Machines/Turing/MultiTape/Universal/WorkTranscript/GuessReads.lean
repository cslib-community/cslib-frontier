/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Guess
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Composition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Sequential
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.CountedMotion
import Mathlib.Tactic.FinCases

/-!
# Occurrence-preserving guesses at a parked input cursor

A transcript controller guesses the work symbols, with two bits for each binary work
cell. It uses the existing binary counting scanner on a unary length register,
redirecting the scanner's output to a work tape. The actual input head stays parked.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib MultiTapeCTM MultiTapeMachine

/-- Read the unary length on virtual input tapes and leave the guessed word on the output
work tape. The redirectors add no choice occurrences or time steps. -/
public abbrev guessReadBits : MultiTapeCTM 3 Bool Unit :=
  guessMachine.inputFromTape.outputToTape

variable {input : List Bool}

/-- The scanner uses a unary length word, its left boundary marker, and the guessed bits
in the third tape's prefix. The actual input position is independent of these three heads. -/
@[expose] public def guessReadCfg (p : Fin (input.length + 2)) (n : ℕ)
    (state : Option Unit) (consumed : ℕ) (bits : List Bool) : Cfg 3 Bool Unit input :=
  ⟨state, p, ![tapeOfList (encUnary n), Function.update (fun _ => none) (-1) (some true),
    tapeOfList bits], ![consumed, consumed, bits.length], []⟩

private def wrap (p : Fin (input.length + 2)) {n : ℕ}
    (c : Cfg 0 Bool Unit (encUnary n)) : Cfg 3 Bool Unit input :=
  (OutputToTape.config (InputFromTape.config true (Config.emptyOracleEquiv.symm c) input p)).tapes

private theorem wrap_config (p : Fin (input.length + 2)) (n i : ℕ)
    (state : Option Unit) (bits : List Bool) (hi : i ≤ (encUnary n).length) :
    wrap p (GuessMachine.config (encUnary n) state i bits hi) =
      guessReadCfg p n state i bits := by
  refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) rfl
  · fin_cases j <;> rfl
  · fin_cases j
    · change ((i + 1 : ℕ) : ℤ) - 1 = i
      omega
    · change ((i + 1 : ℕ) : ℤ) - 1 = i
      omega
    · rfl

private theorem runList_wrap (p : Fin (input.length + 2)) {n fuel : ℕ}
    (c : Cfg 0 Bool Unit (encUnary n)) :
    guessReadBits.runList fuel (wrap p c) = (guessMachine.runList fuel c).map (wrap p) := by
  let cfg := Config.emptyOracleEquiv.symm c
  have h := runConfigFrom_outputToTape guessMachine.inputFromTape chooseOccurrence
    chooseOccurrence_map Empty.elim fuel (InputFromTape.config true cfg input p)
  rw [runConfigFrom_inputFromTape guessMachine chooseOccurrence chooseOccurrence_map
    Empty.elim] at h
  have hh := congrArg (List.map Config.tapes) <|
    congrArg (OracleComp.interpret (fun n => List.ofFn (id : Fin n → Fin n))) h
  simp only [OracleComp.interpret_map, interpret_runConfigFrom_eq_map_runList, List.map_eq_map,
    List.map_map, Function.comp_def] at hh
  have ht (z : Cfg 3 Bool Unit input) : (Config.emptyOracleEquiv.symm z).tapes = z := rfl
  simp only [ht, List.map_id_fun', id_eq] at hh
  have hc : cfg.tapes = c := rfl
  change guessReadBits.runList fuel (wrap p c) = (guessMachine.runList fuel cfg.tapes).map
    (wrap p) at hh
  rwa [hc] at hh

/-- At the exact scanner clock, all words of the requested length occur once. On every
endpoint the actual input head stays parked and the guessed word is on the third tape. -/
public theorem runList_guessReadBits (p : Fin (input.length + 2)) (n : ℕ) :
    (guessReadBits.runList (n + 1) (guessReadCfg p n (some ()) 0 [])).Perm
      ((BitString.enumList n).map (guessReadCfg p n none n)) := by
  have hinit := wrap_config p n 0 (some ()) [] (Nat.zero_le _)
  rw [← hinit, runList_wrap, ← GuessMachine.init_eq_config]
  have h := (GuessMachine.interpret_runProgram (encUnary n)).map (wrap p)
  simp only [List.map_map, Function.comp_def, wrap_config] at h
  simpa only [runList, encUnary_apply, List.length_replicate] using h

/-- The buffered scanner's native clock bounds every branch, including the empty guess. -/
public theorem haltsWithin_guessReadBits (p : Fin (input.length + 2)) (n : ℕ) :
    guessReadBits.HaltsWithin (n + 1) (guessReadCfg p n (some ()) 0 []) := by
  apply haltsWithin_of_halted _
    (GuessMachine.nonblocking.inputFromTape.outputToTape).actions_ne_nil
  intro result h
  have h' := (runList_guessReadBits p n).mem_iff.mp h
  obtain ⟨bits, _, rfl⟩ := List.mem_map.mp h'
  rfl

private def rewindReadRegisters : MultiTapeTM 3 Bool Bool :=
  countedMotion 0 (fun _ => -1) (fun _ => -1) (fun _ => 1)

/-- The buffered scanner followed by a deterministic rewind of its three work heads.
The length word and boundary marker can be used again in the next round. -/
public noncomputable def guessReadWords : MultiTapeCTM 3 Bool (Unit ⊕ Bool) :=
  guessReadBits.seq (ofDeterministic rewindReadRegisters)

/-- Neither the length scan nor the deterministic rewind blocks. -/
public theorem guessReadWords_nonblocking : guessReadWords.Nonblocking :=
  (GuessMachine.nonblocking.inputFromTape.outputToTape).seq (nonblocking_ofDeterministic _)

/-- A guessed word at the origin of its output tape, with the three heads reset. -/
@[expose] public def guessReadReady (p : Fin (input.length + 2)) (n : ℕ) (bits : List Bool) :
    Cfg 3 Bool Unit input :=
  { guessReadCfg p n none n bits with workTapePos := fun _ => 0 }

private theorem rewindReadRegisters_run (p : Fin (input.length + 2)) (n : ℕ)
    (bits : List Bool) (hbits : bits.length = n) :
    rewindReadRegisters.runFrom
        ((guessReadCfg p n none n bits).withState (some rewindReadRegisters.q₀)) (n + 2) =
      (guessReadReady p n bits).withState none := by
  let c := guessReadCfg p n none n bits
  have hpos (j : ℕ) :
      CountedMotion.position (fun _ => -1) (fun _ => -1) c 0 j = (n : ℤ) - 1 - j := by
    simp [CountedMotion.position, c, guessReadCfg, sub_eq_add_neg]
  have hinside (j : ℕ) (hj : j < n) :
      c.workTapes 0 (CountedMotion.position (fun _ => -1) (fun _ => -1) c 0 j) ≠ none := by
    rw [hpos, show (n : ℤ) - 1 - j = ((n - 1 - j : ℕ) : ℤ) by omega]
    change tapeOfList (encUnary n) ((n - 1 - j : ℕ) : ℤ) ≠ none
    have hj' : n - 1 - j < n := by omega
    simp [tapeOfList_ofNat, encUnary_apply, hj']
  have hleft : c.workTapes 0 (CountedMotion.position (fun _ => -1) (fun _ => -1) c 0 n) =
      none := by
    rw [hpos, show (n : ℤ) - 1 - n = -1 by omega]
    change tapeOfList (encUnary n) (-1) = none
    exact (tapeOfList_eq_none_iff _ _).mpr (Or.inl (by decide))
  obtain ⟨hr, _⟩ := CountedMotion.run 0 (fun _ => -1) (fun _ => -1) (fun _ => 1) c n
    hinside hleft
  refine hr.trans (Cfg.ext rfl rfl rfl (funext fun i => ?_) rfl)
  fin_cases i <;> simp [CountedMotion.finish, CountedMotion.position, guessReadReady, guessReadCfg,
    Cfg.withState, c, hbits]

/-- Every guessed word still occurs once after rewinding, now at the origin of its register.
All branches halt within the scan and rewind clocks. -/
public theorem haltsWithin_runList_guessReadWords (p : Fin (input.length + 2)) (n : ℕ) :
    let start := (guessReadCfg p n none 0 []).withState (some guessReadWords.initial)
    guessReadWords.HaltsWithin (2 * n + 3) start ∧
      (guessReadWords.runList (2 * n + 3) start).Perm
        ((BitString.enumList n).map fun bits => (guessReadReady p n bits).withState none) := by
  let cfg := Config.emptyOracleEquiv.symm (guessReadCfg p n (some ()) 0 [])
  let finish (a : Cfg 3 Bool Unit input) := { a with workTapePos := fun _ => 0 }
  have hnon : guessReadBits.Nonblocking := GuessMachine.nonblocking.inputFromTape.outputToTape
  have h := haltsWithin_runList_seq_ofDeterministic rewindReadRegisters cfg hnon
    (haltsWithin_guessReadBits p n) (u := n + 2) finish (fun result hm => ?_)
  · have t : n + 1 + (n + 2) = 2 * n + 3 := by omega
    change guessReadWords.HaltsWithin (2 * n + 3) _ ∧ _
    rw [← t]
    refine ⟨h.1, ?_⟩
    change (runList (guessReadBits.seq (ofDeterministic rewindReadRegisters)) _
      (Sequential.left (ofDeterministic rewindReadRegisters) cfg).tapes).Perm _
    rw [h.2]
    have hmap := (runList_guessReadBits p n).map
      (fun a => (finish a).withState (none : Option (Unit ⊕ Bool)))
    rw [List.map_map] at hmap
    exact hmap
  · have hm' := (runList_guessReadBits p n).mem_iff.mp hm
    obtain ⟨bits, hb, rfl⟩ := List.mem_map.mp hm'
    exact rewindReadRegisters_run p n bits (BitString.length_of_mem_enumList hb)

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
