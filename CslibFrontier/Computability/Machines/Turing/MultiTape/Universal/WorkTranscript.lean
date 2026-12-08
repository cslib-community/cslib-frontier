/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.DescriptionLookup

/-!
# Verifying work-tape observations

A work-tape transcript records the symbols observed before each write-and-move action. A
verifier checks one column in order, updating only that work tape. A separate control pass
checks transition lookup, input-head movement, and the first halt. A halting run of a described
machine yields one transcript, and every successful check agrees with the universal interpreter.

This module supplies the correctness invariant for a transcript simulator. It uses the work
tapes and write-and-move actions of the universal interpreter.
-/

public section

namespace Turing.MultiTapeTM.Universal

/-- The reads and write-and-move actions of a transcript row, indexed by the work tape. -/
structure WorkTranscriptRow (k : ℕ) where
  /-- The symbols read before the action. -/
  read : Fin k → Option ℕ
  /-- The actions selected using those reads. -/
  action : Fin k → TapeAct

namespace WorkTranscriptRow

variable {k : ℕ}

/-- Check the reads on tape `i` in order, replaying only that tape's actions. -/
@[expose] def checkTape (i : Fin k) (tape : Tape) : List (WorkTranscriptRow k) → Bool
  | [] => true
  | row :: rest =>
    decide (row.read i = tape.read) && checkTape i (tape.apply (row.action i)) rest

/-- Check the transitions of a transcript from the given control state and input position.
The work symbols are supplied by the transcript and checked in the separate tape passes.
A missing transition, a mismatched action, or a row after halting rejects the transcript. -/
@[expose] def checkControl (d : Desc) (input : List ℕ) (state : Option ℕ) (pos : ℕ) :
    List (WorkTranscriptRow k) → Option (List ℕ)
  | [] => if state.isNone then some [] else none
  | row :: rest => do
    let q ← state
    let symbol := inputSymbol input pos
    let entry ← d.table.find? (·.1 = ⟨q, symbol, List.ofFn row.read⟩)
    if entry.2.workTapes = List.ofFn row.action then
      let out ← checkControl d input entry.2.state (moveInput pos symbol entry.2.inputTape) rest
      some (entry.2.output.toList ++ out)
    else none

/-- A successful control check of a nonempty log determines its first action and
a successful check of the remaining rows from that action's next state. -/
theorem checkControl_cons {d : Desc} {input : List ℕ} {state : Option ℕ}
    {pos : ℕ} {row : WorkTranscriptRow k} {rest : List (WorkTranscriptRow k)} {out : List ℕ}
    (h : checkControl d input state pos (row :: rest) = some out) :
    ∃ q, state = some q ∧ ∃ entry,
      d.table.find? (·.1 = ⟨q, inputSymbol input pos, List.ofFn row.read⟩) = some entry ∧
      entry.2.workTapes = List.ofFn row.action ∧
      ∃ remaining, checkControl d input entry.2.state
        (moveInput pos (inputSymbol input pos) entry.2.inputTape) rest = some remaining ∧
        out = entry.2.output.toList ++ remaining := by
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entry, he, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i haction
    obtain ⟨remaining, hr, hout⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨q, hq, entry, he, haction, remaining, hr, (Option.some.inj hout).symm⟩
  · contradiction

private theorem eq_of_checks {d : Desc} {input : List ℕ}
    {rows other : List (WorkTranscriptRow k)} {tapes : Fin k → Tape}
    {state : Option ℕ} {pos : ℕ} {out out' : List ℕ}
    (ht : ∀ i, checkTape i (tapes i) rows = true)
    (ht' : ∀ i, checkTape i (tapes i) other = true)
    (hc : checkControl d input state pos rows = some out)
    (hc' : checkControl d input state pos other = some out') : rows = other := by
  induction rows generalizing other tapes state pos out out' with
  | nil =>
    cases other with
    | nil => rfl
    | cons row rest =>
      obtain ⟨q, rfl, -⟩ := checkControl_cons hc'
      simp [checkControl] at hc
  | cons row rest ih =>
    cases other with
    | nil =>
      obtain ⟨q, rfl, -⟩ := checkControl_cons hc
      simp [checkControl] at hc'
    | cons next tail =>
      simp only [checkTape, Bool.and_eq_true, decide_eq_true_eq] at ht ht'
      have hr : row.read = next.read := funext fun i => (ht i).1.trans (ht' i).1.symm
      obtain ⟨q, rfl, entry, he, ha, remaining, hrest, -⟩ := checkControl_cons hc
      obtain ⟨q', hq, entry', he', ha', remaining', htail, -⟩ := checkControl_cons hc'
      obtain rfl := Option.some.inj hq
      rw [← hr, he] at he'
      obtain rfl := Option.some.inj he'
      have hrow : row = next := by
        cases row
        cases next
        cases hr
        cases List.ofFn_injective (ha.symm.trans ha')
        rfl
      subst next
      congr 1
      exact ih (fun i => (ht i).2) (fun i => (ht' i).2) hrest htail

private theorem stepOut_of_lookup {d : Desc} {input : List ℕ}
    {tapes : Fin k → Tape} {q pos : ℕ} {entry : Key × Act} {action : Fin k → TapeAct}
    (lookup : d.table.find? (·.1 = ⟨q, inputSymbol input pos,
      List.ofFn (fun i => (tapes i).read)⟩) = some entry)
    (work : entry.2.workTapes = List.ofFn action) (emitted : List ℕ) :
    stepOut d input (⟨some q, pos, List.ofFn tapes⟩, emitted) =
      (⟨entry.2.state, moveInput pos (inputSymbol input pos) entry.2.inputTape,
        List.ofFn (fun i => (tapes i).apply (action i))⟩, emitted ++ entry.2.output.toList) := by
  simp only [stepOut, step, SCfg.key, List.map_ofFn, Function.comp_def, lookup, Act.apply,
    work, applyTapes_ofFn]

private theorem run_of_checks {d : Desc} {input : List ℕ}
    {rows : List (WorkTranscriptRow k)} {tapes : Fin k → Tape} {state : Option ℕ}
    {pos : ℕ} {out : List ℕ} (emitted : List ℕ)
    (ht : ∀ i, checkTape i (tapes i) rows = true)
    (hc : checkControl d input state pos rows = some out) :
    ∃ final : SCfg, final.state = none ∧
      (stepOut d input)^[rows.length] (⟨state, pos, List.ofFn tapes⟩, emitted) =
        (final, emitted ++ out) := by
  induction rows generalizing tapes state pos out emitted with
  | nil =>
    cases state with
    | none =>
      simp only [checkControl, Option.isNone, ↓reduceIte, Option.some.injEq] at hc
      subst out
      exact ⟨⟨none, pos, List.ofFn tapes⟩, rfl, by simp⟩
    | some q => simp [checkControl] at hc
  | cons row rest ih =>
    simp only [checkTape, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨q, rfl, entry, he, ha, remaining, hrest, rfl⟩ := checkControl_cons hc
    have hr : row.read = fun i => (tapes i).read := funext fun i => (ht i).1
    rw [hr] at he
    have hstep := stepOut_of_lookup he ha emitted
    obtain ⟨final, hh, hf⟩ := ih (emitted ++ entry.2.output.toList) (fun i => (ht i).2) hrest
    refine ⟨final, hh, ?_⟩
    simpa only [List.length_cons, Function.iterate_succ_apply, hstep, List.append_assoc]
      using hf

/-- Check a complete transcript using the control pass and independent work-tape passes. -/
@[expose] def check (d : Desc) (input : List ℕ) (tapes : Fin k → Tape)
    (state : Option ℕ) (pos : ℕ) (rows : List (WorkTranscriptRow k)) : Option (List ℕ) :=
  if ∀ i, checkTape i (tapes i) rows = true then checkControl d input state pos rows else none

/-- Two successful checks from the same configuration use the same transcript. In particular,
a verifier that guesses rows only up to the first halt cannot gain accepting paths by guessing
different work symbols or additional rows. -/
theorem eq_of_check_eq_some {d : Desc} {input : List ℕ} {tapes : Fin k → Tape}
    {state : Option ℕ} {pos : ℕ} {rows other : List (WorkTranscriptRow k)} {out out' : List ℕ}
    (h : check d input tapes state pos rows = some out)
    (h' : check d input tapes state pos other = some out') : rows = other := by
  unfold check at h h'
  split at h <;> split at h' <;> try contradiction
  exact eq_of_checks ‹_› ‹_› h h'

/-- The output of a successful check is the output of the universal interpreter after
one transition per row, when the described machine has halted. -/
theorem run_of_check_eq_some {d : Desc} {input : List ℕ} {tapes : Fin k → Tape}
    {state : Option ℕ} {pos : ℕ} {rows : List (WorkTranscriptRow k)} {out : List ℕ}
    (h : check d input tapes state pos rows = some out) :
    ∃ final : SCfg, final.state = none ∧
      (stepOut d input)^[rows.length] (⟨state, pos, List.ofFn tapes⟩, []) = (final, out) := by
  unfold check at h
  split at h
  · rename_i hrows
    simpa only [List.nil_append] using run_of_checks [] hrows h
  · contradiction

/-- A live control state has a matching transition with exactly the expected work actions. -/
private def HasWorkActions (k : ℕ) (d : Desc) (input : List ℕ) (c : SCfg) : Prop :=
  ∀ q, c.state = some q → ∃ (e : Key × Act) (action : Fin k → TapeAct),
    d.table.find? (·.1 = c.key input q) = some e ∧ e.2.workTapes = List.ofFn action

private theorem exists_of_run {d : Desc} {input : List ℕ} {fuel : ℕ}
    {tapes : Fin k → Tape} {state : Option ℕ} {pos : ℕ} {emitted : List ℕ}
    (legal : ∀ i < fuel, HasWorkActions k d input
      ((stepOut d input)^[i] (⟨state, pos, List.ofFn tapes⟩, emitted)).1)
    (halt : ((stepOut d input)^[fuel] (⟨state, pos, List.ofFn tapes⟩, emitted)).1.state = none) :
    ∃ (rows : List (WorkTranscriptRow k)) (out : List ℕ), rows.length ≤ fuel ∧
      (∀ i, checkTape i (tapes i) rows = true) ∧ checkControl d input state pos rows = some out ∧
      ((stepOut d input)^[fuel] (⟨state, pos, List.ofFn tapes⟩, emitted)).2 = emitted ++ out := by
  induction fuel generalizing tapes state pos emitted with
  | zero =>
    simp only [Function.iterate_zero_apply] at halt ⊢
    subst state
    exact ⟨[], [], by simp [checkTape, checkControl]⟩
  | succ fuel ih =>
    cases state with
    | none =>
      have fixed : stepOut d input (⟨none, pos, List.ofFn tapes⟩, emitted) =
          (⟨none, pos, List.ofFn tapes⟩, emitted) := stepOut_of_state_eq_none rfl emitted
      rw [Function.iterate_fixed fixed]
      exact ⟨[], [], by simp [checkTape, checkControl]⟩
    | some q =>
      have h := legal 0 (Nat.zero_lt_succ fuel)
      obtain ⟨entry, action, he, ha⟩ := h q rfl
      simp only [Function.iterate_zero_apply, SCfg.key, List.map_ofFn, Function.comp_def] at he
      have hstep := stepOut_of_lookup he ha emitted
      simp only [Function.iterate_succ_apply, hstep] at halt ⊢
      have hlegal i (hi : i < fuel) := legal (i + 1) (Nat.succ_lt_succ hi)
      simp only [Function.iterate_succ_apply, hstep] at hlegal
      obtain ⟨rows, out, hlen, ht, hc, ho⟩ := ih hlegal halt
      refine ⟨⟨fun i => (tapes i).read, action⟩ :: rows, entry.2.output.toList ++ out,
        Nat.succ_le_succ hlen, ?_, ?_, ?_⟩
      · intro i
        simp [checkTape, ht i]
      · simp [checkControl, he, ha, hc]
      · simpa only [List.append_assoc] using ho

/-- A clocked halting run of a native machine has a transcript. It has at most one row per
available step, and the control pass emits the renamed native output. -/
theorem exists_check_desc {Symbol State : Type} [Fintype State] [Fintype Symbol]
    (eS : State ↪ ℕ) (eY : Symbol ↪ ℕ) (tm : MultiTapeTM k Symbol State)
    (input : List Symbol) {fuel : ℕ} (halt : (tm.runFrom (tm.initCfg input) fuel).Halted) :
    ∃ rows : List (WorkTranscriptRow k), rows.length ≤ fuel ∧
      check (desc eS eY tm) (input.map eY) (fun _ => Tape.blank) (some (eS tm.q₀)) 1 rows =
        some ((tm.runFrom (tm.initCfg input) fuel).output.map eY) := by
  let d := desc eS eY tm
  let x := input.map eY
  let run i := (stepOut d x)^[i] (init d, [])
  have hinit : init d = ⟨some (eS tm.q₀), 1, List.ofFn (fun _ : Fin k => Tape.blank)⟩ := by
    simp [init, d, desc, Tape.blank, List.ofFn_const]
  have hlegal i : HasWorkActions k d x (run i).1 := by
    intro q hq
    have ⟨hcfg, hshape⟩ := toCfg_iterate eS eY tm input i
    have hs : ((tm.runFrom (tm.initCfg input) i).state.map eS) = some q := by
      exact (congrArg Cfg.state hcfg).trans hq
    obtain ⟨state, _, rfl⟩ := Option.map_eq_some_iff.mp hs
    have hl := find?_desc eS eY tm state (tm.runFrom (tm.initCfg input) i).inputSymbol
      (tm.runFrom (tm.initCfg input) i).workTapeSymbols
    have hk := key_toCfg hshape (run i).2 (eS state)
    rw [← hcfg, Cfg.inputSymbol_map] at hk
    have hw : ((tm.runFrom (tm.initCfg input) i).map eS eY).workTapeSymbols =
        Option.map eY ∘ (tm.runFrom (tm.initCfg input) i).workTapeSymbols :=
      funext fun j => Cfg.workTapeSymbols_map _ _ _ j
    rw [hw] at hk
    change (run i).1.key x (eS state) = _ at hk
    rw [← hk] at hl
    let action := (tm.tr state (tm.runFrom (tm.initCfg input) i).inputSymbol
      (tm.runFrom (tm.initCfg input) i).workTapeSymbols).map eS eY
    exact ⟨_, action.workTapes, hl, rfl⟩
  have hcfg := (toCfg_iterate eS eY tm input fuel).1
  have hhalt : (run fuel).1.state = none := by
    rw [← show ((tm.runFrom (tm.initCfg input) fuel).state.map eS) = (run fuel).1.state
      from congrArg Cfg.state hcfg]
    change (tm.runFrom (tm.initCfg input) fuel).state = none at halt
    rw [halt]
    rfl
  have hout : (run fuel).2 = (tm.runFrom (tm.initCfg input) fuel).output.map eY :=
    (congrArg Cfg.output hcfg).symm
  have h := exists_of_run (d := d) (input := x) (fuel := fuel) (emitted := [])
    (tapes := fun _ : Fin k => Tape.blank) (state := some (eS tm.q₀)) (pos := 1)
  simp only [← hinit] at h
  obtain ⟨rows, out, hlen, ht, hc, ho⟩ := h (fun i _ => hlegal i) hhalt
  rw [List.nil_append, hout] at ho
  exact ⟨rows, hlen, by simpa only [check, ite_eq_left ht, ho] using hc⟩

/-- Every work-tape observation is blank or one of the two bit symbols. -/
@[expose] def BinaryReads (rows : List (WorkTranscriptRow k)) : Prop :=
  ∀ row ∈ rows, ∀ i, ∃ bit : Option Bool, bit.map eBit = row.read i

/-- Acceptance by a completed transcript of a bounded binary-machine run. Every step
must have a matching table entry. The output must consist of one true symbol. -/
@[expose] def AcceptsBinaryTranscript (d : Desc) (input : List Bool) (fuel : ℕ) : Prop :=
  ∃ rows : List (WorkTranscriptRow d.tapes), rows.length ≤ fuel ∧ BinaryReads rows ∧
    check d (input.map eBit) (fun _ => Tape.blank) (some d.q₀) 1 rows = some [eBit true]

/-- A binary transcript needs at least one transition to leave its initial state. -/
public theorem not_acceptsBinaryTranscript_zero (d : Desc) (input : List Bool) :
    ¬ AcceptsBinaryTranscript d input 0 := by
  rintro ⟨rows, hrows, _, hcheck⟩
  have hn : rows = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hrows)
  subst rows
  simp [check, checkControl] at hcheck

private theorem binaryReads_of_checkControl {d : Desc} {input : List ℕ}
    (hTable : ∀ entry ∈ d.table, ∀ val ∈ entry.1.work, ∃ bit : Option Bool, bit.map eBit = val)
    {state : Option ℕ} {pos : ℕ} {rows : List (WorkTranscriptRow k)} {out : List ℕ}
    (h : checkControl d input state pos rows = some out) :
    BinaryReads rows := by
  induction rows generalizing state pos out with
  | nil => simp [BinaryReads]
  | cons row tail ih =>
    obtain ⟨q, rfl, entry, he, _, rest, ht, _⟩ := checkControl_cons h
    have hk := List.find?_some he
    simp only [decide_eq_true_eq] at hk
    intro r hr i
    rcases List.mem_cons.mp hr with rfl | hr
    · apply hTable entry (List.mem_of_find?_eq_some he)
      rw [hk]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    · exact ih ht r hr i

/-- A description obtained from a native binary machine has an accepting transcript
exactly when that machine halts with one true symbol within the supplied clock. -/
theorem acceptsBinaryTranscript_desc_iff {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) (input : List Bool) (fuel : ℕ) :
    AcceptsBinaryTranscript (desc eS eBit tm) input fuel ↔
      (tm.runFrom (tm.initCfg input) fuel).Halted ∧
        (tm.runFrom (tm.initCfg input) fuel).output = [true] := by
  let d := desc eS eBit tm
  let x := input.map eBit
  have hinit : init d = ⟨some (eS tm.q₀), 1, List.ofFn (fun _ : Fin k => Tape.blank)⟩ := by
    simp [init, d, desc, Tape.blank, List.ofFn_const]
  constructor
  · rintro ⟨rows, hlen, _, hcheck⟩
    have hc : check d x (fun _ : Fin k => Tape.blank) (some (eS tm.q₀)) 1 rows =
        some [eBit true] := hcheck
    obtain ⟨final, hh, hr⟩ := run_of_check_eq_some hc
    rw [← hinit] at hr
    have hs : simulate d x rows.length = ([eBit true], true) := by
      refine (congrArg (fun c : SCfg × List ℕ => (c.2, c.1.state.isNone)) hr).trans ?_
      simp [hh]
    rw [show simulate d x rows.length = _ from simulate_desc eS eBit tm input rows.length] at hs
    obtain ⟨hword, halted⟩ := Prod.mk.inj hs
    have hhalt : (tm.runFrom (tm.initCfg input) rows.length).Halted :=
      Option.isNone_iff_eq_none.mp halted
    have houtput : (tm.runFrom (tm.initCfg input) rows.length).output = [true] :=
      List.map_injective_iff.mpr eBit.injective (hword.trans List.map_singleton.symm)
    rw [runFrom_eq_of_halt _ _ hlen hhalt]
    exact ⟨hhalt, houtput⟩
  · rintro ⟨hhalt, houtput⟩
    obtain ⟨rows, hlen, hcheck⟩ := exists_check_desc eS eBit tm input hhalt
    rw [houtput, List.map_singleton] at hcheck
    have table (entry : Key × Act) (he : entry ∈ d.table) (val : Option ℕ)
        (hw : val ∈ entry.1.work) : ∃ bit : Option Bool, bit.map eBit = val := by
      obtain ⟨⟨q, inp, reads⟩, _, rfl⟩ := List.mem_map.mp he
      change val ∈ List.ofFn (fun i => (reads i).map eBit) at hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact ⟨reads i, rfl⟩
    refine ⟨rows, hlen, ?_, hcheck⟩
    unfold check at hcheck
    split at hcheck
    · exact binaryReads_of_checkControl table hcheck
    · contradiction

end WorkTranscriptRow

end Turing.MultiTapeTM.Universal
