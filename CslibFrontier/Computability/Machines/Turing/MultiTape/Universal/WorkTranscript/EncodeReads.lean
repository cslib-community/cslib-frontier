/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputHead
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Comp
import Mathlib.Data.List.Induction

/-!
# Translating guessed reads into transition-key fields

The two passes convert the scanner's paired bits into the ordinary list of framed optional
unary symbols. A trailing bit records whether every pair is canonical. A blank cell has
only one accepted tag, and an incomplete pair never passes.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib.Encoding

private def unaryTags : Transducer Bool (Bool × Option Bool) where
  q₀ := (true, none)
  step
    | (valid, none), present => ((valid, some present), if present then [true] else [])
    | (valid, some present), bit =>
      ((valid && (present || !bit), none), if present && bit then [true, false] else [false])
  final q := [q.1 && q.2.isNone]
  length_step_le := by
    rintro ⟨valid, _ | present⟩ b
    · cases b <;> simp
    · cases present <;> cases b <;> simp
  length_final_le _ := by simp

private def expandBit (b : Bool) : List Bool := if b then [true, true] else [false]

private def delimitTags : Transducer Bool (Option Bool) where
  q₀ := none
  step prev bit := (some bit, prev.elim [] expandBit)
  final := Option.toList
  length_step_le := by
    rintro (_ | b) _
    · simp
    · cases b <;> simp [expandBit]
  length_final_le := by rintro (_ | _) <;> simp

private theorem delimitTags_run (w : List Bool) (flag : Bool) :
    delimitTags.run none (w ++ [flag]) = w.flatMap expandBit ++ [flag] := by
  have hp (w : List Bool) (b : Bool) :
      delimitTags.run (some b) (w ++ [flag]) = expandBit b ++ w.flatMap expandBit ++ [flag] := by
    induction w generalizing b with
    | nil => simp [delimitTags, Transducer.run]
    | cons a rest ih =>
      rw [List.cons_append, Transducer.run_cons]
      change expandBit b ++ delimitTags.run (some a) (rest ++ [flag]) = _
      rw [ih, List.flatMap_cons]
      simp only [List.append_assoc]
  cases w with
  | nil => rfl
  | cons a w => exact hp w a

private theorem unaryTags_nonempty (q : Bool × Option Bool) (bits : List Bool) :
    unaryTags.run q bits ≠ [] := by
  induction bits generalizing q with
  | nil => simp [unaryTags, Transducer.run]
  | cons b rest ih => simp [ih]

private theorem last_unaryTags (valid : Bool) (w : List Bool) :
    (unaryTags.run (valid, none) w).getLast? = some true ↔
      valid = true ∧ ∃ reads, w = tagCells reads := by
  induction w using List.twoStepInduction generalizing valid with
  | nil =>
    have h : ∃ reads, tagCells reads = [] := ⟨[], rfl⟩
    simp [unaryTags, Transducer.run, h]
  | singleton b =>
    have hf : (unaryTags.run (valid, none) [b]).getLast? = some false := by
      cases valid <;> cases b <;> rfl
    rw [hf]
    constructor
    · simp
    · rintro ⟨_, reads, hs⟩
      have hh := congrArg List.length hs
      simp only [List.length_singleton, length_tagCells] at hh
      omega
  | cons_cons p b rest ih _ =>
    rw [Transducer.run_cons, Transducer.run_cons]
    change ((if p then [true] else []) ++
      ((if p && b then [true, false] else [false]) ++
        unaryTags.run (valid && (p || !b), none) rest)).getLast? = _ ↔ _
    rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (unaryTags_nonempty _ _), ih]
    constructor
    · rintro ⟨hab, reads, rfl⟩
      rcases Bool.and_eq_true_iff.mp hab with ⟨hv, hp⟩
      refine ⟨hv, (if p then some b else none) :: reads, ?_⟩
      cases p <;> cases b <;> simp_all [tagCells, List.flatMap_cons, peekWord]
    · rintro ⟨hv, reads, hs⟩
      cases reads with
      | nil => simp [tagCells] at hs
      | cons a reads =>
        simp only [tagCells, List.flatMap_cons, peekWord, List.cons_append, List.nil_append,
          List.cons.injEq] at hs
        obtain ⟨rfl, rfl, hs⟩ := hs
        exact ⟨by cases a <;> simp [hv], reads, hs⟩

private def symbolTags (a : Option Bool) : List Bool :=
  List.replicate ((eSym (a.map eBit)).length) true ++ [false]

private theorem unaryTags_run_tagCells (reads : List (Option Bool)) :
    unaryTags.run (true, none) (tagCells reads) = reads.flatMap symbolTags ++ [true] := by
  induction reads with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | none => exact congrArg (false :: ·) ih
    | some a =>
      cases a
      · exact congrArg (fun w => true :: false :: w) ih
      · exact congrArg (fun w => true :: true :: false :: w) ih

/-- Convert guessed presence/value bits to the standard encoded work-symbol list, then
append the canonical-tag verdict. Inspect the last bit before using the payload. -/
public def encodeReadWord (bits : List Bool) : List Bool :=
  delimitTags.run none (unaryTags.run (true, none) bits)

/-- The final bit accepts exactly the canonical words. -/
public theorem encodeReadWord_valid_iff (bits : List Bool) :
    (encodeReadWord bits).getLast? = some true ↔ ∃ reads, bits = tagCells reads := by
  let word := unaryTags.run (true, none) bits
  have h : word ≠ [] := unaryTags_nonempty (true, none) bits
  have hw : word = word.dropLast ++ [word.getLast h] := (List.dropLast_append_getLast h).symm
  have hlast (pref : List Bool) (flag : Bool) :
      (delimitTags.run none (pref ++ [flag])).getLast? = (pref ++ [flag]).getLast? := by
    rw [delimitTags_run]
    simp
  have hv := last_unaryTags true bits
  change word.getLast? = some true ↔ _ at hv
  change (delimitTags.run none word).getLast? = some true ↔ _
  rw [show (delimitTags.run none word).getLast? = word.getLast? from hw ▸ hlast _ _]
  simpa using hv

/-- On a canonical word, the payload is exactly the encoding used in an interpreter's
key and the final bit is true. -/
public theorem encodeReadWord_tagCells (reads : List (Option Bool)) :
    encodeReadWord (tagCells reads) = encList eSym (reads.map (Option.map eBit)) ++ [true] := by
  rw [encodeReadWord, unaryTags_run_tagCells, delimitTags_run]
  congr 1
  induction reads with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_cons, encList_cons, List.flatMap_append, ih]
    congr 1
    cases a with
    | none => rfl
    | some b => cases b <;> rfl

/-- The canonicality check and translation are a pair of finite-state scans. Their native
composition takes linear time and workspace in the guessed word. -/
public theorem encodeReadWord_computable :
    ∃ c, ComputableInTimeAndSpace encodeReadWord encBits encBits
      (fun bits => 20 * bits.length + 41) (fun bits => 10 * bits.length + c) := by
  have h₁ := unaryTags.computableTidilyInTimeAndSpace (encIn := encBits) (encOut := encBits)
    (f := unaryTags.run unaryTags.q₀) (fun _ => rfl)
  have h₂ := delimitTags.computableTidilyInTimeAndSpace (encIn := encBits) (encOut := encBits)
    (f := delimitTags.run delimitTags.q₀) (fun _ => rfl)
  obtain ⟨c, h⟩ := h₂.comp h₁
  refine ⟨c + 10, h.computableInTimeAndSpace.mono ?_ ?_⟩
  all_goals
    intro bits
    have hlen (q : Bool × Option Bool) :
        (unaryTags.run q bits).length ≤ 2 * bits.length + 2 := by
      induction bits generalizing q with
      | nil => exact unaryTags.length_final_le q
      | cons a rest ih =>
        rw [Transducer.run_cons, List.length_append, List.length_cons]
        have hstep := unaryTags.length_step_le q a
        have hrest := ih (unaryTags.step q a).1
        omega
    have H := hlen unaryTags.q₀
    simp only [encBits_apply] at *
    omega

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
