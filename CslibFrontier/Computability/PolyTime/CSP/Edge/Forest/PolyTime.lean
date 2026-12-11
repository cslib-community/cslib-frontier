/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.CSP.Edge.Forest.Program
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen

/-!
# Native polynomial-time chronological forest search

Certificates use ordinary `ComputableInPolyTime`, realized by the library's native multitape
machines. Work positions are unary, original names binary, and output global positions binary.
The bounds charge actual encoded records and all list/option framing.
-/

public section

namespace Cslib.Complexity.CSP.EdgeForest

open Cslib.Logic.PL Cslib.Logic.PL.CSP Turing.MultiTapeTM
open EdgeAugmenting (encRecord)

attribute [local fun_prop] EdgeAugmenting.poly_idxOf EdgeAugmenting.poly_flip
  EdgeAugmenting.poly_validWith EdgeAugmenting.poly_inconsistentWith

@[local fun_prop]
private theorem poly_eraseDups :
    ComputableInPolyTime (List.eraseDups (α := ℕ)) (encList encNat) (encList encNat) :=
  ComputableInPolyTime.eraseDupsByWithInput .id' (by fun_prop)

@[local fun_prop]
private theorem poly_roots : ComputableInPolyTime roots encInput (encList encNat) := by
  fun_prop [roots]

@[local fun_prop]
private theorem poly_used : ComputableInPolyTime used encWorkLog (encList encRecord) := by
  fun_prop [used]

@[local fun_prop]
private theorem poly_children : ComputableInPolyTime children encWorkLog (encList encNat) := by
  fun_prop [children]

@[local fun_prop]
private theorem poly_visited : ComputableInPolyTime
    (fun p : List ℕ × WorkLog × ℕ => visited p.1 p.2.1 p.2.2)
    (encProd (encList encNat) (encProd encWorkLog encNat)) encBool := by
  fun_prop [visited]

@[local fun_prop]
private theorem poly_parentConstraint : ComputableInPolyTime
    (fun p : WorkLog × ℕ => parentConstraint p.1 p.2)
    (encProd encWorkLog encNat) (encSilentOption encUnary) := by
  fun_prop [parentConstraint]

@[local fun_prop]
private theorem poly_root : ComputableInPolyTime (fun p : WorkLog × ℕ => root p.1 p.2)
    (encProd encWorkLog encNat) encNat := by
  unfold root
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encWorkExpansion) (encL := encWorkLog)
    (growth := fun p => (encWorkLog p.1).length) (by fun_prop)
    ⟨by fun_prop, by fun_prop, inferInstance, inferInstance⟩
    ⟨(ComputableInPolyTime.fst encWorkLog encNat).polyBounded_length, ?_⟩
  rintro p v ⟨⟨constraint, port, parentVariable⟩, outputs⟩ he
  have hb := length_le_encList_of_mem encWorkExpansion he
  have hr : (encNat parentVariable).length ≤
      (encWorkExpansion ⟨⟨constraint, port, parentVariable⟩, outputs⟩).length := by
    enc_len [encWorkExpansion_apply, encWorkExpansionFields, encRecord, encOccurrenceRecord_apply]
  dsimp only [encWorkLog]
  split <;> omega

@[local fun_prop]
private theorem poly_partners : ComputableInPolyTime
    (fun p : Input × OccurrenceRecord ℕ => partners p.1 p.2)
    (encProd encInput encRecord) (encList encRecord) := by
  fun_prop [partners]

/-- Scan parameters: roots, older log and input port. -/
private structure ScanArgs where
  /-- Original root variable names. -/
  roots : List ℕ
  /-- Completed older work log. -/
  log : WorkLog
  /-- Input positional record being expanded. -/
  input : OccurrenceRecord ℕ

/-- Roots and older log are framed in order, followed by the input record. -/
private enc_structure encScanArgs : ScanArgs where
  roots : (encList encNat), log : encWorkLog, input : encRecord

private theorem poly_scanStep : ComputableInPolyTime
    (fun p : (ScanArgs × ScanState) × OccurrenceRecord ℕ =>
      scanStep p.1.1.roots p.1.1.log p.1.1.input p.1.2 p.2)
    (encProd (encProd encScanArgs encScanState) encRecord) encScanState := by
  fun_prop [scanStep]

private theorem scanStep_size (rs : List ℕ) (es : WorkLog) (a b : OccurrenceRecord ℕ)
    (s : ScanState) :
    (encScanState (scanStep rs es a s b)).length ≤
      (encScanState s).length + 2 * (2 * (encRecord b).length + 1) := by
  unfold scanStep
  dsimp only
  split
  · omega
  · split
    · enc_len [encScanState_apply, encScanStateFields, encList_append]
    · split
      · omega
      · simp [encScanState_apply, encScanStateFields]; omega

@[local fun_prop]
private theorem poly_scan : ComputableInPolyTime
    (fun p : List ℕ × WorkLog × OccurrenceRecord ℕ ×
        List (OccurrenceRecord ℕ) × List (OccurrenceRecord ℕ) =>
      scan p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (encProd (encList encNat) (encProd encWorkLog
      (encProd encRecord (encProd (encList encRecord) (encList encRecord))))) encScanState := by
  unfold scan
  have hlist : ComputableInPolyTime
      (fun p : List ℕ × WorkLog × OccurrenceRecord ℕ ×
          List (OccurrenceRecord ℕ) × List (OccurrenceRecord ℕ) => p.2.2.2.2)
      (encProd (encList encNat) (encProd encWorkLog
        (encProd encRecord (encProd (encList encRecord) (encList encRecord)))))
      (encList encRecord) := by fun_prop
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (par := fun p : List ℕ × WorkLog × OccurrenceRecord ℕ ×
        List (OccurrenceRecord ℕ) × List (OccurrenceRecord ℕ) =>
      ⟨p.1, p.2.1, p.2.2.1⟩)
    (step := fun p s b => scanStep p.roots p.log p.input s b)
    (encP := encScanArgs) (encA := encRecord) (encL := encList encRecord)
    (by fun_prop) hlist (by fun_prop) poly_scanStep
    (growth := fun p => 4 * (encList encRecord p.2.2.2.2).length + 4)
    (by growth_poly) fun p s b hb => ?_
  have he := length_le_encList_of_mem encRecord hb
  exact (scanStep_size p.1 p.2.1 p.2.2.1 b s).trans (by omega)

private theorem poly_step : ComputableInPolyTime (fun p : Input × State => step p.1 p.2)
    (encProd encInput encState) encState := by
  fun_prop [step]

private theorem scan_size (rs : List ℕ) (es : WorkLog) (a : OccurrenceRecord ℕ)
    (bs : List (OccurrenceRecord ℕ)) (s : ScanState) :
    (encScanState (bs.foldl (scanStep rs es a) s)).length ≤
      (encScanState s).length + 2 * (encList encRecord bs).length := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    have hi := ih (scanStep rs es a s b)
    have hs := scanStep_size rs es a b s
    enc_len [List.foldl_cons]

private theorem step_size (input : Input) (s : State) :
    (encState (step input s)).length ≤ (encState s).length +
      32 * (encList encRecord (CSP.occurrences input.body)).length + 32 := by
  rcases s with ⟨log, remaining, status⟩
  let B := (encList encRecord (CSP.occurrences input.body)).length
  simp only [step]
  split
  · omega
  · cases hn : remaining.find? (fun r => visited (roots input) log r.var) with
    | none => simp [encState_apply, encStateFields]; omega
    | some a =>
      simp only [Option.elim_some]
      split
      next ha =>
        have ha' := length_le_encList_of_mem encRecord ha
        have hp : (encList encRecord (partners input a)).length ≤ B :=
          ComputableInDegree.length_encList_filter_le _ _ _
        have hs := scan_size (roots input) log a (partners input a) ⟨[], none⟩
        change (encScanState (scan (roots input) log a [] (partners input a))).length ≤
          (encScanState ⟨[], none⟩).length + 2 * _ at hs
        generalize ho : scan (roots input) log a [] (partners input a) = out at *
        rcases out with ⟨os, event⟩
        have hos : (encList encRecord os).length ≤ B + 1 := by
          enc_len [encScanState_apply, encScanStateFields] at hs
        cases event with
        | none =>
          have hf := ComputableInDegree.length_encList_filter_le encRecord
            (fun b => decide (b ∉ used (⟨a, os⟩ :: log))) remaining
          simp only [Option.elim_none]
          have h1 : (encState ⟨⟨a, os⟩ :: log,
              remaining.filter (fun b => decide (b ∉ used (⟨a, os⟩ :: log))), none⟩).length ≤
              (encState ⟨⟨a, os⟩ :: log, remaining, none⟩).length := by
            simp only [encState_apply, encStateFields, length_encProd]
            gcongr
          exact h1.trans (by
            enc_len [encState_apply, encStateFields, encWorkLog,
              encWorkExpansion_apply, encWorkExpansionFields])
        | some b =>
          have hb : (encRecord b).length ≤ 2 * B + 2 := by
            enc_len [encScanState_apply, encScanStateFields] at hs
          simp [encState_apply, encStateFields, encEvent_apply, encEventFields,
            -Cslib.Encoding.length_encList, -encOccurrenceRecord_apply]
          omega
      next => simp [encState_apply, encStateFields]; omega

@[local fun_prop]
private theorem poly_loop : ComputableInPolyTime
    (fun input => (step input)^[(CSP.occurrences input.body).length + 1]
      ⟨[], CSP.occurrences input.body, none⟩) encInput encState := by
  refine ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (by fun_prop) (by fun_prop) poly_step
    (growth := fun input => 32 * (encList encRecord (CSP.occurrences input.body)).length + 32)
    ⟨by growth_poly [EdgeAugmenting.poly_records.comp (encInput_body_polyTime .id')], step_size⟩

/-- Compute an occurrence record's binary output position by scanning the actual occurrence
list; an absent record returns the actual list length, also encoded in binary. -/
@[scoped fun_prop] theorem poly_binaryIndex {α : Type} {e : α ↪ List Bool}
    {F : α → CSP Table ℕ} {o : α → OccurrenceRecord ℕ}
    (hF : ComputableInPolyTime F e (encCSP encTable encNat))
    (ho : ComputableInPolyTime o e encRecord) :
    ComputableInPolyTime (fun x => (CSP.occurrences (F x)).idxOf (o x)) e encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    (EdgeAugmenting.poly_idxOf (EdgeAugmenting.poly_records.comp hF) ho)

@[local fun_prop]
private theorem poly_finishExpansion : ComputableInPolyTime
    (fun p : CSP Table ℕ × WorkExpansion => finishExpansion p.1 p.2)
    (encProd (encCSP encTable encNat) encWorkExpansion) encExpansionCode := by
  fun_prop [finishExpansion]

@[local fun_prop]
private theorem poly_finish : ComputableInPolyTime (fun p : Input × State => finish p.1 p.2)
    (encProd encInput encState) (encSilentOption encResultCode) := by
  fun_prop [finish]

/-- Uniform ordinary native polynomial time on every raw explicit-table CSP and finite buffer.
No implementation, runtime, semantic or invariant premise is supplied to this certificate. -/
@[fun_prop] theorem computableInPolyTime_run :
    ComputableInPolyTime run encInput (encSilentOption encResultCode) := by
  fun_prop [run]

end Cslib.Complexity.CSP.EdgeForest
