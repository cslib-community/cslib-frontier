/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
-- Uses the private counter addresses, clock writer, and framing equations.
import all CslibFrontier.Computability.Complexity.Problems.G3.Framing
-- Uses the private selector layout, semantic constructor, and winning-game proof.
import all CslibFrontier.Computability.Complexity.Problems.G3.Game
-- Uses the private paced views, transition rows, and work-window compiler.
import all CslibFrontier.Computability.Complexity.Problems.G3.MachineRows
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
import CslibFrontier.Foundations.Data.Nat.Fields
import CslibFrontier.Logics.Propositional.CNF.Encoding
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Streaming the transition table of the G3 game

A clause address selects a row and then a header, input-marker, or work-cell check. Unused
addresses in a row emit tautologies so all rows have the same stride.

## Main results

`numericRawAt_eq` identifies the emitted clause with the semantic table at that address.

## References

* [Stockmeyer and Chandra, *Provably Difficult Combinatorial Games*][StockmeyerChandra1979]
-/

-- This companion module shares implementation details, not a public API.
set_option linter.privateModule false

/-!
## Local framed clauses

The row compiler uses pins, writes, and four-clause implications for moving a
marker. These certificates emit exactly those lists, including tautologies
in unused slots. Intermediate names may have unary encodings.
-/

namespace Cslib.Complexity.G3ClauseEmitter

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInLogSpace
open G3IndexedRow (tautology pin writeClause markerClause)

variable {α V : Type} {enc : α ↪ List Bool} {encV : V ↪ List Bool}

private abbrev encLiteral (encV : V ↪ List Bool) := encProd encV encBool

private theorem absent_logSpace {f : α → Option V}
    (hf : ComputableInLogSpace f enc (encSilentOption encV)) :
    ComputableInLogSpace (fun x => (f x).isNone) enc encBool :=
  (of_isEmpty (encIn := encSilentOption encV) fun o => by cases o <;> rfl).comp' hf

private theorem tautology_logSpace {v : α → V} (hv : ComputableInLogSpace v enc encV) :
    ComputableInLogSpace (fun x => tautology (v x)) enc (encClause encV) :=
  (hv.pair (.const false)).listCons (listSingleton.comp' (hv.pair (.const true)))

private theorem pin_logSpace {v : α → V} {p : α → Option Bool}
    (hv : ComputableInLogSpace v enc encV)
    (hp : ComputableInLogSpace p enc (encSilentOption encBool)) :
    ComputableInLogSpace (fun x => pin (v x) (p x)) enc (encClause encV) := by
  have hbit := (optionGetD false).comp' hp
  refine ((absent_logSpace hp).ite (tautology_logSpace hv)
    (listSingleton.comp' (hv.pair hbit))).congr_fun fun x => ?_
  cases p x <;> simp only [pin, Option.elim_none, Option.elim_some, Option.isNone_none,
    Option.isNone_some, Option.getD_some, Bool.false_eq_true, ite_false, ite_true]

private theorem write_logSpace {dst src : α → V} {copied value direction : α → Bool}
    (hd : ComputableInLogSpace dst enc encV) (hs : ComputableInLogSpace src enc encV)
    (hc : ComputableInLogSpace copied enc encBool) (hv : ComputableInLogSpace value enc encBool)
    (hb : ComputableInLogSpace direction enc encBool) :
    ComputableInLogSpace
      (fun x => writeClause (dst x) (if copied x then .inr (src x) else .inl (value x))
        (direction x))
      enc (encClause encV) := by
  have hcopy := (hs.pair hb.bool_not).listCons (listSingleton.comp' (hd.pair hb))
  have hwrite := hb.ite (tautology_logSpace hd) (listSingleton.comp' (hd.pair hv))
  refine (hc.ite hcopy hwrite).congr_fun fun x => ?_
  cases copied x <;> simp only [Bool.false_eq_true, ite_false, ite_true, writeClause]

private theorem markerBackLiteral_logSpace (default : V) {dst : α → V}
    {src : α → Option V} (hd : ComputableInLogSpace dst enc encV)
    (hs : ComputableInLogSpace src enc (encSilentOption encV)) :
    ComputableInLogSpace (fun x => (src x).elim (dst x, false) fun v => (v, true))
      enc (encLiteral encV) := by
  have hi := (optionGetD default).comp' hs
  refine ((absent_logSpace hs).ite (hd.pair (.const false)) (hi.pair (.const true))).congr_fun
    fun x => ?_
  cases src x <;> simp only [Option.elim_none, Option.elim_some, Option.isNone_none,
    Option.isNone_some, Option.getD_some, Bool.false_eq_true, ite_false, ite_true]

private theorem marker_logSpace (default : V) {dst : α → V} {src : α → Fin 3 → Option V}
    (hd : ComputableInLogSpace dst enc encV)
    (hs : ∀ i, ComputableInLogSpace (fun x => src x i) enc (encSilentOption encV))
    (j : Fin 4) :
    ComputableInLogSpace (fun x => markerClause (dst x) (src x) j) enc (encClause encV) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · have hl i := markerBackLiteral_logSpace default hd (hs i)
    have h := (hd.pair (.const false)).listCons ((hl 0).listCons
      ((hl 1).listCons (listSingleton.comp' (hl 2))))
    exact h.congr_fun fun _ => rfl
  · have hi := hs i
    have hv := (optionGetD default).comp' hi
    have hpair : ComputableInLogSpace (fun x => [((src x i).getD default, false), (dst x, true)])
        enc (encClause encV) :=
      (hv.pair (.const false)).listCons (listSingleton.comp' (hd.pair (.const true)))
    refine ((absent_logSpace hi).ite (tautology_logSpace hd) hpair).congr_fun fun x => ?_
    change (src x i).elim _ _ = _
    cases src x i <;> simp only [Option.elim_none, Option.elim_some, Option.isNone_none,
      Option.isNone_some, Option.getD_some, Bool.false_eq_true, ite_false, ite_true]

private theorem select_logSpace {count : ℕ} (f : Fin count → α → V) (fallback : α → V)
    {index : α → ℕ} (hi : ComputableInLogSpace index enc encUnary)
    (hf : ∀ i, ComputableInLogSpace (f i) enc encV)
    (hd : ComputableInLogSpace fallback enc encV) :
    ComputableInLogSpace (fun x => if h : index x < count then f ⟨index x, h⟩ x else fallback x)
      enc encV := by
  induction count generalizing index with
  | zero =>
    exact hd.congr_fun fun _ => dite_eq_right (Nat.not_lt_zero _)
  | succ count ih =>
    have hrest := ih (fun i => f i.succ) (hi.unarySub (.const 1)) (fun i => hf i.succ)
    refine ((hi.unaryEq (.const 0)).ite_decide (hf 0) hrest).congr_fun fun x => ?_
    by_cases hz : index x = 0
    · have hlt : index x < count + 1 := by omega
      rw [dite_eq_left hlt, ite_eq_left hz]
      exact congrArg (fun i => f i x) (Fin.ext hz)
    · rw [ite_eq_right hz]
      by_cases hlt : index x < count + 1
      · have hb : index x - 1 < count := by omega
        rw [dite_eq_left hlt, dite_eq_left hb]
        apply congrArg (fun i => f i x)
        apply Fin.ext
        change index x = index x - 1 + 1
        omega
      · have hb : ¬index x - 1 < count := by omega
        rw [dite_eq_right hlt, dite_eq_right hb]

end Cslib.Complexity.G3ClauseEmitter

/-!
## Read a native row slot from its unary address

The six consecutive regions use only additions and comparisons. Within a region,
the existing finite product numbering packs the coordinate fields by quotient
and remainder, so this address does not construct any row or formula.
-/

namespace Cslib.Complexity.G3RowSlot

open G3IndexedRow (Slot Stride slotNumbering)
open Turing.MultiTapeTM ComputableInLogSpace

/-- Region number and offset of a slot in the native clause layout. -/
private structure Address where
  region : ℕ
  offset : ℕ

/-- Both coordinates of a row address are unary counters. -/
private def encAddress : Address ↪ List Bool :=
  ⟨fun a => encProd encUnary encUnary (a.region, a.offset), fun a b hab => by
    have h := (encProd encUnary encUnary).injective hab
    cases a
    cases b
    cases h
    rfl⟩

private def decode (header inputs tapes slot : ℕ) : Address :=
  let headerWrite := header
  let inputRead := headerWrite + header * 2
  let inputWrite := inputRead + inputs
  let workRead := inputWrite + inputs * 4
  let workWrite := workRead + tapes * 2
  if slot < headerWrite then ⟨0, slot⟩
  else if slot < inputRead then ⟨1, slot - headerWrite⟩
  else if slot < inputWrite then ⟨2, slot - inputRead⟩
  else if slot < workRead then ⟨3, slot - inputWrite⟩
  else if slot < workWrite then ⟨4, slot - workRead⟩
  else ⟨5, slot - workWrite⟩

private theorem address_logSpace {α : Type} {enc : α ↪ List Bool} {region offset : α → ℕ}
    (hregion : ComputableInLogSpace region enc encUnary)
    (hoffset : ComputableInLogSpace offset enc encUnary) :
    ComputableInLogSpace (fun x => ⟨region x, offset x⟩) enc encAddress :=
  (hregion.pair hoffset).congr fun _ => rfl

private theorem decode_logSpace {α : Type} {enc : α ↪ List Bool} {header inputs tapes slot : α → ℕ}
    (hh : ComputableInLogSpace header enc encUnary)
    (hi : ComputableInLogSpace inputs enc encUnary)
    (ht : ComputableInLogSpace tapes enc encUnary)
    (hs : ComputableInLogSpace slot enc encUnary) :
    ComputableInLogSpace (fun x => decode (header x) (inputs x) (tapes x) (slot x))
      enc encAddress := by
  have hInputRead := hh.unaryAdd (hh.unaryMul (.const 2))
  let hInputWrite := hInputRead.unaryAdd hi
  let hWorkRead := hInputWrite.unaryAdd (hi.unaryMul (.const 4))
  let hWorkWrite := hWorkRead.unaryAdd (ht.unaryMul (.const 2))
  have h4 := (hs.unaryLt hWorkWrite).ite_decide
    (address_logSpace (.const 4) (hs.unarySub hWorkRead))
    (address_logSpace (.const 5) (hs.unarySub hWorkWrite))
  have h3 := (hs.unaryLt hWorkRead).ite_decide
    (address_logSpace (.const 3) (hs.unarySub hInputWrite)) h4
  have h2 := (hs.unaryLt hInputWrite).ite_decide
    (address_logSpace (.const 2) (hs.unarySub hInputRead)) h3
  have h1 := (hs.unaryLt hInputRead).ite_decide (address_logSpace (.const 1) (hs.unarySub hh)) h2
  exact (hs.unaryLt hh).ite_decide (address_logSpace (.const 0) hs) h1

private abbrev bitIndex (b : Bool) : ℕ := (finTwoEquiv.symm b).val

private theorem bitIndex_lt (b : Bool) : bitIndex b < 2 := (finTwoEquiv.symm b).isLt

private theorem bitIndex_eq_one (b : Bool) : decide (bitIndex b = 1) = b := by
  cases b <;> rfl

private def addressOf {header inputs tapes cells : ℕ} :
    Slot header inputs tapes cells → Address
  | .inl j => ⟨0, j.val⟩
  | .inr (.inl (j, b)) => ⟨1, bitIndex b + 2 * j.val⟩
  | .inr (.inr (.inl j)) => ⟨2, j.val⟩
  | .inr (.inr (.inr (.inl (j, d)))) => ⟨3, d.val + 4 * j.val⟩
  | .inr (.inr (.inr (.inr (.inl (t, b))))) => ⟨4, bitIndex b + 2 * t.val⟩
  | .inr (.inr (.inr (.inr (.inr (t, j, b, d))))) =>
    ⟨5, ((bitIndex d + 2 * bitIndex b) + 4 * j.val) + (cells * 4) * t.val⟩

private theorem decode_slotNumbering {h p k c : ℕ} (s : Slot h p k c) :
    decode h p k (slotNumbering s).val = addressOf s := by
  rcases s with j | ⟨j, b⟩ | j | ⟨j, d⟩ | ⟨t, b⟩ | ⟨t, j, b, d⟩
  · change decode h p k j.val = ⟨0, j.val⟩
    simp only [decode, ite_eq_left j.isLt]
  · have hj := j.isLt
    have hb : bitIndex b < 2 := (finTwoEquiv.symm b).isLt
    change decode h p k (h + (bitIndex b + 2 * j.val)) = ⟨1, bitIndex b + 2 * j.val⟩
    dsimp only [decode]
    split_ifs <;> first | omega | (congr 1; omega)
  · have hj := j.isLt
    change decode h p k (h + (h * 2 + j.val)) = ⟨2, j.val⟩
    dsimp only [decode]
    split_ifs <;> first | omega | (congr 1; omega)
  · have hj := j.isLt
    have hd := d.isLt
    change decode h p k (h + (h * 2 + (p + (d.val + 4 * j.val)))) = ⟨3, d.val + 4 * j.val⟩
    dsimp only [decode]
    split_ifs <;> first | omega | (congr 1; omega)
  · have ht := t.isLt
    have hb : bitIndex b < 2 := (finTwoEquiv.symm b).isLt
    change decode h p k (h + (h * 2 + (p + (p * 4 + (bitIndex b + 2 * t.val))))) =
      ⟨4, bitIndex b + 2 * t.val⟩
    dsimp only [decode]
    split_ifs <;> first | omega | (congr 1; omega)
  · let offset := ((bitIndex d + 2 * bitIndex b) + 4 * j.val) + (c * 4) * t.val
    change decode h p k (h + (h * 2 + (p + (p * 4 + (k * 2 + offset))))) = ⟨5, offset⟩
    dsimp only [decode]
    split_ifs <;> first | omega | (congr 1; omega)

private theorem unpackWork {k c : ℕ} (t : Fin k) (j : Fin c) (tag direction : Bool) :
    let offset := bitIndex direction + 2 * bitIndex tag + 4 * j.val + (c * 4) * t.val
    offset / 4 / c = t.val ∧ offset / 4 % c = j.val ∧
      offset / 2 % 2 = bitIndex tag ∧ offset % 2 = bitIndex direction := by
  let base := j.val + c * t.val
  let low := bitIndex direction + 2 * bitIndex tag
  let offset := low + 4 * j.val + (c * 4) * t.val
  have hb := bitIndex_lt tag
  have hd := bitIndex_lt direction
  have hl : low < 4 := by dsimp only [low]; omega
  have hshape : offset = low + 4 * base := by dsimp only [offset, base]; ring
  have hquot : offset / 4 = base := by
    rw [hshape, Nat.add_mul_div_left_of_lt _ hl]
  have hbit : offset = bitIndex direction + 2 * (bitIndex tag + 2 * base) := by
    rw [hshape]
    dsimp only [low]
    omega
  change offset / 4 / c = _ ∧ offset / 4 % c = _ ∧ offset / 2 % 2 = _ ∧ offset % 2 = _
  rw [hquot]
  refine ⟨Nat.add_mul_div_left_of_lt t.val j.isLt, Nat.add_mul_mod_of_lt t.val j.isLt, ?_, ?_⟩
  · rw [hbit, Nat.add_mul_div_left_of_lt _ hd, Nat.add_mul_mod_of_lt _ hb]
  · rw [hbit, Nat.add_mul_mod_of_lt _ hd]

end Cslib.Complexity.G3RowSlot

/-!
## Counter sources for the moving marker and bounded work tapes

The input head clamps to the two end markers. In contrast, a work-cell copy
outside the stored window reads blank. An explicit write, including a write
of blank, overrides the old cell only at the old head.
-/

namespace Turing.MultiTapeATM.G3RowFieldsEmitter

open MultiTapeTM ComputableInLogSpace
open Cslib.Complexity Cslib.Logic.PL
open G3IndexedRow (candidate markerSourceAt writeClause)
open G3NativeCompiler (Header HeaderSize headerCoreBit headerNumbering inputSource headSlot
  cellSource)
open G3NativeIndex (candidate_logSpace inWorkWindow inWorkWindow_logSpace
  markerSourceAt_map_val markerSourceExists markerSourceExists_logSpace offsetSlot_map_val
  shiftedIndex shiftedIndex_logSpace writesHere writesHere_iff writesHere_logSpace)
open G3RowSlot (bitIndex)
open G3TapeWindow (CoreBit offsetSlot workBit workCellSource)
open G3ClauseEmitter (write_logSpace)

variable {α : Type} {enc : α ↪ List Bool}

private def markerIndex (move : Option SignType) (n j : ℕ) (i : Fin 3) : Option ℕ :=
  match move with
  | none => if i = 0 then some j else none
  | some d => if markerSourceExists d n j i then some (candidate j i) else none

private theorem markerIndex_eq {k n : ℕ} {State : Type}
    (row : G3NativeRows.Row k State) (j : Fin (n + 2)) (i : Fin 3) :
    (inputSource row j i).map Fin.val = markerIndex
      (row.instruction.map fun entry => entry.action.inputTape) n j.val i := by
  cases h : row.instruction with
  | none =>
    by_cases h0 : i = 0 <;> simp [inputSource, h, markerIndex, h0]
  | some entry =>
    simpa only [inputSource, h, Option.elim_some, Option.map_some, markerIndex] using
      markerSourceAt_map_val entry.action.inputTape j i

private theorem markerIndex_logSpace (move : Option SignType) (i : Fin 3) :
    ComputableInLogSpace (fun x : List Bool × ℕ => markerIndex move x.1.length x.2 i)
      (encProd encBits encUnary) (encSilentOption encUnary) := by
  have hj := snd encBits encUnary
  cases move with
  | none =>
    by_cases h : i = 0
    · simpa only [markerIndex, ite_eq_left h] using optionSome.comp' hj
    · simpa only [markerIndex, ite_eq_right h] using
        (const (encIn := encProd encBits encUnary) (encMid := encSilentOption encUnary) none)
  | some d =>
    exact (markerSourceExists_logSpace d i).ite_decide
      (optionSome.comp' (candidate_logSpace hj i)) (.const none)

private def workSourceIndex (write : Option (Option Bool)) (move : SignType)
    (r j : ℕ) (tag : Bool) : Bool ⊕ ℕ :=
  if writesHere move r j ∧ write.isSome then .inl (workBit (write.getD none) tag)
  else if inWorkWindow move r j then .inr (shiftedIndex move j)
  else .inl false

private theorem workSourceIndex_eq {k r : ℕ} {State : Type}
    (row : G3NativeRows.Row k State) (t : Fin k) (j : Fin (2 * r + 1)) (tag : Bool) :
    (cellSource row t j tag).map id Fin.val =
      row.instruction.elim (.inr j.val) fun entry =>
        workSourceIndex (entry.action.workTapes t).1 (entry.action.workTapes t).2 r j.val tag := by
  cases h : row.instruction with
  | none => simp only [cellSource, h, Option.elim_none, Sum.map_inr]
  | some entry =>
    let update := entry.action.workTapes t
    let z := (j.val : ℤ) - r + (update.2 : ℤ)
    have hslot := offsetSlot_map_val update.2 r j.val
    change (offsetSlot r z).map Fin.val = _ at hslot
    simp only [cellSource, h, Option.elim]
    change (match workCellSource r update.1 z with
      | .constant symbol => Sum.inl (workBit symbol tag)
      | .copy i => Sum.inr i).map id Fin.val =
        workSourceIndex update.1 update.2 r j.val tag
    let blank : G3TapeWindow.WorkCellSource Bool r := .constant none
    have hcopy : (match (offsetSlot r z).elim blank G3TapeWindow.WorkCellSource.copy with
      | .constant symbol => Sum.inl (workBit symbol tag)
      | .copy i => Sum.inr i).map id (Fin.val : Fin (2 * r + 1) → ℕ) =
        if inWorkWindow update.2 r j.val then .inr (shiftedIndex update.2 j.val)
        else .inl false := by
      by_cases hw : inWorkWindow update.2 r j.val
      · rw [ite_eq_left hw] at hslot ⊢
        cases hs : offsetSlot r z with
        | none =>
          simp only [hs, Option.map_none] at hslot
          cases hslot
        | some i =>
          have hi := Option.some.inj (by simpa only [hs, Option.map_some] using hslot)
          simp only [Option.elim_some, Sum.map_inr, hi]
      · rw [ite_eq_right hw] at hslot ⊢
        cases hs : offsetSlot r z with
        | none => cases tag <;> rfl
        | some i =>
          simp only [hs, Option.map_some] at hslot
          cases hslot
    by_cases hz : writesHere update.2 r j.val
    · have hzero : z = 0 := (writesHere_iff _ _ _).mp hz
      cases hw : update.1 with
      | none =>
        simpa [workCellSource, workSourceIndex, hw] using hcopy
      | some symbol =>
        simp [workCellSource, hzero, workSourceIndex, hz]
    · have hzero : z ≠ 0 := mt (writesHere_iff _ _ _).mpr hz
      cases hw : update.1 <;> simpa [workCellSource, workSourceIndex, hw, hz, hzero] using hcopy

private theorem workWrite_logSpace (write : Option (Option Bool)) (move : SignType) (tag : Bool)
    {r j dst old : α → ℕ} {direction : α → Bool}
    (hr : ComputableInLogSpace r enc encUnary) (hj : ComputableInLogSpace j enc encUnary)
    (hd : ComputableInLogSpace dst enc encUnary) (ho : ComputableInLogSpace old enc encUnary)
    (hb : ComputableInLogSpace direction enc encBool) :
    ComputableInLogSpace (fun x =>
      writeClause (dst x) (if writesHere move (r x) (j x) ∧ write.isSome then
        .inl (workBit (write.getD none) tag)
      else if inWorkWindow move (r x) (j x) then .inr (old x) else .inl false) (direction x))
      enc (encClause encUnary) := by
  have hcopy := write_logSpace hd ho (.const true) (.const false) hb
  have hblank := write_logSpace hd ho (.const false) (.const false) hb
  have hread := (inWorkWindow_logSpace move hr hj).ite_decide hcopy hblank
  have hwrite := write_logSpace hd ho (.const false) (.const (workBit (write.getD none) tag)) hb
  cases write with
  | none =>
    refine hread.congr_fun fun x => ?_
    by_cases hw : inWorkWindow move (r x) (j x) <;> simp [hw]
  | some symbol =>
    refine ((writesHere_logSpace move hr hj).ite_decide hwrite hread).congr_fun fun x => ?_
    by_cases hz : writesHere move (r x) (j x) <;>
      by_cases hw : inWorkWindow move (r x) (j x) <;> simp [hz, hw]

private theorem headerIndex_eq {k r n : ℕ} {State : Type} [Fintype State]
    (j : Fin (HeaderSize State)) :
    (CoreBit.numbering k r n State (headerCoreBit (headerNumbering.symm j))).val = j.val := by
  generalize he : (headerNumbering (State := State)).symm j = h
  have hj : headerNumbering h = j := by rw [← he, Equiv.apply_symm_apply]
  rw [← hj]
  rcases h with ⟨⟩ | q | s <;> rfl

private def markerName (header j : ℕ) : ℕ := header + j

private theorem markerName_eq {k r n : ℕ} {State : Type} [Fintype State]
    (j : Fin (n + 2)) :
    markerName (HeaderSize State) j.val = (CoreBit.numbering k r n State (.input j)).val := by
  change (1 + (Fintype.card (Option State) + Fintype.card OutputSummary)) + j.val =
    1 + (Fintype.card (Option State) + (Fintype.card OutputSummary + j.val))
  omega

private def workName (header inputs cells tape index tag : ℕ) : ℕ :=
  header + (inputs + (tag + 2 * index + (cells * 2) * tape))

private theorem workName_eq {k r n : ℕ} {State : Type} [Fintype State]
    (t : Fin k) (j : Fin (2 * r + 1)) (tag : Bool) :
    workName (HeaderSize State) (n + 2) (2 * r + 1) t.val j.val (bitIndex tag) =
      (CoreBit.numbering k r n State (.work t j tag)).val := by
  change (1 + (Fintype.card (Option State) + Fintype.card OutputSummary)) +
      ((n + 2) + (bitIndex tag + 2 * j.val + (2 * r + 1) * 2 * t.val)) =
    1 + (Fintype.card (Option State) + (Fintype.card OutputSummary +
      ((n + 2) + (bitIndex tag + 2 * j.val + (2 * r + 1) * 2 * t.val))))
  omega

private theorem workName_logSpace (header : ℕ) {inputs cells tape index tag : α → ℕ}
    (hp : ComputableInLogSpace inputs enc encUnary) (hc : ComputableInLogSpace cells enc encUnary)
    (ht : ComputableInLogSpace tape enc encUnary) (hj : ComputableInLogSpace index enc encUnary)
    (hb : ComputableInLogSpace tag enc encUnary) :
    ComputableInLogSpace (fun x => workName header (inputs x) (cells x) (tape x) (index x) (tag x))
      enc encUnary :=
  (const header).unaryAdd (hp.unaryAdd ((hb.unaryAdd ((const 2).unaryMul hj)).unaryAdd
    ((hc.unaryMul (.const 2)).unaryMul ht)))

end Turing.MultiTapeATM.G3RowFieldsEmitter

/-!
## Exact guard and write callbacks for a transition row

Header and work-symbol lookups have fixed finite domains once the machine
is fixed. The input guards and marker sources read the original word using
unary positions. Defaults outside a callback's addressed domain do not
become clauses of the game.
-/

namespace Turing.MultiTapeATM.G3RowCallbacks

open MultiTapeTM ComputableInLogSpace
open Cslib.Complexity Cslib.Logic.PL
open G3IndexedRow (writeClause)
open G3NativeCompiler (HeaderSize headerNumbering requiredHeader writtenHeader)
open G3NativeIndex (differentInput_logSpace)
open G3TapeWindow (workBit)
open G3ClauseEmitter (absent_logSpace select_logSpace write_logSpace)
open G3RowFieldsEmitter (markerIndex markerIndex_logSpace)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable {α : Type} {enc : α ↪ List Bool}

private noncomputable def headerGuardAt (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) (i : ℕ) : Option Bool :=
  if h : i < HeaderSize State then requiredHeader atm row (headerNumbering.symm ⟨i, h⟩) else none

private theorem headerGuardAt_logSpace (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) {i : α → ℕ} (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => headerGuardAt atm row (i x)) enc (encSilentOption encBool) :=
  select_logSpace (fun j _ => requiredHeader atm row (headerNumbering.symm j)) (fun _ => none)
    hi (fun _ => .const _) (.const none)

private noncomputable def headerSourceAt (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) (i : ℕ) : Option Bool :=
  if h : i < HeaderSize State then writtenHeader atm row (headerNumbering.symm ⟨i, h⟩) else none

private theorem headerSourceAt_logSpace (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) {i : α → ℕ} (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => headerSourceAt atm row (i x)) enc (encSilentOption encBool) :=
  select_logSpace (fun j _ => writtenHeader atm row (headerNumbering.symm j)) (fun _ => none)
    hi (fun _ => .const _) (.const none)

private theorem headerWriteAt_logSpace (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) {i src dst : α → ℕ} {direction : α → Bool}
    (hi : ComputableInLogSpace i enc encUnary) (hs : ComputableInLogSpace src enc encUnary)
    (hd : ComputableInLogSpace dst enc encUnary) (hb : ComputableInLogSpace direction enc encBool) :
    ComputableInLogSpace (fun x => writeClause (dst x)
      ((headerSourceAt atm row (i x)).elim (.inr (src x)) Sum.inl) (direction x))
      enc (encClause encUnary) := by
  have ho := headerSourceAt_logSpace atm row hi
  refine (write_logSpace hd hs (absent_logSpace ho) ((optionGetD false).comp' ho) hb).congr_fun
    fun x => ?_
  cases headerSourceAt atm row (i x) <;> rfl

private def inputGuardAt (row : G3NativeRows.Row k State) (word : List Bool) (i : ℕ) :
    Option Bool :=
  row.instruction.bind fun entry => if inputAt word i = entry.input then none else some false

omit [Fintype State] [DecidableEq State] in
private theorem inputGuardAt_logSpace (row : G3NativeRows.Row k State) :
    ComputableInLogSpace (fun p : List Bool × ℕ => inputGuardAt row p.1 p.2)
      (encProd encBits encUnary) (encSilentOption encBool) := by
  cases h : row.instruction with
  | none =>
    refine (const none).congr_fun fun _ => ?_
    simp only [inputGuardAt, h, Option.bind_none]
  | some entry =>
    refine ((differentInput_logSpace entry.input).ite_decide (.const (some false))
      (.const none)).congr_fun fun p => ?_
    by_cases he : inputAt p.1 p.2 = entry.input <;> simp [inputGuardAt, h, he]

private theorem markerNameAt_logSpace (move : Option SignType) (i : Fin 3)
    {word : α → List Bool} {dst : α → ℕ} {name : α → ℕ → ℕ}
    (hw : ComputableInLogSpace word enc encBits) (hd : ComputableInLogSpace dst enc encUnary)
    (hn : ComputableInLogSpace (fun p : α × ℕ => name p.1 p.2) (encProd enc encUnary) encUnary) :
    ComputableInLogSpace (fun x => (markerIndex move (word x).length (dst x) i).map (name x))
      enc (encSilentOption encUnary) := by
  have ho := (markerIndex_logSpace move i).comp' (hw.pair hd)
  have hs := hn.comp' ((ComputableInLogSpace.id (encIn := enc)).pair ((optionGetD 0).comp' ho))
  refine ((absent_logSpace ho).ite (.const none) (optionSome.comp' hs)).congr_fun fun x => ?_
  cases markerIndex move (word x).length (dst x) i <;> rfl

omit [Fintype State] [DecidableEq State] in
private theorem headGuard_logSpace (row : G3NativeRows.Row k State) (t : Fin k)
    {tag : α → Bool} (hb : ComputableInLogSpace tag enc encBool) :
    ComputableInLogSpace
      (fun x => row.instruction.map fun entry => workBit (entry.workTapes t) (tag x))
      enc (encSilentOption encBool) :=
  (of_finite (encIn := encBool) (fun b => row.instruction.map fun entry =>
    workBit (entry.workTapes t) b)).comp' hb

end Turing.MultiTapeATM.G3RowCallbacks

/-!
## Emit the six regions of one native transition-table row

A slot address identifies the field and the relevant literal order.
The physical names are in the old or the new player's bank, independently
of which native instruction the row represents.
-/

namespace Turing.MultiTapeATM.G3RowEmitter

open MultiTapeTM ComputableInLogSpace
open Cslib.Complexity Cslib.Logic.PL
open G3IndexedRow (pin writeClause markerClause)
open G3NativeCompiler (HeaderSize)
open G3NativeGame (Budget)
open G3NativeIndex (bankName bankName_logSpace budget_logSpace cellCount_logSpace
  inWorkWindow radius radius_logSpace shiftedIndex shiftedIndex_logSpace writesHere)
open G3ClauseEmitter (marker_logSpace pin_logSpace select_logSpace write_logSpace)
open G3RowCallbacks (headerGuardAt headerGuardAt_logSpace headerSourceAt headerWriteAt_logSpace
  headGuard_logSpace inputGuardAt inputGuardAt_logSpace markerNameAt_logSpace)
open G3RowFieldsEmitter (markerIndex markerName workName workName_logSpace workSourceIndex
  workWrite_logSpace)
open G3RowSlot (Address encAddress bitIndex decode decode_logSpace)
open G3TapeWindow (workBit)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (atm : MultiTapeATM k Bool State) (c d : ℕ) (second : Bool)

private abbrev encOffset := encProd encBits encUnary

private noncomputable def nameIn (word : List Bool) (i : ℕ) : ℕ :=
  bankName (Budget atm word (radius c d word)) second i

omit [DecidableEq State] in
private theorem nameIn_logSpace {α : Type} {enc : α ↪ List Bool} {word : α → List Bool} {i : α → ℕ}
    (hw : ComputableInLogSpace word enc encBits) (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => nameIn atm c d second (word x) (i x)) enc encUnary :=
  bankName_logSpace ((budget_logSpace atm c d).comp' hw) (.const second) hi

private def direction (offset : ℕ) : Bool := decide (offset % 2 = 1)

private theorem direction_logSpace {α : Type} {enc : α ↪ List Bool} {i : α → ℕ}
    (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => direction (i x)) enc encBool :=
  (hi.unaryMod (.const 2)).unaryEq (.const 1)

private def cells (c d : ℕ) (word : List Bool) : ℕ := 2 * radius c d word + 1

private noncomputable def markerIn (word : List Bool) (j : ℕ) : ℕ :=
  nameIn atm c d second word (markerName (HeaderSize State) j)

omit [DecidableEq State] in
private theorem markerIn_logSpace {α : Type} {enc : α ↪ List Bool} {word : α → List Bool}
    {i : α → ℕ}
    (hw : ComputableInLogSpace word enc encBits) (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => markerIn atm c d second (word x) (i x)) enc encUnary :=
  nameIn_logSpace atm c d second hw ((const (HeaderSize State)).unaryAdd hi)

private noncomputable def workIn (word : List Bool) (t j : ℕ) (tag : Bool) : ℕ :=
  nameIn atm c d second word
    (workName (HeaderSize State) (word.length + 2) (cells c d word) t j (bitIndex tag))

omit [DecidableEq State] in
private theorem workIn_logSpace (t : Fin k) (tag : Bool)
    {α : Type} {enc : α ↪ List Bool} {word : α → List Bool} {i : α → ℕ}
    (hw : ComputableInLogSpace word enc encBits) (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => workIn atm c d second (word x) t.val (i x) tag) enc encUnary :=
  nameIn_logSpace atm c d second hw
    (workName_logSpace (HeaderSize State) ((bitsLength.comp' hw).unaryAdd (.const 2))
      ((cellCount_logSpace c d).comp' hw) (.const t.val) hi (.const (bitIndex tag)))

private noncomputable def readWork (row : G3NativeRows.Row k State)
    (word : List Bool) (t : Fin k) (tag : Bool) : Clause ℕ :=
  pin (workIn atm c d (!second) word t.val (radius c d word) tag)
    (row.instruction.map fun entry => workBit (entry.workTapes t) tag)

omit [DecidableEq State] in
private theorem readWork_logSpace (row : G3NativeRows.Row k State) (t : Fin k) (tag : Bool) :
    ComputableInLogSpace (fun p : List Bool × ℕ => readWork atm c d second row p.1 t tag)
      encOffset (encClause encUnary) :=
  let hw := fst encBits encUnary
  pin_logSpace (workIn_logSpace atm c d (!second) t tag hw ((radius_logSpace c d).comp' hw))
    (headGuard_logSpace row t (.const tag))

private noncomputable def writeWork (row : G3NativeRows.Row k State)
    (word : List Bool) (offset : ℕ) (t : Fin k) (tag : Bool) : Clause ℕ :=
  let j := offset / 4 % cells c d word
  let old := fun i => workIn atm c d (!second) word t.val i tag
  let src := row.instruction.elim (.inr j) fun entry =>
    workSourceIndex (entry.action.workTapes t).1 (entry.action.workTapes t).2
      (radius c d word) j tag
  writeClause (workIn atm c d second word t.val j tag) (src.map id old) (direction offset)

private theorem map_workSourceIndex (name : ℕ → ℕ) (write : Option (Option Bool)) (move : SignType)
    (r j : ℕ) (tag : Bool) :
    (workSourceIndex write move r j tag).map id name =
      if writesHere move r j ∧ write.isSome then .inl (workBit (write.getD none) tag)
      else if inWorkWindow move r j then .inr (name (shiftedIndex move j)) else .inl false := by
  unfold workSourceIndex
  by_cases hw : writesHere move r j ∧ write.isSome
  · simp only [ite_eq_left hw, Sum.map_inl, id_eq]
  · simp only [ite_eq_right hw]
    by_cases hr : inWorkWindow move r j
    · simp only [ite_eq_left hr, Sum.map_inr]
    · simp only [ite_eq_right hr, Sum.map_inl, id_eq]

omit [DecidableEq State] in
private theorem writeWork_logSpace (row : G3NativeRows.Row k State) (t : Fin k) (tag : Bool) :
    ComputableInLogSpace (fun p : List Bool × ℕ => writeWork atm c d second row p.1 p.2 t tag)
      encOffset (encClause encUnary) := by
  have hw := fst encBits encUnary
  have hs := snd encBits encUnary
  have hc := (cellCount_logSpace c d).comp' hw
  have hr := (radius_logSpace c d).comp' hw
  have hj := (hs.unaryDiv (.const 4)).unaryMod hc
  have hb := direction_logSpace hs
  have hd := workIn_logSpace atm c d second t tag hw hj
  cases h : row.instruction with
  | none =>
    have ho := workIn_logSpace atm c d (!second) t tag hw hj
    refine (write_logSpace hd ho (.const true) (.const false) hb).congr_fun fun _ => ?_
    simp only [writeWork, h, Option.elim_none, Sum.map_inr, ite_true, cells]
  | some entry =>
    let update := entry.action.workTapes t
    have ho := workIn_logSpace atm c d (!second) t tag hw (shiftedIndex_logSpace update.2 hj)
    refine (workWrite_logSpace update.1 update.2 tag hr hj hd ho hb).congr_fun fun _ => ?_
    simp only [writeWork, h, Option.elim_some, map_workSourceIndex, update, cells]

private noncomputable def rowRegion (row : G3NativeRows.Row k State) (region : Fin 6)
    (p : List Bool × ℕ) : Clause ℕ :=
  let word := p.1
  let off := p.2
  match region.val with
  | 0 => pin (nameIn atm c d (!second) word off) (headerGuardAt atm row off)
  | 1 =>
    let j := off / 2
    writeClause (nameIn atm c d second word j)
      ((headerSourceAt atm row j).elim (.inr (nameIn atm c d (!second) word j)) Sum.inl)
      (direction off)
  | 2 => pin (markerIn atm c d (!second) word off) (inputGuardAt row word off)
  | 3 =>
    let j := off / 4
    let incoming := fun i =>
      (markerIndex (row.instruction.map fun entry => entry.action.inputTape) word.length j i).map
        (markerIn atm c d (!second) word)
    markerClause (markerIn atm c d second word j) incoming ⟨off % 4, Nat.mod_lt _ (by decide)⟩
  | 4 =>
    if h : off / 2 < k then readWork atm c d second row word ⟨off / 2, h⟩ (direction off) else []
  | _ =>
    if h : off / 4 / cells c d word < k then
      writeWork atm c d second row word off ⟨off / 4 / cells c d word, h⟩ (direction (off / 2))
    else []

private theorem applyBool {V : Type} (f : Bool → V) (b : Bool) :
    f b = if b then f true else f false := by
  cases b <;> rfl

private theorem rowRegion_logSpace (row : G3NativeRows.Row k State) (i : Fin 6) :
    ComputableInLogSpace (rowRegion atm c d second row i) encOffset (encClause encUnary) := by
  have hw := fst encBits encUnary
  have hs := snd encBits encUnary
  have h2 := hs.unaryDiv (.const 2)
  have h4 := hs.unaryDiv (.const 4)
  have hb := direction_logSpace hs
  fin_cases i
  · exact pin_logSpace (nameIn_logSpace atm c d (!second) hw hs) (headerGuardAt_logSpace atm row hs)
  · exact headerWriteAt_logSpace atm row h2 (nameIn_logSpace atm c d (!second) hw h2)
      (nameIn_logSpace atm c d second hw h2) hb
  · exact pin_logSpace (markerIn_logSpace atm c d (!second) hw hs) (inputGuardAt_logSpace row)
  · have hd := markerIn_logSpace atm c d second hw h4
    have ho := markerIn_logSpace atm c d (!second) (hw.comp' (fst encOffset encUnary))
      (snd encOffset encUnary)
    have hincoming j := markerNameAt_logSpace
      (name := fun (p : List Bool × ℕ) j => markerIn atm c d (!second) p.1 j)
      (row.instruction.map fun entry => entry.action.inputTape) j hw h4 ho
    refine (select_logSpace _ (fun _ => []) (hs.unaryMod (.const 4))
      (fun j => marker_logSpace 0 hd hincoming j) (.const [])).congr_fun fun x => ?_
    exact (dite_eq_left (Nat.mod_lt x.2 (by decide : 0 < 4))).symm
  · exact select_logSpace _ (fun _ => []) h2 (fun t =>
      (hb.ite (readWork_logSpace atm c d second row t true)
        (readWork_logSpace atm c d second row t false)).congr_fun
        fun x => applyBool (readWork atm c d second row x.1 t) (direction x.2)) (.const [])
  · have ht := h4.unaryDiv ((cellCount_logSpace c d).comp' hw)
    exact select_logSpace _ (fun _ => []) ht (fun t =>
      ((direction_logSpace h2).ite (writeWork_logSpace atm c d second row t true)
        (writeWork_logSpace atm c d second row t false)).congr_fun
        fun x => applyBool (writeWork atm c d second row x.1 x.2 t)
          (direction (x.2 / 2))) (.const [])

private noncomputable def rowAt (row : G3NativeRows.Row k State) (word : List Bool) (slot : ℕ) :
    Clause ℕ :=
  let address := decode (HeaderSize State) (word.length + 2) k slot
  if h : address.region < 6 then
    rowRegion atm c d second row ⟨address.region, h⟩ (word, address.offset)
  else []

private theorem rowAt_logSpace (row : G3NativeRows.Row k State) :
    ComputableInLogSpace (fun p : List Bool × ℕ => rowAt atm c d second row p.1 p.2)
      encOffset (encClause encUnary) := by
  have hw := fst encBits encUnary
  have hj := snd encBits encUnary
  have hp := (bitsLength.comp' hw).unaryAdd (.const 2)
  let addr := fun p : List Bool × ℕ => decode (HeaderSize State) (p.1.length + 2) k p.2
  have ha := decode_logSpace (.const (HeaderSize State)) hp (.const k) hj
  have hpair : ComputableInLogSpace (fun p => ((addr p).region, (addr p).offset)) encOffset
      (encProd encUnary encUnary) := ha.congr fun _ => rfl
  exact select_logSpace _ (fun _ => []) hpair.fst'
    (fun i => (rowRegion_logSpace atm c d second row i).comp' (hw.pair hpair.snd')) (.const [])

end Turing.MultiTapeATM.G3RowEmitter

/-!
## Exactness of the addressed row writer

Each numeric slot has the same clause, in the same occurrence order, as
the corresponding slot in the finite transition table used by the game proof.
-/

namespace Turing.MultiTapeATM.G3RowEmitterCorrect

open MultiTapeTM
open Cslib.Complexity Cslib.Logic.PL
open G3IndexedRow (Fields Slot clauseAt markerClause pin slotNumbering tautology writeClause)
open G3NativeCompiler (HeaderSize compileRow coreFields headSlot)
open G3NativeIndex (radius)
open G3RowCallbacks (headerGuardAt headerSourceAt inputGuardAt)
open G3RowEmitter (cells direction markerIn nameIn readWork rowAt rowRegion workIn writeWork)
open G3RowFieldsEmitter (headerIndex_eq markerIndex_eq markerName markerName_eq workName
  workName_eq workSourceIndex_eq)
open G3RowSlot (addressOf bitIndex bitIndex_eq_one bitIndex_lt decode_slotNumbering unpackWork)
open G3TapeWindow (CoreBit)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (atm : MultiTapeATM k Bool State) (c d : ℕ) (second : Bool)

private noncomputable def physicalFields (word : List Bool) :
    Fields ℕ (HeaderSize State) (word.length + 2) k (cells c d word) where
  headerBit i := nameIn atm c d second word i.val
  markerBit i := markerIn atm c d second word i.val
  workBit t j b := workIn atm c d second word t.val j.val b

omit [DecidableEq State] in
private theorem physicalFields_eq (word : List Bool) :
    physicalFields atm c d second word =
      coreFields (k := k) (r := radius c d word) (n := word.length)
        (fun v : CoreBit k (radius c d word) word.length State =>
          nameIn atm c d second word
            (CoreBit.numbering k (radius c d word) word.length State v).val) := by
  unfold physicalFields coreFields
  congr 1
  · funext i
    exact congrArg (nameIn atm c d second word)
      (headerIndex_eq (k := k) (r := radius c d word) (n := word.length) (State := State) i).symm
  · funext j
    rw [markerIn, markerName_eq]
  · funext t j b
    change Fin (2 * radius c d word + 1) at j
    exact congrArg (nameIn atm c d second word)
      (workName_eq (r := radius c d word) (n := word.length) (State := State) t j b)

private theorem unpackDirection (i : ℕ) (b : Bool) :
    (bitIndex b + 2 * i) / 2 = i ∧ direction (bitIndex b + 2 * i) = b := by
  refine ⟨Nat.add_mul_div_left_of_lt _ (bitIndex_lt b), ?_⟩
  rw [direction, Nat.add_mul_mod_of_lt _ (bitIndex_lt b), bitIndex_eq_one]

private theorem rowAt_eq (row : G3NativeRows.Row k State) (word : List Bool)
    (s : Slot (HeaderSize State) (word.length + 2) k (cells c d word)) :
    rowAt atm c d second row word (slotNumbering s).val =
      clauseAt (physicalFields atm c d (!second) word) (physicalFields atm c d second word)
        (headSlot (radius c d word)) (compileRow atm word (radius c d word) row) s := by
  rw [rowAt, decode_slotNumbering]
  rcases s with j | ⟨j, b⟩ | j | ⟨j, b⟩ | ⟨t, b⟩ | ⟨t, j, b, e⟩
  · simp [addressOf, rowRegion, physicalFields, clauseAt, compileRow, headerGuardAt, j.isLt]
  · have ⟨hj, hb⟩ := unpackDirection j.val b
    simp only [addressOf, show 1 < 6 by decide, dite_eq_left, rowRegion, hj, hb, clauseAt,
      physicalFields, compileRow, headerSourceAt, j.isLt]
    cases G3NativeCompiler.writtenHeader atm row
      (G3NativeCompiler.headerNumbering.symm j) <;> rfl
  · rfl
  · have hj := Nat.add_mul_div_left_of_lt j.val b.isLt
    have hb := Nat.add_mul_mod_of_lt j.val b.isLt
    simp only [addressOf, show 3 < 6 by decide, dite_eq_left, rowRegion, hj, hb, clauseAt,
      physicalFields, compileRow]
    congr 1
    funext i
    rw [← markerIndex_eq row j i, Option.map_map]
    rfl
  · have ⟨ht, hb⟩ := unpackDirection t.val b
    simp only [addressOf, show 4 < 6 by decide, dite_eq_left, rowRegion, ht, hb, t.isLt,
      clauseAt, physicalFields, compileRow, readWork]
  · have h := unpackWork t j b e
    let off := bitIndex e + 2 * bitIndex b + 4 * j.val + (cells c d word * 4) * t.val
    have hoff : bitIndex e + 2 * bitIndex b + 4 * j.val + (cells c d word * 4) * t.val = off := rfl
    have ht : off / 4 / cells c d word = t.val := h.1
    have hj : off / 4 % cells c d word = j.val := h.2.1
    have hb : direction (off / 2) = b := by rw [direction, h.2.2.1, bitIndex_eq_one]
    have he : direction off = e := by rw [direction, h.2.2.2, bitIndex_eq_one]
    simp only [addressOf, show 5 < 6 by decide, dite_eq_left, rowRegion, hoff,
      ht, hj, hb, he, t.isLt, writeWork, clauseAt, physicalFields, compileRow]
    rw [← workSourceIndex_eq row t j b]
    cases G3NativeCompiler.cellSource row t j b <;> rfl

omit [Fintype State] [DecidableEq State] in
private theorem clauseAt_relabel {V W : Type} {h p k' m : ℕ}
    (old new : Fields V h p k' m) (name : V → W)
    (mapped : Fields V h p k' m → Fields W h p k' m)
    (hm : ∀ a, mapped a =
      ⟨name ∘ a.headerBit, name ∘ a.markerBit, fun t j b => name (a.workBit t j b)⟩)
    (head : Fin m) (row : G3IndexedRow.Row h p k' m) (s : Slot h p k' m) :
    (clauseAt old new head row s).relabel name = clauseAt (mapped old) (mapped new) head row s := by
  rw [hm old, hm new]
  rcases s with j | ⟨j, b⟩ | j | ⟨j, d⟩ | ⟨t, b⟩ | ⟨t, j, b, e⟩ <;> simp only [clauseAt]
  · cases row.headerGuard j <;> rfl
  · cases row.headerSource j <;> cases b <;> rfl
  · cases row.inputGuard j <;> rfl
  · refine Fin.cases ?_ (fun i => ?_) d
    · simp only [markerClause, Fin.cases_zero, Clause.relabel, List.map_cons, List.map_ofFn]
      congr 1
      apply congrArg List.ofFn
      funext i
      simp only [Function.comp_apply]
      cases row.markerSource j i <;> rfl
    · simp only [markerClause, Fin.cases_succ]
      cases row.markerSource j i <;> rfl
  · cases row.headGuard t b <;> rfl
  · cases row.cellSource t j b <;> cases e <;> rfl

end Turing.MultiTapeATM.G3RowEmitterCorrect

/-!
## Numeric addresses for the selector clause and guarded row checks

Clause zero activates at least one selector. Each subsequent address
selects one row and one of its fixed-stride slots. The selector added
to that clause refers to the same row for every slot.
-/

namespace Turing.MultiTapeATM.G3RawEmitter

open MultiTapeTM ComputableInLogSpace
open Cslib.Complexity Cslib.Logic.PL
open G3ClauseEmitter (select_logSpace)
open G3IndexedRow (Fields Slot slotNumbering)
open G3NativeCompiler (HeaderSize compileRow coreFields headSlot)
open G3NativeGame (Budget ChecksPerRow CoreLength RowCount table)
open G3NativeIndex (address_guardedGrid coreLength_logSpace radius rawCount_logSpace
  rawFormula_getElem?_grid rawFormula_getElem?_zero tableRow tableRow_logSpace tableSlot
  tableSlot_logSpace)
open G3OrderedEmitter (map_range_getD_eq rawAt)
open G3RowEmitter (encOffset nameIn nameIn_logSpace rowAt rowAt_logSpace)
open G3RowEmitterCorrect (clauseAt_relabel physicalFields_eq rowAt_eq)
open G3SuccessorCompiler (RawCount rawFormula)
open G3TapeWindow (CoreBit)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (atm : MultiTapeATM k Bool State) (c d : ℕ) (second : Bool)

private noncomputable def selectorName (word : List Bool) (i : ℕ) : ℕ :=
  nameIn atm c d second word (CoreLength k (radius c d word) word.length State + i)

omit [DecidableEq State] in
private theorem selectorName_logSpace {α : Type} {enc : α ↪ List Bool} {word : α → List Bool}
    {i : α → ℕ}
    (hw : ComputableInLogSpace word enc encBits) (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => selectorName atm c d second (word x) (i x)) enc encUnary :=
  nameIn_logSpace atm c d second hw
    (((coreLength_logSpace (k := k) (State := State) c d).comp' hw).unaryAdd hi)

private noncomputable def rawName (word : List Bool) :
    (Fin (CoreLength k (radius c d word) word.length State) ⊕
      Fin (CoreLength k (radius c d word) word.length State)) ⊕ Fin (RowCount atm) → ℕ
  | .inl (.inl i) => nameIn atm c d (!second) word i.val
  | .inl (.inr i) => nameIn atm c d second word i.val
  | .inr i => selectorName atm c d second word i.val

private noncomputable def numericRawAt (word : List Bool) (q : ℕ) : Clause ℕ :=
  if q = 0 then (List.range (RowCount atm)).map fun i => (selectorName atm c d second word i, true)
  else
    let stride := ChecksPerRow k (radius c d word) word.length State
    let i := tableRow stride q
    if h : i < RowCount atm then
      (selectorName atm c d second word i, false) ::
        rowAt atm c d second ((G3NativeRows.rows atm)[i]) word (tableSlot stride q)
    else []

private theorem numericRawAt_logSpace :
    ComputableInLogSpace (fun p : List Bool × ℕ => numericRawAt atm c d second p.1 p.2)
      encOffset (encClause encUnary) := by
  have hw := fst encBits encUnary
  have hq := snd encBits encUnary
  have hi := tableRow_logSpace (k := k) (State := State) c d
  have hs := tableSlot_logSpace (k := k) (State := State) c d
  let e := encProd encOffset encUnary
  have hsel := selectorName_logSpace atm c d second
    (hw.comp' (fst encOffset encUnary)) (snd encOffset encUnary)
  have h0 := map_range_const (RowCount atm)
    (hsel.pair (const (encIn := e) (encMid := encBool) true))
  have hbranch : ∀ i : Fin (RowCount atm), ComputableInLogSpace
      (fun p : List Bool × ℕ =>
        (selectorName atm c d second p.1
          (tableRow (ChecksPerRow k (radius c d p.1) p.1.length State) p.2), false) ::
          rowAt atm c d second ((G3NativeRows.rows atm)[i.val]) p.1
            (tableSlot (ChecksPerRow k (radius c d p.1) p.1.length State) p.2))
      encOffset (encClause encUnary) := fun i =>
    ((selectorName_logSpace atm c d second hw hi).pair (.const false)).listCons
      ((rowAt_logSpace atm c d second ((G3NativeRows.rows atm)[i.val])).comp' (hw.pair hs))
  have hgrid := select_logSpace _ (fun _ => []) hi hbranch (.const [])
  exact (hq.unaryEq (.const 0)).ite_decide h0 hgrid

private theorem table_relabel_eq (word : List Bool) (i : Fin (RowCount atm))
    (s : Fin (ChecksPerRow k (radius c d word) word.length State)) :
    ((table atm word (radius c d word) i s).relabel (rawName atm c d second word ∘ Sum.inl)) =
      rowAt atm c d second ((G3NativeRows.rows atm)[i.val]) word s.val := by
  let r := radius c d word
  let n := word.length
  let V := Fin (CoreLength k r n State) ⊕ Fin (CoreLength k r n State)
  let number := CoreBit.numbering k r n State
  let label := rawName atm c d second word ∘ Sum.inl
  let lhs := coreFields (V := V) (Sum.inl ∘ number)
  let rhs := coreFields (V := V) (Sum.inr ∘ number)
  let mapFields (a : Fields V (HeaderSize State) (n + 2) k (2 * r + 1)) :
      Fields ℕ (HeaderSize State) (n + 2) k (2 * r + 1) :=
    ⟨label ∘ a.headerBit, label ∘ a.markerBit, fun t j b => label (a.workBit t j b)⟩
  let row := compileRow atm word r ((G3NativeRows.rows atm)[i.val])
  let addresses : Slot (HeaderSize State) (n + 2) k (2 * r + 1) ≃
      Fin (ChecksPerRow k r n State) := slotNumbering
  let slot := addresses.symm s
  change ((G3IndexedRow.clauseAt lhs rhs (headSlot r) row slot).relabel label) = _
  rw [clauseAt_relabel lhs rhs label mapFields (fun _ => rfl)]
  have ho : mapFields lhs = G3RowEmitterCorrect.physicalFields atm c d (!second) word :=
    (physicalFields_eq atm c d (!second) word).symm
  have hn : mapFields rhs = G3RowEmitterCorrect.physicalFields atm c d second word :=
    (physicalFields_eq atm c d second word).symm
  rw [ho, hn]
  calc
    _ = rowAt atm c d second ((G3NativeRows.rows atm)[i.val]) word (addresses slot).val :=
      (rowAt_eq atm c d second ((G3NativeRows.rows atm)[i.val]) word slot).symm
    _ = _ := congrArg (fun t => rowAt atm c d second ((G3NativeRows.rows atm)[i.val]) word t.val)
      (addresses.apply_symm_apply s)

private theorem numericRawAt_eq (word : List Bool) (q : ℕ)
    (hq : q < RawCount (RowCount atm) (ChecksPerRow k (radius c d word) word.length State)) :
    numericRawAt atm c d second word q =
      (rawAt (rawFormula (table atm word (radius c d word))) q).relabel
        (rawName atm c d second word) := by
  cases q with
  | zero =>
    rw [numericRawAt, ite_eq_left (rfl : (0 : ℕ) = 0), rawAt, List.getD_eq_getElem?_getD,
      rawFormula_getElem?_zero, Option.getD_some, Clause.relabel, List.map_ofFn]
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  | succ q =>
    let stride := ChecksPerRow k (radius c d word) word.length State
    have hq' : q < RowCount atm * stride := by change q + 1 < 1 + RowCount atm * stride at hq; omega
    let grid : Fin (RowCount atm * stride) := ⟨q, hq'⟩
    let ij : Fin (RowCount atm) × Fin stride := finProdFinEquiv.symm grid
    have ha := address_guardedGrid grid
    have hr : tableRow stride (q + 1) < RowCount atm := ha.1 ▸ ij.1.isLt
    have hrow : (⟨tableRow stride (q + 1), hr⟩ : Fin (RowCount atm)) = ij.1 := Fin.ext ha.1.symm
    have hslot : ij.2.val = tableSlot stride (q + 1) := ha.2
    have hget : (rawFormula (table atm word (radius c d word)))[q + 1]? =
        some ((Sum.inr ij.1, false) ::
          (table atm word (radius c d word) ij.1 ij.2).relabel Sum.inl) :=
      rawFormula_getElem?_grid (table atm word (radius c d word)) grid
    rw [numericRawAt, ite_eq_right (Nat.succ_ne_zero q), dite_eq_left hr,
      rawAt, List.getD_eq_getElem?_getD, hget, Option.getD_some, Clause.relabel, List.map_cons]
    change _ = (selectorName atm c d second word ij.1.val, false) ::
      (((table atm word (radius c d word) ij.1 ij.2).relabel Sum.inl).relabel
        (rawName atm c d second word))
    rw [Clause.relabel_comp, table_relabel_eq]
    let guarded (i : Fin (RowCount atm)) (s : ℕ) :=
      (selectorName atm c d second word i.val, false) ::
        rowAt atm c d second ((G3NativeRows.rows atm)[i.val]) word s
    change guarded ⟨tableRow stride (q + 1), hr⟩ (tableSlot stride (q + 1)) = guarded ij.1 ij.2.val
    rw [hrow, hslot]

end Turing.MultiTapeATM.G3RawEmitter
