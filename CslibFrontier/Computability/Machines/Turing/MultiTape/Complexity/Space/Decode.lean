/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Configuration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer

/-!
# Decoding finite configurations

`Turing.MultiTapeTM.decodeFiniteCfg` reads a finite configuration from any word, inverting
`Turing.MultiTapeTM.encFiniteCfg`. A malformed word still decodes to a configuration. The
fields are read off the frames of the encoding by `undelimit` and `dropDelimited`, counts are
clamped into range, and the cells of a stack tape are read by a finite transducer and folded into
a canonical tape by `StackTape.cons`, last cell first. For quadratic time and space certificates,
see `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Decode`.

## Main definitions

* `Turing.MultiTapeTM.decodeStackTape`, `Turing.MultiTapeTM.decodeBiTape`: decoders of tapes.
* `Turing.MultiTapeTM.decodeTapes`: the decoder of a fixed finite family of tapes.
* `Turing.MultiTapeTM.decodeFiniteCfg`: the decoder of finite configurations.

## Main results

* `Turing.MultiTapeTM.decodeFiniteCfg_encFiniteCfg`: decoding inverts the encoding.

## Implementation notes

Only `undelimit`, `dropDelimited`, list folds and finite transducers from the main development are
used. The cell transducer `Turing.MultiTapeTM.cellsTransducer` splits a framed list of cells, a
special case of splitting a word into its framed words; a general splitter with list decoders,
once available, could replace it, and `Turing.MultiTapeTM.decodeState` is a decoder of a finite
encoding from its length.
-/

@[expose] public section

namespace Turing.MultiTapeTM

open Cslib.Turing

/-! ### Cells -/

/-- The bits of a cell: whether it is occupied, then its symbol, `false` when it is blank. -/
def cellBits (cell : Option Bool) : List Bool := [cell.isSome, cell.getD false]

/-- The bits of a framed cell, from a summary of its framed word: blank while the word is empty,
otherwise occupied, with the second bit of the word as its symbol. -/
def contentBits : Option (Option Bool) → List Bool
  | none => [false, false]
  | some none => [true, false]
  | some (some symbol) => [true, symbol]

@[simp]
theorem length_contentBits (content : Option (Option Bool)) : (contentBits content).length = 2 := by
  rcases content with _ | _ | _ <;> rfl

/-- Record a bit of a framed word in its summary: only the first two bits matter. -/
def pushContent : Option (Option Bool) → Bool → Option (Option Bool)
  | none, _ => some none
  | some none, bit => some (some bit)
  | some (some symbol), _ => some (some symbol)

/-- The transducer emitting the bits of every framed cell. Its state is the summary of the framed
word read so far, and whether a bit of that word is expected next. -/
def cellsTransducer : Transducer Bool (Option (Option Bool) × Bool) where
  q₀ := (none, false)
  step state bit :=
    if state.2 then ((pushContent state.1 bit, false), [])
    else if bit then ((state.1, true), [])
    else ((none, false), contentBits state.1)
  final state := if state = (none, false) then [] else contentBits state.1
  length_step_le state bit := by split_ifs <;> simp
  length_final_le state := by split_ifs <;> simp

/-- The transducer emits the bits of a framed cell and continues after its frame. -/
theorem cellsTransducer_run_delimit (cell : Option Bool) (rest : List Bool) :
    cellsTransducer.run (none, false) (delimit (encSilentOption encBool cell) ++ rest) =
      cellBits cell ++ cellsTransducer.run (none, false) rest := by
  rcases cell with _ | _ | _ <;> rfl

/-- On an encoded list of cells, the transducer emits the bits of every cell. -/
theorem cellsTransducer_run_encList (cells : List (Option Bool)) :
    cellsTransducer.run cellsTransducer.q₀ (encList (encSilentOption encBool) cells) =
      cells.flatMap cellBits := by
  change cellsTransducer.run (none, false) _ = _
  induction cells with
  | nil => rfl
  | cons cell cells ih => rw [encList_cons, cellsTransducer_run_delimit, ih, List.flatMap_cons]

/-! ### Stack tapes -/

/-- Read the reversed bits of cells into a tape, last cell first: a symbol bit is held until the
occupancy bit before it. -/
def stackStep : Option Bool × StackTape Bool → Bool → Option Bool × StackTape Bool
  | (none, tape), symbol => (some symbol, tape)
  | (some symbol, tape), occupied =>
    (none, StackTape.cons (if occupied then some symbol else none) tape)

/-- **Decode a stack tape** from any word, inverting `encStackTape encBool`. -/
def decodeStackTape (word : List Bool) : StackTape Bool :=
  ((cellsTransducer.run cellsTransducer.q₀ word).reverse.foldl stackStep (none, .nil)).2

/-- The fold over the reversed bits of cells prepends the cells, last first. -/
theorem foldl_stackStep (cells : List (Option Bool)) (tape : StackTape Bool) :
    (cells.flatMap cellBits).reverse.foldl stackStep (none, tape) =
      (none, cells.foldr StackTape.cons tape) := by
  induction cells with
  | nil => rfl
  | cons cell cells ih =>
    rw [List.flatMap_cons, List.reverse_append, List.foldl_append, ih]
    rcases cell with _ | _ <;> rfl

/-- Prepending the stored cells of a stack tape to the empty tape rebuilds it. -/
theorem _root_.Cslib.Turing.StackTape.foldr_cons_toList {Symbol : Type*}
    (tape : StackTape Symbol) : tape.toList.foldr StackTape.cons .nil = tape := by
  induction h : tape.toList generalizing tape with
  | nil => exact (StackTape.ext (by rw [h]; rfl)).symm
  | cons cell cells ih =>
    have htail : tape.tail.toList = cells := by rw [StackTape.tail_toList, h]; rfl
    have hhead : tape.head = cell := by
      cases tape with | mk values _ => cases h; rfl
    rw [List.foldr_cons, ih _ htail, ← hhead, StackTape.cons_head_tail]

/-- A word encoding a list of cells decodes to the tape of the cells, without the blank cells
at its end. -/
theorem decodeStackTape_encList (cells : List (Option Bool)) :
    decodeStackTape (encList (encSilentOption encBool) cells) =
      cells.foldr StackTape.cons .nil := by
  rw [decodeStackTape, cellsTransducer_run_encList, foldl_stackStep]

/-- Decoding inverts the encoding of stack tapes. -/
theorem decodeStackTape_encStackTape (tape : StackTape Bool) :
    decodeStackTape (encStackTape encBool tape) = tape := by
  rw [encStackTape_apply, decodeStackTape_encList, StackTape.foldr_cons_toList]

/-- A step of `Turing.MultiTapeTM.stackStep` lengthens the encoded state by at most four bits. -/
theorem length_stackStep_le (state : Option Bool × StackTape Bool) (bit : Bool) :
    (encProd (encSilentOption encBool) (encStackTape encBool) (stackStep state bit)).length ≤
      (encProd (encSilentOption encBool) (encStackTape encBool) state).length + 4 := by
  rcases state with ⟨_ | symbol, tape⟩
  · simp [stackStep, encSilentOption_some, encBool_apply]
  · simp only [stackStep, length_encProd, encStackTape_apply, StackTape.cons_toList]
    split_ifs <;> cases bit <;>
      simp [encSilentOption_some, encBool_apply, encList_cons] <;> omega

/-! ### Two-sided tapes and configurations -/

/-- Decode a cell encoded by `encSilentOption encBool`. -/
def decodeCell (word : List Bool) : Option Bool :=
  if word.isEmpty then none else some (word.tail.headD false)

/-- Decoding inverts the encoding of cells. -/
@[simp]
theorem decodeCell_encOption (cell : Option Bool) :
    decodeCell (encSilentOption encBool cell) = cell := by
  rcases cell with _ | _ | _ <;> rfl

/-- **Decode a two-sided tape** from any word, inverting `encBiTape encBool`. -/
def decodeBiTape (word : List Bool) : BiTape Bool :=
  ⟨decodeCell (undelimit word), decodeStackTape (undelimit (dropDelimited word)),
    decodeStackTape (dropDelimited (dropDelimited word))⟩

/-- Decoding inverts the encoding of two-sided tapes. -/
theorem decodeBiTape_encBiTape (tape : BiTape Bool) :
    decodeBiTape (encBiTape encBool tape) = tape := by
  simp only [decodeBiTape, encBiTape_apply, encProd_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, decodeCell_encOption, decodeStackTape_encStackTape]

/-- Dropping `n` frames from an encoded list drops its first `n` elements. -/
theorem dropDelimited_iterate_encList {α : Type*} (enc : α ↪ List Bool) (values : List α) (n : ℕ) :
    dropDelimited^[n] (encList enc values) = encList enc (values.drop n) := by
  induction n generalizing values with
  | zero => rfl
  | succ n ih =>
    rcases values with _ | ⟨value, values⟩
    · have hnil : dropDelimited [] = [] := rfl
      simpa [hnil] using ih []
    · rw [Function.iterate_succ_apply, encList_cons, dropDelimited_delimit_append, ih,
        List.drop_succ_cons]

/-- Decode a family of `k` tapes from any word, inverting `encPi (encBiTape encBool)`. -/
noncomputable def decodeTapes (k : ℕ) (word : List Bool) : Fin k → BiTape Bool :=
  fun tape => decodeBiTape (undelimit (dropDelimited^[(Fintype.equivFin (Fin k) tape).val] word))

/-- Decoding inverts the encoding of families of tapes. -/
theorem decodeTapes_encPi {k : ℕ} (tapes : Fin k → BiTape Bool) :
    decodeTapes k (encPi (encBiTape encBool) tapes) = tapes := by
  funext tape
  have hlt : (Fintype.equivFin (Fin k) tape).val <
      (List.ofFn fun i => tapes ((Fintype.equivFin (Fin k)).symm i)).length := by
    simpa using (Fintype.equivFin (Fin k) tape).isLt
  rw [decodeTapes, encPi_apply, dropDelimited_iterate_encList, List.drop_eq_getElem_cons hlt,
    encList_cons, undelimit_delimit_append, decodeBiTape_encBiTape]
  simp

section Configuration

variable {k : ℕ} {State : Type} [Finite State]

/-- Decode a control state from the length of its encoding by `encFinite`, clamped into range. -/
noncomputable def decodeState (n : ℕ) : Option State :=
  letI := Fintype.ofFinite (Option State)
  (Fintype.equivFin (Option State)).symm ⟨min n (Fintype.card (Option State) - 1), by
    have := Fintype.card_pos (α := Option State)
    omega⟩

/-- A decoded control state is encoded by the clamped count. -/
theorem encFinite_decodeState (n : ℕ) : encFinite (Option State) (decodeState n) =
    encUnary (min n (Nat.card (Option State) - 1)) := by
  let := Fintype.ofFinite (Option State)
  simp [decodeState, encFinite, Nat.card_eq_fintype_card]

/-- Decoding inverts the encoding of control states. -/
@[simp]
theorem decodeState_length_encFinite (state : Option State) :
    decodeState (encFinite (Option State) state).length = state := by
  let := Fintype.ofFinite (Option State)
  have hlt := (Fintype.equivFin (Option State) state).isLt
  rw [decodeState, Equiv.symm_apply_eq]
  ext
  simp only [encFinite, Function.Embedding.coeFn_mk, encUnary_apply, List.length_replicate]
  omega

/-- **Decode a finite configuration** from any word, inverting `encFiniteCfg`. -/
noncomputable def decodeFiniteCfg (word : List Bool) : FiniteCfg k Bool State where
  input := undelimit word
  state := decodeState (undelimit (dropDelimited word)).length
  inputPos := ⟨min (undelimit (dropDelimited (dropDelimited word))).length
    ((undelimit word).length + 1), by
    omega⟩
  workTapes := decodeTapes k (undelimit (dropDelimited (dropDelimited (dropDelimited word))))
  output := dropDelimited (dropDelimited (dropDelimited (dropDelimited word)))

/-- **Decoding inverts the encoding of finite configurations.** -/
theorem decodeFiniteCfg_encFiniteCfg (finite : FiniteCfg k Bool State) :
    decodeFiniteCfg (encFiniteCfg finite) = finite := by
  rcases finite with ⟨input, state, inputPos, workTapes, output⟩
  have hpos := inputPos.isLt
  simp only [decodeFiniteCfg, encFiniteCfg_apply, encProd_apply, encBits_apply,
    undelimit_delimit_append, dropDelimited_delimit_append, decodeState_length_encFinite,
    decodeTapes_encPi, encUnary_apply, List.length_replicate]
  have hinput : undelimit (delimit input ++ (delimit (encFinite (Option State) state) ++
      (delimit (List.replicate inputPos true) ++ (delimit (encPi (encBiTape encBool) workTapes) ++
        output)))) = input := undelimit_delimit_append _ _
  refine FiniteCfg.ext hinput rfl ((Fin.heq_ext_iff
    (congrArg (fun word => word.length + 2) hinput)).mpr ?_) rfl rfl
  exact Nat.min_eq_left (by omega)

end Configuration

end Turing.MultiTapeTM
