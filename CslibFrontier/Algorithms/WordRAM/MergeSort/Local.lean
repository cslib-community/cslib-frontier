/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.PointerMachine.Local
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Algorithms.WordRAM.MergeSort
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort

/-!
# Buffered merge sort with local addresses

The input is a packed key array. Each cell in the two merge buffers holds a numeric
index and a reference to its key. The merge compares keys through those references and
copies both fields of the selected entry. Cursors move one cell at a time.

After each pass the program swaps the source and destination registers. The caller
reads the numeric permutation from the buffer named by `resultReg` after the last pass.

## Main definitions

* `code`: the structured local-address sorter.
* `inputState`, `resultReg`, `permutation`: the prepared input and the numeric output.
* `wordRAMProgram`, `wordRAMInput`: the ordinary word-RAM program and its prepared input.

## Main results

* `code_exec`: the structured sorter's instruction bound.
* `pointer_sorts` and `pointer_sorts_small`: stable permutation output and instruction
  counts on the packed pointer machine.
* `packed_backends_agree`: the two backends return the same numeric permutation.
* `wordRAM_sorts` and `wordRAM_sorts_small`: stable permutation output and instruction counts
  for the interleaved standard word-RAM program.
* `wordRAM_address_arithmetic`, `wordRAM_offsets`: fixed-offset arithmetic in that program.
-/

public section

namespace Cslib.Algorithms.WordRAM.MergeSort.LocalRef

open Cslib.WordRAM.Local

/-- Scalar operations used for the run lengths and counters. -/
inductive Scalar where
  | add
  | sub

/-- Natural-number keys and counters with addition, subtraction, and less-than. -/
@[expose, reducible] def model : Cslib.PointerMachine.Model where
  Value := ℕ
  undefined := 0
  Op := Scalar
  Test := Unit
  evalOp
    | .add, a, b => a + b
    | .sub, a, b => a - b
  evalTest _ a b := decide (a < b)

private abbrev key : Fin 8 := 0

/-- Holds the current source buffer, including the final numeric permutation on exit. -/
abbrev resultReg : Fin 8 := 1

private abbrev src := resultReg
private abbrev dst : Fin 8 := 2
private abbrev left : Fin 8 := 3
private abbrev right : Fin 8 := 4
private abbrev out : Fin 8 := 5
private abbrev lkey : Fin 8 := 6
private abbrev rkey : Fin 8 := 7

private abbrev zero : Fin 11 := 0
private abbrev one : Fin 11 := 1
private abbrev len : Fin 11 := 2
private abbrev width : Fin 11 := 3
private abbrev remain : Fin 11 := 4
private abbrev lcount : Fin 11 := 5
private abbrev rcount : Fin 11 := 6
private abbrev walk : Fin 11 := 7
private abbrev lvalue : Fin 11 := 8
private abbrev rvalue : Fin 11 := 9
private abbrev two : Fin 11 := 10

private abbrev SortCode := Program.Code (Op model 8 11) (Test model 8 11)
private abbrev instr := @Program.Code.op (Op model 8 11) (Test model 8 11)
local infixr:70 " ▷ " => Program.Code.seq

private def less (a b : Fin 11) : Test model 8 11 := .scalar () a b

private def next (r : Fin 8) : SortCode := instr (.move .next r r)

private def dec (r : Fin 11) : SortCode := instr (.scalar .sub r r one)

private def copyScalar (dst src : Fin 11) : SortCode := instr (.copyData dst src)

private def copyRef (dst src : Fin 8) : SortCode := instr (.copyAddr dst src)

private def writeEntry (head item : Fin 8) : SortCode :=
  instr (.storeData out lvalue) ▷ instr (.storeAddr out item) ▷ next out ▷ next head

private def emit (head item : Fin 8) (count : Fin 11) : SortCode :=
  instr (.loadData lvalue head) ▷ (writeEntry head item ▷ dec count)

private def initStep : SortCode :=
  instr (.scalar .sub lvalue len remain) ▷ (writeEntry key key ▷ dec remain)

private def initEntries : SortCode :=
  copyRef out src ▷ copyScalar remain len ▷ .loopUntil (less remain one) initStep

private def takeRun (count : Fin 11) : SortCode :=
  .branch (less remain width) (copyScalar count remain) (copyScalar count width) ▷
    instr (.scalar .sub remain remain count)

private def compareHeads : SortCode :=
  instr (.loadAddr rkey right) ▷ instr (.loadData lvalue lkey) ▷ instr (.loadData rvalue rkey)

private def mergeStep : SortCode :=
  instr (.loadAddr lkey left) ▷
    .branch (less zero rcount)
      (compareHeads ▷ .branch (less rvalue lvalue) (emit right rkey rcount) (emit left lkey lcount))
      (emit left lkey lcount)

private def drainRight : SortCode :=
  instr (.loadAddr rkey right) ▷ emit right rkey rcount

private def preparePair : SortCode :=
  takeRun lcount ▷ takeRun rcount ▷ copyRef right left ▷ copyScalar walk lcount ▷
    .loopUntil (less walk one) (next right ▷ dec walk)

private def mergePair : SortCode :=
  preparePair ▷ ((.loopUntil (less lcount one) mergeStep ▷
    .loopUntil (less rcount one) drainRight) ▷ copyRef left right)

private def swapBuffers : SortCode :=
  copyRef left src ▷ copyRef src dst ▷ copyRef dst left

private def doubleWidth : SortCode := instr (.scalar .add width width width)

private def mergePass : SortCode :=
  copyScalar remain len ▷ copyRef left src ▷ copyRef out dst ▷
  .loopUntil (less remain one) mergePair ▷ swapBuffers ▷ doubleWidth

private def sortTwo : SortCode :=
  instr (.loadData lvalue key) ▷ next key ▷ instr (.loadData rvalue key) ▷
  copyRef out src ▷
  .branch (less rvalue lvalue)
    (instr (.storeData out one) ▷ next out ▷ instr (.storeData out zero))
    (instr (.storeData out zero) ▷ next out ▷ instr (.storeData out one))

/-- Sort references by key and return the numeric permutation buffer in `resultReg`. -/
def code : Program.Code (Op model 8 11) (Test model 8 11) :=
  .branch (less two len)
    (initEntries ▷ copyScalar width one ▷ .loop (less width len) mergePass)
    (.branch (less one len) sortTwo
      (.branch (less zero len) (instr (.storeData src zero)) .skip))

private def permBase (n : ℕ) : ℕ := n

private def scratchBase (n : ℕ) : ℕ := 2 * n

/-- Packed keys followed by equally sized output and scratch slices. -/
def inputState (keys : List ℕ) : Data model (3 * keys.length) 8 11 :=
  let n := keys.length
  { addr := fun r =>
      if hn : 0 < n then
        if r = key then some ⟨0, by omega⟩
        else if r = src then some ⟨permBase n, by unfold permBase; omega⟩
        else if r = dst then some ⟨scratchBase n, by unfold scratchBase; omega⟩
        else none
      else none
    scalars := fun r => if r = len then n else if r = one then 1 else if r = two then 2 else 0
    values := fun a => keys[a.val]?.getD 0
    refs := fun _ => none }

/-- Read the numeric permutation from the returned buffer. -/
def permutation {n : ℕ} (x : Data model (3 * n) 8 11) : List ℕ :=
  (x.addr resultReg).elim [] fun base =>
    (List.range n).filterMap fun i =>
      if h : base.val + i < 3 * n then some (x.values ⟨base.val + i, h⟩) else none

/-- Read the numeric output buffer of the compiled packed pointer-machine sorter. -/
def pointerPermutation (n : ℕ) (x : PointerMachine.State model (layout 8 11)) :
    List ℕ :=
  (x.ptr resultReg).elim [] fun base =>
    (List.range n).filterMap fun i => (x.heap[base + i]?).map fun cell => cell.data 0

/-- Pointer-machine readback agrees with local-memory readback on the encoded state. -/
theorem pointerPermutation_encode {n : ℕ} (x : Data model (3 * n) 8 11) (pc : ℕ) :
    pointerPermutation n { encode x with pc := pc } = permutation x := by
  have hptr : ({ encode x with pc := pc }).ptr resultReg =
      (x.addr resultReg).map Fin.val := encode_ptr x resultReg
  have hheap : ({ encode x with pc := pc }).heap = (encode x).heap := rfl
  unfold pointerPermutation permutation
  rw [hptr, hheap]
  cases hp : x.addr resultReg with
  | none => rfl
  | some base =>
    simp only [Option.map_some, Option.elim_some]
    simp only [List.filterMap_eq_flatMap_toList]
    apply List.flatMap_congr
    intro i _
    apply congrArg Option.toList
    by_cases hi : base.val + i < 3 * n
    · have hh : base.val + i < (encode x).heap.length := by simpa using hi
      rw [dite_eq_left hi, List.getElem?_eq_getElem hh, Option.map_some]
      exact congrArg some (encode_heap_getElem_data x ⟨base.val + i, hi⟩ hh)
    · have hh : ¬base.val + i < (encode x).heap.length := by simpa using hi
      rw [dite_eq_right hi, List.getElem?_eq_none (Nat.le_of_not_gt hh), Option.map_none]

/-! ## Interleaved Word-RAM lowering and lockstep simulation

The structured program `code` executes both on the local-address RAM (compiling one-for-one to the
packed pointer machine) and on a standard 20-register Word RAM via `lowerWordCode`, where keys
occupy one word and each merge-buffer entry occupies two adjacent words (index and key reference).
`BothWithin` couples a local-address execution with its lockstep Word-RAM simulation so correctness
and both exact instruction bounds are proved once.
-/

section WordRAMLowering

open Cslib.WordRAM (BinOp Cond Fits GenericOp Instr Next Runs flatMachine step_halt)

private abbrev FlatCode := Cslib.Program.Code (GenericOp .standard 20) (Cond 20)

private def ptrReg (i : Fin 8) : Fin 20 := i.castLE (by decide)

private def scalarReg (i : Fin 11) : Fin 20 := ⟨8 + i.val, by omega⟩

private def fieldAddr : Fin 20 := 19

private def wordOp (o : Cslib.WordRAM.Op .standard 20) : FlatCode := .op (.inl o)

-- Keys occupy one word each. Buffer entries occupy two adjacent words.
private def lowerWordOp : Cslib.WordRAM.Local.Op model 8 11 → FlatCode
  | .null dst => wordOp (.const (ptrReg dst) 0)
  | .copyAddr dst src => wordOp (.copy (ptrReg dst) (ptrReg src))
  | .move dir dst src =>
    let stride := if src = key then one else two
    let op := match dir with
      | .next => BinOp.add
      | .prev => BinOp.sub
    wordOp (.bin op (ptrReg dst) (ptrReg src) (scalarReg stride))
  | .copyData dst src => wordOp (.copy (scalarReg dst) (scalarReg src))
  | .scalar op dst a b =>
    let bin := match op with
      | .add => BinOp.add
      | .sub => BinOp.sub
    wordOp (.bin bin (scalarReg dst) (scalarReg a) (scalarReg b))
  | .loadData dst src => wordOp (.load (scalarReg dst) (ptrReg src))
  | .storeData dst src => wordOp (.store (ptrReg dst) (scalarReg src))
  | .loadAddr dst src =>
    wordOp (.bin .add fieldAddr (ptrReg src) (scalarReg one)) ▷
      wordOp (.load (ptrReg dst) fieldAddr)
  | .storeAddr dst src =>
    wordOp (.bin .add fieldAddr (ptrReg dst) (scalarReg one)) ▷
      wordOp (.store fieldAddr (ptrReg src))

private def lowerWordTest : Cslib.WordRAM.Local.Test model 8 11 → Cond 20
  | .addrEq a b => .eq (ptrReg a) (ptrReg b)
  | .scalar _ a b => .lt (scalarReg a) (scalarReg b)

private def lowerWordCode : SortCode → FlatCode
  | .skip => .skip
  | .op o => lowerWordOp o
  | .seq a b => .seq (lowerWordCode a) (lowerWordCode b)
  | .branch t a b => .branch (lowerWordTest t) (lowerWordCode a) (lowerWordCode b)
  | .loop t b => .loop (lowerWordTest t) (lowerWordCode b)
  | .loopUntil t b => .loopUntil (lowerWordTest t) (lowerWordCode b)

/-- Standard word-RAM code for the sorter on interleaved index/reference buffers.
The halt returns the base address of the active permutation buffer. -/
def wordRAMProgram : Cslib.WordRAM.Program .standard 20 :=
  (lowerWordCode code).assemble (flatMachine 0 .standard 20) 0 ++ [.halt (ptrReg resultReg)]

/-- Prepare the three slices for the ordinary word-RAM program. Each key occupies one
word, followed by two buffers of two-word entries. -/
def wordRAMInput (keys : List ℕ) : Cslib.WordRAM.State 20 :=
  let n := keys.length
  ⟨0, ⟨fun i =>
    if i = ptrReg src then n else if i = ptrReg dst then 3 * n else
    if i = scalarReg len then n else if i = scalarReg one then 1 else
    if i = scalarReg two then 2 else 0,
    fun a => keys[a]?.getD 0⟩⟩

/-- The register naming the active interleaved output buffer after sorting. -/
abbrev wordRAMResultReg : Fin 20 := 1

private def localArithmetic (i : Instr .standard 20) : Bool :=
  match i with
  | .op (.alu (.bin op) dst args) =>
    let args : Fin 2 → Fin 20 := args
    if dst.val < 8 ∨ dst = fieldAddr then
      decide ((op = .add ∨ op = .sub) ∧ (args 0).val < 8 ∧
        (args 1 = scalarReg one ∨ args 1 = scalarReg two))
    else
      decide (8 ≤ (args 0).val ∧ (args 0).val < 19 ∧
        8 ≤ (args 1).val ∧ (args 1).val < 19)
  | .op (.alu .width _ _) => false
  | _ => true

/-- All arithmetic that produces an address uses a cursor and one of the two fixed
offset registers. The other arithmetic uses only scalar operands. -/
theorem wordRAM_address_arithmetic {op : BinOp} {d a b : Fin 20}
    (h : Instr.op (Cslib.WordRAM.Op.bin op d a b) ∈ wordRAMProgram)
    (hd : d.val < 8 ∨ d.val = 19) :
    (op = .add ∨ op = .sub) ∧ a.val < 8 ∧ (b.val = 9 ∨ b.val = 18) := by
  have check : wordRAMProgram.all localArithmetic = true := by decide
  have hl := List.all_eq_true.mp check _ h
  have hd' : d.val < 8 ∨ d = fieldAddr := hd.imp_right fun he => Fin.ext he
  simp only [localArithmetic, Cslib.WordRAM.Op.bin, ite_eq_left hd', decide_eq_true_eq] at hl
  obtain ⟨ho, ha, hb⟩ := hl
  exact ⟨ho, ha, hb.imp (congrArg Fin.val) (congrArg Fin.val)⟩

private def destination : Cslib.WordRAM.Op .standard 20 → Option (Fin 20)
  | .const d _ | .copy d _ | .load d _ | .alu _ d _ => some d
  | .store _ _ => none

private theorem eval_keeps_register {w : ℕ} {x y : Cslib.WordRAM.Data 20}
    {o : Cslib.WordRAM.Op .standard 20} {i : Fin 20}
    (h : o.eval w x = some y) (hi : destination o ≠ some i) : y.regs i = x.regs i := by
  cases o with
  | const =>
    obtain ⟨_, rfl⟩ := Cslib.WordRAM.Data.put_eq_some.mp h
    simp only [destination] at hi
    exact Function.update_of_ne (fun h => hi (congrArg some h.symm)) _ _
  | alu =>
    obtain ⟨_, _, _, rfl⟩ := Cslib.WordRAM.Op.eval_alu_eq_some.mp h
    simp only [destination] at hi
    exact Function.update_of_ne (fun h => hi (congrArg some h.symm)) _ _
  | copy | load =>
    cases h
    simp only [destination] at hi
    exact Function.update_of_ne (fun h => hi (congrArg some h.symm)) _ _
  | store =>
    cases h
    rfl

private theorem step_offsets {w : ℕ} {x y : Cslib.WordRAM.State 20}
    (h : Next w wordRAMProgram x y) (i : Fin 20)
    (hi : i = scalarReg one ∨ i = scalarReg two) : y.data.regs i = x.data.regs i := by
  let keeps (i : Fin 20) : Instr .standard 20 → Bool
    | .op op => decide (destination op ≠ some i)
    | _ => true
  have check : wordRAMProgram.all (keeps i) = true := by
    rcases hi with rfl | rfl <;> decide
  unfold Next Cslib.WordRAM.step at h
  split at h
  · cases h
  · next o ho =>
    have hold := List.all_eq_true.mp check _ (List.mem_of_getElem? ho)
    split at h
    · next z hz =>
      cases h
      exact eval_keeps_register hz (of_decide_eq_true hold)
    · cases h
  all_goals first | (cases h; rfl) | cases h

/-- A run from the prepared input preserves the two fixed address offsets. -/
theorem wordRAM_offsets {w t : ℕ} {keys : List ℕ} {y : Cslib.WordRAM.State 20}
    (h : Runs w wordRAMProgram (wordRAMInput keys) y t) :
    y.data.regs 9 = 1 ∧ y.data.regs 18 = 2 := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ _ _ _ hs ih =>
    exact ⟨(step_offsets hs 9 (Or.inl rfl)).trans ih.1,
      (step_offsets hs 18 (Or.inr rfl)).trans ih.2⟩

private abbrev MachineState (cells : ℕ) := Data model cells 8 11
private abbrev WordData := Cslib.WordRAM.Data 20

private abbrev within {cells : ℕ} (c : SortCode) (x y : MachineState cells) (t : ℕ) :=
  Program.ExecWithin (instructionSet model cells 8 11) c x y t

private abbrev wordWithin (w : ℕ) (c : FlatCode) (x y : WordData) (t : ℕ) :=
  Cslib.Program.ExecWithin (Cslib.WordRAM.instructionSet w .standard 20) c x y t

private theorem wordAssemble_width (c : FlatCode) (w pc : ℕ) :
    c.assemble (flatMachine w .standard 20) pc = c.assemble (flatMachine 0 .standard 20) pc := by
  induction c generalizing pc with
  | op o => rcases o with _ | ⟨_, _⟩ <;> rfl
  | _ => simp [Cslib.Program.Code.assemble, flatMachine, *]

private theorem wordRAM_finish {w t : ℕ} {keys : List ℕ} {y : WordData}
    (he : Cslib.Program.Exec (Cslib.WordRAM.instructionSet w .standard 20)
      (lowerWordCode code) (wordRAMInput keys).data y t) :
    ∃ z : Cslib.WordRAM.State 20, z.data = y ∧
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) z t ∧
      Cslib.WordRAM.step w wordRAMProgram z = .halt (z.data.regs wordRAMResultReg) := by
  let finish := (lowerWordCode code).size
  let z : Cslib.WordRAM.State 20 := ⟨finish, y⟩
  have run := he.runs (flatMachine w .standard 20) [] [.halt wordRAMResultReg]
  have hrun : Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) z t := by
    simp only [List.nil_append, List.length_nil, Nat.zero_add, wordAssemble_width] at run
    exact run.map (r' := Next w wordRAMProgram)
      (fun a : ℕ × WordData => (⟨a.1, a.2⟩ : Cslib.WordRAM.State 20)) (fun _ _ h => h)
  have hend : Cslib.WordRAM.step w wordRAMProgram z = .halt (y.regs wordRAMResultReg) := by
    apply step_halt
    let ops := (lowerWordCode code).assemble (flatMachine 0 .standard 20) 0
    have hlen : ops.length = finish := Cslib.Program.Code.length_assemble _ _ _
    change (ops ++ [.halt wordRAMResultReg])[finish]? = _
    rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  exact ⟨z, rfl, hrun, hend⟩

private theorem ptrReg_ne_scalarReg (r : Fin 8) (s : Fin 11) : ptrReg r ≠ scalarReg s := by
  intro h; have := congrArg Fin.val h; simp [ptrReg, scalarReg] at this; omega

private theorem scalarReg_ne_ptrReg (s : Fin 11) (r : Fin 8) : scalarReg s ≠ ptrReg r :=
  (ptrReg_ne_scalarReg r s).symm

private theorem wordPrimitive {w : ℕ} {o : Cslib.WordRAM.Op .standard 20} {x y : WordData}
    (h : o.eval w x = some y) : wordWithin w (wordOp o) x y 1 :=
  Cslib.Program.ExecWithin.op h

private theorem ptrReg_ne_fieldAddr (r : Fin 8) : ptrReg r ≠ fieldAddr := by
  intro h; have := congrArg Fin.val h; simp [ptrReg, fieldAddr] at this; omega

private theorem scalarReg_ne_fieldAddr (s : Fin 11) : scalarReg s ≠ fieldAddr := by
  intro h; have := congrArg Fin.val h; simp [scalarReg, fieldAddr] at this; omega

private theorem ptrReg_injective : Function.Injective ptrReg := fun _ _ h =>
  Fin.ext (by simpa [ptrReg] using congrArg Fin.val h)

private theorem scalarReg_injective : Function.Injective scalarReg := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp [scalarReg] at this; omega)

/-- Interleaved word address of local cell `p`: keys `[0, n)` have stride 1 and buffer cells
`[n, 3 * n)` have stride 2. The map is continuous at `p = n`. -/
private def wordPos (n p : ℕ) : ℕ := if p < n then p else n + 2 * (p - n)

private theorem wordPos_injective (n : ℕ) : Function.Injective (wordPos n) := by
  intro a b h
  unfold wordPos at h
  split at h <;> split at h <;> omega

private theorem wordPos_ne_succ {n a b : ℕ} (hb : n ≤ b) : wordPos n a ≠ wordPos n b + 1 := by
  unfold wordPos
  split <;> split <;> omega

private theorem wordPos_succ_of_lt {n p : ℕ} (h : p < n) : wordPos n (p + 1) = wordPos n p + 1 := by
  unfold wordPos
  split <;> omega

private theorem wordPos_succ_of_ge {n p : ℕ} (h : n ≤ p) : wordPos n (p + 1) = wordPos n p + 2 := by
  unfold wordPos
  split <;> split <;> omega

private theorem wordPos_add_of_ge {n p : ℕ} (h : n ≤ p) (i : ℕ) :
    wordPos n (p + i) = wordPos n p + 2 * i := by
  unfold wordPos
  split <;> split <;> omega

private theorem wordPos_le_bound {n : ℕ} (a : Fin (3 * n)) : wordPos n a.val + 2 ≤ 5 * n + 2 := by
  have := a.isLt
  unfold wordPos
  split <;> omega

/-- Lockstep simulation relation between a local-address RAM state and an interleaved Word-RAM
state. -/
private structure WordSim (n : ℕ) (x : MachineState (3 * n)) (s : WordData) : Prop where
  scalars : ∀ r : Fin 11, s.regs (scalarReg r) = x.scalars r
  addr : ∀ r (a : Fin (3 * n)), x.addr r = some a → s.regs (ptrReg r) = wordPos n a.val
  values : ∀ a : Fin (3 * n), s.mem (wordPos n a.val) = x.values a
  refs : ∀ a : Fin (3 * n), n ≤ a.val → ∀ k, x.refs a = some k →
    s.mem (wordPos n a.val + 1) = wordPos n k.val

private theorem wordSim_input (keys : List ℕ) :
    WordSim keys.length (inputState keys) (wordRAMInput keys).data := by
  let n := keys.length
  refine ⟨?_, ?_, ?_, fun _ _ _ h => by cases h⟩
  · intro r
    simp only [wordRAMInput, inputState, ptrReg_ne_scalarReg _ r |>.symm,
      scalarReg_injective.eq_iff, ↓reduceIte]
  · intro r a ha
    simp only [inputState] at ha
    split at ha
    · next hn =>
      by_cases hk : r = key
      · subst hk; simp only [↓reduceIte, Option.some.injEq] at ha; subst ha
        simp only [wordRAMInput, wordPos, hn, ↓reduceIte, ptrReg_injective.eq_iff,
          ptrReg_ne_scalarReg, show key ≠ src by decide, show key ≠ dst by decide]
      · by_cases hs : r = src
        · subst hs; simp only [hk, ↓reduceIte, Option.some.injEq] at ha; subst ha
          simp [wordRAMInput, wordPos, permBase]
        · by_cases hd : r = dst
          · subst hd; simp only [hk, hs, ↓reduceIte, Option.some.injEq] at ha; subst ha
            have hwp : wordPos keys.length (scratchBase keys.length) = 3 * keys.length := by
              unfold wordPos scratchBase; split <;> omega
            simpa only [wordRAMInput, ptrReg_injective.eq_iff,
              show dst ≠ src by decide, ↓reduceIte] using hwp.symm
          · simp [hk, hs, hd] at ha
    · cases ha
  · intro a
    simp only [wordRAMInput, inputState, wordPos]
    split
    · rfl
    · next hge =>
      have h1 : keys.length ≤ a.val := by omega
      have h2 : keys.length ≤ keys.length + 2 * (a.val - keys.length) := by omega
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-- Joint execution on both the local-address RAM (within `tL`) and its interleaved Word-RAM
lowering (within `tW`), preserving `WordSim`. -/
private def BothWithin (n : ℕ) (c : SortCode) (x y : MachineState (3 * n)) (tL tW : ℕ) : Prop :=
  within c x y tL ∧
  ∀ w, Fits w (5 * n + 2) → ∀ s, WordSim n x s →
    ∃ s', wordWithin w (lowerWordCode c) s s' tW ∧ WordSim n y s'

private theorem BothWithin.mono {n : ℕ} {c : SortCode} {x y : MachineState (3 * n)}
    {tL tW tL' tW' : ℕ} (h : BothWithin n c x y tL tW) (hL : tL ≤ tL') (hW : tW ≤ tW') :
    BothWithin n c x y tL' tW' :=
  ⟨h.1.mono hL, fun w hf s hs =>
    let ⟨s', hw, hsim⟩ := h.2 w hf s hs
    ⟨s', hw.mono hW, hsim⟩⟩

private theorem BothWithin.skip {n : ℕ} {x : MachineState (3 * n)} :
    BothWithin n .skip x x 0 0 :=
  ⟨Program.ExecWithin.skip, fun _ _ s hs => ⟨s, Program.ExecWithin.skip, hs⟩⟩

private theorem BothWithin.seq {n : ℕ} {c₁ c₂ : SortCode} {x y z : MachineState (3 * n)}
    {l₁ w₁ l₂ w₂ : ℕ} (h₁ : BothWithin n c₁ x y l₁ w₁) (h₂ : BothWithin n c₂ y z l₂ w₂) :
    BothWithin n (c₁ ▷ c₂) x z (l₁ + l₂) (w₁ + w₂) :=
  ⟨h₁.1.seq h₂.1, fun w hf s hs =>
    let ⟨s₁, hs₁, hsim₁⟩ := h₁.2 w hf s hs
    let ⟨s₂, hs₂, hsim₂⟩ := h₂.2 w hf s₁ hsim₁
    ⟨s₂, hs₁.seq hs₂, hsim₂⟩⟩

private theorem less_holds {cells : ℕ} (x : MachineState cells) (a b : Fin 11) :
    (instructionSet model cells 8 11).Holds (less a b) x ↔ x.scalars a < x.scalars b := by
  simp [less, model]

private theorem wordLess_holds {n : ℕ} {x : MachineState (3 * n)} {s : WordData}
    (hs : WordSim n x s) (a b : Fin 11) :
    (lowerWordTest (less a b)).Holds s ↔ x.scalars a < x.scalars b := by
  change s.regs (scalarReg a) < s.regs (scalarReg b) ↔ _
  rw [hs.scalars, hs.scalars]

private theorem BothWithin.branch_pos {n : ℕ} {a b : Fin 11} {pos neg : SortCode}
    {x y : MachineState (3 * n)} {tL tW : ℕ}
    (ht : x.scalars a < x.scalars b) (h : BothWithin n pos x y tL tW) :
    BothWithin n (.branch (less a b) pos neg) x y (tL + 1) (tW + 1) :=
  ⟨Program.ExecWithin.branch_pos ((less_holds x a b).2 ht) h.1, fun w hf s hs =>
    let ⟨s', hw, hsim⟩ := h.2 w hf s hs
    ⟨s', Program.ExecWithin.branch_pos ((wordLess_holds hs a b).2 ht) hw, hsim⟩⟩

private theorem BothWithin.branch_neg {n : ℕ} {a b : Fin 11} {pos neg : SortCode}
    {x y : MachineState (3 * n)} {tL tW : ℕ}
    (ht : ¬x.scalars a < x.scalars b) (h : BothWithin n neg x y tL tW) :
    BothWithin n (.branch (less a b) pos neg) x y (tL + 2) (tW + 2) :=
  ⟨Program.ExecWithin.branch_neg (fun h' => ht ((less_holds x a b).1 h')) h.1, fun w hf s hs =>
    let ⟨s', hw, hsim⟩ := h.2 w hf s hs
    ⟨s', Program.ExecWithin.branch_neg (fun h' => ht ((wordLess_holds hs a b).1 h')) hw, hsim⟩⟩

private theorem BothWithin.loopUntil_exit {n : ℕ} {a b : Fin 11} {body : SortCode}
    {x : MachineState (3 * n)} (ht : x.scalars a < x.scalars b) :
    BothWithin n (.loopUntil (less a b) body) x x 1 1 :=
  ⟨Program.ExecWithin.loopUntil_exit ((less_holds x a b).2 ht), fun _ _ s hs =>
    ⟨s, Program.ExecWithin.loopUntil_exit ((wordLess_holds hs a b).2 ht), hs⟩⟩

private theorem BothWithin.loopUntil_iter {n : ℕ} {a b : Fin 11} {body : SortCode}
    {x y z : MachineState (3 * n)} {l₁ w₁ l₂ w₂ : ℕ}
    (ht : ¬x.scalars a < x.scalars b)
    (h₁ : BothWithin n body x y l₁ w₁)
    (h₂ : BothWithin n (.loopUntil (less a b) body) y z l₂ w₂) :
    BothWithin n (.loopUntil (less a b) body) x z (l₁ + l₂ + 2) (w₁ + w₂ + 2) :=
  ⟨Program.ExecWithin.loopUntil_iter (fun h => ht ((less_holds x a b).1 h)) h₁.1 h₂.1,
    fun w hf s hs =>
      let ⟨s₁, hs₁, hsim₁⟩ := h₁.2 w hf s hs
      let ⟨s₂, hs₂, hsim₂⟩ := h₂.2 w hf s₁ hsim₁
      ⟨s₂, Program.ExecWithin.loopUntil_iter (fun h => ht ((wordLess_holds hs a b).1 h)) hs₁ hs₂,
        hsim₂⟩⟩

private theorem BothWithin.loop_exit {n : ℕ} {a b : Fin 11} {body : SortCode}
    {x : MachineState (3 * n)} (ht : ¬x.scalars a < x.scalars b) :
    BothWithin n (.loop (less a b) body) x x 2 2 :=
  ⟨Program.ExecWithin.loop_exit (fun h => ht ((less_holds x a b).1 h)), fun _ _ s hs =>
    ⟨s, Program.ExecWithin.loop_exit (fun h => ht ((wordLess_holds hs a b).1 h)), hs⟩⟩

private theorem BothWithin.loop_iter {n : ℕ} {a b : Fin 11} {body : SortCode}
    {x y z : MachineState (3 * n)} {l₁ w₁ l₂ w₂ : ℕ}
    (ht : x.scalars a < x.scalars b)
    (h₁ : BothWithin n body x y l₁ w₁)
    (h₂ : BothWithin n (.loop (less a b) body) y z l₂ w₂) :
    BothWithin n (.loop (less a b) body) x z (l₁ + l₂ + 2) (w₁ + w₂ + 2) :=
  ⟨Program.ExecWithin.loop_iter ((less_holds x a b).2 ht) h₁.1 h₂.1,
    fun w hf s hs =>
      let ⟨s₁, hs₁, hsim₁⟩ := h₁.2 w hf s hs
      let ⟨s₂, hs₂, hsim₂⟩ := h₂.2 w hf s₁ hsim₁
      ⟨s₂, Program.ExecWithin.loop_iter ((wordLess_holds hs a b).2 ht) hs₁ hs₂, hsim₂⟩⟩

private theorem BothWithin.loopUntil_potential {n : ℕ} (a b : Fin 11) (body : SortCode)
    (P : MachineState (3 * n) → Prop) (ΦL ΦW : MachineState (3 * n) → ℕ)
    (step : ∀ x, P x → ¬x.scalars a < x.scalars b →
      ∃ y tL tW, BothWithin n body x y tL tW ∧ P y ∧
        tL + 2 + ΦL y ≤ ΦL x ∧ tW + 2 + ΦW y ≤ ΦW x)
    {x : MachineState (3 * n)} (hx : P x) :
    ∃ y, BothWithin n (.loopUntil (less a b) body) x y (ΦL x + 1) (ΦW x + 1) ∧
      P y ∧ y.scalars a < y.scalars b := by
  induction x using (_root_.measure ΦL).wf.induction with
  | h x ih =>
    by_cases ht : x.scalars a < x.scalars b
    · exact ⟨x, (BothWithin.loopUntil_exit ht).mono (by omega) (by omega), hx, ht⟩
    · obtain ⟨y, tL, tW, hy, hPy, hL, hW⟩ := step x hx ht
      obtain ⟨z, hz, hPz, htz⟩ := ih y (show ΦL y < ΦL x by omega) hPy
      exact ⟨z, (BothWithin.loopUntil_iter ht hy hz).mono (by omega) (by omega), hPz, htz⟩

private theorem BothWithin.countdown {n tL tW : ℕ} (counter : Fin 11) (body : SortCode)
    (P : MachineState (3 * n) → Prop)
    (hone : ∀ x, P x → x.scalars one = 1)
    (step : ∀ x, P x → 0 < x.scalars counter →
      ∃ y, BothWithin n body x y tL tW ∧ P y ∧ y.scalars counter = x.scalars counter - 1)
    {x : MachineState (3 * n)} (hx : P x) :
    ∃ y, BothWithin n (.loopUntil (less counter one) body) x y
        (x.scalars counter * (tL + 2) + 1) (x.scalars counter * (tW + 2) + 1) ∧
      P y ∧ y.scalars counter = 0 := by
  obtain ⟨y, hy, hPy, hlt⟩ := BothWithin.loopUntil_potential counter one body P
    (fun z => z.scalars counter * (tL + 2)) (fun z => z.scalars counter * (tW + 2))
    (fun z hz ht => by
      have hpos : 0 < (z.scalars counter : ℕ) := by
        rw [hone z hz] at ht
        exact Nat.le_of_not_gt ht
      obtain ⟨y, hy, hPy, hdec⟩ := step z hz hpos
      have hmul : ∀ T, T + 2 + ((z.scalars counter : ℕ) - 1) * (T + 2) ≤
          (z.scalars counter : ℕ) * (T + 2) := fun T => by
        let k : ℕ := z.scalars counter
        have hk : 1 ≤ k := hpos
        calc T + 2 + (k - 1) * (T + 2)
            = (1 + (k - 1)) * (T + 2) := by rw [Nat.add_mul, Nat.one_mul]
          _ = k * (T + 2) := by rw [Nat.add_sub_cancel' hk]
          _ ≤ k * (T + 2) := le_rfl
      exact ⟨y, tL, tW, hy, hPy, hdec ▸ hmul tL, hdec ▸ hmul tW⟩)
    hx
  exact ⟨y, hy, hPy, Nat.lt_one_iff.mp (hone y hPy ▸ hlt)⟩

/-! ### Primitive operations under lockstep simulation -/

private theorem both_copyAddr {n : ℕ} (dst src : Fin 8) (x : MachineState (3 * n)) :
    BothWithin n (copyRef dst src) x ((Op.copyAddr dst src).eval x) 1 1 := by
  refine ⟨Program.ExecWithin.op rfl, fun w _ s hs =>
    ⟨s.set (ptrReg dst) (s.regs (ptrReg src)), wordPrimitive rfl,
      ⟨fun r => by simp [Op.eval, scalarReg_ne_ptrReg, hs.scalars],
       fun r a ha => by
        by_cases h : r = dst
        · subst h; simp only [Op.eval, Function.update_self] at ha
          simpa using hs.addr src a ha
        · simp only [Op.eval, Function.update_of_ne h] at ha
          simp [ptrReg_injective.ne h, hs.addr r a ha],
       hs.values, hs.refs⟩⟩⟩

private theorem both_copyData {n : ℕ} (dst src : Fin 11) (x : MachineState (3 * n)) :
    BothWithin n (copyScalar dst src) x ((Op.copyData dst src).eval x) 1 1 := by
  refine ⟨Program.ExecWithin.op rfl, fun w _ s hs =>
    ⟨s.set (scalarReg dst) (s.regs (scalarReg src)), wordPrimitive rfl,
      ⟨fun r => by
        by_cases h : r = dst
        · subst h; simp [Op.eval, hs.scalars]
        · simp [Op.eval, h, scalarReg_injective.ne h, hs.scalars],
       fun r a ha => by simp [ptrReg_ne_scalarReg, hs.addr r a ha],
       hs.values, hs.refs⟩⟩⟩

private theorem both_scalar {n : ℕ} (op : Scalar) (dst a b : Fin 11) (x : MachineState (3 * n))
    (hfit : model.evalOp op (x.scalars a) (x.scalars b) ≤ 5 * n + 2) :
    BothWithin n (instr (.scalar op dst a b)) x
      ((Op.scalar (M := model) op dst a b).eval x) 1 1 := by
  refine ⟨Program.ExecWithin.op rfl, fun w hw s hs => ?_⟩
  refine ⟨s.set (scalarReg dst) (model.evalOp op (x.scalars a) (x.scalars b)), wordPrimitive ?_,
    ⟨fun r => by
      by_cases h : r = dst
      · subst h; simp [Op.eval]
      · simp [Op.eval, h, scalarReg_injective.ne h, hs.scalars],
     fun r p hp => by simp [ptrReg_ne_scalarReg, hs.addr r p hp],
     hs.values, hs.refs⟩⟩
  cases op <;>
    (rw [Cslib.WordRAM.Op.eval_bin, hs.scalars, hs.scalars]
     exact Cslib.WordRAM.Data.put_of_fits (hw.of_le hfit))

private theorem both_next {n : ℕ} (r : Fin 8) (x : MachineState (3 * n)) {a : Fin (3 * n)}
    (hr : x.addr r = some a)
    (hstride : if r = key then a.val < n ∧ x.scalars one = 1
      else n ≤ a.val ∧ x.scalars two = 2) :
    BothWithin n (next r) x ((Op.move .next r r).eval x) 1 1 := by
  refine ⟨Program.ExecWithin.op rfl, fun w hw s hs => ?_⟩
  let step : ℕ := if r = key then 1 else 2
  have hstep : s.regs (scalarReg (if r = key then one else two)) = step := by
    rw [hs.scalars]
    by_cases hk : r = key
    · simp only [hk, ↓reduceIte, step] at hstride ⊢; exact hstride.2
    · simp only [hk, ↓reduceIte, step] at hstride ⊢; exact hstride.2
  have hbound : wordPos n a.val + step ≤ 5 * n + 2 := by
    have := wordPos_le_bound a
    dsimp only [step]; split <;> omega
  refine ⟨s.set (ptrReg r) (wordPos n a.val + step), wordPrimitive ?_,
    ⟨fun j => by simp [Op.eval, hr, scalarReg_ne_ptrReg, hs.scalars],
     fun j b hb => by
      by_cases hj : j = r
      · subst hj
        simp only [Op.eval, hr, Option.elim_some, Function.update_self, Direction.move] at hb
        split at hb
        · next hlt =>
          cases Option.some.inj hb
          simp only [Cslib.WordRAM.Data.set_regs, Function.update_self]
          by_cases hk : j = key
          · simp only [hk, ↓reduceIte, step] at hstride ⊢
            exact (wordPos_succ_of_lt hstride.1).symm
          · simp only [hk, ↓reduceIte, step] at hstride ⊢
            exact (wordPos_succ_of_ge hstride.1).symm
        · cases hb
      · simp only [Op.eval, hr, Option.elim_some, Function.update_of_ne hj] at hb
        simp [ptrReg_injective.ne hj, hs.addr j b hb],
     by simp only [Op.eval, hr, Option.elim_some, Cslib.WordRAM.Data.set_mem]; exact hs.values,
     by simp only [Op.eval, hr, Option.elim_some, Cslib.WordRAM.Data.set_mem]; exact hs.refs⟩⟩
  rw [Cslib.WordRAM.Op.eval_bin, hs.addr r a hr, hstep]
  exact Cslib.WordRAM.Data.put_of_fits (hw.of_le hbound)

private theorem both_loadData {n : ℕ} (dst : Fin 11) (src : Fin 8) (x : MachineState (3 * n))
    {a : Fin (3 * n)} (hsrc : x.addr src = some a) :
    BothWithin n (instr (.loadData dst src)) x ((Op.loadData dst src).eval x) 1 1 := by
  refine ⟨Program.ExecWithin.op rfl, fun w _ s hs =>
    ⟨s.set (scalarReg dst) (s.mem (s.regs (ptrReg src))), wordPrimitive rfl,
      ⟨fun r => by
        by_cases h : r = dst
        · subst h; simp [Op.eval, hsrc, hs.addr src a hsrc, hs.values a]
        · simp [Op.eval, hsrc, h, scalarReg_injective.ne h, hs.scalars],
       fun r b hb => by simp only [Op.eval, hsrc, Option.elim_some] at hb
                        simp [ptrReg_ne_scalarReg, hs.addr r b hb],
       by simp only [Op.eval, hsrc, Option.elim_some, Cslib.WordRAM.Data.set_mem]; exact hs.values,
       by simp only [Op.eval, hsrc, Option.elim_some, Cslib.WordRAM.Data.set_mem]; exact hs.refs⟩⟩⟩

private theorem both_storeData {n : ℕ} (dst : Fin 8) (src : Fin 11) (x : MachineState (3 * n))
    {a : Fin (3 * n)} (hdst : x.addr dst = some a) :
    BothWithin n (instr (.storeData dst src)) x ((Op.storeData dst src).eval x) 1 1 := by
  refine ⟨Program.ExecWithin.op rfl, fun w _ s hs =>
    ⟨s.write (s.regs (ptrReg dst)) (s.regs (scalarReg src)), wordPrimitive rfl,
      ⟨by simp only [Op.eval, hdst, Option.elim_some, Cslib.WordRAM.Data.write_regs]
          exact hs.scalars,
       by simp only [Op.eval, hdst, Option.elim_some, Cslib.WordRAM.Data.write_regs]
          exact hs.addr,
       fun b => by
        simp only [Op.eval, hdst, Option.elim_some, Cslib.WordRAM.Data.write_mem,
          hs.addr dst a hdst, hs.scalars]
        by_cases h : b = a
        · subst h; simp
        · rw [Function.update_of_ne (fun he => h (Fin.ext (wordPos_injective n he))),
            Function.update_of_ne h, hs.values],
       fun b hb k hk => by
        simp only [Op.eval, hdst, Option.elim_some] at hk
        simp only [Cslib.WordRAM.Data.write_mem, hs.addr dst a hdst,
          Function.update_of_ne (wordPos_ne_succ hb).symm]
        exact hs.refs b hb k hk⟩⟩⟩

private theorem both_loadAddr {n : ℕ} (dst src : Fin 8) (x : MachineState (3 * n))
    {a : Fin (3 * n)} (hsrc : x.addr src = some a) (ha : n ≤ a.val) (h1 : x.scalars one = 1) :
    BothWithin n (instr (.loadAddr dst src)) x ((Op.loadAddr dst src).eval x) 1 2 := by
  refine ⟨Program.ExecWithin.op rfl, fun w hw s hs => ?_⟩
  let s₁ := s.set fieldAddr (wordPos n a.val + 1)
  have h₁ : wordWithin w (wordOp (.bin .add fieldAddr (ptrReg src) (scalarReg one))) s s₁ 1 := by
    apply wordPrimitive
    rw [Cslib.WordRAM.Op.eval_bin, hs.addr src a hsrc, hs.scalars, h1]
    exact Cslib.WordRAM.Data.put_of_fits (hw.of_le (by
      have := wordPos_le_bound a; change wordPos n a.val + 1 ≤ 5 * n + 2; omega))
  let s₂ := s₁.set (ptrReg dst) (s.mem (wordPos n a.val + 1))
  have h₂ : wordWithin w (wordOp (.load (ptrReg dst) fieldAddr)) s₁ s₂ 1 := by
    apply wordPrimitive
    simp [s₁, s₂]
  refine ⟨s₂, h₁.seq h₂,
    ⟨fun r => by simp [Op.eval, hsrc, s₂, s₁, scalarReg_ne_ptrReg,
        scalarReg_ne_fieldAddr, hs.scalars],
     fun r b hb => by
      by_cases h : r = dst
      · subst h
        simp only [Op.eval, hsrc, Option.elim_some, Function.update_self] at hb
        simp only [s₂, Cslib.WordRAM.Data.set_regs, Function.update_self]
        exact hs.refs a ha b hb
      · simp only [Op.eval, hsrc, Option.elim_some, Function.update_of_ne h] at hb
        simp [s₂, s₁, ptrReg_injective.ne h, ptrReg_ne_fieldAddr r, hs.addr r b hb],
     by simp only [Op.eval, hsrc, Option.elim_some, s₂, s₁, Cslib.WordRAM.Data.set_mem]
        exact hs.values,
     by simp only [Op.eval, hsrc, Option.elim_some, s₂, s₁, Cslib.WordRAM.Data.set_mem]
        exact hs.refs⟩⟩

private theorem both_storeAddr {n : ℕ} (dst src : Fin 8) (x : MachineState (3 * n))
    {a : Fin (3 * n)} (hdst : x.addr dst = some a) (ha : n ≤ a.val) (h1 : x.scalars one = 1) :
    BothWithin n (instr (.storeAddr dst src)) x ((Op.storeAddr dst src).eval x) 1 2 := by
  refine ⟨Program.ExecWithin.op rfl, fun w hw s hs => ?_⟩
  let s₁ := s.set fieldAddr (wordPos n a.val + 1)
  have h₁ : wordWithin w (wordOp (.bin .add fieldAddr (ptrReg dst) (scalarReg one))) s s₁ 1 := by
    apply wordPrimitive
    rw [Cslib.WordRAM.Op.eval_bin, hs.addr dst a hdst, hs.scalars, h1]
    exact Cslib.WordRAM.Data.put_of_fits (hw.of_le (by
      have := wordPos_le_bound a; change wordPos n a.val + 1 ≤ 5 * n + 2; omega))
  let s₂ := s₁.write (wordPos n a.val + 1) (s.regs (ptrReg src))
  have h₂ : wordWithin w (wordOp (.store fieldAddr (ptrReg src))) s₁ s₂ 1 := by
    apply wordPrimitive
    simp [s₁, s₂, ptrReg_ne_fieldAddr src]
  refine ⟨s₂, h₁.seq h₂,
    ⟨fun r => by simp [Op.eval, hdst, s₂, s₁, scalarReg_ne_fieldAddr r, hs.scalars],
     fun r b hb => by
      simp only [Op.eval, hdst, Option.elim_some] at hb
      simp [s₂, s₁, ptrReg_ne_fieldAddr r, hs.addr r b hb],
     fun b => by
      simp only [Op.eval, hdst, Option.elim_some, s₂, s₁, Cslib.WordRAM.Data.write_mem,
        Cslib.WordRAM.Data.set_mem, Function.update_of_ne (wordPos_ne_succ ha)]
      exact hs.values b,
     fun b hb k hk => by
      simp only [Op.eval, hdst, Option.elim_some] at hk
      simp only [s₂, s₁, Cslib.WordRAM.Data.write_mem, Cslib.WordRAM.Data.set_mem]
      by_cases h : b = a
      · subst h
        simp only [Function.update_self] at hk ⊢
        exact hs.addr src k hk
      · simp only [Function.update_of_ne h] at hk
        have hne : wordPos n b.val + 1 ≠ wordPos n a.val + 1 := fun he =>
          h (Fin.ext (wordPos_injective n (Nat.add_right_cancel he)))
        rw [Function.update_of_ne hne]
        exact hs.refs b hb k hk⟩⟩

/-! ## Unified correctness and instruction-count proofs -/

-- A null cursor at the end of the array denotes its one-past position.
private def localPos {cells : ℕ} (a : Option (Fin cells)) : ℕ :=
  a.elim cells Fin.val

private theorem localPos_some {cells : ℕ} {a : Option (Fin cells)} (h : localPos a < cells) :
    ∃ p : Fin cells, a = some p ∧ p.val = localPos a := by
  cases a with
  | none => exact (Nat.lt_irrefl _ h).elim
  | some p => exact ⟨p, rfl, rfl⟩

private theorem localPos_next {cells : ℕ} (a : Fin cells) :
    localPos (Direction.move .next a) = a.val + 1 := by
  rw [Direction.move]
  by_cases h : a.val + 1 < cells
  · simp only [dite_eq_left h, localPos, Option.elim_some]
  · simp only [dite_eq_right h, localPos, Option.elim_none]
    have := a.isLt; omega

private def writeEntryState {cells : ℕ} (head item : Fin 8)
    (x : MachineState cells) : MachineState cells :=
  let a := (Op.storeData out lvalue).eval x
  let b := (Op.storeAddr out item).eval a
  let c := (Op.move .next out out).eval b
  (Op.move .next head head).eval c

private theorem writeEntry_both {n : ℕ} (head item : Fin 8) (x : MachineState (3 * n))
    {a h : Fin (3 * n)} (ho : x.addr out = some a) (hh : x.addr head = some h)
    (hne : head ≠ out) (ha : n ≤ a.val) (h1 : x.scalars one = 1) (h2 : x.scalars two = 2)
    (hhead : if head = key then h.val < n else n ≤ h.val) :
    BothWithin n (writeEntry head item) x (writeEntryState head item x) 4 5 ∧
      (writeEntryState head item x).scalars = x.scalars ∧
      (writeEntryState head item x).values = Function.update x.values a (x.scalars lvalue) ∧
      (writeEntryState head item x).refs = Function.update x.refs a (x.addr item) ∧
      (writeEntryState head item x).addr =
        Function.update (Function.update x.addr out (Direction.move .next a))
          head (Direction.move .next h) := by
  have houtNe : out ≠ key := by decide
  let s₁ := (Op.storeData out lvalue).eval x
  let s₂ := (Op.storeAddr out item).eval s₁
  let s₃ := (Op.move .next out out).eval s₂
  have hb₁ := both_storeData out lvalue x ho
  have hb₂ := both_storeAddr out item s₁ (by simp [s₁, Op.eval, ho]) ha
    (by simp [s₁, Op.eval, ho, h1])
  have hb₃ := both_next out s₂ (a := a) (by simp [s₂, s₁, Op.eval, ho])
    (by simp [houtNe, ha, s₂, s₁, Op.eval, ho, h2])
  have hb₄ := both_next head s₃ (a := h)
    (by simp [s₃, s₂, s₁, Op.eval, ho, Function.update_of_ne hne, hh])
    (by split <;> simp_all [s₃, s₂, s₁, Op.eval])
  refine ⟨hb₁.seq (hb₂.seq (hb₃.seq hb₄)), ?_, ?_, ?_, ?_⟩ <;>
    simp only [writeEntryState, Op.eval, ho, Option.elim_some, Function.update_of_ne hne, hh]

private theorem walk_both {n : ℕ} (x : MachineState (3 * n))
    (h1 : x.scalars one = 1) (h2 : x.scalars two = 2)
    (hlo : n ≤ localPos (x.addr right)) (hhi : localPos (x.addr right) + x.scalars walk ≤ 3 * n) :
    ∃ y, BothWithin n (.loopUntil (less walk one) (next right ▷ dec walk)) x y
        (4 * x.scalars walk + 1) (4 * x.scalars walk + 1) ∧
      (∀ i, i ≠ walk → y.scalars i = x.scalars i) ∧
      (∀ i, i ≠ right → y.addr i = x.addr i) ∧ y.values = x.values ∧ y.refs = x.refs ∧
      localPos (y.addr right) = localPos (x.addr right) + x.scalars walk := by
  let endPos := localPos (x.addr right) + x.scalars walk
  let P (z : MachineState (3 * n)) :=
    (∀ i, i ≠ walk → z.scalars i = x.scalars i) ∧
    (∀ i, i ≠ right → z.addr i = x.addr i) ∧ z.values = x.values ∧ z.refs = x.refs ∧
    n ≤ localPos (z.addr right) ∧ localPos (z.addr right) + z.scalars walk = endPos
  have hone (z : MachineState (3 * n)) (hz : P z) : z.scalars one = 1 :=
    (hz.1 one (by decide)).trans h1
  have hs (z : MachineState (3 * n)) (hz : P z) (hp : 0 < z.scalars walk) :
      ∃ y, BothWithin n (next right ▷ dec walk) z y 2 2 ∧ P y ∧
        y.scalars walk = z.scalars walk - 1 := by
    let p := localPos (z.addr right)
    let k : ℕ := z.scalars walk
    have hpk : p + k = endPos := hz.2.2.2.2.2
    have hlt : p < 3 * n := by have : 0 < k := hp; have : endPos ≤ 3 * n := hhi; omega
    obtain ⟨a, ha, haval⟩ := localPos_some hlt
    have h2z : z.scalars two = 2 := (hz.1 two (by decide)).trans h2
    let u := (Op.move .next right right).eval z
    let y := (Op.scalar (M := model) .sub walk walk one).eval u
    have hbu := both_next right z ha (by
      simp only [show right ≠ key by decide, ↓reduceIte]; exact ⟨haval ▸ hz.2.2.2.2.1, h2z⟩)
    have hby := both_scalar .sub walk walk one u (by
      simp only [u, Op.eval, ha, Option.elim_some]
      change k - z.scalars one ≤ 5 * n + 2; have : endPos ≤ 3 * n := hhi; omega)
    have hyw : y.scalars walk = z.scalars walk - 1 := by
      simp [y, u, Op.eval, ha, hone z hz]
    refine ⟨y, hbu.seq hby, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hyw⟩
    · intro i hi; simp [y, u, Op.eval, ha, Function.update_of_ne hi, hz.1 i hi]
    · intro i hi; simp [y, u, Op.eval, ha, Function.update_of_ne hi, hz.2.1 i hi]
    · simp [y, u, Op.eval, ha, hz.2.2.1]
    · simp [y, u, Op.eval, ha, hz.2.2.2.1]
    · simp only [y, u, Op.eval, ha, Option.elim_some, Function.update_self, localPos_next]
      have := hz.2.2.2.2.1; omega
    · simp only [y, u, Op.eval, ha, Option.elim_some, Function.update_self, localPos_next]
      have h1z : (z.scalars one : ℕ) = 1 := hone z hz
      have hkp : 0 < k := hp
      change a.val + 1 + (k - z.scalars one) = endPos
      rw [haval, h1z]; omega
  obtain ⟨y, hy, hPy, hzero⟩ := BothWithin.countdown walk (next right ▷ dec walk) P hone hs
    ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, hlo, rfl⟩
  refine ⟨y, hy.mono (by omega) (by omega), hPy.1, hPy.2.1, hPy.2.2.1, hPy.2.2.2.1, ?_⟩
  simpa [hzero] using hPy.2.2.2.2.2

private theorem takeRun_both {n : ℕ} (x : MachineState (3 * n)) {count : Fin 11}
    (hr : count ≠ remain) (hrem : x.scalars remain ≤ 5 * n + 2) :
    ∃ y, BothWithin n (takeRun count) x y 4 4 ∧
      y.scalars count = min (x.scalars remain : ℕ) (x.scalars width) ∧
      y.scalars remain = (x.scalars remain : ℕ) - x.scalars width ∧
      (∀ i, i ≠ count → i ≠ remain → y.scalars i = x.scalars i) ∧
      y.addr = x.addr ∧ y.values = x.values ∧ y.refs = x.refs := by
  let w : ℕ := min (x.scalars remain) (x.scalars width)
  have hcopy : ∃ a,
      BothWithin n (.branch (less remain width) (copyScalar count remain) (copyScalar count width))
        x a 3 3 ∧ a.scalars = Function.update x.scalars count w ∧
        a.addr = x.addr ∧ a.values = x.values ∧ a.refs = x.refs := by
    by_cases h : (x.scalars remain : ℕ) < x.scalars width
    · exact ⟨_, (BothWithin.branch_pos h (both_copyData count remain x)).mono
        (by decide) (by decide),
        by simp [Op.eval, w, min_eq_left h.le], rfl, rfl, rfl⟩
    · exact ⟨_, BothWithin.branch_neg h (both_copyData count width x),
        by simp [Op.eval, w, min_eq_right (Nat.le_of_not_gt h)], rfl, rfl, rfl⟩
  obtain ⟨a, ha, hsc, haa, hav, har⟩ := hcopy
  let y := (Op.scalar (M := model) .sub remain remain count).eval a
  have hsub := both_scalar .sub remain remain count a (by
    rw [hsc, Function.update_of_ne hr.symm]; exact (Nat.sub_le _ _).trans hrem)
  refine ⟨y, ha.seq hsub, ?_, ?_, ?_, haa, hav, har⟩
  · simp [y, Op.eval, hr, hsc, w]
  · simp only [y, Op.eval, Function.update_self, hsc, Function.update_of_ne hr.symm, model, w]
    let r : ℕ := x.scalars remain; let wd : ℕ := x.scalars width
    change r - min r wd = r - wd; omega
  · intro i hi hj; simp [y, Op.eval, hsc, hi, hj]

private def LocalEntries {cells : ℕ} (x : MachineState cells) (base : ℕ)
    (indices : List ℕ) : Prop :=
  ∀ j (hj : j < indices.length), ∃ a k : Fin cells, a.val = base + j ∧
    k.val = indices[j] ∧ x.values a = k.val ∧ x.refs a = some k

private def LocalKeyMem (keys : List ℕ) (x : MachineState (3 * keys.length)) : Prop :=
  ∀ i : Fin keys.length, x.values ⟨i.val, by have := i.isLt; omega⟩ = keys[i]

private theorem LocalEntries.head {cells : ℕ} {x : MachineState cells} {i : ℕ}
    {p : Option (Fin cells)} {xs : List ℕ} (h : LocalEntries x (localPos p) (i :: xs)) :
    ∃ a k : Fin cells, p = some a ∧ k.val = i ∧ x.values a = i ∧ x.refs a = some k := by
  obtain ⟨a, k, ha, hk, hv, hr⟩ := h 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at ha hk
  obtain ⟨b, hbp, hb⟩ := localPos_some (ha ▸ a.isLt)
  exact ⟨a, k, Fin.ext (ha.trans hb.symm) ▸ hbp, hk, hv.trans hk, hr⟩

private theorem LocalEntries.tail {cells : ℕ} {x : MachineState cells} {base i : ℕ}
    {xs : List ℕ} (h : LocalEntries x base (i :: xs)) : LocalEntries x (base + 1) xs := by
  intro j hj
  obtain ⟨a, k, ha, hk, hv, hr⟩ := h (j + 1) (by simpa using hj)
  exact ⟨a, k, by omega, by simpa using hk, hv, hr⟩

private theorem LocalEntries.frame {cells : ℕ} {x y : MachineState cells} {base : ℕ}
    {xs : List ℕ} (h : LocalEntries x base xs)
    (hmem : ∀ a : Fin cells, base ≤ a.val → a.val < base + xs.length →
      y.values a = x.values a ∧ y.refs a = x.refs a) : LocalEntries y base xs := by
  intro j hj
  obtain ⟨a, k, ha, hk, hv, hr⟩ := h j hj
  obtain ⟨hval, href⟩ := hmem a (by omega) (by omega)
  exact ⟨a, k, ha, hk, hval.trans hv, href.trans hr⟩

private theorem LocalEntries.snoc {cells : ℕ} {x : MachineState cells} {base : ℕ}
    {xs : List ℕ} (h : LocalEntries x base xs) {a k : Fin cells}
    (ha : a.val = base + xs.length) (hv : x.values a = k.val) (hr : x.refs a = some k) :
    LocalEntries x base (xs ++ [k.val]) := by
  intro j hj
  by_cases hj' : j < xs.length
  · obtain ⟨b, l, hb, hl, hw, hq⟩ := h j hj'
    exact ⟨b, l, hb, by simpa only [List.getElem_append_left hj'] using hl, hw, hq⟩
  · have he : j = xs.length := by simp only [List.length_append, List.length_singleton] at hj; omega
    subst j; exact ⟨a, k, ha, by simp, hv, hr⟩

private theorem localEntries_slice {cells : ℕ} {x : MachineState cells} {base : ℕ} {xs : List ℕ}
    (h : LocalEntries x base xs) (lo len : ℕ) :
    LocalEntries x (base + lo) ((xs.drop lo).take len) := by
  intro j hj
  have hj' := hj; rw [List.length_take, List.length_drop] at hj'
  obtain ⟨a, k, ha, hk, hv, hr⟩ := h (lo + j) (by omega)
  exact ⟨a, k, by omega, by rwa [List.getElem_take, List.getElem_drop], hv, hr⟩

private def mergeFrame {cells : ℕ} (x y : MachineState cells) : Prop :=
  ∀ i, i ≠ lcount → i ≠ rcount → i ≠ lvalue → i ≠ rvalue → y.scalars i = x.scalars i

private theorem mergeFrame_trans {cells : ℕ} {x y z : MachineState cells}
    (hxy : mergeFrame x y) (hyz : mergeFrame y z) : mergeFrame x z :=
  fun i hi hj hk hm => (hyz i hi hj hk hm).trans (hxy i hi hj hk hm)

private def mergeSize {cells : ℕ} (x : MachineState cells) : ℕ :=
  x.scalars lcount + x.scalars rcount

private def LocalMemoryFrame {cells : ℕ} (x y : MachineState cells) (lo hi : ℕ) : Prop :=
  ∀ i : Fin cells, i.val < lo ∨ hi ≤ i.val → y.values i = x.values i ∧ y.refs i = x.refs i

private structure LocalMergeContents (keys : List ℕ) (base : ℕ) (L R emitted : List ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  keys_mem : LocalKeyMem keys x
  keys_separate : keys.length ≤ base
  left_entries : LocalEntries x (localPos (x.addr left)) L
  right_entries : LocalEntries x (localPos (x.addr right)) R
  output_entries : LocalEntries x base emitted
  output_cursor : localPos (x.addr out) = base + emitted.length
  left_count : x.scalars lcount = L.length
  right_count : x.scalars rcount = R.length
  left_lo : keys.length ≤ localPos (x.addr left)
  right_lo : keys.length ≤ localPos (x.addr right)
  left_separate : localPos (x.addr left) + L.length ≤ base ∨
    localPos (x.addr out) + (L.length + R.length) ≤ localPos (x.addr left)
  right_separate : localPos (x.addr right) + R.length ≤ base ∨
    localPos (x.addr out) + (L.length + R.length) ≤ localPos (x.addr right)
  output_room : localPos (x.addr out) + (L.length + R.length) ≤ 3 * keys.length

private abbrev localSideHead (side : Bool) := if side then right else left
private abbrev localSideItem (side : Bool) := if side then rkey else lkey
private abbrev localSideCount (side : Bool) := if side then rcount else lcount

-- One step leaves the ends of both input runs and the end of the output unchanged.
private structure LocalMergeFrame {cells : ℕ} (x y : MachineState cells) : Prop where
  scalars : mergeFrame x y
  src : y.addr LocalRef.src = x.addr LocalRef.src
  dst : y.addr LocalRef.dst = x.addr LocalRef.dst
  left_end : localPos (y.addr left) + y.scalars lcount = localPos (x.addr left) + x.scalars lcount
  right_end : localPos (y.addr right) + y.scalars rcount =
    localPos (x.addr right) + x.scalars rcount
  out_le : localPos (x.addr out) ≤ localPos (y.addr out)
  out_end : localPos (y.addr out) + mergeSize y = localPos (x.addr out) + mergeSize x
  mem : LocalMemoryFrame x y (localPos (x.addr out)) (localPos (y.addr out))

private theorem LocalMergeFrame.refl {cells : ℕ} (x : MachineState cells) :
    LocalMergeFrame x x :=
  ⟨fun _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, le_rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem LocalMergeFrame.trans {cells : ℕ} {x y z : MachineState cells}
    (hxy : LocalMergeFrame x y) (hyz : LocalMergeFrame y z) : LocalMergeFrame x z := by
  refine ⟨mergeFrame_trans hxy.scalars hyz.scalars, hyz.src.trans hxy.src,
    hyz.dst.trans hxy.dst, hyz.left_end.trans hxy.left_end, hyz.right_end.trans hxy.right_end,
    hxy.out_le.trans hyz.out_le, hyz.out_end.trans hxy.out_end, fun a ha => ?_⟩
  rcases ha with hlo | hhi
  · have ⟨hv, hr⟩ := hxy.mem a (Or.inl hlo)
    have ⟨hv', hr'⟩ := hyz.mem a (Or.inl (hlo.trans_le hxy.out_le))
    exact ⟨hv'.trans hv, hr'.trans hr⟩
  · have ⟨hv, hr⟩ := hxy.mem a (Or.inr (hyz.out_le.trans hhi))
    have ⟨hv', hr'⟩ := hyz.mem a (Or.inr hhi)
    exact ⟨hv'.trans hv, hr'.trans hr⟩

private structure LocalEmission {cells : ℕ} (x y : MachineState cells) (side : Bool)
    (i : ℕ) : Prop where
  frame : LocalMergeFrame x y
  left_cursor : localPos (y.addr left) = localPos (x.addr left) + if side then 0 else 1
  right_cursor : localPos (y.addr right) = localPos (x.addr right) + if side then 1 else 0
  out_cursor : localPos (y.addr out) = localPos (x.addr out) + 1
  stored : ∃ a k : Fin cells, a.val = localPos (x.addr out) ∧ k.val = i ∧
    y.values a = i ∧ y.refs a = some k

private theorem localEmit_both {n : ℕ} {x : MachineState (3 * n)} (side : Bool)
    {a h k : Fin (3 * n)} (ha : x.addr out = some a) (haLo : n ≤ a.val)
    (hh : x.addr (localSideHead side) = some h) (hhLo : n ≤ h.val)
    (hk : x.addr (localSideItem side) = some k)
    (hv : x.values h = k.val) (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hp : 0 < x.scalars (localSideCount side))
    (hcntLe : x.scalars (localSideCount side) ≤ 5 * n + 2) :
    ∃ y, BothWithin n (emit (localSideHead side) (localSideItem side) (localSideCount side))
        x y 6 7 ∧
      LocalEmission x y side k.val := by
  let hd := localSideHead side
  let item := localSideItem side
  let count := localSideCount side
  let z := (Op.loadData lvalue hd).eval x
  have hbz := both_loadData lvalue hd x hh
  have hzs : z.scalars = Function.update x.scalars lvalue k.val := by
    simp only [z, Op.eval, show x.addr hd = some h from hh, Option.elim_some, hv]
  have hza : z.addr = x.addr := by
    simp only [z, Op.eval, show x.addr hd = some h from hh, Option.elim_some]
  have hzv : z.values = x.values := by
    simp only [z, Op.eval, show x.addr hd = some h from hh, Option.elim_some]
  have hzr : z.refs = x.refs := by
    simp only [z, Op.eval, show x.addr hd = some h from hh, Option.elim_some]
  have hne : hd ≠ out := by cases side <;> decide
  have hkey : hd ≠ key := by cases side <;> decide
  have hc : count ≠ lvalue := by cases side <;> decide
  have h1z : z.scalars one = 1 := by simp [hzs, show one ≠ lvalue by decide, ho]
  have h2z : z.scalars two = 2 := by simp [hzs, show two ≠ lvalue by decide, ht]
  obtain ⟨hbw, hws, hwv, hwr, hwa⟩ := writeEntry_both hd item z
    (hza ▸ ha) (hza ▸ hh) hne haLo h1z h2z (by simp [hkey, hhLo])
  let w := writeEntryState hd item z
  let y := (Op.scalar (M := model) .sub count count one).eval w
  have hby := both_scalar .sub count count one w (by
    dsimp only [w]
    rw [hws, hzs, Function.update_of_ne hc]
    exact (Nat.sub_le (x.scalars count : ℕ) _).trans hcntLe)
  have hys : y.scalars =
      Function.update (Function.update x.scalars lvalue k.val) count (x.scalars count - 1) := by
    simp only [y, w, Op.eval, model, hws, hzs, Function.update_of_ne hc,
      Function.update_of_ne (by decide : one ≠ lvalue), ho]
  have hya : y.addr = Function.update (Function.update x.addr out (Direction.move .next a))
      hd (Direction.move .next h) := hwa.trans (by rw [hza])
  have hyv : y.values = Function.update x.values a k.val := by
    change w.values = _; rw [hwv, hzv, hzs, Function.update_self]
  have hyr : y.refs = Function.update x.refs a (some k) := by
    change w.refs = _; rw [hwr, hzr, hza, show x.addr item = some k from hk]
  have hpot (r : Fin 11) (hr : r ≠ count) (hv' : r ≠ lvalue) : y.scalars r = x.scalars r := by
    rw [hys, Function.update_of_ne hr, Function.update_of_ne hv']
  have hsc : y.scalars count = x.scalars count - 1 := by rw [hys, Function.update_self]
  have haddr (r : Fin 8) (hr : r ≠ hd) (ho' : r ≠ out) : y.addr r = x.addr r := by
    rw [hya, Function.update_of_ne hr, Function.update_of_ne ho']
  have hmove : localPos (y.addr hd) = localPos (x.addr hd) + 1 := by
    rw [hya, Function.update_self, localPos_next, show x.addr hd = some h from hh]; rfl
  have hout : localPos (y.addr out) = localPos (x.addr out) + 1 := by
    rw [hya, Function.update_of_ne hne.symm, Function.update_self, localPos_next, ha]; rfl
  have hleft : localPos (y.addr left) = localPos (x.addr left) + if side then 0 else 1 := by
    cases side
    · exact hmove
    · rw [haddr left (by decide) (by decide)]; simp
  have hright : localPos (y.addr right) = localPos (x.addr right) + if side then 1 else 0 := by
    cases side
    · rw [haddr right (by decide) (by decide)]; simp
    · exact hmove
  let lc : ℕ := x.scalars lcount
  let rc : ℕ := x.scalars rcount
  have hls : localPos (y.addr left) + y.scalars lcount =
      localPos (x.addr left) + x.scalars lcount := by
    cases side
    · rw [hleft, show y.scalars lcount = lc - 1 from hsc]
      have hpos : 0 < lc := hp
      change localPos (x.addr left) + 1 + (lc - 1) = localPos (x.addr left) + lc; omega
    · rw [hleft, hpot lcount (by decide) (by decide)]; simp
  have hrs : localPos (y.addr right) + y.scalars rcount =
      localPos (x.addr right) + x.scalars rcount := by
    cases side
    · rw [hright, hpot rcount (by decide) (by decide)]; simp
    · rw [hright, show y.scalars rcount = rc - 1 from hsc]
      have hpos : 0 < rc := hp
      change localPos (x.addr right) + 1 + (rc - 1) = localPos (x.addr right) + rc; omega
  have hsum : mergeSize y + 1 = mergeSize x := by
    unfold mergeSize; cases side
    · rw [show y.scalars lcount = lc - 1 from hsc, hpot rcount (by decide) (by decide)]
      have hpos : 0 < lc := hp; change lc - 1 + rc + 1 = lc + rc; omega
    · rw [show y.scalars rcount = rc - 1 from hsc, hpot lcount (by decide) (by decide)]
      have hpos : 0 < rc := hp; change lc + (rc - 1) + 1 = lc + rc; omega
  have hm : LocalMemoryFrame x y (localPos (x.addr out)) (localPos (y.addr out)) := by
    intro q hq
    have hr : q ≠ a := by
      rw [hout, ha] at hq; change q.val < a.val ∨ a.val + 1 ≤ q.val at hq
      intro hqa; subst q; omega
    rw [hyv, hyr, Function.update_of_ne hr, Function.update_of_ne hr]; exact ⟨rfl, rfl⟩
  refine ⟨y, hbz.seq (hbw.seq hby),
    ⟨⟨fun r hl hr hv' _ => hpot r (by cases side <;> assumption) hv',
      haddr _ (by cases side <;> decide) (by decide),
      haddr _ (by cases side <;> decide) (by decide),
      hls, hrs, by rw [hout]; omega, by rw [hout]; omega, hm⟩,
      hleft, hright, hout, ⟨a, k, by rw [ha]; rfl, rfl, by rw [hyv, Function.update_self],
        by rw [hyr, Function.update_self]⟩⟩⟩

private theorem LocalMergeContents.emit {keys : List ℕ} {base i : ℕ} {side : Bool}
    {L R U V emitted : List ℕ} {x y : MachineState (3 * keys.length)}
    (h : LocalMergeContents keys base L R emitted x) (he : LocalEmission x y side i)
    (hleft : LocalEntries x (localPos (y.addr left)) U)
    (hright : LocalEntries x (localPos (y.addr right)) V)
    (hl : localPos (y.addr left) + U.length = localPos (x.addr left) + L.length)
    (hr : localPos (y.addr right) + V.length = localPos (x.addr right) + R.length) :
    LocalMergeContents keys base U V (emitted ++ [i]) y := by
  have hlo := h.output_cursor
  have hout := he.out_cursor
  have hlc : y.scalars lcount = U.length := by
    have := he.frame.left_end; rw [h.left_count, ← hl] at this; exact Nat.add_left_cancel this
  have hrc : y.scalars rcount = V.length := by
    have := he.frame.right_end; rw [h.right_count, ← hr] at this; exact Nat.add_left_cancel this
  have htotal := he.frame.out_end
  rw [mergeSize, mergeSize, hlc, hrc, h.left_count, h.right_count] at htotal
  have hstepL : localPos (x.addr left) ≤ localPos (y.addr left) := by rw [he.left_cursor]; omega
  have hstepR : localPos (x.addr right) ≤ localPos (y.addr right) := by rw [he.right_cursor]; omega
  have hb : base ≤ localPos (x.addr out) := by rw [hlo]; omega
  have hend : localPos (y.addr out) ≤ localPos (x.addr out) + (L.length + R.length) := by omega
  obtain ⟨a, k, ha, hk, hv, hq⟩ := he.stored
  refine ⟨?_, h.keys_separate, ?_, ?_, ?_, ?_, hlc, hrc, h.left_lo.trans hstepL,
    h.right_lo.trans hstepR, ?_, ?_, htotal.symm ▸ h.output_room⟩
  · intro j
    have := j.isLt; have := h.keys_separate
    exact (he.frame.mem _ (Or.inl (by change j.val < localPos (x.addr out); omega))).1.trans
      (h.keys_mem j)
  · apply hleft.frame; intro p hp₁ hp₂; apply he.frame.mem
    rcases h.left_separate with h₁ | h₂
    · exact Or.inl (hp₂.trans_le (hl.trans_le (h₁.trans hb)))
    · exact Or.inr (hend.trans (h₂.trans (hstepL.trans hp₁)))
  · apply hright.frame; intro p hp₁ hp₂; apply he.frame.mem
    rcases h.right_separate with h₁ | h₂
    · exact Or.inl (hp₂.trans_le (hr.trans_le (h₁.trans hb)))
    · exact Or.inr (hend.trans (h₂.trans (hstepR.trans hp₁)))
  · rw [← hk]
    exact (h.output_entries.frame (fun a _ hlt =>
      he.frame.mem a (Or.inl (hlo.symm ▸ hlt)))).snoc (ha.trans hlo) (hv.trans hk.symm) hq
  · rw [hout, hlo, List.length_append, List.length_singleton, Nat.add_assoc]
  · rw [hl, htotal]; exact h.left_separate.imp_right (fun hs => hs.trans hstepL)
  · rw [hr, htotal]; exact h.right_separate.imp_right (fun hs => hs.trans hstepR)

private structure LocalMergeRead {cells : ℕ} (x y : MachineState cells) : Prop where
  scalar : ∀ j, j ≠ lvalue → j ≠ rvalue → y.scalars j = x.scalars j
  addr : ∀ j, j ≠ lkey → j ≠ rkey → y.addr j = x.addr j
  values : y.values = x.values
  refs : y.refs = x.refs

private theorem LocalMergeRead.trans {cells : ℕ} {x y z : MachineState cells}
    (hxy : LocalMergeRead x y) (hyz : LocalMergeRead y z) : LocalMergeRead x z :=
  ⟨fun j hj hk => (hyz.scalar j hj hk).trans (hxy.scalar j hj hk),
    fun j hj hk => (hyz.addr j hj hk).trans (hxy.addr j hj hk),
    hyz.values.trans hxy.values, hyz.refs.trans hxy.refs⟩

private theorem LocalMergeRead.frame {cells : ℕ} {x y : MachineState cells}
    (h : LocalMergeRead x y) : LocalMergeFrame x y := by
  have hl := h.addr left (by decide) (by decide)
  have hr := h.addr right (by decide) (by decide)
  have ho := h.addr out (by decide) (by decide)
  have hlc := h.scalar lcount (by decide) (by decide)
  have hrc := h.scalar rcount (by decide) (by decide)
  exact ⟨fun j _ _ hj hk => h.scalar j hj hk, h.addr _ (by decide) (by decide),
    h.addr _ (by decide) (by decide), by rw [hl, hlc], by rw [hr, hrc], by rw [ho],
    by rw [ho, mergeSize, hlc, hrc, mergeSize],
    fun i _ => by rw [h.values, h.refs]; exact ⟨rfl, rfl⟩⟩

private theorem LocalMergeRead.size {cells : ℕ} {x y : MachineState cells}
    (h : LocalMergeRead x y) : mergeSize y = mergeSize x := by
  unfold mergeSize
  rw [h.scalar lcount (by decide) (by decide), h.scalar rcount (by decide) (by decide)]

private theorem LocalMergeContents.read {keys : List ℕ} {base : ℕ}
    {L R emitted : List ℕ} {x y : MachineState (3 * keys.length)}
    (h : LocalMergeContents keys base L R emitted x) (hf : LocalMergeRead x y) :
    LocalMergeContents keys base L R emitted y := by
  have hl := hf.addr left (by decide) (by decide)
  have hr := hf.addr right (by decide) (by decide)
  have ho := hf.addr out (by decide) (by decide)
  have hlc := hf.scalar lcount (by decide) (by decide)
  have hrc := hf.scalar rcount (by decide) (by decide)
  have hm (a : Fin (3 * keys.length)) : y.values a = x.values a ∧ y.refs a = x.refs a := by
    rw [hf.values, hf.refs]; exact ⟨rfl, rfl⟩
  refine ⟨fun j => (hm _).1.trans (h.keys_mem j), h.keys_separate,
    hl.symm ▸ h.left_entries.frame (fun a _ _ => hm a),
    hr.symm ▸ h.right_entries.frame (fun a _ _ => hm a),
    h.output_entries.frame (fun a _ _ => hm a), ho.symm ▸ h.output_cursor,
    hlc.trans h.left_count, hrc.trans h.right_count, hl.symm ▸ h.left_lo, hr.symm ▸ h.right_lo,
    by rw [hl, ho]; exact h.left_separate, by rw [hr, ho]; exact h.right_separate,
    ho.symm ▸ h.output_room⟩

private theorem localLoadRef_frame {cells : ℕ} (x : MachineState cells) (head item : Fin 8)
    (hi : item = lkey ∨ item = rkey) :
    LocalMergeRead x ((Op.loadAddr item head).eval x) := by
  cases h : x.addr head with
  | none =>
    simp only [Op.eval, h, Option.elim_none]
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | some p =>
    simp only [Op.eval, h, Option.elim_some]
    exact ⟨fun _ _ _ => rfl, fun j h₁ h₂ =>
      Function.update_of_ne (hi.elim (· ▸ h₁) (· ▸ h₂)) _ _, rfl, rfl⟩

private theorem localLoadData_frame {cells : ℕ} (x : MachineState cells) (item : Fin 8)
    (r : Fin 11) (hr : r = lvalue ∨ r = rvalue) :
    LocalMergeRead x ((Op.loadData r item).eval x) := by
  cases h : x.addr item with
  | none =>
    simp only [Op.eval, h, Option.elim_none]
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | some p =>
    simp only [Op.eval, h, Option.elim_some]
    exact ⟨fun j h₁ h₂ => Function.update_of_ne (hr.elim (· ▸ h₁) (· ▸ h₂)) _ _,
      fun _ _ _ => rfl, rfl, rfl⟩

private theorem LocalKeyMem.getD {keys : List ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalKeyMem keys x) {a : Fin (3 * keys.length)} (ha : a.val < keys.length) :
    x.values a = keys.getD a.val 0 := by
  rw [List.getD_eq_getElem keys 0 ha]; exact h ⟨a.val, ha⟩

private theorem LocalEmission.decreases {cells : ℕ} {x y : MachineState cells}
    {side : Bool} {i : ℕ} (h : LocalEmission x y side i) : mergeSize y + 1 = mergeSize x := by
  have hs := h.frame.out_end; rw [h.out_cursor, Nat.add_assoc, Nat.add_comm 1] at hs
  exact Nat.add_left_cancel hs

private theorem localCompare_both {n : ℕ} {x : MachineState (3 * n)} {a ki kj : Fin (3 * n)}
    (hl : x.addr lkey = some ki) (hr : x.addr right = some a) (ha : n ≤ a.val)
    (hj : x.refs a = some kj) (h1 : x.scalars one = 1) :
    ∃ y, BothWithin n compareHeads x y 3 4 ∧ LocalMergeRead x y ∧
      y.addr lkey = some ki ∧ y.addr rkey = some kj ∧
      y.scalars lvalue = x.values ki ∧ y.scalars rvalue = x.values kj := by
  let a₁ := (Op.loadAddr rkey right).eval x
  let a₂ := (Op.loadData lvalue lkey).eval a₁
  let y := (Op.loadData rvalue rkey).eval a₂
  have hb₁ := both_loadAddr rkey right x hr ha h1
  have h₁ : a₁.addr lkey = some ki := by
    simp [a₁, Op.eval, hr, Function.update_of_ne (by decide : lkey ≠ rkey), hl]
  have h₂ : a₁.addr rkey = some kj := by simp [a₁, Op.eval, hr, hj]
  have hb₂ := both_loadData lvalue lkey a₁ h₁
  have h₃ : a₂.addr rkey = some kj := by simp [a₂, Op.eval, h₁, h₂]
  have hb₃ := both_loadData rvalue rkey a₂ h₃
  have hf := ((localLoadRef_frame x right rkey (Or.inr rfl)).trans
    (localLoadData_frame a₁ lkey lvalue (Or.inl rfl))).trans
    (localLoadData_frame a₂ rkey rvalue (Or.inr rfl))
  refine ⟨y, hb₁.seq (hb₂.seq hb₃), hf, ?_, ?_, ?_, ?_⟩
  · simp only [y, Op.eval, h₃, Option.elim_some]
    simp only [a₂, Op.eval, h₁, Option.elim_some]
  · simp only [y, Op.eval, h₃, Option.elim_some]
  · simp only [y, Op.eval, h₃, Option.elim_some,
      Function.update_of_ne (by decide : lvalue ≠ rvalue)]
    simp only [a₂, Op.eval, h₁, Option.elim_some, Function.update_self]
    simp only [a₁, Op.eval, hr, Option.elim_some]
  · simp only [y, Op.eval, h₃, Option.elim_some, Function.update_self]
    simp only [a₂, Op.eval, h₁, Option.elim_some]
    simp only [a₁, Op.eval, hr, Option.elim_some]

private theorem localEmitLeft_both {keys : List ℕ} {base i : ℕ}
    {L R emitted : List ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalMergeContents keys base (i :: L) R emitted x) {k : Fin (3 * keys.length)}
    (hk : x.addr lkey = some k) (hi : k.val = i) (h1 : x.scalars one = 1) (h2 : x.scalars two = 2) :
    ∃ y, BothWithin keys.length (emit left lkey lcount) x y 6 7 ∧ LocalEmission x y false i ∧
      LocalMergeContents keys base L R (emitted ++ [i]) y := by
  have hroom := h.output_room; simp only [List.length_cons] at hroom
  obtain ⟨a, ha, haval⟩ := localPos_some (show localPos (x.addr out) < 3 * keys.length by omega)
  have haLo : keys.length ≤ a.val := by rw [haval, h.output_cursor]; have := h.keys_separate; omega
  obtain ⟨p, _, hp, _, hv, _⟩ := h.left_entries.head
  have hpLo : keys.length ≤ p.val := by simpa [hp, localPos] using h.left_lo
  have hc : 0 < (x.scalars lcount : ℕ) := h.left_count.symm ▸ by simp
  have hle : x.scalars lcount ≤ 5 * keys.length + 2 := by
    rw [h.left_count]; simp only [List.length_cons]; omega
  obtain ⟨y, hy, he⟩ := localEmit_both false ha haLo hp hpLo hk (hv.trans hi.symm) h1 h2 hc hle
  rw [hi] at he
  have hL := he.left_cursor; have hR := he.right_cursor
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hL hR
  exact ⟨y, hy, he, h.emit he (hL.symm ▸ h.left_entries.tail) (hR.symm ▸ h.right_entries)
    (by rw [hL, List.length_cons]; omega) (by rw [hR])⟩

private theorem localEmitRight_both {keys : List ℕ} {base i : ℕ}
    {L R emitted : List ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalMergeContents keys base L (i :: R) emitted x) {k : Fin (3 * keys.length)}
    (hk : x.addr rkey = some k) (hi : k.val = i) (h1 : x.scalars one = 1) (h2 : x.scalars two = 2) :
    ∃ y, BothWithin keys.length (emit right rkey rcount) x y 6 7 ∧ LocalEmission x y true i ∧
      LocalMergeContents keys base L R (emitted ++ [i]) y := by
  have hroom := h.output_room; simp only [List.length_cons] at hroom
  obtain ⟨a, ha, haval⟩ := localPos_some (show localPos (x.addr out) < 3 * keys.length by omega)
  have haLo : keys.length ≤ a.val := by rw [haval, h.output_cursor]; have := h.keys_separate; omega
  obtain ⟨p, _, hp, _, hv, _⟩ := h.right_entries.head
  have hpLo : keys.length ≤ p.val := by simpa [hp, localPos] using h.right_lo
  have hc : 0 < (x.scalars rcount : ℕ) := h.right_count.symm ▸ by simp
  have hle : x.scalars rcount ≤ 5 * keys.length + 2 := by
    rw [h.right_count]; simp only [List.length_cons]; omega
  obtain ⟨y, hy, he⟩ := localEmit_both true ha haLo hp hpLo hk (hv.trans hi.symm) h1 h2 hc hle
  rw [hi] at he
  have hL := he.left_cursor; have hR := he.right_cursor
  simp only [ite_true, Nat.add_zero] at hL hR
  exact ⟨y, hy, he, h.emit he (hL.symm ▸ h.left_entries) (hR.symm ▸ h.right_entries.tail)
    (by rw [hL]) (by rw [hR, List.length_cons]; omega)⟩

private abbrev localKeyLE (keys : List ℕ) (a b : ℕ) : Bool :=
  decide (keys.getD a 0 ≤ keys.getD b 0)

private structure LocalMergeModel (keys : List ℕ) (base : ℕ) (goal : List ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  runs : ∃ L R emitted, LocalMergeContents keys base L R emitted x ∧
    emitted ++ List.merge L R (localKeyLE keys) = goal

private theorem localMergeStep_both {keys : List ℕ} {base : ℕ}
    {goal : List ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalMergeModel keys base goal x) (hindex : ∀ i ∈ goal, i < keys.length)
    (hz : x.scalars zero = 0) (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hp : 0 < x.scalars lcount) :
    ∃ y, BothWithin keys.length mergeStep x y 13 16 ∧ LocalMergeFrame x y ∧
      mergeSize y + 1 = mergeSize x ∧ LocalMergeModel keys base goal y := by
  obtain ⟨L, R, emitted, hc, he⟩ := h.runs
  cases L with
  | nil => exact (Nat.lt_irrefl _ (hc.left_count ▸ hp)).elim
  | cons i L =>
    obtain ⟨p, ki, hpi, hki, _, hri⟩ := hc.left_entries.head
    have hpLo : keys.length ≤ p.val := by simpa [hpi, localPos] using hc.left_lo
    let a := (Op.loadAddr lkey left).eval x
    have ha := both_loadAddr lkey left x hpi hpLo ho
    have haf := localLoadRef_frame x left lkey (Or.inl rfl)
    have hca := hc.read haf
    have haz : a.scalars zero = 0 := (haf.scalar zero (by decide) (by decide)).trans hz
    have hao : a.scalars one = 1 := (haf.scalar one (by decide) (by decide)).trans ho
    have hat : a.scalars two = 2 := (haf.scalar two (by decide) (by decide)).trans ht
    have hai : a.addr lkey = some ki := by simp [a, Op.eval, hpi, hri]
    cases R with
    | nil =>
      obtain ⟨y, hy, hyf, hout⟩ := localEmitLeft_both hca hai hki hao hat
      have hnt : ¬a.scalars zero < a.scalars rcount := by rw [haz, hca.right_count]; simp
      refine ⟨y, (ha.seq (BothWithin.branch_neg hnt hy)).mono (by decide) (by decide),
        haf.frame.trans hyf.frame, hyf.decreases.trans haf.size,
        ⟨L, [], emitted ++ [i], hout, by simpa [List.append_assoc] using he⟩⟩
    | cons j R =>
      have hmem (u : ℕ) (hu : u ∈ (i :: L) ++ (j :: R)) : u < keys.length :=
        hindex u (he ▸ List.mem_append_right _ ((List.merge_perm_append _).symm.subset hu))
      have hi := hmem i (List.mem_append_left _ List.mem_cons_self)
      have hj := hmem j (List.mem_append_right _ List.mem_cons_self)
      have htest : a.scalars zero < a.scalars rcount := by rw [haz, hca.right_count]; simp
      obtain ⟨q, kj, hqj, hkj, _, hrj⟩ := hca.right_entries.head
      have hqLo : keys.length ≤ q.val := by simpa [hqj, localPos] using hca.right_lo
      obtain ⟨b, hb, hbf, hbi, hbj, hbl, hbr⟩ := localCompare_both hai hqj hqLo hrj hao
      have hcb := hca.read hbf
      have hbo : b.scalars one = 1 := (hbf.scalar one (by decide) (by decide)).trans hao
      have hbt : b.scalars two = 2 := (hbf.scalar two (by decide) (by decide)).trans hat
      have hleft : b.scalars lvalue = keys.getD i 0 := by
        rw [hbl, hca.keys_mem.getD (hki.symm ▸ hi), hki]
      have hright : b.scalars rvalue = keys.getD j 0 := by
        rw [hbr, hca.keys_mem.getD (hkj.symm ▸ hj), hkj]
      by_cases hcmp : keys.getD j 0 < keys.getD i 0
      · obtain ⟨y, hy, hyf, hout⟩ := localEmitRight_both hcb hbj hkj hbo hbt
        have hbtest : b.scalars rvalue < b.scalars lvalue := by rwa [hleft, hright]
        refine ⟨y, (ha.seq (BothWithin.branch_pos htest
          (hb.seq (BothWithin.branch_pos hbtest hy)))).mono (by decide) (by decide),
          (haf.trans hbf).frame.trans hyf.frame, hyf.decreases.trans (haf.trans hbf).size,
          ⟨i :: L, R, emitted ++ [j], hout, ?_⟩⟩
        rw [List.cons_merge_cons] at he
        simpa only [localKeyLE, decide_eq_false (Nat.not_le_of_gt hcmp), Bool.false_eq_true,
          ite_false, List.append_assoc, List.singleton_append] using he
      · obtain ⟨y, hy, hyf, hout⟩ := localEmitLeft_both hcb hbi hki hbo hbt
        have hbtest : ¬b.scalars rvalue < b.scalars lvalue := by rwa [hleft, hright]
        refine ⟨y, ha.seq (BothWithin.branch_pos htest
          (hb.seq (BothWithin.branch_neg hbtest hy))),
          (haf.trans hbf).frame.trans hyf.frame, hyf.decreases.trans (haf.trans hbf).size,
          ⟨L, j :: R, emitted ++ [i], hout, ?_⟩⟩
        rw [List.cons_merge_cons] at he
        simpa only [localKeyLE, decide_eq_true (Nat.le_of_not_gt hcmp), ite_true,
          List.append_assoc, List.singleton_append] using he

private theorem localDrainStep_both {keys : List ℕ} {base : ℕ}
    {goal : List ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalMergeModel keys base goal x) (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hl : x.scalars lcount = 0) (hp : 0 < x.scalars rcount) :
    ∃ y, BothWithin keys.length drainRight x y 7 9 ∧ LocalMergeFrame x y ∧
      mergeSize y + 1 = mergeSize x ∧ y.scalars lcount = 0 ∧ LocalMergeModel keys base goal y := by
  obtain ⟨L, R, emitted, hc, he⟩ := h.runs
  obtain rfl : L = [] := List.length_eq_zero_iff.mp (hc.left_count.symm.trans hl)
  cases R with
  | nil => exact (Nat.lt_irrefl _ (hc.right_count ▸ hp)).elim
  | cons j R =>
    obtain ⟨p, ki, hpi, hki, _, hri⟩ := hc.right_entries.head
    have hpLo : keys.length ≤ p.val := by simpa [hpi, localPos] using hc.right_lo
    let a := (Op.loadAddr rkey right).eval x
    have ha := both_loadAddr rkey right x hpi hpLo ho
    have haf := localLoadRef_frame x right rkey (Or.inr rfl)
    have hca := hc.read haf
    have hao : a.scalars one = 1 := (haf.scalar one (by decide) (by decide)).trans ho
    have hat : a.scalars two = 2 := (haf.scalar two (by decide) (by decide)).trans ht
    have hai : a.addr rkey = some ki := by simp [a, Op.eval, hpi, hri]
    obtain ⟨y, hy, hyf, hout⟩ := localEmitRight_both hca hai hki hao hat
    refine ⟨y, ha.seq hy, haf.frame.trans hyf.frame, hyf.decreases.trans haf.size,
      hout.left_count, ⟨[], R, emitted ++ [j], hout, by simpa [List.append_assoc] using he⟩⟩

private theorem localMergeLoop_both {n : ℕ} (counter : Fin 11) (body : SortCode)
    (P : MachineState (3 * n) → Prop)
    (step : ∀ x, P x → x.scalars one = 1 → x.scalars two = 2 → 0 < x.scalars counter →
      ∃ y, BothWithin n body x y 13 16 ∧ LocalMergeFrame x y ∧
        mergeSize y + 1 = mergeSize x ∧ P y)
    (x : MachineState (3 * n)) (h1 : x.scalars one = 1) (h2 : x.scalars two = 2) (hx : P x) :
    ∃ y tL tW, BothWithin n (.loopUntil (less counter one) body) x y tL tW ∧
      LocalMergeFrame x y ∧ y.scalars counter = 0 ∧
      tL + 15 * mergeSize y ≤ 15 * mergeSize x + 1 ∧
      tW + 18 * mergeSize y ≤ 18 * mergeSize x + 1 ∧ P y := by
  induction hn : mergeSize x using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    by_cases hy : (x.scalars counter : ℕ) = 0
    · exact ⟨x, 1, 1, BothWithin.loopUntil_exit (by rw [hy, h1]; decide),
        LocalMergeFrame.refl x, hy, by omega, by omega, hx⟩
    · have hpos := Nat.pos_of_ne_zero hy
      have ht : ¬x.scalars counter < x.scalars one := by rw [h1]; exact Nat.not_lt_of_ge hpos
      obtain ⟨y, hy, hxy, hdecr, hyp⟩ := step x hx h1 h2 hpos
      have ho := (hxy.scalars one (by decide) (by decide) (by decide) (by decide)).trans h1
      have ht2 := (hxy.scalars two (by decide) (by decide) (by decide) (by decide)).trans h2
      obtain ⟨z, tL, tW, hz, hyz, hstop, htL, htW, hzp⟩ :=
        ih (mergeSize y) (by omega) y ho ht2 hyp rfl
      exact ⟨z, 13 + tL + 2, 16 + tW + 2, BothWithin.loopUntil_iter ht hy hz, hxy.trans hyz,
        hstop, by omega, by omega, hzp⟩

private theorem localMergeSuffix_both {keys : List ℕ} {base : ℕ}
    {L R emitted : List ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalMergeContents keys base L R emitted x)
    (hindex : ∀ i ∈ emitted ++ (L ++ R), i < keys.length)
    (hz : x.scalars zero = 0) (ho : x.scalars one = 1) (ht : x.scalars two = 2) :
    ∃ y, BothWithin keys.length ((.loopUntil (less lcount one) mergeStep ▷
        .loopUntil (less rcount one) drainRight) ▷ copyRef left right)
        x y (15 * (L.length + R.length) + 3) (18 * (L.length + R.length) + 3) ∧
      LocalKeyMem keys y ∧ LocalEntries y base (emitted ++ List.merge L R (localKeyLE keys)) ∧
      localPos (y.addr left) = localPos (x.addr right) + R.length ∧
      localPos (y.addr out) = localPos (x.addr out) + (L.length + R.length) ∧
      LocalMemoryFrame x y (localPos (x.addr out)) (localPos (y.addr out)) ∧
      mergeFrame x y ∧ y.addr src = x.addr src ∧ y.addr dst = x.addr dst := by
  let goal := emitted ++ List.merge L R (localKeyLE keys)
  have hgoal : ∀ i ∈ goal, i < keys.length := fun i hi =>
    hindex i ((List.Perm.append_left emitted (List.merge_perm_append _)).subset hi)
  obtain ⟨a, tL₁, tW₁, ha, hxa, hla, htL₁, htW₁, hpa⟩ :=
    localMergeLoop_both lcount mergeStep
      (fun z => z.scalars zero = 0 ∧ LocalMergeModel keys base goal z)
      (fun _ hy hone htwo hp => by
        obtain ⟨z, hz', hf, hd, hm⟩ := localMergeStep_both hy.2 hgoal hy.1 hone htwo hp
        exact ⟨z, hz', hf, hd,
          (hf.scalars zero (by decide) (by decide) (by decide) (by decide)).trans hy.1, hm⟩)
      x ho ht ⟨hz, ⟨L, R, emitted, h, rfl⟩⟩
  have hao := (hxa.scalars one (by decide) (by decide) (by decide) (by decide)).trans ho
  have hat := (hxa.scalars two (by decide) (by decide) (by decide) (by decide)).trans ht
  obtain ⟨b, tL₂, tW₂, hb, hab, hrb, htL₂, htW₂, hpb⟩ :=
    localMergeLoop_both rcount drainRight
      (fun z => z.scalars lcount = 0 ∧ LocalMergeModel keys base goal z)
      (fun _ hy hone htwo hp => by
        obtain ⟨z, hz', hf, hd, hl, hm⟩ := localDrainStep_both hy.2 hone htwo hy.1 hp
        exact ⟨z, hz'.mono (by decide) (by decide), hf, hd, hl, hm⟩)
      a hao hat ⟨hla, hpa.2⟩
  obtain ⟨L', R', emitted', hc, he⟩ := hpb.2.runs
  obtain rfl : L' = [] := List.length_eq_zero_iff.mp (hc.left_count.symm.trans hpb.1)
  obtain rfl : R' = [] := List.length_eq_zero_iff.mp (hc.right_count.symm.trans hrb)
  have hout : emitted' = goal := by simpa using he
  have hin : mergeSize x = L.length + R.length := by rw [mergeSize, h.left_count, h.right_count]
  have hfin : mergeSize b = 0 := by simp [mergeSize, hpb.1, hrb]
  let y := (Op.copyAddr left right).eval b
  have hbframe := hxa.trans hab
  have hyl : y.addr left = b.addr right := by simp [y, Op.eval]
  have hyo : y.addr out = b.addr out := by simp [y, Op.eval, show out ≠ left by decide]
  have hys : y.addr src = b.addr src := by simp [y, Op.eval, show src ≠ left by decide]
  have hyd : y.addr dst = b.addr dst := by simp [y, Op.eval, show dst ≠ left by decide]
  refine ⟨y, ((ha.seq hb).seq (both_copyAddr left right b)).mono (by omega) (by omega),
    hc.keys_mem, ?_, ?_, ?_, hyo.symm ▸ hbframe.mem,
    hbframe.scalars, hys.trans hbframe.src, hyd.trans hbframe.dst⟩
  · rw [← show emitted' = emitted ++ List.merge L R (localKeyLE keys) from hout]
    exact hc.output_entries
  · rw [hyl]; simpa only [hrb, h.right_count, Nat.add_zero] using hbframe.right_end
  · rw [hyo]; simpa only [hfin, hin, Nat.add_zero] using hbframe.out_end

private structure LocalPairSetup {cells : ℕ} (x e : MachineState cells) : Prop where
  lcount_eq : e.scalars lcount = min (x.scalars remain : ℕ) (x.scalars width)
  rcount_eq : e.scalars rcount = min ((x.scalars remain : ℕ) - e.scalars lcount) (x.scalars width)
  remain_eq : e.scalars remain = (x.scalars remain : ℕ) - 2 * x.scalars width
  scalars : ∀ i, i ≠ lcount → i ≠ rcount → i ≠ remain → i ≠ walk → e.scalars i = x.scalars i
  addr : ∀ i, i ≠ right → e.addr i = x.addr i
  right_addr : localPos (e.addr right) = localPos (x.addr left) + e.scalars lcount
  values : e.values = x.values
  refs : e.refs = x.refs

private theorem preparePair_both {n : ℕ} (x : MachineState (3 * n))
    (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hrem : x.scalars remain ≤ 5 * n + 2)
    (hlo : n ≤ localPos (x.addr left))
    (hhi : localPos (x.addr left) + min (x.scalars remain : ℕ) (x.scalars width) ≤ 3 * n) :
    ∃ e, BothWithin n preparePair x e
        (4 * min (x.scalars remain : ℕ) (x.scalars width) + 11)
        (4 * min (x.scalars remain : ℕ) (x.scalars width) + 11) ∧
      LocalPairSetup x e := by
  obtain ⟨a, ha, hal, har, hfa, haa, hav, harf⟩ := takeRun_both (count := lcount) x (by decide) hrem
  obtain ⟨b, hb, hbr, hbm, hfb, hba, hbv, hbrf⟩ := takeRun_both (count := rcount) a (by decide)
    (by rw [har]; exact (Nat.sub_le _ _).trans hrem)
  have hab (i : Fin 11) (hl : i ≠ lcount) (hr : i ≠ rcount) (hm : i ≠ remain) :
      b.scalars i = x.scalars i := (hfb i hr hm).trans (hfa i hl hm)
  let c := (Op.copyAddr right left).eval b
  let d := (Op.copyData walk lcount).eval c
  have hdc (i : Fin 11) (hi : i ≠ walk) : d.scalars i = b.scalars i := by simp [d, c, Op.eval, hi]
  have hdwalk : d.scalars walk = b.scalars lcount := by simp [d, c, Op.eval]
  have hbl := (hfb lcount (by decide) (by decide)).trans hal
  have hdAddr : d.addr right = x.addr left := by simp [d, c, Op.eval, hba, haa]
  obtain ⟨e, he, hef, heAddr, heValues, heRefs, hePos⟩ := walk_both d
    ((hdc one (by decide)).trans ((hab one (by decide) (by decide) (by decide)).trans ho))
    ((hdc two (by decide)).trans ((hab two (by decide) (by decide) (by decide)).trans ht))
    (by rw [hdAddr]; exact hlo) (by rw [hdAddr, hdwalk, hbl]; exact hhi)
  have heq (i : Fin 11) (hi : i ≠ walk) : e.scalars i = b.scalars i := (hef i hi).trans (hdc i hi)
  have heL := (heq lcount (by decide)).trans hbl
  refine ⟨e,
    (ha.seq (hb.seq ((both_copyAddr right left b).seq ((both_copyData walk lcount c).seq he)))).mono
      (by rw [hdwalk, hbl]; omega) (by rw [hdwalk, hbl]; omega),
    ⟨heL, ?_, ?_, fun i hl hr hm hw => (heq i hw).trans (hab i hl hr hm), ?_,
      by rw [hePos, hdAddr, hdwalk, hbl, heL],
      heValues.trans (hbv.trans hav), heRefs.trans (hbrf.trans harf)⟩⟩
  · rw [heq rcount (by decide), hbr, hfa width (by decide) (by decide), heL, har]
    let r : ℕ := x.scalars remain; let w : ℕ := x.scalars width
    change min (r - w) w = min (r - min r w) w; omega
  · rw [heq remain (by decide), hbm, har, hfa width (by decide) (by decide), Nat.sub_sub, two_mul]
  · intro i hi
    have h : d.addr i = b.addr i := by simp [d, c, Op.eval, Function.update_of_ne hi]
    exact (heAddr i hi).trans (h.trans (congrFun (hba.trans haa) i))

private def passFrame {cells : ℕ} (x y : MachineState cells) : Prop :=
  y.scalars zero = x.scalars zero ∧ y.scalars one = x.scalars one ∧
    y.scalars two = x.scalars two ∧ y.scalars len = x.scalars len ∧
    y.scalars width = x.scalars width

private theorem passFrame_trans {cells : ℕ} {x y z : MachineState cells}
    (hxy : passFrame x y) (hyz : passFrame y z) : passFrame x z :=
  ⟨hyz.1.trans hxy.1, hyz.2.1.trans hxy.2.1, hyz.2.2.1.trans hxy.2.2.1,
    hyz.2.2.2.1.trans hxy.2.2.2.1, hyz.2.2.2.2.trans hxy.2.2.2.2⟩

private structure LocalPairContents (keys : List ℕ) (base : ℕ) (L R emitted : List ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  keys_mem : LocalKeyMem keys x
  keys_separate : keys.length ≤ base
  left_entries : LocalEntries x (localPos (x.addr left)) L
  right_entries : LocalEntries x (localPos (x.addr left) + L.length) R
  output_entries : LocalEntries x base emitted
  output_cursor : localPos (x.addr out) = base + emitted.length
  left_lo : keys.length ≤ localPos (x.addr left)
  left_length : L.length = min (x.scalars remain : ℕ) (x.scalars width)
  right_length : R.length = min ((x.scalars remain : ℕ) - L.length) (x.scalars width)
  source_room : localPos (x.addr left) + (L.length + R.length) ≤ 3 * keys.length
  output_room : localPos (x.addr out) + (L.length + R.length) ≤ 3 * keys.length
  separate : localPos (x.addr left) + (L.length + R.length) ≤ base ∨
    localPos (x.addr out) + (L.length + R.length) ≤ localPos (x.addr left)
  indices : ∀ i ∈ emitted ++ (L ++ R), i < keys.length

private structure LocalPairOutput (keys : List ℕ) (base : ℕ) (L R emitted : List ℕ)
    (x y : MachineState (3 * keys.length)) : Prop where
  keys_mem : LocalKeyMem keys y
  output : LocalEntries y base (emitted ++ List.merge L R (localKeyLE keys))
  left_cursor : localPos (y.addr left) = localPos (x.addr left) + (L.length + R.length)
  out_cursor : localPos (y.addr out) = localPos (x.addr out) + (L.length + R.length)
  source : y.addr src = x.addr src
  destination : y.addr dst = x.addr dst
  memory : LocalMemoryFrame x y (localPos (x.addr out)) (localPos (y.addr out))
  frame : passFrame x y
  remain_eq : y.scalars remain = (x.scalars remain : ℕ) - 2 * x.scalars width

private theorem mergePair_both {keys : List ℕ} {base : ℕ} {L R emitted : List ℕ}
    {x : MachineState (3 * keys.length)}
    (hx : LocalPairContents keys base L R emitted x)
    (hzero : x.scalars zero = 0) (hone : x.scalars one = 1) (htwo : x.scalars two = 2)
    (hrem : x.scalars remain ≤ 5 * keys.length + 2) :
    ∃ y, BothWithin keys.length mergePair x y
        (19 * min (x.scalars remain : ℕ) (2 * x.scalars width) + 14)
        (22 * min (x.scalars remain : ℕ) (2 * x.scalars width) + 14) ∧
      LocalPairOutput keys base L R emitted x y := by
  obtain ⟨e, he, hs⟩ := preparePair_both x hone htwo hrem hx.left_lo
    (by rw [← hx.left_length]; have := hx.source_room; omega)
  have hleft : localPos (e.addr left) = localPos (x.addr left) := by rw [hs.addr left (by decide)]
  have hout : localPos (e.addr out) = localPos (x.addr out) := by rw [hs.addr out (by decide)]
  have hcntL := hs.lcount_eq.trans hx.left_length.symm
  have hcntR : e.scalars rcount = R.length := by rw [hs.rcount_eq, hcntL, ← hx.right_length]
  have hright : localPos (e.addr right) = localPos (x.addr left) + L.length := by
    rw [hs.right_addr, hcntL]
  have frame (i : Fin (3 * keys.length)) : e.values i = x.values i ∧ e.refs i = x.refs i :=
    ⟨congrFun hs.values i, congrFun hs.refs i⟩
  have hm : LocalMergeContents keys base L R emitted e :=
    ⟨fun i => (frame _).1.trans (hx.keys_mem i), hx.keys_separate,
      hleft.symm ▸ hx.left_entries.frame (fun a _ _ => frame a),
      hright.symm ▸ hx.right_entries.frame (fun a _ _ => frame a),
      hx.output_entries.frame (fun a _ _ => frame a), hout.trans hx.output_cursor,
      hcntL, hcntR, hleft.symm ▸ hx.left_lo, by rw [hright]; have := hx.left_lo; omega,
      by rw [hleft, hout]; have := hx.separate; omega,
      by rw [hright, hout]; have := hx.separate; omega, hout.symm ▸ hx.output_room⟩
  have hsc (r : Fin 11) (h1 : r ≠ lcount) (h2 : r ≠ rcount) (h3 : r ≠ remain) (h4 : r ≠ walk) :
      e.scalars r = x.scalars r := hs.scalars r h1 h2 h3 h4
  obtain ⟨y, hy, hk, hp, hl, hyo, hmem, hmf, hys, hyd⟩ := localMergeSuffix_both hm hx.indices
    ((hsc zero (by decide) (by decide) (by decide) (by decide)).trans hzero)
    ((hsc one (by decide) (by decide) (by decide) (by decide)).trans hone)
    ((hsc two (by decide) (by decide) (by decide) (by decide)).trans htwo)
  have hsum : L.length + R.length = min (x.scalars remain : ℕ) (2 * x.scalars width) := by
    rw [hx.left_length, hx.right_length, hx.left_length]
    let r : ℕ := x.scalars remain; let w : ℕ := x.scalars width
    change min r w + min (r - min r w) w = min r (2 * w); omega
  have hpf (r : Fin 11) (h1 : r ≠ lcount) (h2 : r ≠ rcount) (h3 : r ≠ lvalue) (h4 : r ≠ rvalue)
      (h5 : r ≠ remain) (h6 : r ≠ walk) : y.scalars r = x.scalars r :=
    (hmf r h1 h2 h3 h4).trans (hsc r h1 h2 h5 h6)
  refine ⟨y, (he.seq hy).mono (by rw [hsum]; omega) (by rw [hsum]; omega),
    ⟨hk, hp, by rw [hl, hright]; omega, hyo.trans (by rw [hout]),
      hys.trans (hs.addr src (by decide)), hyd.trans (hs.addr dst (by decide)),
      fun i hi =>
        let hh := hmem i (by rw [hout]; exact hi)
        ⟨hh.1.trans (frame i).1, hh.2.trans (frame i).2⟩,
      ⟨hpf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hpf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hpf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hpf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hpf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      (hmf remain (by decide) (by decide) (by decide) (by decide)).trans hs.remain_eq⟩⟩

-- Each pair takes up to two runs of width w, including a possibly partial last pair.
private def pairs (r w : ℕ) : ℕ :=
  if r = 0 then 0 else (r - 1) / (2 * w) + 1

private theorem pairs_step {r w : ℕ} (hr : 0 < r) (hw : 0 < w) :
    pairs r w = pairs (r - 2 * w) w + 1 := by
  by_cases h : r ≤ 2 * w
  · have hdiv : (r - 1) / (2 * w) = 0 := Nat.div_eq_of_lt (by omega)
    simp [pairs, hr.ne', Nat.sub_eq_zero_of_le h, hdiv]
  · have hrest : 0 < r - 2 * w := by omega
    have he : r - 1 = (r - 2 * w - 1) + 2 * w := by omega
    unfold pairs
    rw [ite_eq_right hr.ne', ite_eq_right hrest.ne', he, Nat.add_div_right _ (by omega)]

private def localBuffers (n : ℕ) (x : MachineState (3 * n)) : Prop :=
  (localPos (x.addr src) = n ∧ localPos (x.addr dst) = 2 * n) ∨
    (localPos (x.addr src) = 2 * n ∧ localPos (x.addr dst) = n)

private structure LocalPassModel (keys source : List ℕ) (W : ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  keys_mem : LocalKeyMem keys x
  buffers : localBuffers keys.length x
  input : LocalEntries x (localPos (x.addr src)) source
  source_length : source.length = keys.length
  source_indices : ∀ i ∈ source, i < keys.length
  width_eq : x.scalars width = W
  progress : ∃ emitted q,
    LocalEntries x (localPos (x.addr dst)) emitted ∧
    emitted.length + x.scalars remain = keys.length ∧
    emitted.length = min keys.length (q * (2 * W)) ∧
    localPos (x.addr left) = localPos (x.addr src) + emitted.length ∧
    localPos (x.addr out) = localPos (x.addr dst) + emitted.length ∧
    StableMergePrefix keys source (2 * W) emitted.length emitted

private theorem passPair_indices {keys source emitted : List ℕ} {m l r width : ℕ}
    (h : StableMergePrefix keys source width m emitted) :
    (emitted ++ (source.drop m).take l ++ (source.drop (m + l)).take r).Subset source := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_of_mem_take (h.perm.subset hi)
    · exact List.mem_of_mem_drop (List.mem_of_mem_take hi)
  · exact List.mem_of_mem_drop (List.mem_of_mem_take hi)

private theorem localPassModel_step
    {keys source : List ℕ} {W : ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalPassModel keys source W x)
    (hz : x.scalars zero = 0) (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hr : 0 < x.scalars remain) (hstable : StableRuns keys W source) :
    ∃ y, BothWithin keys.length mergePair x y
        (19 * min (x.scalars remain : ℕ) (2 * W) + 14)
        (22 * min (x.scalars remain : ℕ) (2 * W) + 14) ∧
      LocalPassModel keys source W y ∧ passFrame x y ∧
      y.scalars remain = (x.scalars remain : ℕ) - 2 * W := by
  obtain ⟨emitted, q, hem, hlen, hq, hleft, hout, hprefix⟩ := h.progress
  let n := keys.length
  let m := emitted.length
  let r : ℕ := x.scalars remain
  let l := min r W
  let b := min (r - l) W
  let L := (source.drop m).take l
  let R := (source.drop (m + l)).take b
  let tail := List.merge L R (localKeyLE keys)
  have hcl : L.length = l := by simp [L, List.length_take, List.length_drop, h.source_length]; omega
  have hcr : R.length = b := by simp [R, List.length_take, List.length_drop, h.source_length]; omega
  have hpair : l + b = min r (2 * W) := by dsimp [l, b]; omega
  have hb := h.buffers
  have hpairContents : LocalPairContents keys (localPos (x.addr dst)) L R emitted x :=
    ⟨h.keys_mem, by unfold localBuffers at hb; omega,
      hleft.symm ▸ localEntries_slice h.input m l,
      by rw [hleft, hcl, Nat.add_assoc]; exact localEntries_slice h.input (m + l) b,
      hem, hout, by rw [hleft]; unfold localBuffers at hb; omega,
      by rw [hcl, h.width_eq], by rw [hcr, hcl, h.width_eq],
      by rw [hcl, hcr, hleft]; unfold localBuffers at hb; omega,
      by rw [hcl, hcr, hout]; unfold localBuffers at hb; omega,
      by rw [hcl, hcr, hleft, hout]; unfold localBuffers at hb; omega,
      fun i hi => h.source_indices i (passPair_indices (l := l) (r := b) hprefix
        (by simpa only [List.append_assoc] using hi))⟩
  obtain ⟨y, hy, hp⟩ := mergePair_both hpairContents hz ho ht (by change r ≤ _; omega)
  have hslen : tail.length = l + b := by
    rw [show tail.length = (L ++ R).length from (List.merge_perm_append _).length_eq,
      List.length_append, hcl, hcr]
  have hm : m = q * (2 * W) := by
    have hq' : m = min n (q * (2 * W)) := hq
    have hlen' : m + r = n := hlen
    have hr' : 0 < r := hr
    omega
  have hnewlen : (emitted ++ tail).length = m + l + b := by rw [List.length_append, hslen]; omega
  have hnewq : (emitted ++ tail).length = min n ((q + 1) * (2 * W)) := by
    rw [hnewlen, Nat.add_assoc m l b, hpair, Nat.add_mul, ← hm, Nat.one_mul]; omega
  have hpre : StableMergePrefix keys source (2 * W) (m + l + b) (emitted ++ tail) := by
    apply stableMergePrefix_step h.source_length hstable hprefix hm (mid := m + l)
    · omega
    · omega
    · simp only [tail, L, R, m, Nat.add_sub_cancel_left]
  have hlOut := hp.out_cursor; rw [hcl, hcr, hout] at hlOut
  have hlLeft := hp.left_cursor; rw [hcl, hcr, hleft] at hlLeft
  refine ⟨y, h.width_eq ▸ hy,
    ⟨hp.keys_mem, by simpa only [localBuffers, hp.source, hp.destination] using hb,
      ?_, h.source_length, h.source_indices, hp.frame.2.2.2.2.trans h.width_eq,
      ⟨emitted ++ tail, q + 1, hp.destination.symm ▸ hp.output, ?_, hnewq,
        by rw [hp.source, hnewlen, hlLeft]; omega,
        by rw [hp.destination, hnewlen, hlOut]; omega, hnewlen.symm ▸ hpre⟩⟩,
    hp.frame, h.width_eq ▸ hp.remain_eq⟩
  · rw [hp.source]
    intro j hj
    obtain ⟨a, k, ha, hk, hv, href⟩ := h.input j hj
    have hjn : j < keys.length := hj.trans_le h.source_length.le
    have hmem := hp.memory a (by rw [hout, hlOut]; unfold localBuffers at hb; omega)
    exact ⟨a, k, ha, hk, hmem.1.trans hv, hmem.2.trans href⟩
  · rw [hp.remain_eq, h.width_eq, hnewlen, Nat.add_assoc m l b, hpair]
    change m + min r (2 * W) + (r - 2 * W) = n; omega

private structure LocalSortContents (keys : List ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  keys_mem : LocalKeyMem keys x
  buffers : localBuffers keys.length x
  entries : ∃ indices,
    LocalEntries x (localPos (x.addr src)) indices ∧
    indices.Perm (List.range keys.length) ∧
    StableRuns keys (x.scalars width) indices

private theorem mergePass_both {keys : List ℕ} {x : MachineState (3 * keys.length)}
    (hi : LocalSortContents keys x) (hl : x.scalars len = keys.length)
    (hz : x.scalars zero = 0) (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hw : 0 < x.scalars width) (hwn : x.scalars width < keys.length) :
    ∃ y, BothWithin keys.length mergePass x y
        (19 * keys.length + 16 * pairs keys.length (x.scalars width) + 8)
        (22 * keys.length + 16 * pairs keys.length (x.scalars width) + 8) ∧
      LocalSortContents keys y ∧ y.scalars zero = 0 ∧ y.scalars one = 1 ∧
      y.scalars two = 2 ∧ y.scalars len = keys.length ∧
      y.scalars width = 2 * (x.scalars width : ℕ) := by
  obtain ⟨source, hse, hperm, hstable⟩ := hi.entries
  let W : ℕ := x.scalars width
  let a := (Op.copyData remain len).eval x
  let b := (Op.copyAddr left src).eval a
  let c := (Op.copyAddr out dst).eval b
  have hc (r : Fin 11) (hr : r ≠ remain) : c.scalars r = x.scalars r := Function.update_of_ne hr _ _
  have hcr : c.scalars remain = keys.length := by simp [c, b, a, Op.eval, hl]
  have hs : c.addr src = x.addr src := by
    simp [c, b, a, Op.eval, show src ≠ left by decide, show src ≠ out by decide]
  have hd' : c.addr dst = x.addr dst := by
    simp [c, b, a, Op.eval, show dst ≠ left by decide, show dst ≠ out by decide]
  have hcl : c.addr left = x.addr src := by simp [c, b, a, Op.eval, show left ≠ out by decide]
  have hco : c.addr out = x.addr dst := rfl
  have hmodel : LocalPassModel keys source W c :=
    ⟨hi.keys_mem, by simpa only [localBuffers, hs, hd'] using hi.buffers, hs.symm ▸ hse,
      by simpa using hperm.length_eq, fun i hi => List.mem_range.mp (hperm.subset hi),
      hc width (by decide), ⟨[], 0, fun _ hj => by simp at hj, by simp [hcr], by simp,
        by simp [hcl, hs], by simp [hco, hd'], stableMergePrefix_empty keys source _⟩⟩
  let Inv (z : MachineState (3 * keys.length)) :=
    LocalPassModel keys source W z ∧ passFrame c z
  have hcz : c.scalars zero = 0 := (hc zero (by decide)).trans hz
  have hco1 : c.scalars one = 1 := (hc one (by decide)).trans ho
  have hct2 : c.scalars two = 2 := (hc two (by decide)).trans ht
  obtain ⟨d, hd, ⟨hoModel, hcf⟩, hstop⟩ := BothWithin.loopUntil_potential remain one mergePair Inv
    (fun z => 19 * z.scalars remain + 16 * pairs (z.scalars remain) W)
    (fun z => 22 * z.scalars remain + 16 * pairs (z.scalars remain) W)
    (fun z ⟨hm, hpf⟩ hnt => by
      have hpos : 0 < (z.scalars remain : ℕ) := by
        rw [hpf.2.1, hco1] at hnt; exact Nat.le_of_not_gt hnt
      obtain ⟨u, hu, hmu, hfu, hrem⟩ := localPassModel_step hm
        (hpf.1.trans hcz) (hpf.2.1.trans hco1) (hpf.2.2.1.trans hct2) hpos hstable
      have hpa := pairs_step hpos hw
      let r : ℕ := z.scalars remain
      refine ⟨u, _, _, hu, ⟨hmu, passFrame_trans hpf hfu⟩, ?_, ?_⟩
      · rw [hrem, hpa]
        change 19 * min r (2 * W) + 14 + 2 + (19 * (r - 2 * W) + 16 * pairs (r - 2 * W) W) ≤
          19 * r + 16 * (pairs (r - 2 * W) W + 1); omega
      · rw [hrem, hpa]
        change 22 * min r (2 * W) + 14 + 2 + (22 * (r - 2 * W) + 16 * pairs (r - 2 * W) W) ≤
          22 * r + 16 * (pairs (r - 2 * W) W + 1); omega)
    ⟨hmodel, rfl, rfl, rfl, rfl, rfl⟩
  have hrem0 : d.scalars remain = 0 := Nat.lt_one_iff.mp ((hcf.2.1.trans hco1) ▸ hstop)
  obtain ⟨output, _, hout, houtLen, _, _, _, hp⟩ := hoModel.progress
  have hLen : output.length = keys.length := by rw [hrem0, Nat.add_zero] at houtLen; exact houtLen
  have hper : output.Perm source := by
    have h := hp.perm; rw [hLen, ← hoModel.source_length, List.take_length] at h; exact h
  let d₁ := (Op.copyAddr left src).eval d
  let d₂ := (Op.copyAddr src dst).eval d₁
  let d₃ := (Op.copyAddr dst left).eval d₂
  let y := (Op.scalar (M := model) .add width width width).eval d₃
  have hdw : d.scalars width = W := hoModel.width_eq
  have hfin := ((both_copyAddr left src d).seq
    ((both_copyAddr src dst d₁).seq (both_copyAddr dst left d₂))).seq
    (both_scalar .add width width width d₃ (by
      have hwn' : W < keys.length := hwn
      change (d.scalars width : ℕ) + (d.scalars width : ℕ) ≤ 5 * keys.length + 2
      rw [hdw]
      exact (Nat.add_le_add hwn'.le hwn'.le).trans (by omega)))
  have hsrc : y.addr src = d.addr dst := by
    simp [y, d₃, d₂, d₁, Op.eval, Function.update_of_ne (by decide : src ≠ dst),
      Function.update_of_ne (by decide : dst ≠ left)]
  have hdst : y.addr dst = d.addr src := by
    simp [y, d₃, d₂, d₁, Op.eval, Function.update_of_ne (by decide : left ≠ src)]
  have hyw : y.scalars width = 2 * W := by
    change (d.scalars width : ℕ) + (d.scalars width : ℕ) = 2 * W
    rw [hdw, two_mul]
  have hysc (r : Fin 11) (hr : r ≠ width) : y.scalars r = d.scalars r :=
    Function.update_of_ne hr _ _
  have hrun := (both_copyData remain len x).seq
    ((both_copyAddr left src a).seq ((both_copyAddr out dst b).seq (hd.seq hfin)))
  refine ⟨y, hrun.mono (by rw [hcr]; dsimp only [W]; omega) (by rw [hcr]; dsimp only [W]; omega),
    ⟨hoModel.keys_mem, ?_, ⟨output, hsrc.symm ▸ hout, hper.trans hperm, hyw.symm ▸ hp.runs⟩⟩,
    (hysc zero (by decide)).trans (hcf.1.trans hcz),
    (hysc one (by decide)).trans (hcf.2.1.trans hco1),
    (hysc two (by decide)).trans (hcf.2.2.1.trans hct2),
    (hysc len (by decide)).trans (hcf.2.2.2.1.trans ((hc len (by decide)).trans hl)), hyw⟩
  unfold localBuffers; rw [hsrc, hdst]
  rcases hoModel.buffers with h | h
  · exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inl ⟨h.2, h.1⟩

/-- The initialized prefix occupies the beginning of the primary buffer. -/
private structure LocalInitInv (keys : List ℕ) (hn : 0 < keys.length)
    (x : MachineState (3 * keys.length)) : Prop where
  remain_le : x.scalars remain ≤ keys.length
  scalars : ∀ r, r ≠ remain → r ≠ lvalue → x.scalars r = (inputState keys).scalars r
  src : x.addr LocalRef.src = (inputState keys).addr LocalRef.src
  dst : x.addr LocalRef.dst = (inputState keys).addr LocalRef.dst
  key : x.addr LocalRef.key = some ⟨keys.length - x.scalars remain, by omega⟩
  out : x.addr LocalRef.out =
    some ⟨permBase keys.length + (keys.length - x.scalars remain), by unfold permBase; omega⟩
  keys_eq : ∀ i : Fin keys.length, x.values ⟨i.val, by have := i.isLt; omega⟩ = keys[i]
  values : ∀ i : Fin keys.length, i.val < keys.length - x.scalars remain →
    x.values ⟨permBase keys.length + i.val, by unfold permBase; have := i.isLt; omega⟩ = i.val
  refs : ∀ i : Fin keys.length, i.val < keys.length - x.scalars remain →
    x.refs ⟨permBase keys.length + i.val, by unfold permBase; have := i.isLt; omega⟩ =
      some ⟨i.val, by have := i.isLt; omega⟩

private theorem initEntries_both (keys : List ℕ) (hn : 0 < keys.length) :
    ∃ y, BothWithin keys.length initEntries (inputState keys) y
        (8 * keys.length + 3) (9 * keys.length + 3) ∧
      y.scalars remain = 0 ∧ LocalInitInv keys hn y := by
  let n := keys.length
  let x := inputState keys
  let a := (Op.copyAddr out src).eval x
  let b := (Op.copyData remain len).eval a
  have hbr : b.scalars remain = n := by simp [b, a, Op.eval, x, inputState, n]
  have hone (z : MachineState (3 * n)) (hz : LocalInitInv keys hn z) : z.scalars one = 1 :=
    (hz.scalars one (by decide) (by decide)).trans rfl
  have hs (z : MachineState (3 * n)) (hz : LocalInitInv keys hn z) (hp : 0 < z.scalars remain) :
      ∃ y, BothWithin n initStep z y 6 7 ∧ LocalInitInv keys hn y ∧
        y.scalars remain = z.scalars remain - 1 := by
    let rem : ℕ := z.scalars remain
    let k : ℕ := n - rem
    have hzrem : rem ≤ n := hz.remain_le
    have hremPos : 0 < rem := hp
    have hk : k < n := Nat.sub_lt hn hremPos
    let ka : Fin (3 * n) := ⟨k, by omega⟩
    let oa : Fin (3 * n) := ⟨permBase n + k, by unfold permBase; omega⟩
    let c := (Op.scalar (M := model) .sub lvalue len remain).eval z
    have hcLen : z.scalars len = n := (hz.scalars len (by decide) (by decide)).trans rfl
    have hcVal : c.scalars lvalue = k := by simp [c, Op.eval, model, hcLen, k, rem]
    have hbc := both_scalar .sub lvalue len remain z (by
      exact (Nat.sub_le (z.scalars len : ℕ) _).trans (by rw [hcLen]; omega))
    have h1c : c.scalars one = 1 := by
      simp [c, Op.eval, Function.update_of_ne (by decide : one ≠ lvalue), hone z hz]
    have h2in : (inputState keys).scalars two = 2 := by
      simp [inputState, show two ≠ len by decide, show two ≠ one by decide]
    have h2c : c.scalars two = 2 := by
      simp [c, Op.eval, Function.update_of_ne (by decide : two ≠ lvalue),
        (hz.scalars two (by decide) (by decide)).trans h2in]
    obtain ⟨hd, hds, hdv, hdr, hda⟩ := writeEntry_both key key c (a := oa) (h := ka)
      hz.out hz.key (by decide) (by simp [oa, permBase]) h1c h2c (by simp [ka, hk])
    let d := writeEntryState key key c
    let y := (Op.scalar (M := model) .sub remain remain one).eval d
    have hby := both_scalar .sub remain remain one d (by
      dsimp only [d]; rw [hds]
      simp only [c, Op.eval, Function.update_of_ne (by decide : remain ≠ lvalue),
        Function.update_of_ne (by decide : one ≠ lvalue)]
      exact (Nat.sub_le rem _).trans (hzrem.trans (by omega)))
    have hr : y.scalars remain = rem - 1 := by
      change (d.scalars remain : ℕ) - (d.scalars one : ℕ) = rem - 1
      dsimp only [d]; rw [hds]
      simp only [c, Op.eval, Function.update_of_ne (by decide : remain ≠ lvalue),
        Function.update_of_ne (by decide : one ≠ lvalue), hone z hz, rem]
    have hik : n - y.scalars remain = k + 1 := by
      rw [hr]; dsimp only [k]; omega
    refine ⟨y, hbc.seq (hd.seq hby), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hr⟩
    · change (y.scalars remain : ℕ) ≤ n
      rw [hr]; exact (Nat.sub_le rem 1).trans hzrem
    · intro r h₁ h₂
      change Function.update d.scalars remain _ r = _
      rw [Function.update_of_ne h₁]; dsimp only [d]; rw [hds]
      simp only [c, Op.eval, Function.update_of_ne h₂]
      exact hz.scalars r h₁ h₂
    · simp only [y, d, Op.eval, hda, Function.update_of_ne (by decide : src ≠ key),
        Function.update_of_ne (by decide : src ≠ out)]
      exact hz.src
    · simp only [y, d, Op.eval, hda, Function.update_of_ne (by decide : dst ≠ key),
        Function.update_of_ne (by decide : dst ≠ out)]
      exact hz.dst
    · simp only [y, d, Op.eval, hda, Function.update_self, Direction.move, ka,
        dite_eq_left (show k + 1 < 3 * n by omega)]
      exact congrArg some (Fin.ext hik.symm)
    · simp only [y, d, Op.eval, hda, Function.update_of_ne (by decide : out ≠ key),
        Function.update_self, Direction.move, oa,
        dite_eq_left (show permBase n + k + 1 < 3 * n by unfold permBase; omega)]
      exact congrArg some (Fin.ext (by
        unfold permBase; change n + k + 1 = n + (n - y.scalars remain); rw [hik]; omega))
    · intro i
      simp only [y, d, Op.eval, hdv]
      rw [Function.update_of_ne (fun eq => by
        have := i.isLt; have := congrArg Fin.val eq; simp [oa, permBase] at this; omega)]
      exact hz.keys_eq i
    · intro i hi
      simp only [y, d, Op.eval, hdv, hcVal]
      by_cases hi' : i.val = k
      · rw [show (⟨permBase n + i.val, _⟩ : Fin (3 * n)) = oa from Fin.ext (by simp [oa, hi']),
          Function.update_self, hi']
      · rw [Function.update_of_ne (fun eq =>
          hi' (by have := congrArg Fin.val eq; simp [oa, permBase] at this; omega))]
        exact hz.values i (by
          change i.val < n - (y.scalars remain : ℕ) at hi; rw [hr] at hi
          change i.val < n - rem; omega)
    · intro i hi
      simp only [y, d, Op.eval, hdr]
      by_cases hi' : i.val = k
      · rw [show (⟨permBase n + i.val, _⟩ : Fin (3 * n)) = oa from Fin.ext (by simp [oa, hi']),
          Function.update_self, show c.addr key = some ka from hz.key]
        exact congrArg some (Fin.ext hi'.symm)
      · rw [Function.update_of_ne (fun eq =>
          hi' (by have := congrArg Fin.val eq; simp [oa, permBase] at this; omega))]
        exact hz.refs i (by
          change i.val < n - (y.scalars remain : ℕ) at hi; rw [hr] at hi
          change i.val < n - rem; omega)
  have hb : LocalInitInv keys hn b := by
    refine ⟨hbr.le, fun r h₁ _ => Function.update_of_ne h₁ _ _,
      by simp [b, a, x, Op.eval, Function.update_of_ne (by decide : src ≠ out)],
      by simp [b, a, x, Op.eval, Function.update_of_ne (by decide : dst ≠ out)],
      by simp [b, a, Op.eval, Function.update_of_ne (by decide : key ≠ out), x, inputState, hn],
      by simp [b, a, Op.eval, x, inputState, hn],
      fun i => by simp [b, a, Op.eval, x, inputState, i.isLt],
      fun i hi => ?_, fun i hi => ?_⟩
    · rw [hbr, Nat.sub_self] at hi; omega
    · rw [hbr, Nat.sub_self] at hi; omega
  obtain ⟨y, hy, hinv, hrem⟩ :=
    BothWithin.countdown remain initStep (LocalInitInv keys hn) hone hs hb
  exact ⟨y, ((both_copyAddr out src x).seq ((both_copyData remain len a).seq hy)).mono
    (by rw [hbr]; omega) (by rw [hbr]; omega), hrem, hinv⟩

-- At width 2^k the quotient bounds the remaining geometric sum of pair counts.
-- The linear term pays the scan, one pair per pass, and the fixed pass overhead.
private def outerBudget (p n k : ℕ) : ℕ :=
  (Nat.clog 2 n - k) * (p * n + 26) + 16 * ((n - 1) / 2 ^ k) + 2

private theorem outerBudget_step {p n k : ℕ} (hn : 0 < n) (hk : k < Nat.clog 2 n) :
    (p * n + 16 * pairs n (2 ^ k) + 8) + 2 + outerBudget p n (k + 1) ≤ outerBudget p n k := by
  let q := (n - 1) / 2 ^ k
  have hdiv : (n - 1) / (2 * 2 ^ k) = q / 2 := by rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  have hstep : Nat.clog 2 n - k = (Nat.clog 2 n - (k + 1)) + 1 := by omega
  unfold outerBudget
  rw [hstep, Nat.add_mul, hpow, hdiv]
  simp only [pairs, ite_eq_right hn.ne', hdiv, Nat.one_mul]
  omega

private theorem outer_both {keys : List ℕ} {k : ℕ} {x : MachineState (3 * keys.length)}
    (hi : LocalSortContents keys x) (hl : x.scalars len = keys.length)
    (hz : x.scalars zero = 0) (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hw : x.scalars width = 2 ^ k) :
    ∃ y, BothWithin keys.length (.loop (less width len) mergePass) x y
        (outerBudget 19 keys.length k) (outerBudget 22 keys.length k) ∧
      LocalSortContents keys y ∧ keys.length ≤ y.scalars width := by
  induction h : Nat.clog 2 keys.length - k using Nat.strong_induction_on generalizing k x with
  | _ remaining ih =>
    by_cases hlt : x.scalars width < x.scalars len
    · have hpowLt : 2 ^ k < keys.length := by rwa [hw, hl] at hlt
      have hk : k < Nat.clog 2 keys.length := (Nat.lt_clog_iff_pow_lt (by decide)).2 hpowLt
      obtain ⟨z, hzExec, hzs, hz0, hz1, hz2, hzl, hzw⟩ :=
        mergePass_both hi hl hz ho ht (by rw [hw]; positivity) (by rwa [hl] at hlt)
      have hpow : z.scalars width = 2 ^ (k + 1) := by rw [hzw, hw, pow_succ, Nat.mul_comm]
      obtain ⟨y, hy, hys, hyw⟩ := ih _ (by omega) hzs hzl hz0 hz1 hz2 hpow rfl
      have hbL := outerBudget_step (p := 19) (Nat.zero_lt_of_lt hpowLt) hk
      have hbW := outerBudget_step (p := 22) (Nat.zero_lt_of_lt hpowLt) hk
      exact ⟨y, (BothWithin.loop_iter hlt hzExec hy).mono (by rw [hw] at *; omega)
        (by rw [hw] at *; omega), hys, hyw⟩
    · exact ⟨x, (BothWithin.loop_exit hlt).mono (by unfold outerBudget; omega)
        (by unfold outerBudget; omega), hi, by rw [hl] at hlt; exact Nat.le_of_not_gt hlt⟩

private theorem localEntries_permutation {n : ℕ} (hn : 0 < n)
    {x : MachineState (3 * n)} {indices : List ℕ}
    (h : LocalEntries x (localPos (x.addr src)) indices) (hlen : indices.length = n) :
    permutation x = indices := by
  cases hs : x.addr src with
  | none =>
    obtain ⟨a, _, ha, _, _, _⟩ := h 0 (hlen ▸ hn)
    have := a.isLt; rw [hs] at ha; change a.val = 3 * n + 0 at ha; omega
  | some base =>
    unfold permutation
    have hrange : List.range n = List.range indices.length := congrArg List.range hlen.symm
    rw [show x.addr resultReg = some base from hs]
    simp only [Option.elim_some, hrange]
    calc
      _ = (List.range indices.length).filterMap (indices[·]?) := by
        simp only [List.filterMap_eq_flatMap_toList]
        apply List.flatMap_congr; intro i hi; apply congrArg Option.toList
        have hi' := List.mem_range.mp hi
        obtain ⟨a, k, ha, hk, hv, _⟩ := h i hi'
        rw [hs] at ha; change a.val = base.val + i at ha
        have hb : base.val + i < 3 * n := ha ▸ a.isLt
        rw [dite_eq_left hb, List.getElem?_eq_getElem hi',
          show (⟨base.val + i, hb⟩ : Fin (3 * n)) = a from Fin.ext ha.symm, hv, hk]
      _ = indices := List.filterMap_range_getElem?

private theorem wordSim_readback {n : ℕ} {x : MachineState (3 * n)} {s : WordData}
    {base : Fin (3 * n)} {output : List ℕ}
    (hsim : WordSim n x s) (hres : x.addr resultReg = some base) (hlo : n ≤ base.val)
    (hroom : base.val + output.length ≤ 3 * n)
    (hvals : ∀ i (hi : i < output.length), x.values ⟨base.val + i, by omega⟩ = output[i]) :
    ∀ i (hi : i < output.length), s.mem (s.regs wordRAMResultReg + 2 * i) = output[i] := by
  intro i hi
  rw [show wordRAMResultReg = ptrReg resultReg from rfl, hsim.addr resultReg base hres,
    ← wordPos_add_of_ge hlo i, hsim.values ⟨base.val + i, by omega⟩]
  exact hvals i hi

private theorem localCode_both (keys : List ℕ) (hn : 3 ≤ keys.length) :
    ∃ y, BothWithin keys.length code (inputState keys) y
        (19 * keys.length * Nat.clog 2 keys.length + 24 * keys.length +
          26 * Nat.clog 2 keys.length - 9)
        (22 * keys.length * Nat.clog 2 keys.length + 25 * keys.length +
          26 * Nat.clog 2 keys.length - 9) ∧
      (permutation y).Perm (List.range keys.length) ∧
      (permutation y).Pairwise (StableKeyOrder keys) ∧
      ∃ base : Fin (3 * keys.length), y.addr resultReg = some base ∧
        keys.length ≤ base.val ∧ base.val + (permutation y).length ≤ 3 * keys.length ∧
        ∀ i (hi : i < (permutation y).length) (h3 : base.val + i < 3 * keys.length),
          y.values ⟨base.val + i, h3⟩ = (permutation y)[i] := by
  let x := inputState keys
  have hnpos : 0 < keys.length := by omega
  obtain ⟨a, ha, harest, hi⟩ := initEntries_both keys hnpos
  let b := (Op.copyData width one).eval a
  have hb := both_copyData width one a
  have hsc (i : Fin 11) (h₁ : i ≠ width) (h₂ : i ≠ remain) (h₃ : i ≠ lvalue) :
      b.scalars i = x.scalars i :=
    (show b.scalars i = a.scalars i from Function.update_of_ne h₁ _ _).trans (hi.scalars i h₂ h₃)
  have hz : b.scalars zero = 0 := hsc zero (by decide) (by decide) (by decide)
  have ho : b.scalars one = 1 := hsc one (by decide) (by decide) (by decide)
  have ht2 : b.scalars two = 2 := hsc two (by decide) (by decide) (by decide)
  have hl : b.scalars len = keys.length := hsc len (by decide) (by decide) (by decide)
  have hw : b.scalars width = 2 ^ (0 : ℕ) := by
    simp only [b, Op.eval, Function.update_self, pow_zero]
    exact hi.scalars one (by decide) (by decide)
  have hs : localPos (b.addr src) = keys.length := by
    change localPos (a.addr src) = _; rw [hi.src]; simp [inputState, hnpos, permBase, localPos]
  have hd : localPos (b.addr dst) = 2 * keys.length := by
    change localPos (a.addr dst) = _; rw [hi.dst]
    simp [inputState, hnpos, scratchBase, localPos, show dst ≠ src by decide,
      show dst ≠ key by decide]
  have hbmodel : LocalSortContents keys b :=
    ⟨hi.keys_eq, Or.inl ⟨hs, hd⟩, ⟨List.range keys.length, fun j hj => by
      simp only [List.length_range] at hj
      refine ⟨⟨keys.length + j, by omega⟩, ⟨j, by omega⟩, by rw [hs], by simp,
        hi.values ⟨j, hj⟩ (by simp [harest, hj]), hi.refs ⟨j, hj⟩ (by simp [harest, hj])⟩,
      .refl _, by rw [hw, pow_zero]; exact stableRuns_range keys⟩⟩
  obtain ⟨y, hy, hf, hlarge⟩ := outer_both hbmodel hl hz ho ht2 hw
  obtain ⟨indices, he, hperm, hord⟩ := hf.entries
  have hlen : indices.length = keys.length := by simpa using hperm.length_eq
  have hfinal := localEntries_permutation hnpos he hlen
  have hbuf := hf.buffers
  have hsrcLt : localPos (y.addr src) < 3 * keys.length := by unfold localBuffers at hbuf; omega
  obtain ⟨base, hbase, hbval⟩ := localPos_some hsrcLt
  have hlo : keys.length ≤ base.val := by rw [hbval]; unfold localBuffers at hbuf; omega
  have hroom : base.val + keys.length ≤ 3 * keys.length := by
    rw [hbval]; unfold localBuffers at hbuf; omega
  have hcode : BothWithin keys.length code x y
      (8 * keys.length + 3 + (1 + outerBudget 19 keys.length 0) + 1)
      (9 * keys.length + 3 + (1 + outerBudget 22 keys.length 0) + 1) :=
    BothWithin.branch_pos (show x.scalars two < x.scalars len from hn) (ha.seq (hb.seq hy))
  refine ⟨y, hcode.mono ?_ ?_, hfinal ▸ hperm, hfinal ▸ hord.finish (hlen.le.trans hlarge),
    base, hbase, hlo, by rw [hfinal, hlen]; exact hroom, ?_⟩
  · unfold outerBudget
    simp only [Nat.sub_zero, pow_zero, Nat.div_one, Nat.mul_add]
    rw [Nat.mul_comm (Nat.clog 2 keys.length) (19 * keys.length),
      Nat.mul_comm (Nat.clog 2 keys.length) 26]
    omega
  · unfold outerBudget
    simp only [Nat.sub_zero, pow_zero, Nat.div_one, Nat.mul_add]
    rw [Nat.mul_comm (Nat.clog 2 keys.length) (22 * keys.length),
      Nat.mul_comm (Nat.clog 2 keys.length) 26]
    omega
  · intro i hi' h3
    simp only [hfinal] at hi' ⊢
    obtain ⟨a, k, ha, hk, hv, _⟩ := he i hi'
    rw [← hbval] at ha
    rw [show (⟨base.val + i, h3⟩ : Fin (3 * keys.length)) = a from Fin.ext ha.symm, hv, hk]

private theorem shortCode_both (keys : List ℕ) (hn : keys.length ≤ 1) :
    ∃ y, BothWithin keys.length code (inputState keys) y 6 6 ∧
      permutation y = List.range keys.length ∧
      ∀ hpos : 0 < keys.length, ∃ base : Fin (3 * keys.length),
        y.addr resultReg = some base ∧ keys.length ≤ base.val ∧
        base.val + keys.length ≤ 3 * keys.length ∧
        ∀ i (hi : i < keys.length), y.values ⟨base.val + i, by omega⟩ = i := by
  let x := inputState keys
  have ht : ¬x.scalars two < x.scalars len := by change ¬2 < keys.length; omega
  have ho : ¬x.scalars one < x.scalars len := by change ¬1 < keys.length; omega
  by_cases hz : 0 < keys.length
  · have hlen1 : keys.length = 1 := by omega
    let base : Fin (3 * keys.length) := ⟨permBase keys.length, by unfold permBase; omega⟩
    have hsrc : x.addr src = some base := by
      simp [x, inputState, hz, base, show src ≠ key by decide]
    let y := (Op.storeData src zero).eval x
    have hcode : BothWithin keys.length code x y 6 6 :=
      BothWithin.branch_neg ht (BothWithin.branch_neg ho
        (BothWithin.branch_pos (show x.scalars zero < x.scalars len from hz)
          (both_storeData src zero x hsrc)))
    refine ⟨y, hcode, ?_, fun _ => ⟨base, by simp [y, Op.eval, hsrc],
      by simp [base, permBase], by simp [base, permBase]; omega, fun i hi => ?_⟩⟩
    · cases keys with
      | nil => simp at hlen1
      | cons a as =>
        obtain rfl : as = [] := by simpa using hlen1
        simp (config := { decide := true }) [y, x, Op.eval, inputState, permutation, permBase]
    · obtain rfl : i = 0 := by omega
      simp only [y, Op.eval, hsrc, Option.elim_some, Function.update_self, Nat.add_zero]
      rfl
  · have hzero : keys.length = 0 := by omega
    have hcode : BothWithin keys.length code x x 6 6 :=
      BothWithin.branch_neg ht (BothWithin.branch_neg ho
        (BothWithin.branch_neg (show ¬x.scalars zero < x.scalars len from hz) BothWithin.skip))
    exact ⟨x, hcode, by cases ha : x.addr resultReg <;> simp [permutation, hzero, ha],
      fun hp => (hz hp).elim⟩

private theorem twoCode_both (a b : ℕ) :
    ∃ y, BothWithin 2 code (inputState [a, b]) y 12 12 ∧
      (permutation y).Perm (List.range 2) ∧ (permutation y).Pairwise (StableKeyOrder [a, b]) ∧
      y.addr resultReg = some ⟨2, by decide⟩ ∧
      ∀ i (hi : i < (permutation y).length) (h6 : 2 + i < 6),
        y.values ⟨2 + i, h6⟩ = (permutation y)[i] := by
  let x : MachineState 6 := inputState [a, b]
  let v := (Op.loadData lvalue key).eval x
  let w := (Op.move .next key key).eval v
  let z := (Op.loadData rvalue key).eval w
  let s := (Op.copyAddr out src).eval z
  have hprefix (q : SortCode) {y : MachineState 6} {l r : ℕ} (h : BothWithin 2 q s y l r) :
      BothWithin 2 (instr (.loadData lvalue key) ▷ next key ▷
        instr (.loadData rvalue key) ▷ copyRef out src ▷ q) x y (1 + (1 + (1 + (1 + l))))
          (1 + (1 + (1 + (1 + r)))) :=
    (both_loadData (n := 2) lvalue key x (a := ⟨0, by decide⟩) rfl).seq
      ((both_next (n := 2) key v (a := ⟨0, by decide⟩) rfl ⟨by decide, rfl⟩).seq
        ((both_loadData (n := 2) rvalue key w (a := ⟨1, by decide⟩) rfl).seq
          ((both_copyAddr (n := 2) out src z).seq h)))
  let writes (i j : Fin 11) := instr (.storeData out i) ▷ next out ▷ instr (.storeData out j)
  have put (i j : Fin 11) :
      ∃ y, BothWithin 2 (writes i j) s y 3 3 ∧ permutation y = [s.scalars i, s.scalars j] ∧
        y.addr resultReg = some ⟨2, by decide⟩ ∧
        y.values ⟨2, by decide⟩ = s.scalars i ∧ y.values ⟨3, by decide⟩ = s.scalars j := by
    let t := (Op.storeData out i).eval s
    let u := (Op.move .next out out).eval t
    let y := (Op.storeData out j).eval u
    have hbw : BothWithin 2 (writes i j) s y 3 3 :=
      (both_storeData (n := 2) out i s (a := ⟨2, by decide⟩) rfl).seq
        ((both_next (n := 2) out t (a := ⟨2, by decide⟩) rfl
          ⟨by decide, by rfl⟩).seq
          (both_storeData (n := 2) out j u (a := ⟨3, by decide⟩) rfl))
    exact ⟨y, hbw, rfl, rfl, rfl, rfl⟩
  have finish {y : MachineState 6} (h : BothWithin 2 sortTwo x y 9 9) :
      BothWithin 2 code x y 12 12 :=
    BothWithin.branch_neg (show ¬(2 : ℕ) < 2 by decide)
      (BothWithin.branch_pos (show (1 : ℕ) < 2 by decide) h)
  by_cases hab : b < a
  · obtain ⟨y, hy, hp, hres, hv0, hv1⟩ := put one zero
    have hsort : BothWithin 2 sortTwo x y 8 8 := by
      unfold sortTwo
      have hb := BothWithin.branch_pos (neg := writes zero one)
        (show s.scalars rvalue < s.scalars lvalue from hab) hy
      exact hprefix _ hb
    refine ⟨y, finish (hsort.mono (by decide) (by decide)), ?_, ?_, hres, ?_⟩
    · rw [hp, show s.scalars one = 1 from rfl, show s.scalars zero = 0 from rfl]
      exact List.Perm.swap 0 1 []
    · rw [hp, show s.scalars one = 1 from rfl, show s.scalars zero = 0 from rfl]
      simp [StableKeyOrder, hab]
    · intro i hi h6; simp only [hp] at hi ⊢; match i with | 0 => exact hv0 | 1 => exact hv1
  · obtain ⟨y, hy, hp, hres, hv0, hv1⟩ := put zero one
    have hsort : BothWithin 2 sortTwo x y 9 9 := by
      unfold sortTwo
      have hb := BothWithin.branch_neg (pos := writes one zero)
        (show ¬s.scalars rvalue < s.scalars lvalue from hab) hy
      exact hprefix _ hb
    refine ⟨y, finish hsort, ?_, ?_, hres, ?_⟩
    · rw [hp, show s.scalars one = 1 from rfl, show s.scalars zero = 0 from rfl]; rfl
    · rw [hp, show s.scalars one = 1 from rfl, show s.scalars zero = 0 from rfl]
      simp [StableKeyOrder]; omega
    · intro i hi h6; simp only [hp] at hi ⊢; match i with | 0 => exact hv0 | 1 => exact hv1

/-! ## Public theorems -/

/-- From a prepared input of length at least three, the buffered sorter runs within
`19 * N * L + 24 * N + 26 * L - 9` structured instructions, where `L = Nat.clog 2 N`. -/
theorem code_exec (keys : List ℕ) (hn : 3 ≤ keys.length) :
    ∃ y, Program.ExecWithin (instructionSet model (3 * keys.length) 8 11) code (inputState keys) y
      (19 * keys.length * Nat.clog 2 keys.length + 24 * keys.length +
        26 * Nat.clog 2 keys.length - 9) := by
  obtain ⟨y, h, _⟩ := localCode_both keys hn
  exact ⟨y, h.1⟩

/-- The packed pointer-machine program returns the stable numeric permutation of the
original keys within the stated instruction bound, including its final halt. -/
theorem pointer_sorts (keys : List ℕ) (hn : 3 ≤ keys.length) :
    ∃ y t, PointerMachine.Executes (compile code).program (encode (inputState keys)) y t ∧
      t ≤ 19 * keys.length * Nat.clog 2 keys.length + 24 * keys.length +
        26 * Nat.clog 2 keys.length - 8 ∧
      (pointerPermutation keys.length y).Perm (List.range keys.length) ∧
      (pointerPermutation keys.length y).Pairwise (StableKeyOrder keys) := by
  obtain ⟨y, ⟨⟨t, ht, he⟩, _⟩, hp, ho, _⟩ := localCode_both keys hn
  refine ⟨_, t + 1, executes_compile he, by omega, ?_, ?_⟩
  · rwa [pointerPermutation_encode]
  · rwa [pointerPermutation_encode]

/-- The packed pointer-machine sorter handles the empty list and singleton within
seven instructions, including halt. The output is the stable permutation of the input. -/
theorem pointer_sorts_short (keys : List ℕ) (hn : keys.length ≤ 1) :
    ∃ y t, PointerMachine.Executes (compile code).program (encode (inputState keys)) y t ∧
      t ≤ 7 ∧ pointerPermutation keys.length y = List.range keys.length := by
  obtain ⟨y, ⟨⟨t, ht, he⟩, _⟩, hy, _⟩ := shortCode_both keys hn
  exact ⟨_, t + 1, executes_compile he, by omega, (pointerPermutation_encode y _).trans hy⟩

/-- The packed pointer-machine sorter returns the stable permutation of two keys. -/
theorem pointer_sorts_two (a b : ℕ) :
    ∃ y t, PointerMachine.Executes (compile code).program (encode (inputState [a, b])) y t ∧
      t ≤ 13 ∧ (pointerPermutation 2 y).Perm (List.range 2) ∧
      (pointerPermutation 2 y).Pairwise (StableKeyOrder [a, b]) := by
  obtain ⟨y, ⟨⟨t, ht, he⟩, _⟩, hp, hs, _⟩ := twoCode_both a b
  exact ⟨_, t + 1, executes_compile he, by omega,
    (pointerPermutation_encode y _) ▸ hp, (pointerPermutation_encode y _) ▸ hs⟩

/-- The packed pointer-machine sorter returns a stable permutation for lengths up to two.
The bound includes the final halt. -/
theorem pointer_sorts_small (keys : List ℕ) (hn : keys.length ≤ 2) :
    ∃ y t, PointerMachine.Executes (compile code).program (encode (inputState keys)) y t ∧
      t ≤ (if keys.length < 2 then 7 else 13) ∧
      (pointerPermutation keys.length y).Perm (List.range keys.length) ∧
      (pointerPermutation keys.length y).Pairwise (StableKeyOrder keys) := by
  by_cases h : keys.length < 2
  · obtain ⟨y, t, hr, ht, he⟩ := pointer_sorts_short keys (by omega)
    have hord : (List.range keys.length).Pairwise (StableKeyOrder keys) := by
      rcases (show keys.length = 0 ∨ keys.length = 1 by omega) with hs | hs <;> rw [hs] <;> simp
    exact ⟨y, t, hr, by simpa [h] using ht, he ▸ .refl _, he ▸ hord⟩
  · have hn' : keys.length = 2 := by omega
    match keys with
    | a :: b :: rest =>
      obtain rfl : rest = [] := by simpa using hn'
      exact pointer_sorts_two a b

/-- Small packed pointer-machine inputs halt within seven instructions for lengths zero and
one, or thirteen instructions for length two. -/
theorem pointer_exec_small (keys : List ℕ) (hn : keys.length ≤ 2) :
    ∃ y t, PointerMachine.Executes (compile code).program (encode (inputState keys)) y t ∧
      t ≤ if keys.length < 2 then 7 else 13 := by
  obtain ⟨y, t, hr, ht, _, _⟩ := pointer_sorts_small keys hn
  exact ⟨y, t, hr, ht⟩

/-- The flat Word RAM sorter halts at the active output buffer and returns the stable sorted
permutation. The run count includes its final halt. The caller supplies a prepared array of
at least three keys and a word width that holds the keys and interleaved buffer addresses. -/
theorem wordRAM_sorts {w : ℕ} (keys : List ℕ) (hn : 3 ≤ keys.length)
    (hfit : Fits w (5 * keys.length + 2)) (_hkeys : ∀ k ∈ keys, Fits w k) :
    ∃ (y : Cslib.WordRAM.State 20) (t : ℕ) (output : List ℕ),
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) y t ∧
      Cslib.WordRAM.step w wordRAMProgram y = .halt (y.data.regs wordRAMResultReg) ∧
      t + 1 ≤ 22 * keys.length * Nat.clog 2 keys.length + 25 * keys.length +
        26 * Nat.clog 2 keys.length - 8 ∧
      output.Perm (List.range keys.length) ∧ output.Pairwise (StableKeyOrder keys) ∧
      ∀ i (hi : i < output.length),
        y.data.mem (y.data.regs wordRAMResultReg + 2 * i) = output[i] := by
  obtain ⟨yL, hboth, hperm, hord, base, hres, hlo, hroom, hvals⟩ := localCode_both keys hn
  obtain ⟨s', ⟨t, ht, he⟩, hsim⟩ := hboth.2 w hfit (wordRAMInput keys).data (wordSim_input keys)
  obtain ⟨z, hzy, hrun, hend⟩ := wordRAM_finish he
  refine ⟨z, t, permutation yL, hrun, hend, by omega, hperm, hord, ?_⟩
  rw [hzy]
  exact wordSim_readback hsim hres hlo hroom (fun i hi => hvals i hi (by omega))

/-- The direct word-RAM implementation halts from the prepared input within the stated
instruction count, including halt. -/
theorem wordRAM_executes {w : ℕ} (keys : List ℕ) (hn : 3 ≤ keys.length)
    (hfit : Fits w (5 * keys.length + 2)) (hkeys : ∀ k ∈ keys, Fits w k) :
    ∃ base t, Cslib.WordRAM.Executes w wordRAMProgram (wordRAMInput keys) base t ∧
      t ≤ 22 * keys.length * Nat.clog 2 keys.length + 25 * keys.length +
        26 * Nat.clog 2 keys.length - 8 := by
  obtain ⟨y, t, _, hrun, hend, ht, _⟩ := wordRAM_sorts keys hn hfit hkeys
  exact ⟨_, t + 1, ⟨y, t, hrun, hend, rfl⟩, ht⟩

/-- The standard Word RAM sorter returns a stable permutation for inputs of length at most two.
The bound includes the final halt. -/
theorem wordRAM_sorts_small {w : ℕ} (keys : List ℕ) (hn : keys.length ≤ 2)
    (hfit : Fits w (5 * keys.length + 2)) (_hkeys : ∀ k ∈ keys, Fits w k) :
    ∃ (y : Cslib.WordRAM.State 20) (t : ℕ) (output : List ℕ),
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) y t ∧
      Cslib.WordRAM.step w wordRAMProgram y = .halt (y.data.regs wordRAMResultReg) ∧
      t + 1 ≤ (if keys.length < 2 then 7 else 13) ∧
      output.Perm (List.range keys.length) ∧ output.Pairwise (StableKeyOrder keys) ∧
      ∀ i (hi : i < output.length),
        y.data.mem (y.data.regs wordRAMResultReg + 2 * i) = output[i] := by
  by_cases h : keys.length < 2
  · obtain ⟨yL, hboth, hperm, hvals⟩ := shortCode_both keys (by omega)
    obtain ⟨s', ⟨t, ht, he⟩, hsim⟩ := hboth.2 w hfit (wordRAMInput keys).data (wordSim_input keys)
    obtain ⟨z, hzy, hrun, hend⟩ := wordRAM_finish he
    have hord : (List.range keys.length).Pairwise (StableKeyOrder keys) := by
      rcases (show keys.length = 0 ∨ keys.length = 1 by omega) with hs | hs <;> rw [hs] <;> simp
    refine ⟨z, t, List.range keys.length, hrun, hend, by rw [ite_eq_left h]; omega,
      .refl _, hord, ?_⟩
    intro i hi
    simp only [List.length_range] at hi
    obtain ⟨base, hres, hlo, hroom, hv⟩ := hvals (Nat.zero_lt_of_lt hi)
    rw [hzy]
    exact wordSim_readback hsim hres hlo (by simpa using hroom)
      (fun j hj => by simpa using hv j (by simpa using hj)) i (by simpa using hi)
  · have hn' : keys.length = 2 := by omega
    match keys with
    | a :: b :: rest =>
      obtain rfl : rest = [] := by simpa using hn'
      obtain ⟨yL, hboth, hperm, hord, hres, hvals⟩ := twoCode_both a b
      obtain ⟨s', ⟨t, ht, he⟩, hsim⟩ :=
        hboth.2 w hfit (wordRAMInput [a, b]).data (wordSim_input [a, b])
      obtain ⟨z, hzy, hrun, hend⟩ := wordRAM_finish he
      have hlen : (permutation yL).length = 2 := by simpa using hperm.length_eq
      refine ⟨z, t, permutation yL, hrun, hend, ?_, hperm, hord, ?_⟩
      · change t + 1 ≤ 13; omega
      · rw [hzy]
        exact wordSim_readback hsim hres (by decide)
          (by change 2 + (permutation yL).length ≤ 6; omega)
          (fun i hi => hvals i hi (by omega))

/-- The packed implementations run to completion and their numeric outputs agree.
The two machine states use their own buffer layouts. -/
theorem packed_backends_agree {w : ℕ} (keys : List ℕ)
    (hfit : Fits w (5 * keys.length + 2)) (hkeys : ∀ k ∈ keys, Fits w k) :
    ∃ (u : Cslib.WordRAM.State 20) (v : PointerMachine.State model (layout 8 11))
      (tWord tPointer : ℕ),
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) u tWord ∧
      Cslib.WordRAM.step w wordRAMProgram u = .halt (u.data.regs wordRAMResultReg) ∧
      PointerMachine.Executes (compile code).program (encode (inputState keys)) v tPointer ∧
      ((List.range keys.length).map fun i => u.data.mem (u.data.regs wordRAMResultReg + 2 * i)) =
        pointerPermutation keys.length v := by
  have hword : ∃ (u : Cslib.WordRAM.State 20) (t : ℕ) (output : List ℕ),
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) u t ∧
      Cslib.WordRAM.step w wordRAMProgram u = .halt (u.data.regs wordRAMResultReg) ∧
      output.Perm (List.range keys.length) ∧ output.Pairwise (StableKeyOrder keys) ∧
      ∀ i (hi : i < output.length),
        u.data.mem (u.data.regs wordRAMResultReg + 2 * i) = output[i] := by
    by_cases hn : 3 ≤ keys.length
    · obtain ⟨u, t, out, hr, hh, _, hs⟩ := wordRAM_sorts keys hn hfit hkeys
      exact ⟨u, t, out, hr, hh, hs⟩
    · obtain ⟨u, t, out, hr, hh, _, hs⟩ := wordRAM_sorts_small keys (by omega) hfit hkeys
      exact ⟨u, t, out, hr, hh, hs⟩
  have hptr : ∃ v t,
      PointerMachine.Executes (compile code).program (encode (inputState keys)) v t ∧
      (pointerPermutation keys.length v).Perm (List.range keys.length) ∧
      (pointerPermutation keys.length v).Pairwise (StableKeyOrder keys) := by
    by_cases hn : 3 ≤ keys.length
    · obtain ⟨v, t, hr, _, hs⟩ := pointer_sorts keys hn
      exact ⟨v, t, hr, hs⟩
    · obtain ⟨v, t, hr, _, hs⟩ := pointer_sorts_small keys (by omega)
      exact ⟨v, t, hr, hs⟩
  obtain ⟨u, wt, output, hrun, hhalt, hperm, hord, hread⟩ := hword
  obtain ⟨v, pt, hpExec, hpPerm, hpOrd⟩ := hptr
  have same : output = pointerPermutation keys.length v :=
    List.Perm.eq_of_pairwise
      (fun _ _ _ _ h₁ h₂ => (h₁.asym h₂).elim) hord hpOrd (hperm.trans hpPerm.symm)
  refine ⟨u, v, wt, pt, hrun, hhalt, hpExec, ?_⟩
  rw [← same]
  apply List.ext_getElem
  · simpa using hperm.length_eq.symm
  · intro i _ hi
    simpa only [List.getElem_map, List.getElem_range] using hread i hi

end WordRAMLowering

end Cslib.Algorithms.WordRAM.MergeSort.LocalRef
