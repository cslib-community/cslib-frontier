/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MergeSort.Local.Defs

/-!
# Structured subroutines, Word-RAM lowering, and lockstep simulation

Internal implementation module for `CslibFrontier.Algorithms.WordRAM.MergeSort.Local`. Defines the
local-address register layout, structured merge-sort subroutines, the interleaved 20-register
Word-RAM lowering (`lowerWordCode`), the lockstep state relation (`WordSim`), and the joint
execution judgment (`BothWithin`) with its control-flow combinators and primitive-operation proofs.

## Implementation notes

Keys occupy single words in `[0, n)` while each merge-buffer cell in `[n, 3 * n)` lowers via
`wordPos` to two adjacent words holding the index and key reference. `BothWithin` couples a
local-address execution bound `tL` with a Word-RAM simulation bound `tW`, allowing correctness and
both instruction counts to be proved in a single pass. Every declaration here lives in
`LocalRef.Internal`; `Local.Merge` and `Local.Pass` publicly import this layer while `Local.Spec`
imports `Local.Pass` privately, so none of this scaffolding enters the public API of
`CslibFrontier.Algorithms.WordRAM.MergeSort.Local`.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MergeSort.LocalRef.Internal

open Cslib.WordRAM (BinOp Cond Fits)
open Cslib.WordRAM.Local

/-! ### Register layout and structured subroutines -/

/-- Pointer register indexing the input key slice `[0, n)`. -/
abbrev key : Fin 8 := 0
/-- Pointer register holding the active source buffer (aliased to `resultReg`). -/
abbrev src : Fin 8 := resultReg
/-- Pointer register holding the active destination buffer. -/
abbrev dst : Fin 8 := 2
/-- Pointer register tracking the left run cursor during a merge. -/
abbrev left : Fin 8 := 3
/-- Pointer register tracking the right run cursor during a merge. -/
abbrev right : Fin 8 := 4
/-- Pointer register tracking the output cursor during initialization and merging. -/
abbrev out : Fin 8 := 5
/-- Pointer register holding the key address loaded from the left run head. -/
abbrev lkey : Fin 8 := 6
/-- Pointer register holding the key address loaded from the right run head. -/
abbrev rkey : Fin 8 := 7

/-- Constant scalar register `0`. -/
abbrev zero : Fin 11 := 0
/-- Constant scalar register `1` (also key-array stride in the Word-RAM lowering). -/
abbrev one : Fin 11 := 1
/-- Scalar register storing the input length `n`. -/
abbrev len : Fin 11 := 2
/-- Scalar register storing the current merge run width `2 ^ k`. -/
abbrev width : Fin 11 := 3
/-- Scalar register counting remaining entries in initialization or the current pass. -/
abbrev remain : Fin 11 := 4
/-- Scalar register counting remaining entries in the left run of the current pair. -/
abbrev lcount : Fin 11 := 5
/-- Scalar register counting remaining entries in the right run of the current pair. -/
abbrev rcount : Fin 11 := 6
/-- Scalar register counting cursor-advance steps in `preparePair`. -/
abbrev walk : Fin 11 := 7
/-- Scalar register holding the loaded left key value or entry index. -/
abbrev lvalue : Fin 11 := 8
/-- Scalar register holding the loaded right key value. -/
abbrev rvalue : Fin 11 := 9
/-- Constant scalar register `2` (also buffer-entry stride in the Word-RAM lowering). -/
abbrev two : Fin 11 := 10

/-- Structured local-address RAM code over `model` with 8 pointer and 11 scalar registers. -/
abbrev SortCode := Program.Code (Op model 8 11) (Test model 8 11)

/-- Lift a single local-address RAM operation into `SortCode`. -/
abbrev instr := @Program.Code.op (Op model 8 11) (Test model 8 11)

/-- Sequential composition of `Program.Code` fragments. -/
scoped infixr:70 " ▷ " => Program.Code.seq

/-- Local-address RAM state with `cells` cells, 8 pointer registers, and 11 scalar registers. -/
abbrev MachineState (cells : ℕ) := Data model cells 8 11

/-- Standard 20-register Word-RAM data state. -/
abbrev WordData := Cslib.WordRAM.Data 20

/-- Structured 20-register Word-RAM code over the standard instruction basis. -/
abbrev WordCode := Cslib.WordRAM.Code .standard 20

/-- Scalar less-than test between registers `a` and `b`. -/
def less (a b : Fin 11) : Test model 8 11 := .scalar () a b

/-- Advance pointer register `r` by one cell. -/
def next (r : Fin 8) : SortCode := instr (.move .next r r)

/-- Decrement scalar register `r` by one. -/
def dec (r : Fin 11) : SortCode := instr (.scalar .sub r r one)

/-- Copy scalar register `src` into `dst`. -/
def copyScalar (dst src : Fin 11) : SortCode := instr (.copyData dst src)

/-- Copy pointer register `src` into `dst`. -/
def copyRef (dst src : Fin 8) : SortCode := instr (.copyAddr dst src)

/-- Store `lvalue` and pointer `item` at `out`, then advance `out` and `head`. -/
def writeEntry (head item : Fin 8) : SortCode :=
  instr (.storeData out lvalue) ▷ instr (.storeAddr out item) ▷ next out ▷ next head

/-- Emit one entry from `head`/`item` to `out` and decrement `count`. -/
def emit (head item : Fin 8) (count : Fin 11) : SortCode :=
  instr (.loadData lvalue head) ▷ (writeEntry head item ▷ dec count)

/-- One iteration of initial buffer population: write `(len - remain, key)` and advance. -/
def initStep : SortCode :=
  instr (.scalar .sub lvalue len remain) ▷ (writeEntry key key ▷ dec remain)

/-- Populate the primary buffer with `(0, &keys[0]), ..., (n - 1, &keys[n - 1])`. -/
def initEntries : SortCode :=
  copyRef out src ▷ copyScalar remain len ▷ .loopUntil (less remain one) initStep

/-- Claim `min remain width` items into `count` and subtract `count` from `remain`. -/
def takeRun (count : Fin 11) : SortCode :=
  .branch (less remain width) (copyScalar count remain) (copyScalar count width) ▷
    instr (.scalar .sub remain remain count)

/-- Load the right key address and both head keys into `lvalue` and `rvalue`. -/
def compareHeads : SortCode :=
  instr (.loadAddr rkey right) ▷ instr (.loadData lvalue lkey) ▷ instr (.loadData rvalue rkey)

/-- One stable comparison-and-emit step while the left run is nonempty. -/
def mergeStep : SortCode :=
  instr (.loadAddr lkey left) ▷
    .branch (less zero rcount)
      (compareHeads ▷
        .branch (less rvalue lvalue) (emit right rkey rcount) (emit left lkey lcount))
      (emit left lkey lcount)

/-- Emit one remaining entry from the right run after the left run is exhausted. -/
def drainRight : SortCode :=
  instr (.loadAddr rkey right) ▷ emit right rkey rcount

/-- Determine `lcount` and `rcount` and walk `right` forward by `lcount` cells from `left`. -/
def preparePair : SortCode :=
  takeRun lcount ▷ takeRun rcount ▷ copyRef right left ▷ copyScalar walk lcount ▷
    .loopUntil (less walk one) (next right ▷ dec walk)

/-- Merge the next adjacent pair of runs of width up to `width`. -/
def mergePair : SortCode :=
  preparePair ▷
    ((.loopUntil (less lcount one) mergeStep ▷ .loopUntil (less rcount one) drainRight) ▷
      copyRef left right)

/-- Swap the `src` and `dst` buffer registers using `left` as a temporary. -/
def swapBuffers : SortCode :=
  copyRef left src ▷ copyRef src dst ▷ copyRef dst left

/-- Double the current run width. -/
def doubleWidth : SortCode := instr (.scalar .add width width width)

/-- Perform one full bottom-up merge pass across all adjacent pairs, swap buffers, and double
`width`. -/
def mergePass : SortCode :=
  copyScalar remain len ▷ copyRef left src ▷ copyRef out dst ▷
    .loopUntil (less remain one) mergePair ▷ swapBuffers ▷ doubleWidth

/-- Fast path for sorting exactly two keys directly into `src`. -/
def sortTwo : SortCode :=
  instr (.loadData lvalue key) ▷ next key ▷ instr (.loadData rvalue key) ▷
    copyRef out src ▷
    .branch (less rvalue lvalue)
      (instr (.storeData out one) ▷ next out ▷ instr (.storeData out zero))
      (instr (.storeData out zero) ▷ next out ▷ instr (.storeData out one))

/-! ### Interleaved Word-RAM lowering -/

/-- Map a local pointer register `0..7` to Word-RAM register `0..7`. -/
def ptrReg (i : Fin 8) : Fin 20 := i.castLE (by decide)

/-- Map a local scalar register `0..10` to Word-RAM register `8..18`. -/
def scalarReg (i : Fin 11) : Fin 20 := ⟨8 + i.val, by omega⟩

/-- Scratch Word-RAM register `19` holding `ptr + 1` for reference-field loads and stores. -/
def fieldAddr : Fin 20 := 19

/-- Lift a single standard Word-RAM operation into `WordCode`. -/
def wordOp (o : Cslib.WordRAM.Op .standard 20) : WordCode := Cslib.WordRAM.Code.op o

/-- Lower a local-address RAM operation to interleaved Word-RAM code. Keys occupy one word each
(stride `one`), while buffer entries occupy two adjacent words (stride `two`). -/
def lowerWordOp : Cslib.WordRAM.Local.Op model 8 11 → WordCode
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

/-- Lower a local-address RAM test to a Word-RAM branch condition. -/
def lowerWordTest : Cslib.WordRAM.Local.Test model 8 11 → Cond 20
  | .addrEq a b => .eq (ptrReg a) (ptrReg b)
  | .scalar _ a b => .lt (scalarReg a) (scalarReg b)

/-- Structurally lower `SortCode` to interleaved 20-register `WordCode`. -/
def lowerWordCode : SortCode → WordCode
  | .skip => .skip
  | .op o => lowerWordOp o
  | .seq a b => .seq (lowerWordCode a) (lowerWordCode b)
  | .branch t a b => .branch (lowerWordTest t) (lowerWordCode a) (lowerWordCode b)
  | .loop t b => .loop (lowerWordTest t) (lowerWordCode b)
  | .loopUntil t b => .loopUntil (lowerWordTest t) (lowerWordCode b)

/-- Local-address execution within `t` instructions. -/
abbrev within {cells : ℕ} (c : SortCode) (x y : MachineState cells) (t : ℕ) :=
  Program.ExecWithin (instructionSet model cells 8 11) c x y t

/-- Standard Word-RAM execution within `t` instructions at word width `w`. -/
abbrev wordWithin (w : ℕ) (c : WordCode) (x y : WordData) (t : ℕ) :=
  Cslib.Program.ExecWithin (Cslib.WordRAM.instructionSet w .standard 20) c x y t

/-! ### Register disjointness and interleaved address map -/

section RegisterDisjointness

private theorem ptrReg_ne_scalarReg (r : Fin 8) (s : Fin 11) : ptrReg r ≠ scalarReg s := by
  intro h
  have hv := congrArg Fin.val h
  simp only [ptrReg, Fin.val_castLE, scalarReg] at hv
  omega

private theorem scalarReg_ne_ptrReg (s : Fin 11) (r : Fin 8) : scalarReg s ≠ ptrReg r :=
  (ptrReg_ne_scalarReg r s).symm

private theorem ptrReg_ne_fieldAddr (r : Fin 8) : ptrReg r ≠ fieldAddr := by
  intro h
  have hv := congrArg Fin.val h
  simp only [ptrReg, Fin.val_castLE, fieldAddr] at hv
  omega

private theorem scalarReg_ne_fieldAddr (s : Fin 11) : scalarReg s ≠ fieldAddr := by
  intro h
  have hv := congrArg Fin.val h
  simp only [scalarReg, fieldAddr] at hv
  omega

private theorem ptrReg_injective : Function.Injective ptrReg := fun _ _ h =>
  Fin.ext (by simpa [ptrReg] using congrArg Fin.val h)

private theorem scalarReg_injective : Function.Injective scalarReg := by
  intro a b h
  have hv := congrArg Fin.val h
  simp only [scalarReg] at hv
  exact Fin.ext (by omega)

private theorem wordPrimitive {w : ℕ} {o : Cslib.WordRAM.Op .standard 20} {x y : WordData}
    (h : o.eval w x = some y) : wordWithin w (wordOp o) x y 1 :=
  Cslib.Program.ExecWithin.op h

end RegisterDisjointness

/-- Interleaved word address of local cell `p`: keys `[0, n)` have stride 1 and buffer cells
`[n, 3 * n)` have stride 2. The map is continuous at `p = n`. -/
def wordPos (n p : ℕ) : ℕ := if p < n then p else n + 2 * (p - n)

section WordPos

variable {n : ℕ}

private theorem wordPos_injective (n : ℕ) : Function.Injective (wordPos n) := by
  intro a b h
  unfold wordPos at h
  split at h <;> split at h <;> omega

private theorem wordPos_ne_succ {a b : ℕ} (hb : n ≤ b) : wordPos n a ≠ wordPos n b + 1 := by
  unfold wordPos
  split <;> split <;> omega

private theorem wordPos_succ_of_lt {p : ℕ} (h : p < n) : wordPos n (p + 1) = wordPos n p + 1 := by
  unfold wordPos
  split <;> omega

private theorem wordPos_succ_of_ge {p : ℕ} (h : n ≤ p) : wordPos n (p + 1) = wordPos n p + 2 := by
  unfold wordPos
  split <;> split <;> omega

private theorem wordPos_add_of_ge {p : ℕ} (h : n ≤ p) (i : ℕ) :
    wordPos n (p + i) = wordPos n p + 2 * i := by
  unfold wordPos
  split <;> split <;> omega

private theorem wordPos_le_bound (a : Fin (3 * n)) : wordPos n a.val + 2 ≤ 5 * n + 2 := by
  have hlt := a.isLt
  unfold wordPos
  split <;> omega

end WordPos

/-! ### Lockstep simulation relation and `BothWithin` combinators -/

/-- Lockstep simulation relation between a local-address RAM state and an interleaved Word-RAM
state. -/
structure WordSim (n : ℕ) (x : MachineState (3 * n)) (s : WordData) : Prop where
  /-- Every scalar register matches its lowered Word-RAM register. -/
  scalars : ∀ r : Fin 11, s.regs (scalarReg r) = x.scalars r
  /-- Every non-null pointer register maps through `wordPos n`. -/
  addr : ∀ r (a : Fin (3 * n)), x.addr r = some a → s.regs (ptrReg r) = wordPos n a.val
  /-- Every cell's numeric payload sits at `wordPos n a`. -/
  values : ∀ a : Fin (3 * n), s.mem (wordPos n a.val) = x.values a
  /-- Every buffer cell's non-null reference sits at `wordPos n a + 1`. -/
  refs : ∀ a : Fin (3 * n), n ≤ a.val → ∀ k, x.refs a = some k →
    s.mem (wordPos n a.val + 1) = wordPos n k.val

/-- The prepared local-address and Word-RAM input states satisfy `WordSim`. -/
theorem wordSim_input (keys : List ℕ) :
    WordSim keys.length (inputState keys) (wordRAMInput keys).data := by
  refine ⟨?_, ?_, ?_, fun _ _ _ h => by cases h⟩
  · -- Scalar registers agree on `len`, `one`, `two`, and default to `0`.
    intro r
    fin_cases r <;> rfl
  · -- Pointer registers map `key ↦ 0`, `src ↦ n`, `dst ↦ 3 * n`.
    intro r a ha
    simp only [inputState] at ha
    split at ha
    · next hn =>
      fin_cases r
      · cases ha
        simp [wordRAMInput, wordPos, hn, ptrReg, wordRAMResultReg]
      · cases ha
        simp [wordRAMInput, wordPos, ptrReg, wordRAMResultReg]
      · cases ha
        have hwp : wordPos keys.length (2 * keys.length) = 3 * keys.length := by
          unfold wordPos
          split <;> omega
        simpa [wordRAMInput, ptrReg, wordRAMResultReg] using hwp.symm
      all_goals cases ha
    · cases ha
  · -- Key words agree on `[0, n)` and both read `0` beyond `n`.
    intro a
    simp only [wordRAMInput, inputState, wordPos]
    split
    · rfl
    · next hge =>
      have h1 : keys.length ≤ a.val := by omega
      have h2 : keys.length ≤ keys.length + 2 * (a.val - keys.length) := by omega
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-- Transfer a buffer readback from local memory through `WordSim` to interleaved Word-RAM memory
at stride 2 from `wordRAMResultReg`. -/
theorem wordSim_readback {n : ℕ} {x : MachineState (3 * n)} {s : WordData}
    {base : Fin (3 * n)} {output : List ℕ}
    (hsim : WordSim n x s) (hres : x.addr resultReg = some base) (hlo : n ≤ base.val)
    (hroom : base.val + output.length ≤ 3 * n)
    (hvals : ∀ i (hi : i < output.length), x.values ⟨base.val + i, by omega⟩ = output[i]) :
    ∀ i (hi : i < output.length), s.mem (s.regs wordRAMResultReg + 2 * i) = output[i] := by
  intro i hi
  have hreg : wordRAMResultReg = ptrReg resultReg := rfl
  rw [hreg, hsim.addr resultReg base hres, ← wordPos_add_of_ge hlo i,
    hsim.values ⟨base.val + i, by omega⟩]
  exact hvals i hi

/-- Joint execution on both the local-address RAM (within `tL`) and its interleaved Word-RAM
lowering (within `tW`), preserving `WordSim`. -/
structure BothWithin (n : ℕ) (c : SortCode) (x y : MachineState (3 * n)) (tL tW : ℕ) : Prop where
  /-- Local-address execution within `tL` instructions. -/
  localExec : within c x y tL
  /-- Lockstep Word-RAM execution within `tW` instructions preserving `WordSim`. -/
  wordSim : ∀ w, Fits w (5 * n + 2) → ∀ s, WordSim n x s →
    ∃ s', wordWithin w (lowerWordCode c) s s' tW ∧ WordSim n y s'

section ControlCombinators

variable {n : ℕ}

private theorem less_holds {cells : ℕ} (x : MachineState cells) (a b : Fin 11) :
    (instructionSet model cells 8 11).Holds (less a b) x ↔ x.scalars a < x.scalars b := by
  simp [less, model]

private theorem wordLess_holds {x : MachineState (3 * n)} {s : WordData}
    (hs : WordSim n x s) (a b : Fin 11) :
    (lowerWordTest (less a b)).Holds s ↔ x.scalars a < x.scalars b := by
  change s.regs (scalarReg a) < s.regs (scalarReg b) ↔ _
  rw [hs.scalars, hs.scalars]

theorem BothWithin.mono {c : SortCode} {x y : MachineState (3 * n)} {tL tW tL' tW' : ℕ}
    (h : BothWithin n c x y tL tW) (hL : tL ≤ tL') (hW : tW ≤ tW') :
    BothWithin n c x y tL' tW' where
  localExec := h.localExec.mono hL
  wordSim w hf s hs := by
    obtain ⟨s', hw, hsim⟩ := h.wordSim w hf s hs
    exact ⟨s', hw.mono hW, hsim⟩

theorem BothWithin.skip {x : MachineState (3 * n)} :
    BothWithin n .skip x x 0 0 where
  localExec := Program.ExecWithin.skip
  wordSim _ _ s hs := ⟨s, Program.ExecWithin.skip, hs⟩

theorem BothWithin.seq {c₁ c₂ : SortCode} {x y z : MachineState (3 * n)} {l₁ w₁ l₂ w₂ : ℕ}
    (h₁ : BothWithin n c₁ x y l₁ w₁) (h₂ : BothWithin n c₂ y z l₂ w₂) :
    BothWithin n (c₁ ▷ c₂) x z (l₁ + l₂) (w₁ + w₂) where
  localExec := h₁.localExec.seq h₂.localExec
  wordSim w hf s hs := by
    obtain ⟨s₁, hs₁, hsim₁⟩ := h₁.wordSim w hf s hs
    obtain ⟨s₂, hs₂, hsim₂⟩ := h₂.wordSim w hf s₁ hsim₁
    exact ⟨s₂, hs₁.seq hs₂, hsim₂⟩

theorem BothWithin.branch_pos {a b : Fin 11} {pos neg : SortCode}
    {x y : MachineState (3 * n)} {tL tW : ℕ}
    (ht : x.scalars a < x.scalars b) (h : BothWithin n pos x y tL tW) :
    BothWithin n (.branch (less a b) pos neg) x y (tL + 1) (tW + 1) where
  localExec := Program.ExecWithin.branch_pos ((less_holds x a b).2 ht) h.localExec
  wordSim w hf s hs := by
    obtain ⟨s', hw, hsim⟩ := h.wordSim w hf s hs
    exact ⟨s', Program.ExecWithin.branch_pos ((wordLess_holds hs a b).2 ht) hw, hsim⟩

theorem BothWithin.branch_neg {a b : Fin 11} {pos neg : SortCode}
    {x y : MachineState (3 * n)} {tL tW : ℕ}
    (ht : ¬x.scalars a < x.scalars b) (h : BothWithin n neg x y tL tW) :
    BothWithin n (.branch (less a b) pos neg) x y (tL + 2) (tW + 2) where
  localExec := Program.ExecWithin.branch_neg (fun h' => ht ((less_holds x a b).1 h')) h.localExec
  wordSim w hf s hs := by
    obtain ⟨s', hw, hsim⟩ := h.wordSim w hf s hs
    exact ⟨s', Program.ExecWithin.branch_neg (fun h' => ht ((wordLess_holds hs a b).1 h')) hw, hsim⟩

theorem BothWithin.loopUntil_exit {a b : Fin 11} {body : SortCode}
    {x : MachineState (3 * n)} (ht : x.scalars a < x.scalars b) :
    BothWithin n (.loopUntil (less a b) body) x x 1 1 where
  localExec := Program.ExecWithin.loopUntil_exit ((less_holds x a b).2 ht)
  wordSim _ _ s hs :=
    ⟨s, Program.ExecWithin.loopUntil_exit ((wordLess_holds hs a b).2 ht), hs⟩

theorem BothWithin.loopUntil_iter {a b : Fin 11} {body : SortCode}
    {x y z : MachineState (3 * n)} {l₁ w₁ l₂ w₂ : ℕ}
    (ht : ¬x.scalars a < x.scalars b)
    (h₁ : BothWithin n body x y l₁ w₁)
    (h₂ : BothWithin n (.loopUntil (less a b) body) y z l₂ w₂) :
    BothWithin n (.loopUntil (less a b) body) x z (l₁ + l₂ + 2) (w₁ + w₂ + 2) where
  localExec := Program.ExecWithin.loopUntil_iter
    (fun h => ht ((less_holds x a b).1 h)) h₁.localExec h₂.localExec
  wordSim w hf s hs := by
    obtain ⟨s₁, hs₁, hsim₁⟩ := h₁.wordSim w hf s hs
    obtain ⟨s₂, hs₂, hsim₂⟩ := h₂.wordSim w hf s₁ hsim₁
    exact ⟨s₂, Program.ExecWithin.loopUntil_iter
      (fun h => ht ((wordLess_holds hs a b).1 h)) hs₁ hs₂, hsim₂⟩

theorem BothWithin.loop_exit {a b : Fin 11} {body : SortCode}
    {x : MachineState (3 * n)} (ht : ¬x.scalars a < x.scalars b) :
    BothWithin n (.loop (less a b) body) x x 2 2 where
  localExec := Program.ExecWithin.loop_exit (fun h => ht ((less_holds x a b).1 h))
  wordSim _ _ s hs :=
    ⟨s, Program.ExecWithin.loop_exit (fun h => ht ((wordLess_holds hs a b).1 h)), hs⟩

theorem BothWithin.loop_iter {a b : Fin 11} {body : SortCode}
    {x y z : MachineState (3 * n)} {l₁ w₁ l₂ w₂ : ℕ}
    (ht : x.scalars a < x.scalars b)
    (h₁ : BothWithin n body x y l₁ w₁)
    (h₂ : BothWithin n (.loop (less a b) body) y z l₂ w₂) :
    BothWithin n (.loop (less a b) body) x z (l₁ + l₂ + 2) (w₁ + w₂ + 2) where
  localExec := Program.ExecWithin.loop_iter
    ((less_holds x a b).2 ht) h₁.localExec h₂.localExec
  wordSim w hf s hs := by
    obtain ⟨s₁, hs₁, hsim₁⟩ := h₁.wordSim w hf s hs
    obtain ⟨s₂, hs₂, hsim₂⟩ := h₂.wordSim w hf s₁ hsim₁
    exact ⟨s₂, Program.ExecWithin.loop_iter
      ((wordLess_holds hs a b).2 ht) hs₁ hs₂, hsim₂⟩

theorem BothWithin.loopUntil_potential (a b : Fin 11) (body : SortCode)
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
      have hdecr : ΦL y < ΦL x := by omega
      obtain ⟨z, hz, hPz, htz⟩ := ih y hdecr hPy
      exact ⟨z, (BothWithin.loopUntil_iter ht hy hz).mono (by omega) (by omega), hPz, htz⟩

theorem BothWithin.countdown {tL tW : ℕ} (counter : Fin 11) (body : SortCode)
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
      have hmul (T : ℕ) :
          T + 2 + ((z.scalars counter : ℕ) - 1) * (T + 2) ≤
            (z.scalars counter : ℕ) * (T + 2) := by
        calc T + 2 + ((z.scalars counter : ℕ) - 1) * (T + 2)
            = (1 + ((z.scalars counter : ℕ) - 1)) * (T + 2) := by
                rw [Nat.add_mul, Nat.one_mul]
          _ = (z.scalars counter : ℕ) * (T + 2) := by
                rw [Nat.add_sub_cancel' hpos]
          _ ≤ (z.scalars counter : ℕ) * (T + 2) := le_rfl
      exact ⟨y, tL, tW, hy, hPy, hdec ▸ hmul tL, hdec ▸ hmul tW⟩)
    hx
  exact ⟨y, hy, hPy, Nat.lt_one_iff.mp (hone y hPy ▸ hlt)⟩

end ControlCombinators

/-! ### Primitive operations under lockstep simulation -/

section Primitives

variable {n : ℕ}

theorem both_copyAddr (dst src : Fin 8) (x : MachineState (3 * n)) :
    BothWithin n (copyRef dst src) x ((Op.copyAddr dst src).eval x) 1 1 where
  localExec := Program.ExecWithin.op rfl
  wordSim _ _ s hs := by
    refine ⟨s.set (ptrReg dst) (s.regs (ptrReg src)), wordPrimitive rfl, ?_⟩
    refine ⟨fun r => by simp [Op.eval, scalarReg_ne_ptrReg, hs.scalars], ?_, hs.values, hs.refs⟩
    intro r a ha
    by_cases h : r = dst
    · subst h
      simp only [Op.eval, Function.update_self] at ha
      simpa using hs.addr src a ha
    · simp only [Op.eval, Function.update_of_ne h] at ha
      simp [ptrReg_injective.ne h, hs.addr r a ha]

theorem both_copyData (dst src : Fin 11) (x : MachineState (3 * n)) :
    BothWithin n (copyScalar dst src) x ((Op.copyData dst src).eval x) 1 1 where
  localExec := Program.ExecWithin.op rfl
  wordSim _ _ s hs := by
    refine ⟨s.set (scalarReg dst) (s.regs (scalarReg src)), wordPrimitive rfl, ?_⟩
    refine ⟨?_, fun r a ha => by simp [ptrReg_ne_scalarReg, hs.addr r a ha], hs.values, hs.refs⟩
    intro r
    by_cases h : r = dst
    · subst h
      simp [Op.eval, hs.scalars]
    · simp [Op.eval, h, scalarReg_injective.ne h, hs.scalars]

theorem both_scalar (op : Scalar) (dst a b : Fin 11) (x : MachineState (3 * n))
    (hfit : model.evalOp op (x.scalars a) (x.scalars b) ≤ 5 * n + 2) :
    BothWithin n (instr (.scalar op dst a b)) x
      ((Op.scalar (M := model) op dst a b).eval x) 1 1 where
  localExec := Program.ExecWithin.op rfl
  wordSim w hw s hs := by
    refine ⟨s.set (scalarReg dst) (model.evalOp op (x.scalars a) (x.scalars b)),
      wordPrimitive ?_, ?_⟩
    · cases op <;>
        (rw [Cslib.WordRAM.Op.eval_bin, hs.scalars, hs.scalars]
         exact Cslib.WordRAM.Data.put_of_fits (hw.of_le hfit))
    · refine ⟨?_, fun r p hp => by simp [ptrReg_ne_scalarReg, hs.addr r p hp], hs.values, hs.refs⟩
      intro r
      by_cases h : r = dst
      · subst h
        simp [Op.eval]
      · simp [Op.eval, h, scalarReg_injective.ne h, hs.scalars]

theorem both_next (r : Fin 8) (x : MachineState (3 * n)) {a : Fin (3 * n)}
    (hr : x.addr r = some a)
    (hstride : if r = key then a.val < n ∧ x.scalars one = 1
      else n ≤ a.val ∧ x.scalars two = 2) :
    BothWithin n (next r) x ((Op.move .next r r).eval x) 1 1 where
  localExec := Program.ExecWithin.op rfl
  wordSim w hw s hs := by
    -- Compute the lowered word stride (`1` for `key`, `2` for buffer cursors).
    let step : ℕ := if r = key then 1 else 2
    have hstep : s.regs (scalarReg (if r = key then one else two)) = step := by
      rw [hs.scalars]
      by_cases hk : r = key
      · simp only [hk, ↓reduceIte, step] at hstride ⊢
        exact hstride.2
      · simp only [hk, ↓reduceIte, step] at hstride ⊢
        exact hstride.2
    have hbound : wordPos n a.val + step ≤ 5 * n + 2 := by
      have haBound := wordPos_le_bound a
      dsimp only [step]
      split <;> omega
    -- Execute the Word-RAM addition and verify `WordSim` preservation.
    refine ⟨s.set (ptrReg r) (wordPos n a.val + step), wordPrimitive ?_, ?_⟩
    · rw [Cslib.WordRAM.Op.eval_bin, hs.addr r a hr, hstep]
      exact Cslib.WordRAM.Data.put_of_fits (hw.of_le hbound)
    · refine ⟨fun j => by simp [Op.eval, hr, scalarReg_ne_ptrReg, hs.scalars], ?_, ?_, ?_⟩
      · intro j b hb
        by_cases hj : j = r
        · subst hj
          simp only [Op.eval, hr, Option.elim_some, Function.update_self, Direction.move] at hb
          split at hb
          · cases Option.some.inj hb
            simp only [Cslib.WordRAM.Data.set_regs, Function.update_self]
            by_cases hk : j = key
            · simp only [hk, ↓reduceIte, step] at hstride ⊢
              exact (wordPos_succ_of_lt hstride.1).symm
            · simp only [hk, ↓reduceIte, step] at hstride ⊢
              exact (wordPos_succ_of_ge hstride.1).symm
          · cases hb
        · simp only [Op.eval, hr, Option.elim_some, Function.update_of_ne hj] at hb
          simp [ptrReg_injective.ne hj, hs.addr j b hb]
      · simp only [Op.eval, hr, Option.elim_some, Cslib.WordRAM.Data.set_mem]
        exact hs.values
      · simp only [Op.eval, hr, Option.elim_some, Cslib.WordRAM.Data.set_mem]
        exact hs.refs

theorem both_loadData (dst : Fin 11) (src : Fin 8) (x : MachineState (3 * n))
    {a : Fin (3 * n)} (hsrc : x.addr src = some a) :
    BothWithin n (instr (.loadData dst src)) x ((Op.loadData dst src).eval x) 1 1 where
  localExec := Program.ExecWithin.op rfl
  wordSim _ _ s hs := by
    refine ⟨s.set (scalarReg dst) (s.mem (s.regs (ptrReg src))), wordPrimitive rfl,
      ?_, ?_, ?_, ?_⟩
    · intro r
      by_cases h : r = dst
      · subst h
        simp [Op.eval, hsrc, hs.addr src a hsrc, hs.values a]
      · simp [Op.eval, hsrc, h, scalarReg_injective.ne h, hs.scalars]
    · intro r b hb
      simp only [Op.eval, hsrc, Option.elim_some] at hb
      simp [ptrReg_ne_scalarReg, hs.addr r b hb]
    · simp only [Op.eval, hsrc, Option.elim_some, Cslib.WordRAM.Data.set_mem]
      exact hs.values
    · simp only [Op.eval, hsrc, Option.elim_some, Cslib.WordRAM.Data.set_mem]
      exact hs.refs

theorem both_storeData (dst : Fin 8) (src : Fin 11) (x : MachineState (3 * n))
    {a : Fin (3 * n)} (hdst : x.addr dst = some a) :
    BothWithin n (instr (.storeData dst src)) x ((Op.storeData dst src).eval x) 1 1 where
  localExec := Program.ExecWithin.op rfl
  wordSim _ _ s hs := by
    refine ⟨s.write (s.regs (ptrReg dst)) (s.regs (scalarReg src)), wordPrimitive rfl,
      ?_, ?_, ?_, ?_⟩
    · simp only [Op.eval, hdst, Option.elim_some, Cslib.WordRAM.Data.write_regs]
      exact hs.scalars
    · simp only [Op.eval, hdst, Option.elim_some, Cslib.WordRAM.Data.write_regs]
      exact hs.addr
    · intro b
      simp only [Op.eval, hdst, Option.elim_some, Cslib.WordRAM.Data.write_mem,
        hs.addr dst a hdst, hs.scalars]
      by_cases h : b = a
      · subst h
        simp
      · rw [Function.update_of_ne (fun he => h (Fin.ext (wordPos_injective n he))),
          Function.update_of_ne h, hs.values]
    · intro b hb k hk
      simp only [Op.eval, hdst, Option.elim_some] at hk
      simp only [Cslib.WordRAM.Data.write_mem, hs.addr dst a hdst,
        Function.update_of_ne (wordPos_ne_succ hb).symm]
      exact hs.refs b hb k hk

private theorem wordWithin_fieldAddr {w : ℕ} (ptr : Fin 8) (x : MachineState (3 * n))
    {a : Fin (3 * n)} {s : WordData} (hw : Fits w (5 * n + 2))
    (hs : WordSim n x s) (hptr : x.addr ptr = some a) (h1 : x.scalars one = 1) :
    wordWithin w (wordOp (.bin .add fieldAddr (ptrReg ptr) (scalarReg one))) s
      (s.set fieldAddr (wordPos n a.val + 1)) 1 := by
  apply wordPrimitive
  rw [Cslib.WordRAM.Op.eval_bin, hs.addr ptr a hptr, hs.scalars, h1]
  have hle : wordPos n a.val + 1 ≤ 5 * n + 2 := by
    have haBound := wordPos_le_bound a
    omega
  exact Cslib.WordRAM.Data.put_of_fits (hw.of_le hle)

theorem both_loadAddr (dst src : Fin 8) (x : MachineState (3 * n))
    {a : Fin (3 * n)} (hsrc : x.addr src = some a) (ha : n ≤ a.val) (h1 : x.scalars one = 1) :
    BothWithin n (instr (.loadAddr dst src)) x ((Op.loadAddr dst src).eval x) 1 2 where
  localExec := Program.ExecWithin.op rfl
  wordSim w hw s hs := by
    let s₁ := s.set fieldAddr (wordPos n a.val + 1)
    have h₁ := wordWithin_fieldAddr src x hw hs hsrc h1
    let s₂ := s₁.set (ptrReg dst) (s.mem (wordPos n a.val + 1))
    have h₂ : wordWithin w (wordOp (.load (ptrReg dst) fieldAddr)) s₁ s₂ 1 := by
      apply wordPrimitive
      simp [s₁, s₂]
    refine ⟨s₂, h₁.seq h₂, ?_, ?_, ?_, ?_⟩
    · intro r
      simp [Op.eval, hsrc, s₂, s₁, scalarReg_ne_ptrReg, scalarReg_ne_fieldAddr, hs.scalars]
    · intro r b hb
      by_cases h : r = dst
      · subst h
        simp only [Op.eval, hsrc, Option.elim_some, Function.update_self] at hb
        simp only [s₂, Cslib.WordRAM.Data.set_regs, Function.update_self]
        exact hs.refs a ha b hb
      · simp only [Op.eval, hsrc, Option.elim_some, Function.update_of_ne h] at hb
        simp [s₂, s₁, ptrReg_injective.ne h, ptrReg_ne_fieldAddr r, hs.addr r b hb]
    · simp only [Op.eval, hsrc, Option.elim_some, s₂, s₁, Cslib.WordRAM.Data.set_mem]
      exact hs.values
    · simp only [Op.eval, hsrc, Option.elim_some, s₂, s₁, Cslib.WordRAM.Data.set_mem]
      exact hs.refs

theorem both_storeAddr (dst src : Fin 8) (x : MachineState (3 * n))
    {a : Fin (3 * n)} (hdst : x.addr dst = some a) (ha : n ≤ a.val) (h1 : x.scalars one = 1) :
    BothWithin n (instr (.storeAddr dst src)) x ((Op.storeAddr dst src).eval x) 1 2 where
  localExec := Program.ExecWithin.op rfl
  wordSim w hw s hs := by
    let s₁ := s.set fieldAddr (wordPos n a.val + 1)
    have h₁ := wordWithin_fieldAddr dst x hw hs hdst h1
    let s₂ := s₁.write (wordPos n a.val + 1) (s.regs (ptrReg src))
    have h₂ : wordWithin w (wordOp (.store fieldAddr (ptrReg src))) s₁ s₂ 1 := by
      apply wordPrimitive
      simp [s₁, s₂, ptrReg_ne_fieldAddr src]
    refine ⟨s₂, h₁.seq h₂, ?_, ?_, ?_, ?_⟩
    · intro r
      simp [Op.eval, hdst, s₂, s₁, scalarReg_ne_fieldAddr r, hs.scalars]
    · intro r b hb
      simp only [Op.eval, hdst, Option.elim_some] at hb
      simp [s₂, s₁, ptrReg_ne_fieldAddr r, hs.addr r b hb]
    · intro b
      simp only [Op.eval, hdst, Option.elim_some, s₂, s₁, Cslib.WordRAM.Data.write_mem,
        Cslib.WordRAM.Data.set_mem, Function.update_of_ne (wordPos_ne_succ ha)]
      exact hs.values b
    · intro b hb k hk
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
        exact hs.refs b hb k hk

end Primitives

end Cslib.Algorithms.WordRAM.MergeSort.LocalRef.Internal
