/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Rope.WordRAM.Fold
import CslibFrontier.DataStructure.Rope.WordRAM.Get
import CslibFrontier.DataStructure.Rope.WordRAM.Map
import CslibFrontier.DataStructure.Rope.WordRAM.OfList
import CslibFrontier.DataStructure.Rope.WordRAM.ToList

/-!
# Rope lookup, traversal, construction, folds and map on the word RAM

`getCode` runs on a height-two rope stored at concrete addresses. A successful lookup that turns
right at every node takes exactly the proved bound `14 * height + 14`. An index past the end and
the empty rope report a miss. A stale cached length is followed, as `Rope.get?` follows it.

`toListCode` writes the same rope's elements in order, with a stack of three words, and stays
within `21 * records + 7 * length + 10`. A stale cached length does not affect the traversal.

`ofListCode` builds ropes from input blocks within `7 * n + 113 * k + 17` instructions, and
`toListCode` reads the elements back. The records end at `A + n + 7 * k - 5` for `k ≥ 1` (and
`A + 2` for `k = 0`), the input is unchanged, and the call stack stays within `3 * ⌈log₂ k⌉`
words.

`foldlCode` and `foldrCode` fold the same rope with three steps whose contracts are proved here:
the maximum in a register, a step that keeps the element, and the maximum in a memory word. The
second step shows the order of the visits. The fold contracts are also applied to the stored
rope.

`mapCode` copies the same rope with two steps whose contracts are proved here: one that adds one,
and one that looks the element up in a table of squares in its memory block. Both copies read
back in order with `toListCode`. A node whose children share one leaf record gets two copies of
the leaf, and the source is unchanged.
-/

set_option linter.hashCommand false

namespace CslibFrontierTests.RopeWordRAM

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.Rope.WordRAM

private def sample : Rope ℕ :=
  .node 5 2 (.leaf [10, 11]) (.node 3 1 (.leaf [12]) (.leaf [13, 14]))

/-- `sample` with the root at `0`, its leaves at `5` and `14`, `17`, and the inner node at `9`. -/
private def sampleMem : List ℕ :=
  [2, 5, 2, 5, 9, 1, 2, 10, 11, 2, 3, 1, 14, 17, 1, 1, 12, 1, 2, 13, 14]

private def start (mem : List ℕ) (i : ℕ) : Data 10 :=
  ⟨![0, i, 0, 0, 0, 0, 0, 0, 0, 0], fun a => mem.getD a 0⟩

example : Encodes 21 (fun a => sampleMem.getD a 0) 0 sample := by
  simp only [sample, Encodes, sampleMem]; decide

-- Index 4 turns right twice and is found: exactly `14 * 2 + 14` instructions.
#guard match getCode.eval 8 4 (start sampleMem 4) with
  | some (y, t) => y.regs GetReg.rFound == 1 && y.regs GetReg.rVal == 14 && t == 42
  | none => false

-- Index 0 turns left once and stops at the first leaf.
#guard match getCode.eval 8 4 (start sampleMem 0) with
  | some (y, t) => y.regs GetReg.rFound == 1 && y.regs GetReg.rVal == 10 && t == 24
  | none => false

-- Index 7 is past the end: a miss, with `rVal` left at `0`.
#guard match getCode.eval 8 4 (start sampleMem 7) with
  | some (y, t) => y.regs GetReg.rFound == 0 && y.regs GetReg.rVal == 0 && t == 40
  | none => false

-- The empty rope is a miss after the initialization and the loop exit.
#guard match getCode.eval 8 4 (start [0, 0] 0) with
  | some (y, t) => y.regs GetReg.rFound == 0 && t == 9
  | none => false

/-- The left child caches length `1` but holds two elements. -/
private def stale : Rope ℕ := .node 3 2 (.node 1 1 (.leaf [10]) (.leaf [11])) (.leaf [12])

private def staleMem : List ℕ :=
  [2, 3, 2, 5, 16, 2, 1, 1, 10, 13, 1, 1, 10, 1, 1, 11, 1, 1, 12]

example : Encodes 19 (fun a => staleMem.getD a 0) 0 stale := by
  simp only [stale, Encodes, staleMem]; decide

example : stale.get? 1 = some 12 ∧ stale.toList[1]? = some 11 := by decide

-- The program follows the cached length, as `Rope.get?` does.
#guard match getCode.eval 8 4 (start staleMem 1) with
  | some (y, _) => y.regs GetReg.rFound == 1 && y.regs GetReg.rVal == 12
  | none => false

/-! ### Traversal -/

/-- Put the root at `0`, the output at `40` and the stack at `30`; unused memory holds `91`. -/
private def traversal (mem : List ℕ) : Data 14 :=
  ⟨![0, 40, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], fun a => mem.getD a 91⟩

-- Five records and five elements: `141` instructions against the bound `21 * 5 + 7 * 5 + 10`.
#guard match toListCode.eval 8 20 (traversal sampleMem) with
  | some (y, t) => (List.range 5).map (fun q => y.mem (40 + q)) == sample.toList &&
      y.regs ToListReg.rOut == 45 && t == 141 && records sample = 5
  | none => false

-- The stack stays within `structuralHeight + 1 = 3` words below the output.
#guard match toListCode.eval 8 20 (traversal sampleMem) with
  | some (y, _) => y.mem 32 == 91 &&
      (List.range 7).all (fun i => y.mem (33 + i) == 91) &&
      (List.range 30).all fun b => y.mem b == sampleMem.getD b 91
  | none => false

-- The stale length cache is not read: all three elements are written in order.
#guard match toListCode.eval 8 20 (traversal staleMem) with
  | some (y, _) => (List.range 3).map (fun q => y.mem (40 + q)) == stale.toList &&
      (List.range 7).all (fun i => y.mem (33 + i) == 91)
  | none => false

-- The empty rope writes nothing.
#guard match toListCode.eval 8 20 (traversal [0, 0]) with
  | some (y, t) => y.regs ToListReg.rOut == 40 && t == 22 && y.mem 31 == 91 && y.mem 40 == 91
  | none => false

/-! ### Construction -/

/-- Put the input at address zero, the allocation frontier at `A` and the frame stack at `T`.
Uninitialized registers and unused memory contain nonzero words. -/
private def construction (xs : List ℕ) (B A T : ℕ) : Data 29 :=
  ⟨fun i => [0, xs.length, B, A, T].getD i.val 43, fun a => xs.getD a 91⟩

/-- Traverse the rope at `rRoot` with the stack at `S` and the output at `O`. -/
private def readback (y : Data 29) (S O : ℕ) : Data 14 :=
  ⟨fun i => [y.regs OfListReg.rRoot, O, S].getD i.val 0, y.mem⟩

private def roundTrip (xs : List ℕ) (y : Data 29) (S O : ℕ) : Bool :=
  match toListCode.eval 16 200 (readback y S O) with
  | some (z, _) => (List.range xs.length).map (fun q => z.mem (O + q)) == xs
  | none => false

-- With chunk lengths [2, 2, 1], the root points to a leaf and a taller right subtree.
-- Its five fields are the tag, length, height and two child pointers.
#guard match ofListCode.eval 16 100 (construction [10, 11, 12, 13, 14] 2 10 60) with
  | some (y, t) =>
      let root := y.regs OfListReg.rRoot
      t == 268 && y.regs OfListReg.rF == 31 && root == 26 &&
        (List.range 5).map (fun i => y.mem (root + i)) == [2, 5, 2, 10, 21] &&
        roundTrip [10, 11, 12, 13, 14] y 32 40 &&
        (List.range 10).all (fun b => y.mem b == [10, 11, 12, 13, 14].getD b 91) &&
        (List.range 30).all (fun i => y.mem (66 + i) == 91)
  | none => false

-- Seventeen single-word chunks use five call frames, with three words in each frame.
#guard match ofListCode.eval 16 200 (construction ((List.range 17).map (· + 100)) 1 20 200) with
  | some (y, t) => t ≤ 7 * 17 + 113 * 17 + 17 && y.regs OfListReg.rF == 20 + 17 + 7 * 17 - 5 &&
      roundTrip ((List.range 17).map (· + 100)) y 400 420 &&
      (List.range 100).all (fun i => y.mem (215 + i) == 91)
  | none => false

-- Empty input writes the two-word empty record and leaves the first stack word untouched.
#guard match ofListCode.eval 16 100 (construction [] 3 10 60) with
  | some (y, t) => t == 9 && y.regs OfListReg.rRoot == 10 && y.regs OfListReg.rF == 12 &&
      y.mem 10 == 0 && y.mem 11 == 0 && y.mem 60 == 91
  | none => false

/-! ### Folds -/

/-- Keep the larger of the state in register `0` and the element. -/
private def maxStep : Step 2 where
  code := .branch (.lt 0 1) (.op (.copy 0 1)) (.op (.copy 0 0))
  arg := 1

private theorem maxStep_spec (w : ℕ) :
    maxStep.Spec w max (Step.InReg 0 (Fits w)) (Fits w) 3 0 0 :=
  .of_reg (by decide) (fun x b a _ _ h0 h1 => by
    dsimp only [maxStep] at h1 ⊢
    by_cases h : b < a
    · wram_exec [h0, h1, h]
      exact ⟨by simp [max_eq_right h.le], fun _ _ => rfl⟩
    · wram_exec [h0, h1, h]
      exact ⟨by simp [max_eq_left (not_lt.mp h)], fun _ _ => rfl⟩)
    fun _ _ hb ha => max_lt hb ha

/-- Replace the state in register `0` with the element. -/
private def lastStep : Step 2 where
  code := .op (.copy 0 1)
  arg := 1

private theorem lastStep_spec (w : ℕ) :
    lastStep.Spec w (fun _ a => a) (Step.InReg 0 fun _ => True) (fun _ => True) 1 0 0 :=
  .of_reg (by decide) (fun x b a _ _ _ h1 => by
    dsimp only [lastStep] at h1 ⊢
    wram_exec [h1]
    exact ⟨rfl, fun _ _ => rfl⟩) fun _ _ _ _ => trivial

/-- Keep the larger of the word at address `50` and the element, in that word. -/
private def memMaxStep : Step 3 where
  code := .seq (.op (.const 1 50)) <| .seq (.op (.load 2 1)) <|
    .branch (.lt 2 0) (.op (.store 1 0)) (.op (.copy 2 2))
  arg := 0

/-- The state of `memMaxStep` is the word at address `50`. -/
private def InCell (w b : ℕ) (x : Data 3) : Prop := x.mem 50 = b ∧ Fits w b

private theorem memMaxStep_spec {w : ℕ} (h50 : Fits w 50) :
    memMaxStep.Spec w max (InCell w) (Fits w) 5 50 1 where
  exec x b a hb ha h0 := by
    obtain ⟨hm, hb⟩ := hb
    dsimp only [memMaxStep] at h0 ⊢
    by_cases h : b < a
    · wram_exec [hm, h0, h, h50]
      exact ⟨⟨by simp [max_eq_right h.le], max_lt hb ha⟩,
        fun m hm' => by
          simp only [Data.write]; exact Function.update_of_ne (by omega) _ _⟩
    · wram_exec [hm, h0, h, h50]
      exact ⟨⟨by simp [max_eq_left (not_lt.mp h), hm], max_lt hb ha⟩, fun _ _ => rfl⟩
  congr _ _ _ hb _ hm := ⟨(hm 50 le_rfl (by omega)).trans hb.1, hb.2⟩

/-- The root of `sample` at `0`, the stack at `30`, the buffer at `40` and the value `z` in the
first register of the step's bank. -/
private def folding {r : ℕ} (z : ℕ) : Data (17 + r) :=
  ⟨fun i => if i = 1 then 40 else if i = 2 then 30 else if i = 17 then z else 0,
    fun a => sampleMem.getD a 0⟩

-- The contract applies to `sample`: the maximum within `21 * 5 + 14 * 5 + 15` instructions.
example : ∃ y, ExecWithin 8 (foldlCode maxStep) (folding 0) y 190 ∧
    y.regs (FoldReg.bank 0) = 14 := by
  obtain ⟨y, hy, hres, -⟩ := foldlCode_spec (maxStep_spec 8) (L := 21) (S₀ := 30) (O := 40)
    (a := 0) (t := sample) (z := 0) (x := folding 0) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by simp only [sample, Encodes, sampleMem, folding]; decide)
    (by decide) rfl rfl rfl ⟨rfl, by decide⟩
  exact ⟨y, hy, hres.1.trans (by decide)⟩

-- A step that keeps its state in memory: the word at `50` ends as the maximum, within
-- `21 * 5 + 16 * 5 + 15` instructions.
example : ∃ y, ExecWithin 8 (foldrCode memMaxStep) (folding 0) y 200 ∧ y.mem 50 = 14 := by
  obtain ⟨y, hy, hres, -⟩ := foldrCode_spec (memMaxStep_spec (w := 8) (by decide)) (L := 21)
    (S₀ := 30) (O := 40) (a := 0) (t := sample) (z := 0) (x := folding 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp only [sample, Encodes, sampleMem, folding]; decide)
    (by decide) rfl rfl rfl ⟨rfl, by decide⟩
  exact ⟨y, hy, hres.1.trans (by decide)⟩

-- The run takes `176` instructions: the step takes the cheaper branch at every new maximum.
#guard match (foldlCode maxStep).eval 8 40 (folding 0) with
  | some (y, t) => y.regs (FoldReg.bank 0) == 14 && t == 176
  | none => false

-- From the right, only the first element is a new maximum: `180` instructions.
#guard match (foldrCode maxStep).eval 8 40 (folding 0) with
  | some (y, t) => y.regs (FoldReg.bank 0) == 14 && t == 180
  | none => false

-- `foldlCode` visits the elements from left to right and `foldrCode` from right to left. The
-- bound is `21 * 5 + 12 * 5 + 15 = 180`.
#guard match (foldlCode lastStep).eval 8 40 (folding 7) with
  | some (y, t) => y.regs (FoldReg.bank 0) == 14 && t == 171
  | none => false

#guard match (foldrCode lastStep).eval 8 40 (folding 7) with
  | some (y, t) => y.regs (FoldReg.bank 0) == 10 && t == 171
  | none => false

-- The step's memory: the word at `50` ends as the maximum, and the rope's records are unchanged.
#guard match (foldlCode memMaxStep).eval 8 40 (folding 0) with
  | some (y, _) => y.mem 50 == 14 && (List.range 30).all fun b => y.mem b == sampleMem.getD b 0
  | none => false

-- The empty rope leaves the state alone, within the bound `21 * 1 + 15`.
#guard match (foldlCode maxStep).eval 8 40
    ⟨(folding 7).regs, fun a => [0, 0].getD a 0⟩ with
  | some (y, t) => y.regs (FoldReg.bank 0) == 7 && t == 27
  | none => false

/-! ### Map -/

/-- Add one to the element in register `1`, into register `0`. -/
private def succStep : Step 3 where
  code := .seq (.op (.const 2 1)) (.op (.bin .add 0 1 2))
  arg := 1

private theorem succStep_spec (w S : ℕ) :
    succStep.Spec w (fun _ a => a + 1) (Step.InReg 0 fun _ => True) (fun a => Fits w (a + 1)) 2
      S 0 :=
  .of_reg (by decide) (fun x b a _ ha _ h1 => by
    have f1 : Fits w 1 := ha.of_le (by omega)
    dsimp only [succStep] at h1 ⊢
    wram_exec [h1, ha, f1]
    exact ⟨by simp, fun _ _ => rfl⟩) fun _ _ _ _ => trivial

/-- The table of squares in the words `100` to `119`. -/
private def squares (m : ℕ → ℕ) : Prop := ∀ i < 20, m (100 + i) = i * i

/-- Look the element up in the table at `100`, into register `0`. -/
private def tableStep : Step 3 where
  code := .seq (.op (.const 2 100)) (.seq (.op (.bin .add 2 2 1)) (.op (.load 0 2)))
  arg := 1

/-- The state of `tableStep`: the last value in register `0`, and the table. -/
private def InTable (b : ℕ) (x : Data 3) : Prop := x.regs 0 = b ∧ squares x.mem

private theorem tableStep_spec {w : ℕ} (h : Fits w 120) :
    tableStep.Spec w (fun _ a => a * a) InTable (· < 20) 3 100 20 where
  exec x b a hb ha h1 := by
    have f100 : Fits w 100 := h.of_le (by omega)
    have fa : Fits w (100 + a) := h.of_le (by omega)
    have ht := hb.2 a ha
    dsimp only [tableStep] at h1 ⊢
    wram_exec [h1, f100, fa, ht]
    exact ⟨⟨by simp, hb.2⟩, fun _ _ => rfl⟩
  congr _ _ _ hb hr hm :=
    ⟨(hr 0 (by decide)).trans hb.1, fun i hi => (hm _ (by omega) (by omega)).trans (hb.2 i hi)⟩

/-- A rope at `0` in `mem`, the copy from `A` and the task stack at `60`. -/
private def mapping (A : ℕ) (mem : ℕ → ℕ) : Data 19 :=
  ⟨fun i => if i = 1 then A else if i = 2 then 60 else 0, mem⟩

/-- `sampleMem` with the table of squares at `100`. -/
private def withSquares (a : ℕ) : ℕ := if 100 ≤ a ∧ a < 120 then (a - 100) * (a - 100)
  else sampleMem.getD a 0

/-- The first `n` elements that `toListCode` writes for the rope at `root`. -/
private def readCopy (m : ℕ → ℕ) (root n : ℕ) : List ℕ :=
  match toListCode.eval 8 40 ⟨![root, 80, 70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m⟩ with
  | some (y, _) => (List.range n).map fun q => y.mem (80 + q)
  | none => []

-- The contract applies to `sample`: the copy at `31` holds `sample.map (· + 1)`, within
-- `42 * 5 + 8 * 5 + 14` instructions.
example : ∃ y, ExecWithin 8 (mapCode succStep 0) (mapping 30 fun a => sampleMem.getD a 0) y 264 ∧
    y.mem 30 = 31 ∧ Encodes 52 y.mem 31 (sample.map (· + 1)) := by
  obtain ⟨y, hy, hA, he, -⟩ := mapCode_spec (succStep_spec 8 100) (fun _ _ _ h => h.1) (L := 21)
    (A := 30) (T := 60) (cap := 3) (a := 0) (t := sample) (z := 0)
    (x := mapping 30 fun a => sampleMem.getD a 0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp only [sample, Encodes, sampleMem, mapping]; decide) (by decide) rfl rfl rfl
    ⟨rfl, trivial⟩
  exact ⟨y, hy, hA, he⟩

-- A step whose state includes a table in its block: the copy holds the squares.
example : ∃ y, ExecWithin 8 (mapCode tableStep 0) (mapping 30 withSquares) y 269 ∧
    Encodes 52 y.mem 31 (sample.map fun a => a * a) := by
  obtain ⟨y, hy, -, he, -⟩ := mapCode_spec (tableStep_spec (w := 8) (by decide))
    (fun _ _ _ h => h.1) (L := 21) (A := 30) (T := 60) (cap := 3) (a := 0) (t := sample) (z := 0)
    (x := mapping 30 withSquares) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [sample, Encodes, withSquares, sampleMem, mapping]; decide) (by decide) rfl
    rfl rfl ⟨rfl, by simp only [squares, mapping]; decide⟩
  exact ⟨y, hy, he⟩

-- `210` instructions. The copy reads back in order, and the source is unchanged.
#guard match (mapCode succStep 0).eval 8 40 (mapping 30 fun a => sampleMem.getD a 0) with
  | some (y, t) => t == 210 && y.mem 30 == 31 && readCopy y.mem 31 5 == [11, 12, 13, 14, 15] &&
      (List.range 21).all fun b => y.mem b == sampleMem.getD b 0
  | none => false

/-- A node whose two children are the same leaf record, at `5`. -/
private def sharedMem : List ℕ := [2, 4, 1, 5, 5, 1, 2, 10, 11]

-- A shared leaf is copied once for each child, as `Rope.map` copies it: the copied node's
-- children are different records.
#guard match (mapCode succStep 0).eval 8 40 (mapping 20 fun a => sharedMem.getD a 0) with
  | some (y, t) => t == 136 && readCopy y.mem 21 4 == [11, 12, 11, 12] && y.mem 24 != y.mem 25 &&
      (List.range 9).all fun b => y.mem b == sharedMem.getD b 0
  | none => false

#guard match (mapCode tableStep 0).eval 8 40 (mapping 30 withSquares) with
  | some (y, t) => t == 215 && readCopy y.mem 31 5 == [100, 121, 144, 169, 196]
  | none => false

-- The empty rope: one empty record at `21`, within the bound `42 + 14`.
#guard match (mapCode succStep 0).eval 8 40 (mapping 20 fun a => [0, 0].getD a 0) with
  | some (y, t) => t == 34 && y.mem 20 == 21 && y.mem 21 == 0 && y.mem 22 == 0
  | none => false

example : ¬(mapCode succStep 0).ReadsWidth ∧ (mapCode succStep 0).size = succStep.code.size + 70 :=
  ⟨not_readsWidth_mapCode (by decide) 0, mapCode_size succStep 0⟩

end CslibFrontierTests.RopeWordRAM
