/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.Record

/-!
# Append-only bump arena for `CostedIR` on the word RAM

Provides the append-only heap frontier discipline and three `O(1)` structured Word-RAM building
blocks used by `CslibFrontier/Computability/CostedIR/WordRAM/Repr.lean` (and follow-up persistent
map and expression compilation tracked under #2205):

* `ArenaExtends hp hp' mem mem'`: append-only memory growth (`hp ≤ hp'` with all addresses below
  `hp` unchanged), preserving every previously allocated `Cslib.WordRAM.Block.Realizes` cell.
  This is `Cslib.WordRAM.Realization.PreservesBelow hp ⟨mem, hp⟩ ⟨mem', hp'⟩`
  (`CslibFrontier.Computability.WordRAM.Realization.PrefixFrame`), stated directly on bare memory
  functions and frontier naturals because here the frontier lives in a machine register rather
  than a `Memory.State` and to avoid pulling `CslibFrontier.DataStructure.Memory.Spec` into this
  module's imports.
* `allocWords`: bump-allocates and initializes a `k`-word record at frontier `hp` directly on top
  of `Cslib.WordRAM.storeRecord`, advancing `hp` by `k` in exactly `2 * k + 3` instructions
  without zero-filling first (unlike `Cslib.WordRAM.alloc`) and supporting heterogeneous record
  widths without a stack counter (unlike `Cslib.WordRAM.WordStack.push`), while permitting `dst`
  to alias any field register.
* `readField`: loads the word at `*(ptr + offset)` for any static `offset : ℕ` in `3` exact
  instructions by loading `offset` into `cursor` and delegating to `Cslib.WordRAM.readAt`.
* `readNullableField`: loads `*(ptr + offset)` when `ptr ≠ 0` and writes `0` when `ptr = 0`, in
  at most `5` instructions for any static `offset : ℕ` (used for `O(1)` list lengths and cached
  map height/size).

## Main definitions

- `ArenaExtends`: append-only arena extension relation preserving cells below the frontier.
- `allocWords`: bump-allocate and store `k ≥ 1` fields at frontier `hp` (`2 * k + 3` instructions).
- `readField`: load a static field offset `*(ptr + offset)` via `Cslib.WordRAM.readAt` (`3`
  instructions).
- `readNullableField`: read a static field offset of a nullable pointer, returning `0` on null
  (`≤ 5` instructions).

## Main results

- `ArenaExtends.refl`, `ArenaExtends.trans`, `ArenaExtends.of_modifies_ge`,
  `ArenaExtends.of_writeWords`, `ArenaExtends.realizes_block`: preorder and frame-preservation
  laws for append-only arena memory.
- `allocWords_exec`, `allocWords_preserves`, `allocWords_not_readsWidth`, `allocWords_isRandFree`:
  exact `2 * k + 3`-instruction execution, arena extension, block realization, and register frame
  for `allocWords`.
- `readField_exec`, `readField_preserves`, `readField_not_readsWidth`, `readField_isRandFree`:
  exact `3`-instruction execution and register frame for `readField`.
- `readNullableField_execWithin`, `readNullableField_preserves`,
  `readNullableField_not_readsWidth`, `readNullableField_isRandFree`: `≤ 5`-instruction execution
  and register frame for `readNullableField`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib.WordRAM

/-! ## 1. Append-Only Arena Extension -/

/-- Memory `mem'` extends memory `mem` from frontier `hp` to `hp'`: the frontier never shrinks
and every cell strictly below `hp` keeps its value. Equivalently, this is
`Cslib.WordRAM.Realization.PreservesBelow hp ⟨mem, hp⟩ ⟨mem', hp'⟩`, stated directly on bare
memory functions and frontier naturals because here the frontier lives in a register rather than
a `Memory.State`. -/
structure ArenaExtends (hp hp' : ℕ) (mem mem' : ℕ → ℕ) : Prop where
  /-- The arena frontier never shrinks. -/
  le : hp ≤ hp'
  /-- Every address strictly below the old frontier keeps its value. -/
  read_eq : ∀ {a : ℕ}, a < hp → mem' a = mem a

namespace ArenaExtends

/-- Unchanged memory extends itself at any frontier. -/
theorem refl (hp : ℕ) (mem : ℕ → ℕ) : ArenaExtends hp hp mem mem :=
  ⟨le_rfl, fun _ => rfl⟩

/-- Arena extensions compose transitively. -/
theorem trans {hp₁ hp₂ hp₃ : ℕ} {m₁ m₂ m₃ : ℕ → ℕ}
    (h₁ : ArenaExtends hp₁ hp₂ m₁ m₂) (h₂ : ArenaExtends hp₂ hp₃ m₂ m₃) :
    ArenaExtends hp₁ hp₃ m₁ m₃ :=
  ⟨h₁.le.trans h₂.le, fun ha => (h₂.read_eq (ha.trans_le h₁.le)).trans (h₁.read_eq ha)⟩

/-- A memory update modifying only addresses at or above `hp` extends the arena. -/
theorem of_modifies_ge {hp hp' : ℕ} {writes : Finset ℕ} {m m' : ℕ → ℕ}
    (hge : ∀ a ∈ writes, hp ≤ a) (hle : hp ≤ hp') (hmod : Modifies writes m m') :
    ArenaExtends hp hp' m m' :=
  ⟨hle, fun ha => hmod _ fun hm => Nat.not_lt.mpr (hge _ hm) ha⟩

/-- Writing `k` words at frontier `hp` extends the arena to `hp + k`. -/
theorem of_writeWords (hp : ℕ) (mem : ℕ → ℕ) {k : ℕ} (words : Fin k → ℕ) :
    ArenaExtends hp (hp + k) mem (writeWords mem hp words) :=
  of_modifies_ge
    (fun _ ha => (Block.mem_footprint.1 ha).1)
    (Nat.le_add_right hp k)
    (modifies_writeWords mem hp words)

/-- Any block lying strictly below `hp` keeps its realized words across an arena extension. -/
theorem realizes_block {hp hp' : ℕ} {m m' : ℕ → ℕ} (h : ArenaExtends hp hp' m m')
    {b : Block} (hb : b.base + b.length ≤ hp) {vs : Fin b.length → ℕ}
    (hr : b.Realizes m vs) : b.Realizes m' vs :=
  fun i => (h.read_eq (by omega)).trans (hr i)

end ArenaExtends

/-! ## 2. Bump-Allocating `k`-Word Records (`allocWords`) -/

section Routines

variable {r : ℕ}

private theorem storeCursor_isRandFree {k : ℕ} [inst : NeZero k] (cursor one : Fin r)
    (fields : Fin k → Fin r) : (storeCursor cursor one fields).IsRandFree :=
  match k, inst, fields with
  | 0, h, _ => absurd rfl h.out
  | 1, _, _ => trivial
  | k + 2, _, fields =>
    ⟨trivial, trivial, storeCursor_isRandFree cursor one (k := k + 1) (fun i => fields i.succ)⟩

private theorem storeRecord_isRandFree {k : ℕ} [NeZero k] (addr cursor one : Fin r)
    (fields : Fin k → Fin r) : (storeRecord addr cursor one fields).IsRandFree :=
  ⟨trivial, storeCursor_isRandFree cursor one fields⟩

/-- Bump-allocate and initialize a `k`-word record (`k ≥ 1`) at frontier `hp`, storing `fields`
via `Cslib.WordRAM.storeRecord`, writing the allocated pointer into `dst`, and advancing `hp` by
`k` (`2 * k + 3` exact instructions). Because `storeRecord` runs before `dst ← hp`, `dst` may
alias any field register. -/
@[expose] def allocWords {k : ℕ} [NeZero k] (hp dst cursor one : Fin r) (fields : Fin k → Fin r) :
    Code .standard r :=
  ram[ ⟪storeRecord hp cursor one fields⟫; dst ← hp; cursor ← cursor + one; hp ← cursor ]

/-- `allocWords` preserves every register outside `{hp, dst, cursor}`. -/
theorem allocWords_preserves {k : ℕ} [NeZero k] (hp dst cursor one : Fin r)
    (fields : Fin k → Fin r) {j : Fin r} (hj_hp : j ≠ hp) (hj_dst : j ≠ dst)
    (hj_cur : j ≠ cursor) : (allocWords hp dst cursor one fields).Preserves j := by
  refine ⟨storeRecord_preserves hp cursor one fields hj_cur, ?_, ?_, ?_⟩
  · simp [Code.Preserves, Op.dest, hj_dst.symm]
  · simp [Code.Preserves, Op.dest, Op.bin, hj_cur.symm]
  · simp [Code.Preserves, Op.dest, hj_hp.symm]

/-- `allocWords` never reads the physical word width `w`. -/
theorem allocWords_not_readsWidth {k : ℕ} [NeZero k] (hp dst cursor one : Fin r)
    (fields : Fin k → Fin r) : ¬(allocWords hp dst cursor one fields).ReadsWidth := by
  simp [allocWords, Code.ReadsWidth, Op.ReadsWidth, Op.bin, storeRecord_not_readsWidth]

/-- `allocWords` is deterministic (`rand`-free). -/
theorem allocWords_isRandFree {k : ℕ} [NeZero k] (hp dst cursor one : Fin r)
    (fields : Fin k → Fin r) : (allocWords hp dst cursor one fields).IsRandFree :=
  ⟨storeRecord_isRandFree hp cursor one fields, trivial, trivial, trivial⟩

/-- Execute `allocWords` in `2 * k + 3` exact instructions, allocating `Block.mk (x.regs hp) k`
with `x.regs ∘ fields`, advancing `hp` to `x.regs hp + k`, extending the arena, and preserving
every register outside `{hp, dst, cursor}`. -/
theorem allocWords_exec {k w : ℕ} [NeZero k] (hp dst cursor one : Fin r) (fields : Fin k → Fin r)
    (x : Data r) (hone_ne : one ≠ cursor) (hfields_ne : ∀ i, fields i ≠ cursor)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs hp + k)) :
    ∃ y, Exec w (allocWords hp dst cursor one fields) x y (2 * k + 3) ∧
      y.regs dst = x.regs hp ∧
      y.regs hp = x.regs hp + k ∧
      y.mem = writeWords x.mem (x.regs hp) (fun i => x.regs (fields i)) ∧
      ArenaExtends (x.regs hp) (y.regs hp) x.mem y.mem ∧
      (Block.mk (y.regs dst) k).Realizes y.mem (fun i => x.regs (fields i)) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨y₁, hy₁, hy₁mem, -, hy₁cur, hy₁regs⟩ := storeRecord_exec hp cursor one fields x hone_ne
    hfields_ne hone (hfit.of_le (by omega))
  set y₂ := y₁.set dst (y₁.regs hp)
  have hy₂cur : y₂.regs cursor = x.regs hp + (k - 1) := by
    simp only [y₂, Data.set_regs, Function.update_of_ne hdst_cur.symm, hy₁cur]
  have hy₂one : y₂.regs one = 1 := by
    simp only [y₂, Data.set_regs, Function.update_of_ne hdst_one.symm, hy₁regs one hone_ne, hone]
  have hadd : Fits w (BinOp.add.eval (y₂.regs cursor) (y₂.regs one)) := by
    simpa only [BinOp.eval, hy₂cur, hy₂one, show x.regs hp + (k - 1) + 1 = x.regs hp + k by omega]
      using hfit
  set y₃ := y₂.set cursor (BinOp.add.eval (y₂.regs cursor) (y₂.regs one))
  set y₄ := y₃.set hp (y₃.regs cursor)
  have he : Exec w (allocWords hp dst cursor one fields) x y₄ (2 * k + 3) := by
    have hstep := hy₁.seq ((Exec.copy (d := dst) (s := hp)).seq
      ((Exec.bin (f := .add) (d := cursor) hadd).seq (Exec.copy (d := hp) (s := cursor))))
    simpa only [allocWords, y₄, y₃, y₂, show 2 * k + (1 + (1 + 1)) = 2 * k + 3 by omega] using hstep
  have hy₄dst : y₄.regs dst = x.regs hp := by
    simp only [y₄, y₃, y₂, Data.set_regs, Function.update_of_ne hdst_hp,
      Function.update_of_ne hdst_cur, Function.update_self, hy₁regs hp hhp_cur]
  have hy₄hp : y₄.regs hp = x.regs hp + k := by
    simp only [y₄, y₃, Data.set_regs, Function.update_self, BinOp.eval, hy₂cur, hy₂one]
    omega
  have hy₄mem : y₄.mem = writeWords x.mem (x.regs hp) (fun i => x.regs (fields i)) := hy₁mem
  refine ⟨y₄, he, hy₄dst, hy₄hp, hy₄mem, ?_, ?_, fun j hj_hp hj_dst hj_cur => ?_⟩
  · rw [hy₄hp, hy₄mem]; exact ArenaExtends.of_writeWords (x.regs hp) x.mem _
  · rw [hy₄dst, hy₄mem]; exact Block.realizes_writeWords x.mem (x.regs hp) _
  · simp only [y₄, y₃, y₂, Data.set_regs, Function.update_of_ne hj_hp, Function.update_of_ne hj_cur,
      Function.update_of_ne hj_dst, hy₁regs j hj_cur]

/-! ## 3. Static-Offset Field Reads (`readField`, `readNullableField`) -/

/-- Load the word at `*(ptr + offset)` in `3` exact instructions by loading `offset` into `cursor`
and invoking `Cslib.WordRAM.readAt`. `dst` may alias `ptr` or `cursor`. -/
@[expose] def readField (dst ptr cursor : Fin r) (offset : ℕ) : Code .standard r :=
  ram[ cursor ← #offset; ⟪readAt cursor dst ptr cursor⟫ ]

/-- `readField` preserves every register other than `dst` and `cursor`. -/
theorem readField_preserves (dst ptr cursor : Fin r) (offset : ℕ) {j : Fin r}
    (hj_dst : j ≠ dst) (hj_cur : j ≠ cursor) : (readField dst ptr cursor offset).Preserves j :=
  ⟨by simp [Code.Preserves, Op.dest, hj_cur.symm],
   by simp [Code.Preserves, Op.dest, Op.bin, hj_cur.symm],
   by simp [Code.Preserves, Op.dest, hj_dst.symm]⟩

/-- `readField` never reads the physical word width `w`. -/
theorem readField_not_readsWidth (dst ptr cursor : Fin r) (offset : ℕ) :
    ¬(readField dst ptr cursor offset).ReadsWidth := by
  simp [readField, readAt, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

/-- `readField` is deterministic (`rand`-free). -/
theorem readField_isRandFree (dst ptr cursor : Fin r) (offset : ℕ) :
    (readField dst ptr cursor offset).IsRandFree :=
  ⟨trivial, trivial, trivial⟩

/-- Execute `readField` in `3` exact instructions, loading `x.mem (x.regs ptr + offset)` into `dst`
without modifying memory or any register other than `dst` and `cursor`. -/
theorem readField_exec {w : ℕ} (dst ptr cursor : Fin r) (offset : ℕ) (x : Data r)
    (hptr_cur : ptr ≠ cursor) (hfit : Fits w (x.regs ptr + offset)) :
    ∃ y, Exec w (readField dst ptr cursor offset) x y 3 ∧
      y.regs dst = x.mem (x.regs ptr + offset) ∧
      y.mem = x.mem ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  set x₁ := x.set cursor offset
  have he1 : Exec (B := .standard) w (.op (.const cursor offset)) x x₁ 1 :=
    Exec.const (hfit.of_le (Nat.le_add_left offset (x.regs ptr)))
  have hx₁ptr : x₁.regs ptr = x.regs ptr := by
    simp only [x₁, Data.set_regs, Function.update_of_ne hptr_cur]
  have hx₁cur : x₁.regs cursor = offset := by
    simp only [x₁, Data.set_regs, Function.update_self]
  have hfit₁ : Fits w (x₁.regs ptr + x₁.regs cursor) := by
    simpa only [hx₁ptr, hx₁cur] using hfit
  have he2 := readAt_exec (w := w) (tmp := cursor) (dst := dst) (ptr := ptr) (idx := cursor) hfit₁
  refine ⟨(x₁.set cursor (x₁.regs ptr + x₁.regs cursor)).set dst
      (x₁.mem (x₁.regs ptr + x₁.regs cursor)),
    he1.seq he2, ?_, rfl, fun j hj_dst hj_cur => ?_⟩
  · simp only [Data.set_regs, Function.update_self, hx₁ptr, hx₁cur, x₁, Data.set_mem]
  · simp only [x₁, Data.set_regs, Function.update_of_ne hj_dst, Function.update_of_ne hj_cur]

/-- Read field `offset` of a nullable heap pointer `ptr`: sets `dst ← 0` when `ptr = 0`, and
loads `*(ptr + offset)` via `readField` otherwise (at most `5` instructions for any `offset`).
`dst` may alias `ptr` or `cursor`. -/
@[expose] def readNullableField (dst ptr cursor zero : Fin r) (offset : ℕ) : Code .standard r :=
  ram[ if ptr = zero then [ dst ← #0 ] else [ ⟪readField dst ptr cursor offset⟫ ] ]

/-- `readNullableField` preserves every register other than `dst` and `cursor`. -/
theorem readNullableField_preserves (dst ptr cursor zero : Fin r) (offset : ℕ)
    {j : Fin r} (hj_dst : j ≠ dst) (hj_cur : j ≠ cursor) :
    (readNullableField dst ptr cursor zero offset).Preserves j :=
  ⟨by simp [Code.Preserves, Op.dest, hj_dst.symm],
    readField_preserves dst ptr cursor offset hj_dst hj_cur⟩

/-- `readNullableField` never reads the physical word width `w`. -/
theorem readNullableField_not_readsWidth (dst ptr cursor zero : Fin r) (offset : ℕ) :
    ¬(readNullableField dst ptr cursor zero offset).ReadsWidth := by
  simp [readNullableField, Code.ReadsWidth, Op.ReadsWidth, readField_not_readsWidth]

/-- `readNullableField` is deterministic (`rand`-free). -/
theorem readNullableField_isRandFree (dst ptr cursor zero : Fin r) (offset : ℕ) :
    (readNullableField dst ptr cursor zero offset).IsRandFree :=
  ⟨trivial, readField_isRandFree dst ptr cursor offset⟩

/-- Execute `readNullableField` within `5` instructions: returns `0` when `x.regs ptr = 0` and
`x.mem (x.regs ptr + offset)` otherwise, leaving memory and registers outside `{dst, cursor}`
unchanged. -/
theorem readNullableField_execWithin {w : ℕ} (dst ptr cursor zero : Fin r) (offset : ℕ)
    (x : Data r) (hptr_cur : ptr ≠ cursor) (hzero : x.regs zero = 0)
    (hfit : x.regs ptr ≠ 0 → Fits w (x.regs ptr + offset)) :
    ∃ y, ExecWithin w (readNullableField dst ptr cursor zero offset) x y 5 ∧
      y.regs dst = (if x.regs ptr = 0 then 0 else x.mem (x.regs ptr + offset)) ∧
      y.mem = x.mem ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  by_cases hp : x.regs ptr = 0
  · refine ⟨x.set dst 0, ?_, ?_, rfl, fun j hj_dst _ =>
      by simp only [Data.set_regs, Function.update_of_ne hj_dst]⟩
    · exact ((Exec.branch_pos (by simp [Cond.Holds, hp, hzero])
        (Exec.const (fits_zero w))).within).mono (by omega)
    · simp only [Data.set_regs, Function.update_self, hp, ↓reduceIte]
  · obtain ⟨y, hy, hydst, hymem, hyregs⟩ :=
      readField_exec dst ptr cursor offset x hptr_cur (hfit hp)
    refine ⟨y, ?_, by simp only [hp, ↓reduceIte, hydst], hymem, hyregs⟩
    exact (Exec.branch_neg (by simp [Cond.Holds, hp, hzero]) hy).within

end Routines

end Cslib.Computability.CostedIR
