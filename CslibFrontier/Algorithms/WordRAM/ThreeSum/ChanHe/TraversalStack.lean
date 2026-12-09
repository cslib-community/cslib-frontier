/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.OfFn

/-!
# Bulk transfers of Chan–He traversal records

Traversal keeps its seven-word record in registers 64–70. A live-count register and a base
register describe a top-first word stack. The live length counts individual words, and the
first register of a pushed record goes at the highest occupied address. Unoccupied cells can
be dirty. Pop leaves those cells in place.

## Main definitions

* `WordStack.pushRecord` and `WordStack.popRecord` transfer a reversed register bank using
  the native cursor instructions.

## Main results

* `WordStack.pushRecord_exec` and `WordStack.popRecord_exec` charge `2 * k + 3` instructions
  for a nonempty record of `k` words. A zero-word transfer executes a single self-copy.
* `pushFrame_exec` and `popFrame_exec` charge seventeen instructions for seven words.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

open Cslib.WordRAM

namespace WordStack

/-- Scratch register for the record width in words. -/
abbrev width : Fin 9 := 1
/-- Number of occupied word cells. -/
abbrev len : Fin 9 := 2
/-- Base of the reserved word region. -/
abbrev ptr : Fin 9 := 3
/-- Address of the word currently transferred. -/
abbrev addr : Fin 9 := 4
/-- Unit stride used by record loads and stores. -/
abbrev one : Fin 9 := 7

/-- Persistent register, bounded-word, and live array invariants. Cells above the live prefix
may contain old popped values; they are part of the reserved footprint. -/
structure Rep (w base capacity : ℕ) (vs : List ℕ) (x : Data 9) : Prop where
  bounded : x.Bounded w
  pointer : x.regs ptr = base
  length_eq : x.regs len = vs.length
  capacity_le : vs.length ≤ capacity
  contents : ∀ i : Fin vs.length, x.mem (base + i.val) = vs.reverse[i.val]

/-- Reserved memory footprint; it stays fixed through pushes and pops. -/
def footprint (base capacity : ℕ) : Finset ℕ :=
  (Block.mk base capacity).footprint

variable {r n : ℕ}

private theorem Rep.holdsList {w base cap : ℕ} {vs : List ℕ} {x : Data 9}
    (hr : Rep w base cap vs x) : Block.HoldsList base vs.reverse x.mem := by
  intro i
  exact hr.contents ⟨i, by simpa using i.isLt⟩

private theorem contents_of_list {base : ℕ} {vs : List ℕ} {mem : ℕ → ℕ}
    (h : Block.HoldsList base vs.reverse mem) (i : Fin vs.length) :
    mem (base + i.val) = vs.reverse[i.val] := h.get i.val (by simp)

private theorem write_record {base : ℕ} {vs : List ℕ} {mem : ℕ → ℕ} (words : Fin n → ℕ)
    (h : Block.HoldsList base vs.reverse mem) :
    Block.HoldsList base ((List.ofFn words) ++ vs).reverse
      (writeWords mem (base + vs.length) (fun i => words i.rev)) := by
  rw [List.reverse_append]
  apply Block.HoldsList.append
  · apply h.frame
    intro a _ ha
    apply writeWords_of_not_owns
    simp only [Block.Owns, List.length_reverse] at *
    lia
  · intro i
    let j : Fin n := ⟨i.val, by simpa using i.isLt⟩
    simpa [Block.read, List.getElem_reverse, Fin.rev, j, Nat.sub_sub, Nat.add_comm] using
      (writeWords_add_fin mem (base + vs.length) (fun i => words i.rev) j)

private theorem read_record {base : ℕ} {vs : List ℕ} {mem : ℕ → ℕ} (a : Fin n → ℕ)
    (h : Block.HoldsList base ((List.ofFn a) ++ vs).reverse mem) :
    Block.HoldsList base vs.reverse mem ∧
      ∀ i : Fin n, mem (base + vs.length + i.val) = a i.rev := by
  rw [List.reverse_append, Block.holdsList_append_iff] at h
  refine ⟨h.1, fun i => ?_⟩
  simpa [List.getElem_reverse, Fin.rev, Nat.sub_sub, Nat.add_comm] using h.2.get i.val (by simp)

/-- Position the cursor at the lower end of the transfer and update the occupied length. -/
def position (reg : Fin 9 → Fin r) (k : ℕ) (pushing : Bool) : Code .standard r :=
  let stride := reg width
  let inc := reg one
  let cursor := reg addr
  let base := reg ptr
  let top := reg len
  if pushing then ram[ stride ← #k; inc ← #1; cursor ← base + top; top ← top + stride ]
  else ram[ stride ← #k; inc ← #1; top ← top - stride; cursor ← base + top ]

/-- Push a register record in top-first order. Source registers may repeat. -/
def pushRecord (reg : Fin 9 → Fin r) :
    {n : ℕ} → (Fin n → Fin r) → Fin r → Code .standard r
  | 0, _, idle => .op (.copy idle idle)
  | n + 1, fields, _ =>
    .seq (position reg (n + 1) true) (storeCursor (reg addr) (reg one) (fun i => fields i.rev))

/-- Pop a top-first record into successive destination registers. -/
def popRecord (reg : Fin 9 → Fin r) :
    {n : ℕ} → (Fin n → Fin r) → Fin r → Code .standard r
  | 0, _, idle => .op (.copy idle idle)
  | n + 1, fields, _ =>
    .seq (position reg (n + 1) false) (loadCursor (reg addr) (reg one) (fun i => fields i.rev))

/-- Bulk pushes do not inspect the physical word width. -/
theorem pushRecord_not_readsWidth (reg : Fin 9 → Fin r) (src : Fin n → Fin r) (idle : Fin r) :
    ¬(pushRecord reg src idle).ReadsWidth := by
  cases n with
  | zero => exact not_false
  | succ n =>
    exact not_or.mpr ⟨by simp [position, Code.ReadsWidth, Op.bin, Op.ReadsWidth],
      storeCursor_not_readsWidth (reg addr) (reg one) (fun i => src i.rev)⟩

/-- Bulk pops do not inspect the physical word width. -/
theorem popRecord_not_readsWidth (reg : Fin 9 → Fin r) (dst : Fin n → Fin r) (idle : Fin r) :
    ¬(popRecord reg dst idle).ReadsWidth := by
  cases n with
  | zero => exact not_false
  | succ n =>
    exact not_or.mpr ⟨by simp [position, Code.ReadsWidth, Op.bin, Op.ReadsWidth],
      loadCursor_not_readsWidth (reg addr) (reg one) (fun i => dst i.rev)⟩

/-- Transfer the complete register bank, with an exact clock and memory and register frames. -/
theorem pushRecord_exec {n w base cap : ℕ} (reg : Fin 9 → Fin r) (hi : Function.Injective reg)
    (src : Fin n → Fin r) (idle : Fin r) (hd : ∀ i j, src i ≠ reg j)
    (x : Data r) (vs : List ℕ) (hcap : Fits w (base + cap))
    (hr : Rep w base cap vs (x.comap reg)) (hw : ∀ i, Fits w (x.regs (src i)))
    (hv : n + vs.length ≤ cap) :
    ∃ y, Exec w (pushRecord reg src idle) x y (match n with | 0 => 1 | n + 1 => 2 * n + 5) ∧
      Rep w base cap (List.ofFn (fun i => x.regs (src i)) ++ vs) (y.comap reg) ∧
      Modifies (footprint base cap) x.mem y.mem ∧
      ∀ j, (∀ i, j ≠ reg i) → y.regs j = x.regs j := by
  cases n with
  | zero => exact ⟨x, Exec.copy_self, hr, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n =>
    let S := vs.length
    let start := base + S
    let q := (((x.set (reg width) (n + 1)).set (reg one) 1).set (reg addr) start).set
      (reg len) (S + (n + 1))
    have hl : x.regs (reg len) = S := hr.length_eq
    have hp : x.regs (reg ptr) = base := hr.pointer
    have hreg (i j : Fin 9) : reg i = reg j ↔ i = j := hi.eq_iff
    have h₁ : Fits w 1 := hcap.of_le (by lia)
    have hwidth : Fits w (n + 1) := hcap.of_le (by lia)
    have hs : Fits w start := hcap.of_le (by lia)
    have he : Fits w (S + (n + 1)) := hcap.of_le (by lia)
    have hwr : Fits w (start + n) := hcap.of_le (by lia)
    have hq : (q.comap reg).Bounded w := by
      simpa only [q, Data.comap_set hi] using (((hr.bounded.set hwidth).set h₁).set hs).set he
    have qsrc (i) : q.regs (src i) = x.regs (src i) := by simp [q, hd]
    have runInit : Exec w (position reg (n + 1) true) x q 4 := by
      simp only [position, ↓reduceIte]
      wram_exec [hi.eq_iff, hl, hp, q, start, hwidth, h₁, hs, he]
    have qc : q.regs (reg addr) = start := by simp +decide [q, hreg]
    have qo : q.regs (reg one) = 1 := by simp +decide [q, hreg]
    obtain ⟨y, hsrun, hm, hc, hf⟩ := storeCursor_exec (reg addr) (reg one) (fun i => src i.rev)
      q (hi.ne (by decide)) (fun i => hd i.rev _) qo (by simpa [qc] using hwr)
    have mem : y.mem = writeWords x.mem start (fun i => x.regs (src i.rev)) := by
      simpa only [qc, qsrc, q, Data.set_mem] using hm
    have regFit (i : Fin 9) : Fits w (y.regs (reg i)) := by
      by_cases hi' : i = addr
      · subst i
        simpa [hc, qc] using hwr
      · rw [hf _ (hi.ne hi')]
        exact hq.1 i
    have memFit (a : ℕ) : Fits w (y.mem a) := by
      rw [mem]
      by_cases h : (Block.mk start (n + 1)).Owns a
      · obtain ⟨l, u⟩ := h
        let j : Fin (n + 1) := ⟨a - start, by lia⟩
        rw [show a = start + j.val by lia, writeWords_add_fin]
        exact hw _
      · rw [writeWords_of_not_owns h]
        exact hr.bounded.2 a
    have room : (List.ofFn (fun i => x.regs (src i)) ++ vs).length ≤ cap := by
      simpa only [List.length_append, List.length_ofFn] using hv
    refine ⟨y, ?_, ⟨⟨regFit, memFit⟩, ?_, ?_, room, ?_⟩, ?_, ?_⟩
    · simpa only [pushRecord, show 4 + (2 * (n + 1) - 1) = 2 * n + 5 by lia] using
        runInit.seq hsrun
    · rw [Data.comap_regs, hf _ (hi.ne (by decide))]
      simpa +decide [q, hreg] using hp
    · rw [Data.comap_regs, hf _ (hi.ne (by decide))]
      simp only [q, Data.set_regs, Function.update_self, List.length_append, List.length_ofFn, S]
      lia
    · apply contents_of_list
      simpa only [Data.comap_mem, mem] using write_record (fun i => x.regs (src i)) (hr.holdsList)
    · intro a ha
      rw [mem]
      apply writeWords_of_not_owns
      simp only [footprint, Block.mem_footprint, Block.Owns] at ha ⊢
      lia
    · intro j hj
      rw [hf _ (hj _)]
      simp [q, hj]

/-- Transfer the complete register bank, with an exact clock and memory and register frames. -/
theorem popRecord_exec {n w base cap : ℕ} (reg : Fin 9 → Fin r) (hi : Function.Injective reg)
    (dst : Fin n → Fin r) (idle : Fin r) (hinj : Function.Injective dst)
    (hd : ∀ i j, dst i ≠ reg j) (x : Data r) (vs : List ℕ) (a : Fin n → ℕ)
    (hcap : Fits w (base + cap))
    (hr : Rep w base cap (List.ofFn a ++ vs) (x.comap reg)) :
    ∃ y, Exec w (popRecord reg dst idle) x y (match n with | 0 => 1 | n + 1 => 2 * n + 5) ∧
      Rep w base cap vs (y.comap reg) ∧ (∀ i, y.regs (dst i) = a i) ∧
      Modifies (footprint base cap) x.mem y.mem ∧
      ∀ j, (∀ i, j ≠ reg i) → (∀ i, j ≠ dst i) → y.regs j = x.regs j := by
  cases n with
  | zero => exact ⟨x, Exec.copy_self, hr, fun i => Fin.elim0 i, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | succ n =>
    let start := base + vs.length
    let q := (((x.set (reg width) (n + 1)).set (reg one) 1).set (reg len) vs.length).set
      (reg addr) start
    have hl : x.regs (reg len) = n + 1 + vs.length := by
      simpa only [Data.comap_regs, List.length_append, List.length_ofFn] using hr.length_eq
    have hp : x.regs (reg ptr) = base := hr.pointer
    have hreg (i j : Fin 9) : reg i = reg j ↔ i = j := hi.eq_iff
    have hv : n + 1 + vs.length ≤ cap := by
      simpa only [List.length_append, List.length_ofFn] using hr.capacity_le
    have h₁ : Fits w 1 := hcap.of_le (by lia)
    have hwidth : Fits w (n + 1) := hcap.of_le (by lia)
    have hs : Fits w start := hcap.of_le (by lia)
    have he : Fits w vs.length := hcap.of_le (by lia)
    have hwr : Fits w (start + n) := hcap.of_le (by lia)
    have hq : (q.comap reg).Bounded w := by
      simpa only [q, Data.comap_set hi] using (((hr.bounded.set hwidth).set h₁).set he).set hs
    have runInit : Exec w (position reg (n + 1) false) x q 4 := by
      simp only [position, Bool.false_eq_true, ↓reduceIte]
      wram_exec [hi.eq_iff, hl, hp, q, start, hwidth, h₁, hs, he,
        show n + 1 + vs.length - (n + 1) = vs.length by lia]
    have qc : q.regs (reg addr) = start := by simp [q]
    have qo : q.regs (reg one) = 1 := by simp +decide [q, hreg]
    obtain ⟨y, hsrun, hm, fields, hc, hf⟩ := loadCursor_exec (reg addr) (reg one)
      (fun i => dst i.rev) q (hi.ne (by decide)) (fun i => hd i.rev _) (fun i => hd i.rev _)
      (hinj.comp Fin.rev_injective) qo (by simpa [qc] using hwr)
    obtain ⟨rest, record⟩ := read_record a (hr.holdsList)
    have other (j) (hc : j ≠ reg addr) (hdst : ∀ i, j ≠ dst i) : y.regs j = q.regs j :=
      hf _ (fun h => h.elim hc fun ⟨i, h⟩ => hdst i.rev h)
    have retained (i : Fin 9) (hne : i ≠ addr) : y.regs (reg i) = q.regs (reg i) :=
      other _ (hi.ne hne) fun j => (hd j i).symm
    have regFit (i : Fin 9) : Fits w (y.regs (reg i)) := by
      by_cases hi' : i = addr
      · subst i
        simpa [hc, qc] using hwr
      · rw [retained i hi']
        exact hq.1 i
    have mem : y.mem = x.mem := hm
    refine ⟨y, ?_, ⟨⟨regFit, fun i => mem ▸ hr.bounded.2 i⟩, ?_, ?_, by lia, ?_⟩, ?_,
      fun i _ => congrFun mem i, ?_⟩
    · simpa only [popRecord, show 4 + (2 * (n + 1) - 1) = 2 * n + 5 by lia] using
        runInit.seq hsrun
    · rw [Data.comap_regs, retained _ (by decide)]
      simpa +decide [q, hreg] using hp
    · rw [Data.comap_regs, retained _ (by decide)]
      simp +decide [q, hreg]
    · exact fun i => (congrFun mem _).trans (contents_of_list rest i)
    · intro i
      simpa only [Fin.rev_rev, qc, q, Data.set_mem, start] using
        (fields i.rev).trans (by
          simpa only [qc, q, Data.set_mem, Data.comap_mem, Fin.rev_rev, start] using record i.rev)
    · intro j hj hdst
      rw [other _ (hj _) hdst]
      simp [q, hj]

end WordStack

/-- Fuel and the three base/length pairs, retained across both 64-register native kernels. -/
def slot (i : Fin 7) : Fin 128 := ⟨64 + i.val, by omega⟩

/-- Pointer word of the selected pending set. -/
def arraySource (j : Fin 3) : Fin 128 := slot ⟨1 + 2 * j.val, by omega⟩

/-- Length word of the selected pending set. -/
def arrayLength (j : Fin 3) : Fin 128 := slot ⟨2 + 2 * j.val, by omega⟩

/-- The existing stack's workspace lies above every 64-register node-kernel register. -/
def registers (i : Fin 9) : Fin 128 := ⟨96 + i.val, by omega⟩

private theorem registers_injective : Function.Injective registers :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- Caller-owned registers outside the stack dispatcher. -/
abbrev Outside (i : Fin 128) : Prop := i.val < 96 ∨ 105 ≤ i.val

private theorem outside_ne (i : Fin 128) (hi : Outside i) (j : Fin 9) :
    i ≠ registers j := by
  intro h
  have := congrArg Fin.val h
  dsimp [registers, Outside] at *
  omega

private theorem slot_ne_registers (i : Fin 7) (j : Fin 9) : slot i ≠ registers j :=
  outside_ne _ (Or.inl (by dsimp [slot]; omega)) j

/-- Push all seven record words in reverse order with the bulk store. -/
def pushFrame : Code .standard 128 := WordStack.pushRecord registers slot (slot 0)

/-- Push the seven-word descriptor above the older words in seventeen instructions. -/
theorem pushFrame_exec {w base capacity : ℕ} (x : Data 128) (vs : List ℕ)
    (hcap : Fits w (base + capacity))
    (hr : WordStack.Rep w base capacity vs (x.comap registers))
    (hw : ∀ i, Fits w (x.regs (slot i))) (hv : 7 + vs.length ≤ capacity) :
    ∃ y, Exec w pushFrame x y 17 ∧
      WordStack.Rep w base capacity
        ([x.regs (slot 0), x.regs (slot 1), x.regs (slot 2), x.regs (slot 3),
          x.regs (slot 4), x.regs (slot 5), x.regs (slot 6)] ++ vs) (y.comap registers) ∧
      Modifies (WordStack.footprint base capacity) x.mem y.mem ∧
      ∀ j, Outside j → y.regs j = x.regs j := by
  obtain ⟨y, hy, hry, hfy, hpy⟩ :=
    WordStack.pushRecord_exec registers registers_injective slot (slot 0)
      slot_ne_registers x vs hcap hr hw hv
  refine ⟨y, hy, ?_, hfy, fun j hj => hpy j (outside_ne j hj)⟩
  simpa [List.ofFn_succ, Fin.succ] using hry

/-- Pop all seven record words in forward order with the bulk store. -/
def popFrame : Code .standard 128 := WordStack.popRecord registers slot (slot 0)

/-- Restore the seven descriptor registers in seventeen instructions and keep the caller frame. -/
theorem popFrame_exec {w base capacity : ℕ} (x : Data 128) (vs : List ℕ) (a : Fin 7 → ℕ)
    (hcap : Fits w (base + capacity))
    (hr : WordStack.Rep w base capacity
      ([a 0, a 1, a 2, a 3, a 4, a 5, a 6] ++ vs) (x.comap registers)) :
    ∃ y, Exec w popFrame x y 17 ∧ WordStack.Rep w base capacity vs (y.comap registers) ∧
      (∀ i, y.regs (slot i) = a i) ∧
      Modifies (WordStack.footprint base capacity) x.mem y.mem ∧
      ∀ j, Outside j → (j.val < 64 ∨ 71 ≤ j.val) → y.regs j = x.regs j := by
  have hr' : WordStack.Rep w base capacity (List.ofFn a ++ vs) (x.comap registers) := by
    simpa [List.ofFn_succ, Fin.succ] using hr
  obtain ⟨y, hy, hry, hya, hfy, hpy⟩ :=
    WordStack.popRecord_exec registers registers_injective slot (slot 0)
      (fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
      slot_ne_registers x vs a hcap hr'
  refine ⟨y, hy, hry, hya, hfy, fun j hj hj' => hpy j (outside_ne j hj) fun i h => ?_⟩
  have := congrArg Fin.val h
  dsimp [slot] at this
  omega

/-- Record transfers do not inspect the physical word width. -/
theorem not_readsWidth : ¬pushFrame.ReadsWidth ∧ ¬popFrame.ReadsWidth :=
  ⟨WordStack.pushRecord_not_readsWidth registers slot (slot 0),
    WordStack.popRecord_not_readsWidth registers slot (slot 0)⟩

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal
