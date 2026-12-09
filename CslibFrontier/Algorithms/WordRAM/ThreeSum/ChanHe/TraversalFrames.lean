/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.ChanHe.FromNumbers
public import CslibFrontier.Algorithms.ThreeSum.ChanHe.Recursion
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.TraversalStack
public import Mathlib.Data.List.Nodup
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Worklist model, child records, and semantic entries of the Chan–He work stack

This module connects the mathematical Chan–He recursion worklist (`Math`) to the seven-word
native stack records (`Entry`), including native child-record preparation (`pushChildren_exec`),
block readback around the reserved stack gap (`Entry.Around`, `pop_entry`), and direct packed
value bounds (`Entry.Valid.abs_oneArray_le`).

## Main definitions

* `Math.Task`, `Math.step`, `Math.potential`, `Math.Bounded`: bounded mathematical worklist
  and stack-depth invariant for the exact Chan–He recursion.
* `thirdState`, `secondState`, `firstState`, `childWords`: native child-record preparation.
* `Entry`, `Entry.words`, `Entry.task`, `Entry.Stored`, `Entry.Loaded`, `Entry.Around`:
  semantic stack entries, signed-array readback, register ABI, and stack-gap avoidance.

## Main results

* `Math.output_step`, `Math.potential_step`, `Math.bounded_step`, `Math.Bounded.length_le`:
  preorder preservation, transition decrease, and linear stack capacity in root fuel.
* `prepareThird_exec`, `prepareSecond_exec`, `prepareFirst_exec`, `pushChildren_exec`:
  charged native child-record preparation and reverse-order stack pushes.
* `Entry.image_read`, `Entry.read_injOn`, `Entry.Stored.input`, `Entry.loaded_words`:
  signed array readback and stack serialization for duplicate-free entries.
* `Entry.Stored.of_stack_frame`, `pop_entry`: stack-frame preservation and semantic pop.
* `Entry.Valid.abs_oneArray_le`: finite packing value bound for any admitted pending entry.

These worklist invariants, memory-layout proofs, and child-push proofs are original. They reuse
the finite recursion of [ChanHe2020].
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

namespace Math

open Cslib.Algorithms.ThreeSum.ChanHe

/-- One pending call of the existing finite recursion. -/
structure Task where
  /-- Remaining recursion levels. -/
  fuel : ℕ
  /-- The three mathematical sets represented by the native descriptor. -/
  sets : Fin 3 → Finset ℤ

/-- The exact existing preorder associated with one pending call. -/
def Task.output (Q : Finset ℕ) (Λ : ℕ) (t : Task) : List Node :=
  nodes Q Λ t.fuel (t.sets 0) (t.sets 1) (t.sets 2)

/-- The exact existing modulus and three sets of a nonempty call. -/
def Task.node (Q : Finset ℕ) (Λ : ℕ) (t : Task) : Node :=
  ⟨t.sets 0, t.sets 1, t.sets 2, modulus Q Λ (t.sets 0) (t.sets 1) (t.sets 2)⟩

/-- Whether a call is skipped because one of its sets is empty. -/
abbrev Task.empty (t : Task) : Prop := t.sets 0 = ∅ ∨ t.sets 1 = ∅ ∨ t.sets 2 = ∅

/-- The three children, with exactly the mathematical reduction's order and heavy sets. -/
def Task.children (Q : Finset ℕ) (Λ f : ℕ) (t : Task) : List Task :=
  let M := (t.node Q Λ).M
  [⟨f, ![heavy (t.sets 0) M, t.sets 1, t.sets 2]⟩,
    ⟨f, ![t.sets 0, heavy (t.sets 1) M, t.sets 2]⟩,
    ⟨f, ![t.sets 0, t.sets 1, heavy (t.sets 2) M]⟩]

/-- The sequence still to be emitted from a top-first worklist. -/
def output (Q : Finset ℕ) (Λ : ℕ) (ts : List Task) : List Node :=
  ts.flatMap (Task.output Q Λ)

/-- One pop, followed either by a skip or by one emission and three children. -/
def step (Q : Finset ℕ) (Λ : ℕ) (t : Task) (ts : List Task) : List Task × Option Node :=
  match t.fuel with
  | 0 => (ts, none)
  | f + 1 => if t.empty then (ts, none) else (t.children Q Λ f ++ ts, some (t.node Q Λ))

/-- One worklist transition preserves the exact output list, including order and skipped calls. -/
theorem output_step (Q : Finset ℕ) (Λ : ℕ) (t : Task) (ts : List Task) :
    output Q Λ (t :: ts) =
      (step Q Λ t ts).2.toList ++ output Q Λ (step Q Λ t ts).1 := by
  rcases t with ⟨_ | f, S⟩
  · simp [output, step, Task.output, nodes]
  · by_cases he : S 0 = ∅ ∨ S 1 = ∅ ∨ S 2 = ∅ <;>
      simp [output, step, Task.empty, he, Task.output, nodes, Task.children, Task.node,
        List.append_assoc]

/-- Number of transitions for the full ternary tree, counting its zero-fuel leaves. -/
def work : ℕ → ℕ
  | 0 => 1
  | f + 1 => 1 + 3 * work f

/-- Every pending entry costs at least one pop/skip transition. -/
theorem work_pos (f : ℕ) : 1 ≤ work f := by
  cases f <;> simp [work]

/-- Closed form without a truncated quotient. -/
theorem work_eq (f : ℕ) : 2 * work f + 1 = 3 ^ (f + 1) := by
  induction f with
  | zero => decide
  | succ f ih => simp only [work, pow_succ] at *; omega

/-- The sum of the transition budgets of all pending entries. -/
def potential (ts : List Task) : ℕ := (ts.map fun t => work t.fuel).sum

/-- One transition spends at least one unit, including the empty and zero-fuel cases. -/
theorem potential_step (Q : Finset ℕ) (Λ : ℕ) (t : Task) (ts : List Task) :
    potential (step Q Λ t ts).1 + 1 ≤ potential (t :: ts) := by
  rcases t with ⟨_ | f, S⟩
  · simp [step, potential, work]
  · by_cases he : Task.empty ⟨f + 1, S⟩
    · simp only [step, he, ↓reduceIte, potential, List.map_cons, List.sum_cons]
      have := work_pos (f + 1)
      omega
    · simp only [step, he, ↓reduceIte, potential, Task.children, List.map_append,
        List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, work]
      omega

/-- Each entry's fuel plus the pending suffix gives a bound measured from the stack bottom. -/
def Bounded (f : ℕ) : List Task → Prop
  | [] => True
  | t :: ts => 2 * t.fuel + ts.length ≤ 2 * f ∧ Bounded f ts

/-- A single root of fuel `f` satisfies the stack invariant. -/
theorem bounded_singleton (t : Task) : Bounded t.fuel [t] := by
  simp [Bounded]

/-- The explicit stack requires at most `2f+1` entries, even with zero-fuel entries present. -/
theorem Bounded.length_le {f : ℕ} {ts : List Task} (h : Bounded f ts) :
    ts.length ≤ 2 * f + 1 := by
  rcases ts with _ | ⟨t, ts⟩
  · simp
  · simp only [Bounded, List.length_cons] at h ⊢; omega

/-- A native pop/skip or three-child push preserves the same fixed stack capacity. -/
theorem bounded_step {f : ℕ} (Q : Finset ℕ) (Λ : ℕ) (t : Task) (ts : List Task)
    (h : Bounded f (t :: ts)) : Bounded f (step Q Λ t ts).1 := by
  obtain ⟨hf, hts⟩ := h
  rcases ht : t.fuel with _ | g
  · simpa only [step, ht] using hts
  · by_cases he : t.empty
    · simpa only [step, ht, he, ↓reduceIte] using hts
    · simp only [step, ht, he, ↓reduceIte, Task.children, List.cons_append,
        List.nil_append, Bounded, List.length_cons] at *
      exact ⟨by omega, by omega, by omega, hts⟩

end Math

section NativeFrames

open Cslib.WordRAM

/-! ### Native preparation of the three Chan–He child records -/

/-- Save both descriptors needed for restoration and prepare the third child. -/
def thirdState (x : Data 128) : Data 128 :=
  ((((((x.set (slot 0) (x.regs (slot 0) - 1)).set (original 0) (x.regs (slot 3))).set
    (original 1) (x.regs (slot 4))).set (original 2) (x.regs (slot 5))).set
    (original 3) (x.regs (slot 6))).set (slot 5) (x.regs (heavyBase 2))).set
    (slot 6) (x.regs (heavyLength 2))

/-- Restore the third original column and prepare the second child. -/
def secondState (x : Data 128) : Data 128 :=
  (((x.set (slot 5) (x.regs (original 2))).set (slot 6) (x.regs (original 3))).set
    (slot 3) (x.regs (heavyBase 1))).set (slot 4) (x.regs (heavyLength 1))

/-- Restore the second original column and prepare the first child. -/
def firstState (x : Data 128) : Data 128 :=
  (((x.set (slot 3) (x.regs (original 0))).set (slot 4) (x.regs (original 1))).set
    (slot 1) (x.regs (heavyBase 0))).set (slot 2) (x.regs (heavyLength 0))

/-- Exact child-record serialization. Only the selected column is replaced by its heavy output. -/
def childWords (x : Data 128) (j : Fin 3) : List ℕ :=
  [x.regs (slot 0) - 1,
    if j = 0 then x.regs (heavyBase 0) else x.regs (slot 1),
    if j = 0 then x.regs (heavyLength 0) else x.regs (slot 2),
    if j = 1 then x.regs (heavyBase 1) else x.regs (slot 3),
    if j = 1 then x.regs (heavyLength 1) else x.regs (slot 4),
    if j = 2 then x.regs (heavyBase 2) else x.regs (slot 5),
    if j = 2 then x.regs (heavyLength 2) else x.regs (slot 6)]

/-- Every child occupies exactly one seven-word native record. -/
theorem length_childWords (x : Data 128) (j : Fin 3) : (childWords x j).length = 7 := rfl

/-- The fuel subtraction and all six descriptor copies cost seven native instructions. -/
theorem prepareThird_exec {w : ℕ} (x : Data 128) (hx : x.Bounded w) (hone : x.regs one = 1) :
    Exec w prepareThird x (thirdState x) 7 := by
  have hfit : Fits w (x.regs (slot 0) - 1) := (hx.1 (slot 0)).of_le (Nat.sub_le _ _)
  unfold prepareThird thirdState
  wram_exec [hone]

/-- Restoring the third column and replacing the second costs four native copies. -/
theorem prepareSecond_exec {w : ℕ} (x : Data 128) :
    Exec w prepareSecond x (secondState x) 4 := by
  unfold prepareSecond secondState
  wram_exec

/-- Restoring the second column and replacing the first costs four native copies. -/
theorem prepareFirst_exec {w : ℕ} (x : Data 128) :
    Exec w prepareFirst x (firstState x) 4 := by
  unfold prepareFirst firstState
  wram_exec

/-- Register updates outside the stack bank `registers` (96 to 104) leave its view unchanged. -/
private theorem comap_set_outside (x : Data 128) {i : Fin 128} (v : ℕ)
    (hi : i.val < 96 ∨ 105 ≤ i.val) : (x.set i v).comap registers = x.comap registers :=
  Data.ext (Function.update_comp_eq_of_forall_ne _ v fun j h => by
    have := congrArg Fin.val h; simp only [registers] at this; omega) rfl

/-- Child pushes preserve every persistent controller parameter outside the record and stack. -/
theorem pushChildren_preserves : ∀ i : Fin 128,
    ((71 ≤ i.val ∧ i.val < 96) ∨ 109 ≤ i.val) → pushChildren.Preserves i := by decide +kernel

private def words (x : Data 128) : List ℕ :=
  [x.regs (slot 0), x.regs (slot 1), x.regs (slot 2), x.regs (slot 3),
    x.regs (slot 4), x.regs (slot 5), x.regs (slot 6)]

/-- All three child records are pushed by native instructions in reverse order. The resulting
top-first stack contains first, second, third, followed by the original pending suffix. -/
theorem pushChildren_exec {w base capacity : ℕ} (x : Data 128) (vs : List ℕ)
    (hx : x.Bounded w) (hone : x.regs one = 1)
    (hcap : Fits w (base + capacity))
    (hr : WordStack.Rep w base capacity vs (x.comap registers))
    (hcapacity : 21 + vs.length ≤ capacity) :
    ∃ y, Exec w pushChildren x y 66 ∧
      WordStack.Rep w base capacity (childWords x 0 ++ childWords x 1 ++ childWords x 2 ++ vs)
        (y.comap registers) ∧
      Modifies (WordStack.footprint base capacity) x.mem y.mem ∧
      ∀ i, ((71 ≤ i.val ∧ i.val < 96) ∨ 109 ≤ i.val) → y.regs i = x.regs i := by
  let a := thirdState x
  have ha := prepareThird_exec x hx hone
  have hra : WordStack.Rep w base capacity vs (a.comap registers) := by
    simpa (disch := decide) only [a, thirdState, comap_set_outside] using hr
  obtain ⟨b, hb, hrb : WordStack.Rep w base capacity (words a ++ vs) (b.comap registers),
      hfb, hpb⟩ := pushFrame_exec a vs hcap hra
    (fun i => (ha.bounded hx).1 (slot i)) (by omega)
  have hwa : words a = childWords x 2 := by
    simp +decide [words, a, thirdState, childWords, Data.set, slot, original,
      heavyBase, heavyLength]
  let c := secondState b
  have hc := prepareSecond_exec (w := w) b
  have hrc : WordStack.Rep w base capacity (childWords x 2 ++ vs) (c.comap registers) := by
    simpa (disch := decide) only [c, secondState, comap_set_outside, ← hwa] using hrb
  obtain ⟨d, hd, hrd : WordStack.Rep w base capacity (words c ++ (childWords x 2 ++ vs))
      (d.comap registers), hfd, hpd⟩ :=
    pushFrame_exec c (childWords x 2 ++ vs) hcap hrc
    (fun i => (hc.bounded (hb.bounded (ha.bounded hx))).1 (slot i))
    (by simp only [List.length_append, length_childWords]; omega)
  have hwc : words c = childWords x 1 := by
    simp +decide [words, c, secondState, hpb, Outside, a, thirdState, childWords, Data.set,
      slot, original, heavyBase, heavyLength]
  let e := firstState d
  have he := prepareFirst_exec (w := w) d
  have hre : WordStack.Rep w base capacity (childWords x 1 ++ (childWords x 2 ++ vs))
      (e.comap registers) := by
    simpa (disch := decide) only [e, firstState, comap_set_outside, ← hwc] using hrd
  obtain ⟨z, hz, hrz : WordStack.Rep w base capacity
      (words e ++ (childWords x 1 ++ (childWords x 2 ++ vs))) (z.comap registers),
      hfz, _⟩ := pushFrame_exec e (childWords x 1 ++ (childWords x 2 ++ vs))
    hcap hre
    (fun i => (he.bounded (hd.bounded (hc.bounded (hb.bounded (ha.bounded hx))))).1 (slot i))
    (by simp only [List.length_append, length_childWords]; omega)
  have hwe : words e = childWords x 0 := by
    simp +decide [words, e, firstState, hpd, Outside, c, secondState, hpb, a, thirdState,
      childWords, Data.set, slot, original, heavyBase, heavyLength]
  have hrun : Exec w pushChildren x z 66 := ha.seq (hb.seq (hc.seq (hd.seq (he.seq hz))))
  refine ⟨z, hrun, ?_, ?_, fun i hi => hrun.regs_eq (pushChildren_preserves i hi)⟩
  · simpa only [← hwe, List.append_assoc] using hrz
  · intro p hp
    exact (hfz p hp).trans ((hfd p hp).trans (hfb p hp))

/-! ### Semantic entries of the native Chan–He work stack -/

/-- One pending native record and the integer arrays represented by its pointers and lengths. -/
structure Entry where
  /-- Remaining recursion levels. -/
  fuel : ℕ
  /-- The three data bases. -/
  source : Fin 3 → ℕ
  /-- The lists stored at those bases, in their actual enumeration order. -/
  data : Fin 3 → List ℤ

/-- Seven unsigned stack words in the exact native pop order. -/
def Entry.words (e : Entry) : List ℕ :=
  [e.fuel, e.source 0, (e.data 0).length, e.source 1, (e.data 1).length,
    e.source 2, (e.data 2).length]

/-- The unchanged finite recursion task represented by an entry. -/
def Entry.task (e : Entry) : Math.Task := ⟨e.fuel, fun j => (e.data j).toFinset⟩

/-- A zero-fuel or empty-column native entry has no mathematical emission. -/
theorem Entry.step_of_skip (Q : Finset ℕ) (Λ : ℕ) (e : Entry) (es : List Entry)
    (hskip : e.fuel = 0 ∨ (e.data 0).length = 0 ∨
      (e.data 1).length = 0 ∨ (e.data 2).length = 0) :
    Math.step Q Λ e.task (es.map Entry.task) = (es.map Entry.task, none) := by
  by_cases hf : e.fuel = 0
  · simp only [Math.step, Entry.task, hf]
  · have hempty : e.task.empty := by
      simp only [Math.Task.empty, Entry.task, List.toFinset_eq_empty_iff]
      rcases hskip with hf' | h₀ | h₁ | h₂
      · exact (hf hf').elim
      · exact Or.inl (List.eq_nil_of_length_eq_zero h₀)
      · exact Or.inr (Or.inl (List.eq_nil_of_length_eq_zero h₁))
      · exact Or.inr (Or.inr (List.eq_nil_of_length_eq_zero h₂))
    cases he : e.fuel with
    | zero => exact (hf he).elim
    | succ f => simp only [Math.step, show e.task.fuel = f + 1 from he, hempty, ↓reduceIte]

/-- Total extension of the compact list for the existing native array APIs. -/
def Entry.read (e : Entry) (j : Fin 3) (i : ℕ) : ℤ := (e.data j).getD i 0

/-- Each signed-encoded list occupies its concrete block, using the generic memory API. -/
def Entry.Stored (e : Entry) (mem : ℕ → ℕ) : Prop :=
  ∀ j, (Block.mk (e.source j) (e.data j).length).Realizes mem
    (fun i => Signed.encode (e.data j)[i.val])

/-- The current seven record registers contain this entry's actual unsigned metadata. -/
def Entry.Loaded (e : Entry) (x : Data 128) : Prop :=
  x.regs (slot 0) = e.fuel ∧
    (∀ j, x.regs (arraySource j) = e.source j) ∧
    ∀ j, x.regs (arrayLength j) = (e.data j).length

/-- Replace exactly one column by its actual compact heavy list and decrease the fuel. -/
def Entry.child (e : Entry) (j : Fin 3) (base : ℕ) (zs : List ℤ) : Entry :=
  ⟨e.fuel - 1, Function.update e.source j base, Function.update e.data j zs⟩

/-- A pending entry always occupies seven physical stack cells, including empty arrays. -/
theorem Entry.length_words (e : Entry) : e.words.length = 7 := rfl

/-- Inside its valid range the total read function is the actual list element. -/
theorem Entry.read_eq (e : Entry) (j : Fin 3) (i : ℕ) (hi : i < (e.data j).length) :
    e.read j i = (e.data j)[i] := by
  simp only [Entry.read, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- The finite-set input of each existing array kernel is exactly the entry's listed set. -/
theorem Entry.image_read (e : Entry) (j : Fin 3) :
    (Finset.range (e.data j).length).image (e.read j) = (e.data j).toFinset := by
  ext z
  simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset, List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi, hz⟩ => ⟨i, hi, (e.read_eq j i hi).symm.trans hz⟩,
    fun ⟨i, hi, hz⟩ => ⟨i, hi, (e.read_eq j i hi).trans hz⟩⟩

/-- A duplicate-free compact list meets the actual native collision-counting premise. -/
theorem Entry.read_injOn (e : Entry) (j : Fin 3) (h : (e.data j).Nodup) :
    Set.InjOn (e.read j) (↑(Finset.range (e.data j).length) : Set ℕ) := by
  intro i hi k hk he
  have hi' := Finset.mem_range.mp hi
  have hk' := Finset.mem_range.mp hk
  rw [e.read_eq j i hi', e.read_eq j k hk'] at he
  exact h.getElem_inj_iff.mp he

/-- Exact readback in the native array-call format, derived from the generic block realization. -/
theorem Entry.Stored.input {e : Entry} {mem : ℕ → ℕ} (h : e.Stored mem)
    (j : Fin 3) (i : ℕ) (hi : i < (e.data j).length) :
    mem (e.source j + i) = Signed.encode (e.read j i) := by
  rw [e.read_eq j i hi]
  exact h j ⟨i, hi⟩

/-- Readback transfers along a memory equality on the three live blocks. -/
theorem Entry.Stored.congr {e : Entry} {before after : ℕ → ℕ} (h : e.Stored before)
    (hf : ∀ j i, i < (e.data j).length → after (e.source j + i) = before (e.source j + i)) :
    e.Stored after := by
  intro j i
  exact (hf j i.val i.isLt).trans (h j i)

/-- A prefix frame preserves every pending list whose block ends before the fresh allocation. -/
theorem Entry.Stored.of_prefix {e : Entry} {before after : ℕ → ℕ} (h : e.Stored before)
    {frontier : ℕ} (hsrc : ∀ j, e.source j + (e.data j).length ≤ frontier)
    (hf : ∀ a < frontier, after a = before a) : e.Stored after := by
  intro j
  have hs := hsrc j
  ram_keep (h j) using hf

/-- The seven actual register words match the exact work-stack serialization. -/
theorem Entry.loaded_words {e : Entry} {x : Data 128} (h : e.Loaded x) :
    [x.regs (slot 0), x.regs (slot 1), x.regs (slot 2), x.regs (slot 3),
      x.regs (slot 4), x.regs (slot 5), x.regs (slot 6)] = e.words := by
  rcases h with ⟨hf, hs, hn⟩
  change [x.regs (slot 0), x.regs (arraySource 0), x.regs (arrayLength 0),
      x.regs (arraySource 1), x.regs (arrayLength 1),
      x.regs (arraySource 2), x.regs (arrayLength 2)] = _
  simp only [hf, hs, hn, Entry.words]

/-- Replacing a native column changes exactly the corresponding mathematical set. -/
theorem Entry.task_child (e : Entry) (j : Fin 3) (base : ℕ) (zs : List ℤ) :
    (e.child j base zs).task =
      ⟨e.fuel - 1, Function.update e.task.sets j zs.toFinset⟩ := by
  unfold Entry.child Entry.task
  congr 1 with k : 1
  rcases eq_or_ne k j with rfl | hne <;> simp [*]

/-- The native child-record words represent exactly the changed data block, with the two
other columns and their original enumeration orders preserved. -/
theorem Entry.child_words {e : Entry} {x : Data 128} (h : e.Loaded x)
    (bases : Fin 3 → ℕ) (zs : Fin 3 → List ℤ)
    (hb : ∀ j, x.regs (heavyBase j) = bases j)
    (hn : ∀ j, x.regs (heavyLength j) = (zs j).length) (j : Fin 3) :
    childWords x j = (e.child j (bases j) (zs j)).words := by
  obtain ⟨hf, hs, hl⟩ := h
  have hs₀ : x.regs (slot 1) = e.source 0 := hs 0
  have hs₁ : x.regs (slot 3) = e.source 1 := hs 1
  have hs₂ : x.regs (slot 5) = e.source 2 := hs 2
  have hl₀ : x.regs (slot 2) = (e.data 0).length := hl 0
  have hl₁ : x.regs (slot 4) = (e.data 1).length := hl 1
  have hl₂ : x.regs (slot 6) = (e.data 2).length := hl 2
  fin_cases j <;> simp +decide [childWords, Entry.child, Entry.words, hf,
    hs₀, hs₁, hs₂, hl₀, hl₁, hl₂, hb, hn]

/-- The size and magnitude assumptions are the existing finite three-set admissibility notion;
duplicate-free enumeration is the additional native-array obligation. -/
def Entry.Valid (e : Entry) (n U : ℕ) : Prop :=
  (∀ j, (e.data j).Nodup) ∧ Cslib.Algorithms.ThreeSum.ChanHe.Admissible n U
    (e.data 0).toFinset (e.data 1).toFinset (e.data 2).toFinset

/-- Each listed column of a valid entry represents at most `n` distinct integers. -/
theorem Entry.Valid.card_toFinset_le {e : Entry} {n U : ℕ} (h : e.Valid n U) (j : Fin 3) :
    (e.data j).toFinset.card ≤ n := by
  fin_cases j
  exacts [h.2.card₁, h.2.card₂, h.2.card₃]

/-- Each listed column of a valid entry satisfies the magnitude bound `U`. -/
theorem Entry.Valid.bdd {e : Entry} {n U : ℕ} (h : e.Valid n U) (j : Fin 3) :
    Cslib.Algorithms.ThreeSum.Bdd U (e.data j).toFinset := by
  fin_cases j
  exacts [h.2.bdd₁, h.2.bdd₂, h.2.bdd₃]

/-- Native input lengths equal finite-set cardinalities under the duplicate-free obligation. -/
theorem Entry.Valid.length_le {e : Entry} {n U : ℕ} (h : e.Valid n U) (j : Fin 3) :
    (e.data j).length ≤ n :=
  List.toFinset_card_of_nodup (h.1 j) ▸ h.card_toFinset_le j

/-- The existing finite-set magnitude promise bounds every actual native array element. -/
theorem Entry.Valid.natAbs_le {e : Entry} {n U : ℕ} (h : e.Valid n U)
    (j : Fin 3) (i : ℕ) (hi : i < (e.data j).length) : (e.read j i).natAbs ≤ U := by
  have hz : e.read j i ∈ (e.data j).toFinset := by
    rw [e.read_eq j i hi, List.mem_toFinset]
    exact List.getElem_mem hi
  have hb := h.bdd j _ hz
  rw [← Int.natCast_natAbs] at hb
  exact_mod_cast hb

/-- Replacing a column by a duplicate-free subset preserves the existing size/magnitude promises. -/
theorem Entry.Valid.child {e : Entry} {n U : ℕ} (h : e.Valid n U)
    (j : Fin 3) (base : ℕ) (zs : List ℤ) (hnd : zs.Nodup)
    (hsub : zs.toFinset ⊆ (e.data j).toFinset) : (e.child j base zs).Valid n U := by
  have hsub' (k : Fin 3) : ((e.child j base zs).data k).toFinset ⊆ (e.data k).toFinset := by
    by_cases he : k = j
    · subst k
      simpa only [Entry.child, Function.update_self] using hsub
    · simp only [Entry.child, Function.update_of_ne he, Finset.Subset.rfl]
  refine ⟨fun k => ?_, h.2.mono (hsub' 0) (hsub' 1) (hsub' 2)⟩
  by_cases he : k = j
  · subst k
    simpa only [Entry.child, Function.update_self] using hnd
  · simpa only [Entry.child, Function.update_of_ne he] using h.1 k

/-- A child reuses both untouched data blocks and the actual newly written heavy block. -/
theorem Entry.Stored.child {e : Entry} {mem : ℕ → ℕ} (h : e.Stored mem)
    (j : Fin 3) (base : ℕ) (zs : List ℤ)
    (hz : (Block.mk base zs.length).Realizes mem (fun i => Signed.encode zs[i.val])) :
    (e.child j base zs).Stored mem := by
  intro k i
  by_cases he : k = j
  · subst k
    have hi : i.val < zs.length := by
      simpa only [Entry.child, Function.update_self] using i.isLt
    simpa only [Entry.child, Block.read, Function.update_self] using hz ⟨i.val, hi⟩
  · have hi : i.val < (e.data k).length := by
      simpa only [Entry.child, Function.update_of_ne he] using i.isLt
    simpa only [Entry.child, Block.read, Function.update_of_ne he] using h k ⟨i.val, hi⟩

/-- Actual heavy lists and bases give exactly the existing ordered three-child worklist. -/
theorem Entry.task_children (e : Entry) (Q : Finset ℕ) (Λ : ℕ)
    (bases : Fin 3 → ℕ) (zs : Fin 3 → List ℤ)
    (hz : ∀ j, (zs j).toFinset = Cslib.Algorithms.ThreeSum.ChanHe.heavy
      (e.task.sets j) (e.task.node Q Λ).M) :
    [(e.child 0 (bases 0) (zs 0)).task, (e.child 1 (bases 1) (zs 1)).task,
      (e.child 2 (bases 2) (zs 2)).task] = e.task.children Q Λ (e.fuel - 1) := by
  let M := (e.task.node Q Λ).M
  have hupd (i : Fin 3) (S : Finset ℤ) : Function.update e.task.sets i S =
      ![if i = 0 then S else e.task.sets 0,
        if i = 1 then S else e.task.sets 1,
        if i = 2 then S else e.task.sets 2] := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Entry.task_child, Entry.task_child, Entry.task_child, hz 0, hz 1, hz 2,
    hupd 0, hupd 1, hupd 2]
  rfl

/-- The native word-stack length records exactly seven cells per pending entry. -/
theorem length_serialized (es : List Entry) : (es.flatMap Entry.words).length = 7 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, Entry.length_words, ih, List.length_cons]
    omega

/-! ### Live arrays around the native traversal stack -/

/-- Every column lies entirely on one side of the reserved stack interval. -/
def Entry.Around (e : Entry) (base capacity : ℕ) : Prop :=
  ∀ j, e.source j + (e.data j).length ≤ base ∨ base + capacity ≤ e.source j

/-- Avoiding a larger reserved gap also avoids each smaller gap with the same base. -/
theorem Entry.Around.mono_capacity {e : Entry} {base small large : ℕ}
    (h : e.Around base large) (hle : small ≤ large) : e.Around base small :=
  fun j => (h j).imp_right fun hj => by omega

/-- A concrete stack frame cannot alter any live column around its reserved interval. -/
theorem Entry.Stored.of_stack_frame {e : Entry} {before after : ℕ → ℕ}
    {base capacity : ℕ} (h : e.Stored before) (hg : e.Around base capacity)
    (hf : Modifies (WordStack.footprint base capacity) before after) : e.Stored after := by
  apply h.congr
  intro j i hi
  apply hf
  simp only [WordStack.footprint, Block.mem_footprint, Block.Owns]
  rcases hg j with hj | hj <;> omega

/-- A newly allocated heavy block remains above the stack; untouched columns retain their gap. -/
theorem Entry.Around.child {e : Entry} {base capacity p : ℕ} (h : e.Around base capacity)
    (j : Fin 3) (zs : List ℤ) (hp : base + capacity ≤ p) :
    (e.child j p zs).Around base capacity := by
  intro k
  by_cases he : k = j
  · subst k
    exact Or.inr (by simpa only [Entry.child, Function.update_self] using hp)
  · simpa only [Entry.child, Function.update_of_ne he] using h k

/-- Actual native popping restores the semantic entry, preserves the remaining stack and
changes memory only inside the reserved stack interval. -/
theorem pop_entry {w base capacity : ℕ} (x : Data 128) (e : Entry) (es : List Entry)
    (hcap : Fits w (base + capacity))
    (hr : WordStack.Rep w base capacity ((e :: es).flatMap Entry.words) (x.comap registers)) :
    ∃ y, Exec w popFrame x y 17 ∧
      WordStack.Rep w base capacity (es.flatMap Entry.words) (y.comap registers) ∧
      e.Loaded y ∧ Modifies (WordStack.footprint base capacity) x.mem y.mem ∧
      ∀ j, Outside j → (j.val < 64 ∨ 71 ≤ j.val) → y.regs j = x.regs j := by
  let a : Fin 7 → ℕ := ![e.fuel, e.source 0, (e.data 0).length, e.source 1,
    (e.data 1).length, e.source 2, (e.data 2).length]
  have hrep : WordStack.Rep w base capacity
      ([a 0, a 1, a 2, a 3, a 4, a 5, a 6] ++ es.flatMap Entry.words)
      (x.comap registers) := by
    simpa +decide [a, List.flatMap_cons, Entry.words] using hr
  obtain ⟨y, hy, hry, hslots, hframe, hp⟩ := popFrame_exec x _ a hcap hrep
  refine ⟨y, hy, hry, ⟨hslots 0, fun j => ?_, fun j => ?_⟩, hframe, hp⟩
  · fin_cases j <;> first | exact hslots 1 | exact hslots 3 | exact hslots 5
  · fin_cases j <;> first | exact hslots 2 | exact hslots 4 | exact hslots 6

end NativeFrames

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

end

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

/-! ### Direct value bounds for a reached Chan–He traversal node -/

/-- Every packed value has the finite construction's bound at the current admitted entry. -/
theorem Entry.Valid.abs_oneArray_le {e : Entry} {n U : ℕ} (h : e.Valid n U)
    (Q : Finset ℕ) (Λ i : ℕ) :
    |(e.task.node Q Λ).oneArray U i| ≤ 60 * (U : ℤ) + 40 :=
  Cslib.Algorithms.ThreeSum.ChanHe.Node.abs_oneArray_le h.2.bdd₁ h.2.bdd₂ h.2.bdd₃ i

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

end
