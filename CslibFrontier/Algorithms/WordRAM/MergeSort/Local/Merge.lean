/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MergeSort.Local.Simulation
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.List.GetD

/-!
# Cursor primitives and single-pair merge verification

Internal implementation module for `CslibFrontier.Algorithms.WordRAM.MergeSort.Local`. Proves
lockstep execution and framing specifications for the low-level buffer operations (`writeEntry`,
cursor walking, `takeRun`) and for merging an adjacent pair of sorted runs (`mergeStep`,
`drainRight`, and the full merge suffix loop).

## Implementation notes

A null local cursor at the end of the `3 * n`-cell array represents its one-past-end position via
`localPos`. Multi-field loop invariants and postconditions (`WalkInv`, `WalkSpec`, `WriteEntrySpec`,
`TakeRunSpec`, `LocalMergeContents`, `LocalMergeFrame`, `LocalEmission`, `LocalMergeRead`,
`LocalCompareSpec`, `LocalMergeSuffixSpec`) are modeled as `Prop`-valued `structure`s with named
fields so frame composition and cursor arithmetic remain projection-free.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MergeSort.LocalRef.Internal

open Cslib.WordRAM.Local

/-! ### Cursor positions and low-level buffer primitives -/

/-- Cursor position in `0..cells`, interpreting a null pointer as the one-past-end position. -/
def localPos {cells : ℕ} (a : Option (Fin cells)) : ℕ :=
  a.elim cells Fin.val

section LocalPos

variable {cells : ℕ}

theorem localPos_some {a : Option (Fin cells)} (h : localPos a < cells) :
    ∃ p : Fin cells, a = some p ∧ p.val = localPos a := by
  cases a with
  | none => exact (Nat.lt_irrefl _ h).elim
  | some p => exact ⟨p, rfl, rfl⟩

private theorem localPos_next (a : Fin cells) :
    localPos (Direction.move .next a) = a.val + 1 := by
  rw [Direction.move]
  by_cases h : a.val + 1 < cells
  · simp only [dite_eq_left h, localPos, Option.elim_some]
  · simp only [dite_eq_right h, localPos, Option.elim_none]
    have hlt := a.isLt
    omega

end LocalPos

/-- Resulting local-address state after executing `writeEntry head item`. -/
def writeEntryState {cells : ℕ} (head item : Fin 8)
    (x : MachineState cells) : MachineState cells :=
  let a := (Op.storeData out lvalue).eval x
  let b := (Op.storeAddr out item).eval a
  let c := (Op.move .next out out).eval b
  (Op.move .next head head).eval c

/-- State transition effect of `writeEntry head item` writing cell `a` and advancing `out` and
`head`. -/
structure WriteEntrySpec {cells : ℕ} (head item : Fin 8) (a h : Fin cells)
    (x y : MachineState cells) : Prop where
  /-- Scalar registers are untouched. -/
  scalars : y.scalars = x.scalars
  /-- Cell `a` receives scalar `lvalue`. -/
  values : y.values = Function.update x.values a (x.scalars lvalue)
  /-- Cell `a` receives reference `x.addr item`. -/
  refs : y.refs = Function.update x.refs a (x.addr item)
  /-- Only `out` and `head` advance by one cell. -/
  addr : y.addr =
    Function.update (Function.update x.addr out (Direction.move .next a))
      head (Direction.move .next h)

theorem writeEntry_both {n : ℕ} (head item : Fin 8) (x : MachineState (3 * n))
    {a h : Fin (3 * n)} (ho : x.addr out = some a) (hh : x.addr head = some h)
    (hne : head ≠ out) (ha : n ≤ a.val) (h1 : x.scalars one = 1) (h2 : x.scalars two = 2)
    (hhead : if head = key then h.val < n else n ≤ h.val) :
    BothWithin n (writeEntry head item) x (writeEntryState head item x) 4 5 ∧
      WriteEntrySpec head item a h x (writeEntryState head item x) := by
  have houtNe : out ≠ key := by decide
  let s₁ := (Op.storeData out lvalue).eval x
  let s₂ := (Op.storeAddr out item).eval s₁
  let s₃ := (Op.move .next out out).eval s₂
  have hb₁ := both_storeData out lvalue x ho
  have hb₂ := both_storeAddr out item s₁
    (by simp [s₁, Op.eval, ho]) ha (by simp [s₁, Op.eval, ho, h1])
  have hb₃ := both_next out s₂ (a := a)
    (by simp [s₂, s₁, Op.eval, ho]) (by simp [houtNe, ha, s₂, s₁, Op.eval, ho, h2])
  have hb₄ := both_next head s₃ (a := h)
    (by simp [s₃, s₂, s₁, Op.eval, ho, Function.update_of_ne hne, hh])
    (by split <;> simp_all [s₃, s₂, s₁, Op.eval])
  refine ⟨hb₁.seq (hb₂.seq (hb₃.seq hb₄)), ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [writeEntryState, Op.eval, ho, Option.elim_some, Function.update_of_ne hne, hh]

/-- Loop invariant for advancing `right` by `walk` buffer cells. -/
private structure WalkInv {n : ℕ} (x : MachineState (3 * n)) (endPos : ℕ)
    (z : MachineState (3 * n)) : Prop where
  scalars : ∀ i, i ≠ walk → z.scalars i = x.scalars i
  addr : ∀ i, i ≠ right → z.addr i = x.addr i
  values : z.values = x.values
  refs : z.refs = x.refs
  right_lo : n ≤ localPos (z.addr right)
  pos_add : localPos (z.addr right) + z.scalars walk = endPos

/-- Postcondition after advancing `right` by `x.scalars walk` cells. -/
structure WalkSpec {n : ℕ} (x y : MachineState (3 * n)) : Prop where
  /-- All scalar registers except `walk` are preserved. -/
  scalars : ∀ i, i ≠ walk → y.scalars i = x.scalars i
  /-- All pointer registers except `right` are preserved. -/
  addr : ∀ i, i ≠ right → y.addr i = x.addr i
  /-- Cell values are unchanged. -/
  values : y.values = x.values
  /-- Cell references are unchanged. -/
  refs : y.refs = x.refs
  /-- Cursor `right` has advanced by `x.scalars walk`. -/
  right_pos : localPos (y.addr right) = localPos (x.addr right) + x.scalars walk

theorem walk_both {n : ℕ} (x : MachineState (3 * n))
    (h1 : x.scalars one = 1) (h2 : x.scalars two = 2)
    (hlo : n ≤ localPos (x.addr right)) (hhi : localPos (x.addr right) + x.scalars walk ≤ 3 * n) :
    ∃ y, BothWithin n (.loopUntil (less walk one) (next right ▷ dec walk)) x y
        (4 * x.scalars walk + 1) (4 * x.scalars walk + 1) ∧
      WalkSpec x y := by
  let endPos := localPos (x.addr right) + x.scalars walk
  have hone (z : MachineState (3 * n)) (hz : WalkInv x endPos z) : z.scalars one = 1 :=
    (hz.scalars one (by decide)).trans h1
  -- One step advances `right` by one buffer cell and decrements `walk`.
  have hstep (z : MachineState (3 * n)) (hz : WalkInv x endPos z) (hp : 0 < z.scalars walk) :
      ∃ y, BothWithin n (next right ▷ dec walk) z y 2 2 ∧ WalkInv x endPos y ∧
        y.scalars walk = z.scalars walk - 1 := by
    let p := localPos (z.addr right)
    let k : ℕ := z.scalars walk
    have hpk : p + k = endPos := hz.pos_add
    have hlt : p < 3 * n := by
      have hkPos : 0 < k := hp
      have hend : endPos ≤ 3 * n := hhi
      omega
    obtain ⟨a, ha, haval⟩ := localPos_some hlt
    have h2z : z.scalars two = 2 := (hz.scalars two (by decide)).trans h2
    let u := (Op.move .next right right).eval z
    let y := (Op.scalar (M := model) .sub walk walk one).eval u
    have hbu := both_next right z ha (by
      have hne : right ≠ key := by decide
      simp only [hne, ↓reduceIte]
      exact ⟨haval ▸ hz.right_lo, h2z⟩)
    have hby := both_scalar .sub walk walk one u (by
      simp only [u, Op.eval, ha, Option.elim_some]
      change k - z.scalars one ≤ 5 * n + 2
      have hend : endPos ≤ 3 * n := hhi
      omega)
    have hyw : y.scalars walk = z.scalars walk - 1 := by
      simp [y, u, Op.eval, ha, hone z hz]
    refine ⟨y, hbu.seq hby, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hyw⟩
    · intro i hi
      simp [y, u, Op.eval, ha, Function.update_of_ne hi, hz.scalars i hi]
    · intro i hi
      simp [y, u, Op.eval, ha, Function.update_of_ne hi, hz.addr i hi]
    · simp [y, u, Op.eval, ha, hz.values]
    · simp [y, u, Op.eval, ha, hz.refs]
    · simp only [y, u, Op.eval, ha, Option.elim_some, Function.update_self, localPos_next]
      have hloz := hz.right_lo
      omega
    · simp only [y, u, Op.eval, ha, Option.elim_some, Function.update_self, localPos_next]
      have h1z : (z.scalars one : ℕ) = 1 := hone z hz
      have hkp : 0 < k := hp
      change a.val + 1 + (k - z.scalars one) = endPos
      rw [haval, h1z]
      omega
  -- Close by countdown induction on `walk`.
  obtain ⟨y, hy, hPy, hzero⟩ := BothWithin.countdown walk (next right ▷ dec walk)
    (WalkInv x endPos) hone hstep ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, hlo, rfl⟩
  refine ⟨y, hy.mono (by omega) (by omega),
    ⟨hPy.scalars, hPy.addr, hPy.values, hPy.refs, ?_⟩⟩
  simpa [hzero] using hPy.pos_add

/-- Postcondition of `takeRun count` claiming `min remain width` items. -/
structure TakeRunSpec {cells : ℕ} (count : Fin 11) (x y : MachineState cells) : Prop where
  /-- `count` receives `min remain width`. -/
  count_eq : y.scalars count = min (x.scalars remain : ℕ) (x.scalars width)
  /-- `remain` drops by `width` (truncated at `0`). -/
  remain_eq : y.scalars remain = (x.scalars remain : ℕ) - x.scalars width
  /-- All other scalar registers are preserved. -/
  scalars : ∀ i, i ≠ count → i ≠ remain → y.scalars i = x.scalars i
  /-- Pointer registers are unchanged. -/
  addr : y.addr = x.addr
  /-- Cell values are unchanged. -/
  values : y.values = x.values
  /-- Cell references are unchanged. -/
  refs : y.refs = x.refs

theorem takeRun_both {n : ℕ} (x : MachineState (3 * n)) {count : Fin 11}
    (hr : count ≠ remain) (hrem : x.scalars remain ≤ 5 * n + 2) :
    ∃ y, BothWithin n (takeRun count) x y 4 4 ∧ TakeRunSpec count x y := by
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
    rw [hsc, Function.update_of_ne hr.symm]
    exact (Nat.sub_le _ _).trans hrem)
  refine ⟨y, ha.seq hsub, ?_, ?_, ?_, haa, hav, har⟩
  · simp [y, Op.eval, hr, hsc, w]
  · simp only [y, Op.eval, Function.update_self, hsc, Function.update_of_ne hr.symm, model, w]
    let r : ℕ := x.scalars remain
    let wd : ℕ := x.scalars width
    change r - min r wd = r - wd
    omega
  · intro i hi hj
    simp [y, Op.eval, hsc, hi, hj]

/-! ### Buffer-entry, key-memory, and merge-frame invariants -/

/-- Contiguous slice of buffer cells starting at `base` storing `indices` together with matching
key-cell references. -/
def LocalEntries {cells : ℕ} (x : MachineState cells) (base : ℕ) (indices : List ℕ) : Prop :=
  ∀ j (hj : j < indices.length), ∃ a k : Fin cells, a.val = base + j ∧
    k.val = indices[j] ∧ x.values a = k.val ∧ x.refs a = some k

/-- The first `keys.length` local cells store the original input `keys`. -/
def LocalKeyMem (keys : List ℕ) (x : MachineState (3 * keys.length)) : Prop :=
  ∀ i : Fin keys.length, x.values ⟨i.val, by omega⟩ = keys[i]

section EntryLemmas

variable {cells : ℕ}

private theorem LocalEntries.head {x : MachineState cells} {i : ℕ}
    {p : Option (Fin cells)} {xs : List ℕ} (h : LocalEntries x (localPos p) (i :: xs)) :
    ∃ a k : Fin cells, p = some a ∧ k.val = i ∧ x.values a = i ∧ x.refs a = some k := by
  obtain ⟨a, k, ha, hk, hv, hr⟩ := h 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at ha hk
  obtain ⟨b, hbp, hb⟩ := localPos_some (ha ▸ a.isLt)
  exact ⟨a, k, Fin.ext (ha.trans hb.symm) ▸ hbp, hk, hv.trans hk, hr⟩

private theorem LocalEntries.tail {x : MachineState cells} {base i : ℕ}
    {xs : List ℕ} (h : LocalEntries x base (i :: xs)) : LocalEntries x (base + 1) xs := by
  intro j hj
  obtain ⟨a, k, ha, hk, hv, hr⟩ := h (j + 1) (by simpa using hj)
  exact ⟨a, k, by omega, by simpa using hk, hv, hr⟩

theorem LocalEntries.frame {x y : MachineState cells} {base : ℕ}
    {xs : List ℕ} (h : LocalEntries x base xs)
    (hmem : ∀ a : Fin cells, base ≤ a.val → a.val < base + xs.length →
      y.values a = x.values a ∧ y.refs a = x.refs a) : LocalEntries y base xs := by
  intro j hj
  obtain ⟨a, k, ha, hk, hv, hr⟩ := h j hj
  obtain ⟨hval, href⟩ := hmem a (by omega) (by omega)
  exact ⟨a, k, ha, hk, hval.trans hv, href.trans hr⟩

private theorem LocalEntries.snoc {x : MachineState cells} {base : ℕ}
    {xs : List ℕ} (h : LocalEntries x base xs) {a k : Fin cells}
    (ha : a.val = base + xs.length) (hv : x.values a = k.val) (hr : x.refs a = some k) :
    LocalEntries x base (xs ++ [k.val]) := by
  intro j hj
  by_cases hj' : j < xs.length
  · obtain ⟨b, l, hb, hl, hw, hq⟩ := h j hj'
    exact ⟨b, l, hb, by simpa only [List.getElem_append_left hj'] using hl, hw, hq⟩
  · have he : j = xs.length := by
      simp only [List.length_append, List.length_singleton] at hj
      omega
    subst j
    exact ⟨a, k, ha, by simp, hv, hr⟩

theorem localEntries_slice {x : MachineState cells} {base : ℕ} {xs : List ℕ}
    (h : LocalEntries x base xs) (lo len : ℕ) :
    LocalEntries x (base + lo) ((xs.drop lo).take len) := by
  intro j hj
  have hj' := hj
  rw [List.length_take, List.length_drop] at hj'
  obtain ⟨a, k, ha, hk, hv, hr⟩ := h (lo + j) (by omega)
  exact ⟨a, k, by omega, by rwa [List.getElem_take, List.getElem_drop], hv, hr⟩

private theorem LocalKeyMem.getD {keys : List ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalKeyMem keys x) {a : Fin (3 * keys.length)} (ha : a.val < keys.length) :
    x.values a = keys.getD a.val 0 := by
  rw [List.getD_eq_getElem keys 0 ha]
  exact h ⟨a.val, ha⟩

end EntryLemmas

/-- Scalar registers outside `{lcount, rcount, lvalue, rvalue}` are preserved across merge steps. -/
def MergeFrame {cells : ℕ} (x y : MachineState cells) : Prop :=
  ∀ i, i ≠ lcount → i ≠ rcount → i ≠ lvalue → i ≠ rvalue → y.scalars i = x.scalars i

private theorem MergeFrame.trans {cells : ℕ} {x y z : MachineState cells}
    (hxy : MergeFrame x y) (hyz : MergeFrame y z) : MergeFrame x z :=
  fun i hi hj hk hm => (hyz i hi hj hk hm).trans (hxy i hi hj hk hm)

/-- Total number of unmerged elements remaining in `lcount` and `rcount`. -/
private def mergeSize {cells : ℕ} (x : MachineState cells) : ℕ :=
  x.scalars lcount + x.scalars rcount

/-- Memory values and references outside `[lo, hi)` are unchanged between `x` and `y`. -/
def LocalMemoryFrame {cells : ℕ} (x y : MachineState cells) (lo hi : ℕ) : Prop :=
  ∀ i : Fin cells, i.val < lo ∨ hi ≤ i.val → y.values i = x.values i ∧ y.refs i = x.refs i

/-- Full memory and cursor invariant while merging left run `L` and right run `R` after having
emitted `emitted` into the output slice starting at `base`. -/
structure LocalMergeContents (keys : List ℕ) (base : ℕ) (L R emitted : List ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  /-- Input keys remain intact in `[0, n)`. -/
  keys_mem : LocalKeyMem keys x
  /-- Output buffer lies above the key slice. -/
  keys_separate : keys.length ≤ base
  /-- Remaining left run `L` starts at cursor `left`. -/
  left_entries : LocalEntries x (localPos (x.addr left)) L
  /-- Remaining right run `R` starts at cursor `right`. -/
  right_entries : LocalEntries x (localPos (x.addr right)) R
  /-- Already-emitted prefix sits at `base`. -/
  output_entries : LocalEntries x base emitted
  /-- Output cursor sits immediately past `emitted`. -/
  output_cursor : localPos (x.addr out) = base + emitted.length
  /-- `lcount` equals `L.length`. -/
  left_count : x.scalars lcount = L.length
  /-- `rcount` equals `R.length`. -/
  right_count : x.scalars rcount = R.length
  /-- Left cursor lies in the buffer region `[n, 3 * n]`. -/
  left_lo : keys.length ≤ localPos (x.addr left)
  /-- Right cursor lies in the buffer region `[n, 3 * n]`. -/
  right_lo : keys.length ≤ localPos (x.addr right)
  /-- Left run is disjoint from the output slice. -/
  left_separate : localPos (x.addr left) + L.length ≤ base ∨
    localPos (x.addr out) + (L.length + R.length) ≤ localPos (x.addr left)
  /-- Right run is disjoint from the output slice. -/
  right_separate : localPos (x.addr right) + R.length ≤ base ∨
    localPos (x.addr out) + (L.length + R.length) ≤ localPos (x.addr right)
  /-- Remaining output fits inside `[0, 3 * n)`. -/
  output_room : localPos (x.addr out) + (L.length + R.length) ≤ 3 * keys.length

/-- Head cursor selected by `side` (`false = left`, `true = right`). -/
private abbrev localSideHead (side : Bool) : Fin 8 := if side then right else left
/-- Key-address register selected by `side` (`false = lkey`, `true = rkey`). -/
private abbrev localSideItem (side : Bool) : Fin 8 := if side then rkey else lkey
/-- Run-length counter selected by `side` (`false = lcount`, `true = rcount`). -/
private abbrev localSideCount (side : Bool) : Fin 11 := if side then rcount else lcount

/-- One merge step leaves the ends of both input runs, the end of the output slice, buffer
registers `src`/`dst`, and memory outside `[out_x, out_y)` unchanged. -/
private structure LocalMergeFrame {cells : ℕ} (x y : MachineState cells) : Prop where
  /-- Outer scalar registers are preserved. -/
  scalars : MergeFrame x y
  /-- `src` buffer register is unchanged. -/
  src : y.addr LocalRef.Internal.src = x.addr LocalRef.Internal.src
  /-- `dst` buffer register is unchanged. -/
  dst : y.addr LocalRef.Internal.dst = x.addr LocalRef.Internal.dst
  /-- End of the left run is invariant. -/
  left_end : localPos (y.addr left) + y.scalars lcount = localPos (x.addr left) + x.scalars lcount
  /-- End of the right run is invariant. -/
  right_end : localPos (y.addr right) + y.scalars rcount =
    localPos (x.addr right) + x.scalars rcount
  /-- Output cursor only moves forward. -/
  out_le : localPos (x.addr out) ≤ localPos (y.addr out)
  /-- Output cursor plus remaining merge size is invariant. -/
  out_end : localPos (y.addr out) + mergeSize y = localPos (x.addr out) + mergeSize x
  /-- Only cells in `[out_x, out_y)` are modified. -/
  mem : LocalMemoryFrame x y (localPos (x.addr out)) (localPos (y.addr out))

private theorem LocalMergeFrame.refl {cells : ℕ} (x : MachineState cells) :
    LocalMergeFrame x x :=
  ⟨fun _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, le_rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem LocalMergeFrame.trans {cells : ℕ} {x y z : MachineState cells}
    (hxy : LocalMergeFrame x y) (hyz : LocalMergeFrame y z) : LocalMergeFrame x z := by
  refine ⟨hxy.scalars.trans hyz.scalars, hyz.src.trans hxy.src,
    hyz.dst.trans hxy.dst, hyz.left_end.trans hxy.left_end, hyz.right_end.trans hxy.right_end,
    hxy.out_le.trans hyz.out_le, hyz.out_end.trans hxy.out_end, fun a ha => ?_⟩
  rcases ha with hlo | hhi
  · have ⟨hv, hr⟩ := hxy.mem a (Or.inl hlo)
    have ⟨hv', hr'⟩ := hyz.mem a (Or.inl (hlo.trans_le hxy.out_le))
    exact ⟨hv'.trans hv, hr'.trans hr⟩
  · have ⟨hv, hr⟩ := hxy.mem a (Or.inr (hyz.out_le.trans hhi))
    have ⟨hv', hr'⟩ := hyz.mem a (Or.inr hhi)
    exact ⟨hv'.trans hv, hr'.trans hr⟩

/-- Effect of emitting a single entry `i` from `side` into `out`. -/
private structure LocalEmission {cells : ℕ} (x y : MachineState cells) (side : Bool) (i : ℕ) :
    Prop where
  /-- Preserves the merge frame invariants. -/
  frame : LocalMergeFrame x y
  /-- Advances `left` iff `side = false`. -/
  left_cursor : localPos (y.addr left) = localPos (x.addr left) + if side then 0 else 1
  /-- Advances `right` iff `side = true`. -/
  right_cursor : localPos (y.addr right) = localPos (x.addr right) + if side then 1 else 0
  /-- Advances `out` by one cell. -/
  out_cursor : localPos (y.addr out) = localPos (x.addr out) + 1
  /-- Stores entry `(i, &keys[i])` at the previous `out` position. -/
  stored : ∃ a k : Fin cells, a.val = localPos (x.addr out) ∧ k.val = i ∧
    y.values a = i ∧ y.refs a = some k

private theorem LocalEmission.decreases {cells : ℕ} {x y : MachineState cells}
    {side : Bool} {i : ℕ} (h : LocalEmission x y side i) : mergeSize y + 1 = mergeSize x := by
  have hs := h.frame.out_end
  rw [h.out_cursor, Nat.add_assoc, Nat.add_comm 1] at hs
  exact Nat.add_left_cancel hs

/-- Read-only merge frame touching only `{lvalue, rvalue}` and `{lkey, rkey}`. -/
private structure LocalMergeRead {cells : ℕ} (x y : MachineState cells) : Prop where
  /-- Scalars outside `{lvalue, rvalue}` are preserved. -/
  scalar : ∀ j, j ≠ lvalue → j ≠ rvalue → y.scalars j = x.scalars j
  /-- Pointers outside `{lkey, rkey}` are preserved. -/
  addr : ∀ j, j ≠ lkey → j ≠ rkey → y.addr j = x.addr j
  /-- Memory values are untouched. -/
  values : y.values = x.values
  /-- Memory references are untouched. -/
  refs : y.refs = x.refs

section ReadFrames

variable {cells : ℕ}

private theorem LocalMergeRead.trans {x y z : MachineState cells}
    (hxy : LocalMergeRead x y) (hyz : LocalMergeRead y z) : LocalMergeRead x z :=
  ⟨fun j hj hk => (hyz.scalar j hj hk).trans (hxy.scalar j hj hk),
    fun j hj hk => (hyz.addr j hj hk).trans (hxy.addr j hj hk),
    hyz.values.trans hxy.values, hyz.refs.trans hxy.refs⟩

private theorem LocalMergeRead.frame {x y : MachineState cells}
    (h : LocalMergeRead x y) : LocalMergeFrame x y := by
  have hl := h.addr left (by decide) (by decide)
  have hr := h.addr right (by decide) (by decide)
  have ho := h.addr out (by decide) (by decide)
  have hlc := h.scalar lcount (by decide) (by decide)
  have hrc := h.scalar rcount (by decide) (by decide)
  exact ⟨fun j _ _ hj hk => h.scalar j hj hk,
    h.addr _ (by decide) (by decide), h.addr _ (by decide) (by decide),
    by rw [hl, hlc], by rw [hr, hrc], by rw [ho],
    by rw [ho, mergeSize, hlc, hrc, mergeSize],
    fun i _ => by
      rw [h.values, h.refs]
      exact ⟨rfl, rfl⟩⟩

private theorem LocalMergeRead.size {x y : MachineState cells}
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
    rw [hf.values, hf.refs]
    exact ⟨rfl, rfl⟩
  refine ⟨fun j => (hm _).1.trans (h.keys_mem j), h.keys_separate,
    hl.symm ▸ h.left_entries.frame (fun a _ _ => hm a),
    hr.symm ▸ h.right_entries.frame (fun a _ _ => hm a),
    h.output_entries.frame (fun a _ _ => hm a), ho.symm ▸ h.output_cursor,
    hlc.trans h.left_count, hrc.trans h.right_count, hl.symm ▸ h.left_lo, hr.symm ▸ h.right_lo,
    by
      rw [hl, ho]
      exact h.left_separate,
    by
      rw [hr, ho]
      exact h.right_separate,
    ho.symm ▸ h.output_room⟩

private theorem localLoadRef_frame (x : MachineState cells) (head item : Fin 8)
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

private theorem localLoadData_frame (x : MachineState cells) (item : Fin 8)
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

end ReadFrames

/-! ### Emitting, comparing, and single-pair merge loops -/

/-- Execute `emit` from `side`, writing the head entry to `out` and decrementing its counter. -/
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
  -- Phase 1: load the numeric index into `lvalue`, write it to `out`, and decrement `count`.
  let hd := localSideHead side
  let item := localSideItem side
  let count := localSideCount side
  have hh' : x.addr hd = some h := hh
  have hk' : x.addr item = some k := hk
  let z := (Op.loadData lvalue hd).eval x
  have hbz := both_loadData lvalue hd x hh'
  have hz_eq : z = { x with scalars := Function.update x.scalars lvalue k.val } := by
    simp only [z, Op.eval, hh', Option.elim_some, hv]
  have hzs : z.scalars = Function.update x.scalars lvalue k.val := by rw [hz_eq]
  have hza : z.addr = x.addr := by rw [hz_eq]
  have hne : hd ≠ out := by cases side <;> decide
  have hkey : hd ≠ key := by cases side <;> decide
  have hc : count ≠ lvalue := by cases side <;> decide
  have h1z : z.scalars one = 1 := by update_simp [hzs] using ho
  have h2z : z.scalars two = 2 := by update_simp [hzs] using ht
  obtain ⟨hbw, hws⟩ := writeEntry_both hd item z
    (hza ▸ ha) (hza ▸ hh') hne haLo h1z h2z (by simp [hkey, hhLo])
  let w := writeEntryState hd item z
  let y := (Op.scalar (M := model) .sub count count one).eval w
  have hby := both_scalar .sub count count one w (by
    dsimp only [w]
    rw [hws.scalars, hzs, Function.update_of_ne hc]
    exact (Nat.sub_le (x.scalars count : ℕ) _).trans hcntLe)
  -- Phase 2: summarize register and memory transitions from `x` to `y`.
  have hys : y.scalars =
      Function.update (Function.update x.scalars lvalue k.val) count (x.scalars count - 1) := by
    simp only [y, w, Op.eval, model, hws.scalars, hzs, Cslib.Tactic.UpdateSimp.reduceUpdate, ho]
  have hya : y.addr = Function.update (Function.update x.addr out (Direction.move .next a))
      hd (Direction.move .next h) := hws.addr.trans (by rw [hza])
  have hyv : y.values = Function.update x.values a k.val := by
    change (writeEntryState hd item z).values = _
    rw [hws.values, hz_eq]
    simp
  have hyr : y.refs = Function.update x.refs a (some k) := by
    change (writeEntryState hd item z).refs = _
    rw [hws.refs, hz_eq, hk']
  have hpot (r : Fin 11) (hr : r ≠ count) (hv' : r ≠ lvalue) : y.scalars r = x.scalars r := by
    rw [hys, Function.update_of_ne hr, Function.update_of_ne hv']
  have hsc : y.scalars count = x.scalars count - 1 := by rw [hys, Function.update_self]
  have haddr (r : Fin 8) (hr : r ≠ hd) (ho' : r ≠ out) : y.addr r = x.addr r := by
    rw [hya, Function.update_of_ne hr, Function.update_of_ne ho']
  -- Phase 3: track cursor advances, run-end conservation, and the single-cell memory frame.
  have hmove : localPos (y.addr hd) = localPos (x.addr hd) + 1 := by
    rw [hya, Function.update_self, localPos_next, hh']
    rfl
  have hout : localPos (y.addr out) = localPos (x.addr out) + 1 := by
    rw [hya, Function.update_of_ne hne.symm, Function.update_self, localPos_next, ha]
    rfl
  have hleft : localPos (y.addr left) = localPos (x.addr left) + if side then 0 else 1 := by
    cases side
    · exact hmove
    · simp [haddr left (by decide) (by decide)]
  have hright : localPos (y.addr right) = localPos (x.addr right) + if side then 1 else 0 := by
    cases side
    · simp [haddr right (by decide) (by decide)]
    · exact hmove
  have hls : localPos (y.addr left) + y.scalars lcount =
      localPos (x.addr left) + x.scalars lcount := by
    cases side
    · have hylc : y.scalars lcount = (x.scalars lcount : ℕ) - 1 := hsc
      have hpos : 0 < (x.scalars lcount : ℕ) := hp
      simp only [hleft, Bool.false_eq_true, ↓reduceIte, hylc]
      exact Nat.add_assoc _ 1 _ ▸ congrArg (localPos (x.addr left) + ·) (Nat.add_sub_cancel' hpos)
    · simp [hleft, hpot lcount (by decide) (by decide)]
  have hrs : localPos (y.addr right) + y.scalars rcount =
      localPos (x.addr right) + x.scalars rcount := by
    cases side
    · simp [hright, hpot rcount (by decide) (by decide)]
    · have hyrc : y.scalars rcount = (x.scalars rcount : ℕ) - 1 := hsc
      have hpos : 0 < (x.scalars rcount : ℕ) := hp
      simp only [hright, ↓reduceIte, hyrc]
      exact Nat.add_assoc _ 1 _ ▸ congrArg (localPos (x.addr right) + ·) (Nat.add_sub_cancel' hpos)
  have hsum : mergeSize y + 1 = mergeSize x := by
    unfold mergeSize
    cases side
    · have hylc : y.scalars lcount = (x.scalars lcount : ℕ) - 1 := hsc
      have hpos : 0 < (x.scalars lcount : ℕ) := hp
      rw [hylc, hpot rcount (by decide) (by decide)]
      calc (x.scalars lcount : ℕ) - 1 + x.scalars rcount + 1
          = (x.scalars lcount : ℕ) - 1 + 1 + x.scalars rcount := by ac_rfl
        _ = (x.scalars lcount : ℕ) + x.scalars rcount := by rw [Nat.sub_add_cancel hpos]
    · have hyrc : y.scalars rcount = (x.scalars rcount : ℕ) - 1 := hsc
      have hpos : 0 < (x.scalars rcount : ℕ) := hp
      rw [hyrc, hpot lcount (by decide) (by decide)]
      rw [Nat.add_assoc, Nat.sub_add_cancel hpos]
  have hm : LocalMemoryFrame x y (localPos (x.addr out)) (localPos (y.addr out)) := by
    intro q hq
    have hr : q ≠ a := by
      rw [hout, ha] at hq
      change q.val < a.val ∨ a.val + 1 ≤ q.val at hq
      rintro rfl
      omega
    rw [hyv, hyr, Function.update_of_ne hr, Function.update_of_ne hr]
    exact ⟨rfl, rfl⟩
  refine ⟨y, hbz.seq (hbw.seq hby),
    ⟨⟨fun r hl hr hv' _ => hpot r (by cases side <;> assumption) hv',
      haddr _ (by cases side <;> decide) (by decide),
      haddr _ (by cases side <;> decide) (by decide),
      hls, hrs, by omega, by omega, hm⟩,
      hleft, hright, hout, ⟨a, k, by simp [ha, localPos], rfl,
        by rw [hyv, Function.update_self], by rw [hyr, Function.update_self]⟩⟩⟩

private theorem LocalMergeContents.emit {keys : List ℕ} {base i : ℕ} {side : Bool}
    {L R U V emitted : List ℕ} {x y : MachineState (3 * keys.length)}
    (h : LocalMergeContents keys base L R emitted x) (he : LocalEmission x y side i)
    (hleft : LocalEntries x (localPos (y.addr left)) U)
    (hright : LocalEntries x (localPos (y.addr right)) V)
    (hl : localPos (y.addr left) + U.length = localPos (x.addr left) + L.length)
    (hr : localPos (y.addr right) + V.length = localPos (x.addr right) + R.length) :
    LocalMergeContents keys base U V (emitted ++ [i]) y := by
  -- Derive updated run counts and output bounds from the emission frame.
  have hlo := h.output_cursor
  have hout := he.out_cursor
  have hlc : y.scalars lcount = U.length := by
    have hend := he.frame.left_end
    rw [h.left_count, ← hl] at hend
    exact Nat.add_left_cancel hend
  have hrc : y.scalars rcount = V.length := by
    have hend := he.frame.right_end
    rw [h.right_count, ← hr] at hend
    exact Nat.add_left_cancel hend
  have htotal := he.frame.out_end
  rw [mergeSize, mergeSize, hlc, hrc, h.left_count, h.right_count] at htotal
  have hstepL : localPos (x.addr left) ≤ localPos (y.addr left) := by
    rw [he.left_cursor]
    omega
  have hstepR : localPos (x.addr right) ≤ localPos (y.addr right) := by
    rw [he.right_cursor]
    omega
  have hb : base ≤ localPos (x.addr out) := by
    rw [hlo]
    omega
  have hend : localPos (y.addr out) ≤ localPos (x.addr out) + (L.length + R.length) := by omega
  obtain ⟨a, k, ha, hk, hv, hq⟩ := he.stored
  -- Re-establish each slice invariant using `he.frame.mem`.
  refine ⟨?_, h.keys_separate, ?_, ?_, ?_, ?_, hlc, hrc, h.left_lo.trans hstepL,
    h.right_lo.trans hstepR, ?_, ?_, htotal.symm ▸ h.output_room⟩
  · intro j
    have hjLt := j.isLt
    have hsep := h.keys_separate
    have hltOut : j.val < localPos (x.addr out) := by omega
    exact (he.frame.mem _ (Or.inl hltOut)).1.trans (h.keys_mem j)
  · apply hleft.frame
    intro p hp₁ hp₂
    apply he.frame.mem
    rcases h.left_separate with h₁ | h₂
    · exact Or.inl (hp₂.trans_le (hl.trans_le (h₁.trans hb)))
    · exact Or.inr (hend.trans (h₂.trans (hstepL.trans hp₁)))
  · apply hright.frame
    intro p hp₁ hp₂
    apply he.frame.mem
    rcases h.right_separate with h₁ | h₂
    · exact Or.inl (hp₂.trans_le (hr.trans_le (h₁.trans hb)))
    · exact Or.inr (hend.trans (h₂.trans (hstepR.trans hp₁)))
  · rw [← hk]
    exact (h.output_entries.frame (fun a _ hlt =>
      he.frame.mem a (Or.inl (hlo.symm ▸ hlt)))).snoc (ha.trans hlo) (hv.trans hk.symm) hq
  · rw [hout, hlo, List.length_append, List.length_singleton, Nat.add_assoc]
  · rw [hl, htotal]
    exact h.left_separate.imp_right (fun hs => hs.trans hstepL)
  · rw [hr, htotal]
    exact h.right_separate.imp_right (fun hs => hs.trans hstepR)

/-- Postcondition of `compareHeads`: loads `rkey`, `lvalue`, and `rvalue` within a read frame. -/
private structure LocalCompareSpec {n : ℕ} (ki kj : Fin (3 * n))
    (x y : MachineState (3 * n)) : Prop where
  /-- Only `{lvalue, rvalue}` and `{lkey, rkey}` are modified. -/
  read : LocalMergeRead x y
  /-- `lkey` still points to `ki`. -/
  lkey_eq : y.addr lkey = some ki
  /-- `rkey` points to `kj`. -/
  rkey_eq : y.addr rkey = some kj
  /-- `lvalue` holds the key at `ki`. -/
  lvalue_eq : y.scalars lvalue = x.values ki
  /-- `rvalue` holds the key at `kj`. -/
  rvalue_eq : y.scalars rvalue = x.values kj

/-- Execute `compareHeads` to load the right key reference and both head key values. -/
private theorem localCompare_both {n : ℕ} {x : MachineState (3 * n)} {a ki kj : Fin (3 * n)}
    (hl : x.addr lkey = some ki) (hr : x.addr right = some a) (ha : n ≤ a.val)
    (hj : x.refs a = some kj) (h1 : x.scalars one = 1) :
    ∃ y, BothWithin n compareHeads x y 3 4 ∧ LocalCompareSpec ki kj x y := by
  let a₁ := (Op.loadAddr rkey right).eval x
  let a₂ := (Op.loadData lvalue lkey).eval a₁
  let y := (Op.loadData rvalue rkey).eval a₂
  have hb₁ := both_loadAddr rkey right x hr ha h1
  have h₁ : a₁.addr lkey = some ki := by
    simp [a₁, Op.eval, hr, Function.update_of_ne (by decide : lkey ≠ rkey), hl]
  have h₂ : a₁.addr rkey = some kj := by
    simp [a₁, Op.eval, hr, hj]
  have hb₂ := both_loadData lvalue lkey a₁ h₁
  have h₃ : a₂.addr rkey = some kj := by
    simp [a₂, Op.eval, h₁, h₂]
  have hb₃ := both_loadData rvalue rkey a₂ h₃
  have hf := ((localLoadRef_frame x right rkey (Or.inr rfl)).trans
    (localLoadData_frame a₁ lkey lvalue (Or.inl rfl))).trans
    (localLoadData_frame a₂ rkey rvalue (Or.inr rfl))
  have hy : y = { a₂ with scalars := Function.update a₂.scalars rvalue (a₂.values kj) } := by
    simp only [y, Op.eval, h₃, Option.elim_some]
  have ha₂ : a₂ = { a₁ with scalars := Function.update a₁.scalars lvalue (a₁.values ki) } := by
    simp only [a₂, Op.eval, h₁, Option.elim_some]
  have ha₁ : a₁.values = x.values := by
    simp only [a₁, Op.eval, hr, Option.elim_some]
  refine ⟨y, hb₁.seq (hb₂.seq hb₃), hf, hy ▸ ha₂ ▸ h₁, hy ▸ h₃, ?_, ?_⟩
  · rw [hy, ha₂, ha₁]
    simp [Function.update_of_ne (by decide : lvalue ≠ rvalue)]
  · rw [hy, ha₂, ha₁]
    simp

private theorem localEmitSide_both {keys : List ℕ} {base i : ℕ}
    {L R emitted : List ℕ} {x : MachineState (3 * keys.length)} (side : Bool)
    (h : LocalMergeContents keys base (if side then L else i :: L) (if side then i :: R else R)
      emitted x) {k : Fin (3 * keys.length)}
    (hk : x.addr (localSideItem side) = some k) (hi : k.val = i)
    (h1 : x.scalars one = 1) (h2 : x.scalars two = 2) :
    ∃ y, BothWithin keys.length
        (emit (localSideHead side) (localSideItem side) (localSideCount side)) x y 6 7 ∧
      LocalEmission x y side i ∧ LocalMergeContents keys base L R (emitted ++ [i]) y := by
  have hroom := h.output_room
  have hlen : (if side then L else i :: L).length + (if side then i :: R else R).length =
      L.length + R.length + 1 := by
    cases side <;> simp <;> omega
  have houtLt : localPos (x.addr out) < 3 * keys.length := by omega
  obtain ⟨a, ha, haval⟩ := localPos_some houtLt
  have haLo : keys.length ≤ a.val := by
    rw [haval, h.output_cursor]
    have hsep := h.keys_separate
    omega
  have ⟨p, hp, hpLo, hv, hc, hle⟩ : ∃ p, x.addr (localSideHead side) = some p ∧
      keys.length ≤ p.val ∧ x.values p = i ∧ 0 < (x.scalars (localSideCount side) : ℕ) ∧
      x.scalars (localSideCount side) ≤ 5 * keys.length + 2 := by
    cases side <;> simp only [localSideCount, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨p, _, hp, _, hv, _⟩ := h.left_entries.head
      have hcnt : x.scalars lcount = L.length + 1 := by
        simpa only [Bool.false_eq_true, ↓reduceIte, List.length_cons] using h.left_count
      exact ⟨p, hp, by simpa [hp, localPos] using h.left_lo, hv,
        hcnt ▸ Nat.succ_pos _, hcnt ▸ by omega⟩
    · obtain ⟨p, _, hp, _, hv, _⟩ := h.right_entries.head
      have hcnt : x.scalars rcount = R.length + 1 := by
        simpa only [↓reduceIte, List.length_cons] using h.right_count
      exact ⟨p, hp, by simpa [hp, localPos] using h.right_lo, hv,
        hcnt ▸ Nat.succ_pos _, hcnt ▸ by omega⟩
  obtain ⟨y, hy, he⟩ := localEmit_both side ha haLo hp hpLo hk (hv.trans hi.symm) h1 h2 hc hle
  rw [hi] at he
  have hL := he.left_cursor
  have hR := he.right_cursor
  cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at hL hR h
  · exact ⟨y, hy, he, h.emit he (hL.symm ▸ h.left_entries.tail) (hR.symm ▸ h.right_entries)
      (by
        rw [hL, List.length_cons]
        omega)
      (by rw [hR])⟩
  · exact ⟨y, hy, he, h.emit he (hL.symm ▸ h.left_entries) (hR.symm ▸ h.right_entries.tail)
      (by rw [hL])
      (by
        rw [hR, List.length_cons]
        omega)⟩

/-- Boolean comparator `keys[a] ≤ keys[b]` used by `List.merge` for stable merging. -/
abbrev localKeyLE (keys : List ℕ) (a b : ℕ) : Bool :=
  decide (keys.getD a 0 ≤ keys.getD b 0)

/-- Existential merge invariant tying the live buffer contents to the target merged list `goal`. -/
private structure LocalMergeModel (keys : List ℕ) (base : ℕ) (goal : List ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  /-- Witness runs `L`, `R`, and emitted prefix `emitted` whose stable merge yields `goal`. -/
  runs : ∃ L R emitted, LocalMergeContents keys base L R emitted x ∧
    emitted ++ List.merge L R (localKeyLE keys) = goal

/-- Execute one stable comparison-and-emit step `mergeStep` while the left run is nonempty. -/
private theorem localMergeStep_both {keys : List ℕ} {base : ℕ}
    {goal : List ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalMergeModel keys base goal x) (hindex : ∀ i ∈ goal, i < keys.length)
    (hz : x.scalars zero = 0) (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hp : 0 < x.scalars lcount) :
    ∃ y, BothWithin keys.length mergeStep x y 13 16 ∧ LocalMergeFrame x y ∧
      mergeSize y + 1 = mergeSize x ∧ LocalMergeModel keys base goal y := by
  -- Phase 1: unpack the non-empty left run and load its key reference into `lkey`.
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
    -- Phase 2: if the right run is empty, emit from the left; otherwise compare heads.
    cases R with
    | nil =>
      obtain ⟨y, hy, hyf, hout⟩ := localEmitSide_both false hca hai hki hao hat
      have hnt : ¬a.scalars zero < a.scalars rcount := by
        rw [haz, hca.right_count]
        simp
      refine ⟨y, (ha.seq (BothWithin.branch_neg hnt hy)).mono (by decide) (by decide),
        haf.frame.trans hyf.frame, hyf.decreases.trans haf.size,
        ⟨L, [], emitted ++ [i], hout, by simpa [List.append_assoc] using he⟩⟩
    | cons j R =>
      have hmem (u : ℕ) (hu : u ∈ (i :: L) ++ (j :: R)) : u < keys.length :=
        hindex u (he ▸ List.mem_append_right _ ((List.merge_perm_append _).symm.subset hu))
      have hi := hmem i (List.mem_append_left _ List.mem_cons_self)
      have hj := hmem j (List.mem_append_right _ List.mem_cons_self)
      have htest : a.scalars zero < a.scalars rcount := by
        rw [haz, hca.right_count]
        simp
      obtain ⟨q, kj, hqj, hkj, _, hrj⟩ := hca.right_entries.head
      have hqLo : keys.length ≤ q.val := by simpa [hqj, localPos] using hca.right_lo
      obtain ⟨b, hb, hcmpSpec⟩ := localCompare_both hai hqj hqLo hrj hao
      have hbf := hcmpSpec.read
      have hcb := hca.read hbf
      have hbo : b.scalars one = 1 := (hbf.scalar one (by decide) (by decide)).trans hao
      have hbt : b.scalars two = 2 := (hbf.scalar two (by decide) (by decide)).trans hat
      have hleft : b.scalars lvalue = keys.getD i 0 := by
        rw [hcmpSpec.lvalue_eq, hca.keys_mem.getD (hki.symm ▸ hi), hki]
      have hright : b.scalars rvalue = keys.getD j 0 := by
        rw [hcmpSpec.rvalue_eq, hca.keys_mem.getD (hkj.symm ▸ hj), hkj]
      -- Phase 3: break ties in favor of the left run to preserve stability.
      by_cases hcmp : keys.getD j 0 < keys.getD i 0
      · obtain ⟨y, hy, hyf, hout⟩ := localEmitSide_both true hcb hcmpSpec.rkey_eq hkj hbo hbt
        have hbtest : b.scalars rvalue < b.scalars lvalue := by rwa [hleft, hright]
        refine ⟨y, (ha.seq (BothWithin.branch_pos htest
          (hb.seq (BothWithin.branch_pos hbtest hy)))).mono (by decide) (by decide),
          (haf.trans hbf).frame.trans hyf.frame, hyf.decreases.trans (haf.trans hbf).size,
          ⟨i :: L, R, emitted ++ [j], hout, ?_⟩⟩
        rw [List.cons_merge_cons] at he
        simpa only [localKeyLE, decide_eq_false (Nat.not_le_of_gt hcmp), Bool.false_eq_true,
          ite_false, List.append_assoc, List.singleton_append] using he
      · obtain ⟨y, hy, hyf, hout⟩ := localEmitSide_both false hcb hcmpSpec.lkey_eq hki hbo hbt
        have hbtest : ¬b.scalars rvalue < b.scalars lvalue := by rwa [hleft, hright]
        refine ⟨y, ha.seq (BothWithin.branch_pos htest
          (hb.seq (BothWithin.branch_neg hbtest hy))),
          (haf.trans hbf).frame.trans hyf.frame, hyf.decreases.trans (haf.trans hbf).size,
          ⟨L, j :: R, emitted ++ [i], hout, ?_⟩⟩
        rw [List.cons_merge_cons] at he
        simpa only [localKeyLE, decide_eq_true (Nat.le_of_not_gt hcmp), ite_true,
          List.append_assoc, List.singleton_append] using he

/-- Execute one right-run drain step `drainRight` after the left run is exhausted. -/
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
    obtain ⟨y, hy, hyf, hout⟩ := localEmitSide_both true hca hai hki hao hat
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
    · have hlt : x.scalars counter < x.scalars one := by
        rw [hy, h1]
        decide
      exact ⟨x, 1, 1, BothWithin.loopUntil_exit hlt,
        LocalMergeFrame.refl x, hy, by omega, by omega, hx⟩
    · have hpos := Nat.pos_of_ne_zero hy
      have ht : ¬x.scalars counter < x.scalars one := by
        rw [h1]
        exact Nat.not_lt_of_ge hpos
      obtain ⟨y, hy, hxy, hdecr, hyp⟩ := step x hx h1 h2 hpos
      have ho := (hxy.scalars one (by decide) (by decide) (by decide) (by decide)).trans h1
      have ht2 := (hxy.scalars two (by decide) (by decide) (by decide) (by decide)).trans h2
      obtain ⟨z, tL, tW, hz, hyz, hstop, htL, htW, hzp⟩ :=
        ih (mergeSize y) (by omega) y ho ht2 hyp rfl
      exact ⟨z, 13 + tL + 2, 16 + tW + 2, BothWithin.loopUntil_iter ht hy hz, hxy.trans hyz,
        hstop, by omega, by omega, hzp⟩

/-- Postcondition after merging runs `L` and `R` into `base` and advancing `left` to the end of
`R`. -/
structure LocalMergeSuffixSpec (keys : List ℕ) (base : ℕ) (L R emitted : List ℕ)
    (x y : MachineState (3 * keys.length)) : Prop where
  /-- Input keys remain intact. -/
  keys_mem : LocalKeyMem keys y
  /-- Output slice now holds `emitted ++ List.merge L R (localKeyLE keys)`. -/
  output : LocalEntries y base (emitted ++ List.merge L R (localKeyLE keys))
  /-- `left` advances to the end of `R`. -/
  left_cursor : localPos (y.addr left) = localPos (x.addr right) + R.length
  /-- `out` advances by `L.length + R.length`. -/
  out_cursor : localPos (y.addr out) = localPos (x.addr out) + (L.length + R.length)
  /-- Only cells in `[out_x, out_y)` were written. -/
  memory : LocalMemoryFrame x y (localPos (x.addr out)) (localPos (y.addr out))
  /-- Outer scalar registers are preserved. -/
  scalars : MergeFrame x y
  /-- `src` buffer register is unchanged. -/
  src : y.addr LocalRef.Internal.src = x.addr LocalRef.Internal.src
  /-- `dst` buffer register is unchanged. -/
  dst : y.addr LocalRef.Internal.dst = x.addr LocalRef.Internal.dst

theorem localMergeSuffix_both {keys : List ℕ} {base : ℕ}
    {L R emitted : List ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalMergeContents keys base L R emitted x)
    (hindex : ∀ i ∈ emitted ++ (L ++ R), i < keys.length)
    (hz : x.scalars zero = 0) (ho : x.scalars one = 1) (ht : x.scalars two = 2) :
    ∃ y, BothWithin keys.length ((.loopUntil (less lcount one) mergeStep ▷
        .loopUntil (less rcount one) drainRight) ▷ copyRef left right)
        x y (15 * (L.length + R.length) + 3) (18 * (L.length + R.length) + 3) ∧
      LocalMergeSuffixSpec keys base L R emitted x y := by
  let goal := emitted ++ List.merge L R (localKeyLE keys)
  have hgoal : ∀ i ∈ goal, i < keys.length := fun i hi =>
    hindex i ((List.Perm.append_left emitted (List.merge_perm_append _)).subset hi)
  -- Phase 1: run `mergeStep` until the left run is exhausted.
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
  -- Phase 2: drain any remaining entries from the right run.
  obtain ⟨b, tL₂, tW₂, hb, hab, hrb, htL₂, htW₂, hpb⟩ :=
    localMergeLoop_both rcount drainRight
      (fun z => z.scalars lcount = 0 ∧ LocalMergeModel keys base goal z)
      (fun _ hy hone htwo hp => by
        obtain ⟨z, hz', hf, hd, hl, hm⟩ := localDrainStep_both hy.2 hone htwo hy.1 hp
        exact ⟨z, hz'.mono (by decide) (by decide), hf, hd, hl, hm⟩)
      a hao hat ⟨hla, hpa.2⟩
  -- Phase 3: copy `right` to `left` and assemble the combined frame.
  obtain ⟨L', R', emitted', hc, he⟩ := hpb.2.runs
  obtain rfl : L' = [] := List.length_eq_zero_iff.mp (hc.left_count.symm.trans hpb.1)
  obtain rfl : R' = [] := List.length_eq_zero_iff.mp (hc.right_count.symm.trans hrb)
  have hout : emitted' = emitted ++ List.merge L R (localKeyLE keys) := by simpa [goal] using he
  have hin : mergeSize x = L.length + R.length := by
    rw [mergeSize, h.left_count, h.right_count]
  have hfin : mergeSize b = 0 := by
    simp [mergeSize, hpb.1, hrb]
  let y := (Op.copyAddr left right).eval b
  have hbframe := hxa.trans hab
  have hyl : y.addr left = b.addr right := by update_simp [y, Op.eval]
  have hyo : y.addr out = b.addr out := by update_simp [y, Op.eval]
  have hys : y.addr src = b.addr src := by update_simp [y, Op.eval]
  have hyd : y.addr dst = b.addr dst := by update_simp [y, Op.eval]
  refine ⟨y, ((ha.seq hb).seq (both_copyAddr left right b)).mono (by omega) (by omega),
    hc.keys_mem, ?_, ?_, ?_, hyo.symm ▸ hbframe.mem,
    hbframe.scalars, hys.trans hbframe.src, hyd.trans hbframe.dst⟩
  · rw [← hout]
    exact hc.output_entries
  · rw [hyl]
    simpa only [hrb, h.right_count, Nat.add_zero] using hbframe.right_end
  · rw [hyo]
    simpa only [hfin, hin, Nat.add_zero] using hbframe.out_end

end Cslib.Algorithms.WordRAM.MergeSort.LocalRef.Internal
