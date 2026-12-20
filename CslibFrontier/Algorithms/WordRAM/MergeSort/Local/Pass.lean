/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MergeSort.Local.Merge
public import CslibFrontier.Algorithms.WordRAM.MergeSort
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.UpdateSimp

/-!
# Merge passes, buffer initialization, and outer doubling loop

Internal implementation module for `CslibFrontier.Algorithms.WordRAM.MergeSort.Local`. Proves
lockstep execution, stability invariants, and exact instruction bounds for pair preparation
(`preparePair`), single-pair merging (`mergePair`), full bottom-up passes (`mergePass`), initial
buffer population (`initEntries`), the outer run-doubling loop (`outer_both`), and local permutation
readback (`localEntries_permutation`).

## Implementation notes

`PassFrame` and `LocalPassProgress` replace nested conjunctions with named-field `Prop` structures
so pass-invariant preservation stays free of positional projection chains. `outerBudget p n k`
bounds the remaining geometric sum of pair counts from width `2 ^ k` onward, yielding the unified
`19 n ⌈log₂ n⌉ + ...` (local/pointer) and `22 n ⌈log₂ n⌉ + ...` (interleaved Word-RAM) bounds.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MergeSort.LocalRef.Internal

open Cslib.WordRAM.Local

/-! ### Pair preparation and pass frame -/

/-- Postcondition of `preparePair`: `lcount`, `rcount`, and `remain` are updated and `right` is
advanced `lcount` cells past `left`. -/
private structure LocalPairSetup {cells : ℕ} (x e : MachineState cells) : Prop where
  /-- Left run length equals `min remain width`. -/
  lcount_eq : e.scalars lcount = min (x.scalars remain : ℕ) (x.scalars width)
  /-- Right run length equals `min (remain - lcount) width`. -/
  rcount_eq : e.scalars rcount = min ((x.scalars remain : ℕ) - e.scalars lcount) (x.scalars width)
  /-- Remaining count drops by `2 * width`. -/
  remain_eq : e.scalars remain = (x.scalars remain : ℕ) - 2 * x.scalars width
  /-- Scalars outside `{lcount, rcount, remain, walk}` are preserved. -/
  scalars : ∀ i, i ≠ lcount → i ≠ rcount → i ≠ remain → i ≠ walk → e.scalars i = x.scalars i
  /-- Pointers other than `right` are preserved. -/
  addr : ∀ i, i ≠ right → e.addr i = x.addr i
  /-- `right` sits `lcount` cells past `left`. -/
  right_addr : localPos (e.addr right) = localPos (x.addr left) + e.scalars lcount
  /-- Cell values are unchanged. -/
  values : e.values = x.values
  /-- Cell references are unchanged. -/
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
  -- Phase 1: claim the left and right run counts from `remain`.
  obtain ⟨a, ha, hta⟩ := takeRun_both (count := lcount) x (by decide) hrem
  obtain ⟨b, hb, htb⟩ := takeRun_both (count := rcount) a (by decide) (by
    rw [hta.remain_eq]
    exact (Nat.sub_le _ _).trans hrem)
  have hab (i : Fin 11) (hl : i ≠ lcount) (hr : i ≠ rcount) (hm : i ≠ remain) :
      b.scalars i = x.scalars i :=
    (htb.scalars i hr hm).trans (hta.scalars i hl hm)
  -- Phase 2: copy `left` to `right`, set `walk := lcount`, and walk `right` forward.
  let c := (Op.copyAddr right left).eval b
  let d := (Op.copyData walk lcount).eval c
  have hdc (i : Fin 11) (hi : i ≠ walk) : d.scalars i = b.scalars i := by
    simp [d, c, Op.eval, hi]
  have hdwalk : d.scalars walk = b.scalars lcount := by
    simp [d, c, Op.eval]
  have hbl := (htb.scalars lcount (by decide) (by decide)).trans hta.count_eq
  have hdAddr : d.addr right = x.addr left := by
    simp [d, c, Op.eval, htb.addr, hta.addr]
  obtain ⟨e, he, hwe⟩ := walk_both d
    ((hdc one (by decide)).trans ((hab one (by decide) (by decide) (by decide)).trans ho))
    ((hdc two (by decide)).trans ((hab two (by decide) (by decide) (by decide)).trans ht))
    (by
      rw [hdAddr]
      exact hlo)
    (by
      rw [hdAddr, hdwalk, hbl]
      exact hhi)
  -- Phase 3: assemble the combined scalar, cursor, and memory frame.
  have heq (i : Fin 11) (hi : i ≠ walk) : e.scalars i = b.scalars i :=
    (hwe.scalars i hi).trans (hdc i hi)
  have heL := (heq lcount (by decide)).trans hbl
  refine ⟨e,
    (ha.seq (hb.seq ((both_copyAddr right left b).seq ((both_copyData walk lcount c).seq he)))).mono
      (by
        rw [hdwalk, hbl]
        omega)
      (by
        rw [hdwalk, hbl]
        omega),
    ⟨heL, ?_, ?_, fun i hl hr hm hw => (heq i hw).trans (hab i hl hr hm), ?_,
      by rw [hwe.right_pos, hdAddr, hdwalk, hbl, heL],
      hwe.values.trans (htb.values.trans hta.values),
      hwe.refs.trans (htb.refs.trans hta.refs)⟩⟩
  · rw [heq rcount (by decide), htb.count_eq, hta.scalars width (by decide) (by decide),
      heL, hta.remain_eq]
    let r : ℕ := x.scalars remain
    let w : ℕ := x.scalars width
    change min (r - w) w = min (r - min r w) w
    omega
  · rw [heq remain (by decide), htb.remain_eq, hta.remain_eq,
      hta.scalars width (by decide) (by decide), Nat.sub_sub, two_mul]
  · intro i hi
    have h : d.addr i = b.addr i := by
      simp [d, c, Op.eval, Function.update_of_ne hi]
    exact (hwe.addr i hi).trans (h.trans (congrFun (htb.addr.trans hta.addr) i))

/-- Scalar constants and pass parameters (`zero`, `one`, `two`, `len`, `width`) preserved across
every pair merge inside a merge pass. -/
private structure PassFrame {cells : ℕ} (x y : MachineState cells) : Prop where
  /-- Constant `zero` register is preserved. -/
  zero_eq : y.scalars zero = x.scalars zero
  /-- Constant `one` register is preserved. -/
  one_eq : y.scalars one = x.scalars one
  /-- Constant `two` register is preserved. -/
  two_eq : y.scalars two = x.scalars two
  /-- Array length `len` register is preserved. -/
  len_eq : y.scalars len = x.scalars len
  /-- Current run width `width` register is preserved. -/
  width_eq : y.scalars width = x.scalars width

private theorem PassFrame.refl {cells : ℕ} (x : MachineState cells) : PassFrame x x :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem PassFrame.trans {cells : ℕ} {x y z : MachineState cells}
    (hxy : PassFrame x y) (hyz : PassFrame y z) : PassFrame x z :=
  ⟨hyz.zero_eq.trans hxy.zero_eq, hyz.one_eq.trans hxy.one_eq, hyz.two_eq.trans hxy.two_eq,
    hyz.len_eq.trans hxy.len_eq, hyz.width_eq.trans hxy.width_eq⟩

/-! ### Single pair merge -/

/-- Precondition for merging the next adjacent pair `(L, R)` into `base` after `emitted`. -/
private structure LocalPairContents (keys : List ℕ) (base : ℕ) (L R emitted : List ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  /-- Input keys remain intact in `[0, n)`. -/
  keys_mem : LocalKeyMem keys x
  /-- Output buffer lies above the key slice. -/
  keys_separate : keys.length ≤ base
  /-- Left run `L` begins at cursor `left`. -/
  left_entries : LocalEntries x (localPos (x.addr left)) L
  /-- Right run `R` immediately follows `L`. -/
  right_entries : LocalEntries x (localPos (x.addr left) + L.length) R
  /-- Previously emitted prefix sits at `base`. -/
  output_entries : LocalEntries x base emitted
  /-- Output cursor sits past `emitted`. -/
  output_cursor : localPos (x.addr out) = base + emitted.length
  /-- Left cursor lies in the buffer region `[n, 3 * n]`. -/
  left_lo : keys.length ≤ localPos (x.addr left)
  /-- Left run length equals `min remain width`. -/
  left_length : L.length = min (x.scalars remain : ℕ) (x.scalars width)
  /-- Right run length equals `min (remain - L.length) width`. -/
  right_length : R.length = min ((x.scalars remain : ℕ) - L.length) (x.scalars width)
  /-- Source pair fits inside `[0, 3 * n)`. -/
  source_room : localPos (x.addr left) + (L.length + R.length) ≤ 3 * keys.length
  /-- Output slice for this pair fits inside `[0, 3 * n)`. -/
  output_room : localPos (x.addr out) + (L.length + R.length) ≤ 3 * keys.length
  /-- Source pair is disjoint from the output slice. -/
  separate : localPos (x.addr left) + (L.length + R.length) ≤ base ∨
    localPos (x.addr out) + (L.length + R.length) ≤ localPos (x.addr left)
  /-- Every index in `emitted`, `L`, and `R` is a valid key index. -/
  indices : ∀ i ∈ emitted ++ (L ++ R), i < keys.length

/-- Postcondition after merging a single pair `(L, R)`. -/
private structure LocalPairOutput (keys : List ℕ) (base : ℕ) (L R emitted : List ℕ)
    (x y : MachineState (3 * keys.length)) : Prop where
  /-- Input keys remain intact. -/
  keys_mem : LocalKeyMem keys y
  /-- Output slice holds `emitted ++ List.merge L R (localKeyLE keys)`. -/
  output : LocalEntries y base (emitted ++ List.merge L R (localKeyLE keys))
  /-- `left` advances past both runs. -/
  left_cursor : localPos (y.addr left) = localPos (x.addr left) + (L.length + R.length)
  /-- `out` advances by `L.length + R.length`. -/
  out_cursor : localPos (y.addr out) = localPos (x.addr out) + (L.length + R.length)
  /-- `src` buffer register is unchanged. -/
  source : y.addr src = x.addr src
  /-- `dst` buffer register is unchanged. -/
  destination : y.addr dst = x.addr dst
  /-- Only cells in `[out_x, out_y)` were written. -/
  memory : LocalMemoryFrame x y (localPos (x.addr out)) (localPos (y.addr out))
  /-- Pass-level scalar registers are preserved. -/
  frame : PassFrame x y
  /-- `remain` drops by `2 * width`. -/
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
  -- Phase 1: prepare `(lcount, rcount, right)` for the pair.
  obtain ⟨e, he, hs⟩ := preparePair_both x hone htwo hrem hx.left_lo (by
    rw [← hx.left_length]
    have hroom := hx.source_room
    omega)
  have hleft : localPos (e.addr left) = localPos (x.addr left) := by
    rw [hs.addr left (by decide)]
  have hout : localPos (e.addr out) = localPos (x.addr out) := by
    rw [hs.addr out (by decide)]
  have hcntL := hs.lcount_eq.trans hx.left_length.symm
  have hcntR : e.scalars rcount = R.length := by
    rw [hs.rcount_eq, hcntL, ← hx.right_length]
  have hright : localPos (e.addr right) = localPos (x.addr left) + L.length := by
    rw [hs.right_addr, hcntL]
  have frame (i : Fin (3 * keys.length)) : e.values i = x.values i ∧ e.refs i = x.refs i :=
    ⟨congrFun hs.values i, congrFun hs.refs i⟩
  have hm : LocalMergeContents keys base L R emitted e :=
    ⟨fun i => (frame _).1.trans (hx.keys_mem i), hx.keys_separate,
      hleft.symm ▸ hx.left_entries.frame (fun a _ _ => frame a),
      hright.symm ▸ hx.right_entries.frame (fun a _ _ => frame a),
      hx.output_entries.frame (fun a _ _ => frame a), hout.trans hx.output_cursor,
      hcntL, hcntR, hleft.symm ▸ hx.left_lo,
      by
        rw [hright]
        have hlo := hx.left_lo
        omega,
      by
        rw [hleft, hout]
        have hsep := hx.separate
        omega,
      by
        rw [hright, hout]
        have hsep := hx.separate
        omega,
      hout.symm ▸ hx.output_room⟩
  -- Phase 2: execute the merge-and-drain suffix and combine frames.
  have hsc (r : Fin 11) (h1 : r ≠ lcount) (h2 : r ≠ rcount) (h3 : r ≠ remain) (h4 : r ≠ walk) :
      e.scalars r = x.scalars r := hs.scalars r h1 h2 h3 h4
  obtain ⟨y, hy, hms⟩ := localMergeSuffix_both hm hx.indices
    ((hsc zero (by decide) (by decide) (by decide) (by decide)).trans hzero)
    ((hsc one (by decide) (by decide) (by decide) (by decide)).trans hone)
    ((hsc two (by decide) (by decide) (by decide) (by decide)).trans htwo)
  have hsum : L.length + R.length = min (x.scalars remain : ℕ) (2 * x.scalars width) := by
    rw [hx.left_length, hx.right_length, hx.left_length]
    let r : ℕ := x.scalars remain
    let w : ℕ := x.scalars width
    change min r w + min (r - min r w) w = min r (2 * w)
    omega
  have hpf (r : Fin 11) (h1 : r ≠ lcount) (h2 : r ≠ rcount) (h3 : r ≠ lvalue) (h4 : r ≠ rvalue)
      (h5 : r ≠ remain) (h6 : r ≠ walk) : y.scalars r = x.scalars r :=
    (hms.scalars r h1 h2 h3 h4).trans (hsc r h1 h2 h5 h6)
  refine ⟨y,
    (he.seq hy).mono
      (by
        rw [hsum]
        omega)
      (by
        rw [hsum]
        omega),
    ⟨hms.keys_mem, hms.output,
      by
        rw [hms.left_cursor, hright]
        omega,
      hms.out_cursor.trans (by rw [hout]),
      hms.src.trans (hs.addr src (by decide)), hms.dst.trans (hs.addr dst (by decide)),
      fun i hi =>
        let hh := hms.memory i (by
          rw [hout]
          exact hi)
        ⟨hh.1.trans (frame i).1, hh.2.trans (frame i).2⟩,
      ⟨hpf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hpf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hpf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hpf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hpf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      (hms.scalars remain (by decide) (by decide) (by decide) (by decide)).trans hs.remain_eq⟩⟩

/-! ### Full merge pass -/

/-- Number of pairs of width `w` needed to cover `r` remaining elements, including a possibly
partial last pair. -/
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

/-- The `src` and `dst` buffer registers occupy the two disjoint slices `[n, 2 * n)` and
`[2 * n, 3 * n)` in either orientation. -/
def LocalBuffers (n : ℕ) (x : MachineState (3 * n)) : Prop :=
  (localPos (x.addr src) = n ∧ localPos (x.addr dst) = 2 * n) ∨
    (localPos (x.addr src) = 2 * n ∧ localPos (x.addr dst) = n)

/-- Progress invariant after merging `q` adjacent pairs (yielding prefix `emitted`) within a pass
of run width `W`. -/
private structure LocalPassProgress (keys source : List ℕ) (W : ℕ) (emitted : List ℕ) (q : ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  /-- Emitted prefix occupies the beginning of `dst`. -/
  output : LocalEntries x (localPos (x.addr dst)) emitted
  /-- Emitted length plus `remain` equals `keys.length`. -/
  remain_add : emitted.length + x.scalars remain = keys.length
  /-- Emitted length equals `min keys.length (q * (2 * W))`. -/
  emitted_len : emitted.length = min keys.length (q * (2 * W))
  /-- `left` cursor sits `emitted.length` cells into `src`. -/
  left_cursor : localPos (x.addr left) = localPos (x.addr src) + emitted.length
  /-- `out` cursor sits `emitted.length` cells into `dst`. -/
  out_cursor : localPos (x.addr out) = localPos (x.addr dst) + emitted.length
  /-- `emitted` is a valid stable merge prefix of `source` at width `2 * W`. -/
  prefix_stable : StableMergePrefix keys source (2 * W) emitted.length emitted

/-- Full loop invariant for one bottom-up merge pass of run width `W`. -/
private structure LocalPassModel (keys source : List ℕ) (W : ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  /-- Input keys remain intact in `[0, n)`. -/
  keys_mem : LocalKeyMem keys x
  /-- `src` and `dst` occupy the two disjoint merge buffers. -/
  buffers : LocalBuffers keys.length x
  /-- Source buffer holds `source`. -/
  input : LocalEntries x (localPos (x.addr src)) source
  /-- `source` has length `keys.length`. -/
  source_length : source.length = keys.length
  /-- Every index in `source` is a valid key index. -/
  source_indices : ∀ i ∈ source, i < keys.length
  /-- Register `width` equals `W`. -/
  width_eq : x.scalars width = W
  /-- There exists an emitted prefix from `q` merged pairs satisfying `LocalPassProgress`. -/
  progress : ∃ emitted q, LocalPassProgress keys source W emitted q x

private theorem passPair_indices {keys source emitted : List ℕ} {m l r width : ℕ}
    (h : StableMergePrefix keys source width m emitted) :
    (emitted ++ (source.drop m).take l ++ (source.drop (m + l)).take r).Subset source := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_of_mem_take (h.perm.subset hi)
    · exact List.mem_of_mem_drop (List.mem_of_mem_take hi)
  · exact List.mem_of_mem_drop (List.mem_of_mem_take hi)

/-- Execute one pair-merge step inside a bottom-up pass of width `W`. -/
private theorem localPassModel_step
    {keys source : List ℕ} {W : ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalPassModel keys source W x)
    (hz : x.scalars zero = 0) (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hr : 0 < x.scalars remain) (hstable : StableRuns keys W source) :
    ∃ y, BothWithin keys.length mergePair x y
        (19 * min (x.scalars remain : ℕ) (2 * W) + 14)
        (22 * min (x.scalars remain : ℕ) (2 * W) + 14) ∧
      LocalPassModel keys source W y ∧ PassFrame x y ∧
      y.scalars remain = (x.scalars remain : ℕ) - 2 * W := by
  -- Phase 1: slice out the next pair `(L, R)` of runs from `source` and verify buffer separation.
  obtain ⟨emitted, q, hprog⟩ := h.progress
  let n := keys.length
  let m := emitted.length
  let r : ℕ := x.scalars remain
  let l := min r W
  let b := min (r - l) W
  let L := (source.drop m).take l
  let R := (source.drop (m + l)).take b
  let tail := List.merge L R (localKeyLE keys)
  have hlen : m + r = n := hprog.remain_add
  have hcl : L.length = l := by
    simp [L, List.length_take, List.length_drop, h.source_length]
    omega
  have hcr : R.length = b := by
    simp [R, List.length_take, List.length_drop, h.source_length]
    omega
  have hpair : l + b = min r (2 * W) := by
    dsimp only [l, b]
    clear h hprog hlen hcl hcr
    omega
  have hb := h.buffers
  have ⟨hdst_lo, hsrc_lo, hbuf_sep, hsrc_hi, hdst_hi⟩ :
      n ≤ localPos (x.addr dst) ∧ n ≤ localPos (x.addr src) ∧
      (localPos (x.addr src) + n ≤ localPos (x.addr dst) ∨
        localPos (x.addr dst) + n ≤ localPos (x.addr src)) ∧
      localPos (x.addr src) + n ≤ 3 * n ∧ localPos (x.addr dst) + n ≤ 3 * n := by
    rcases hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only [h₁, h₂] <;> omega
  have hpairContents : LocalPairContents keys (localPos (x.addr dst)) L R emitted x :=
    ⟨h.keys_mem, hdst_lo,
      hprog.left_cursor.symm ▸ localEntries_slice h.input m l,
      by
        rw [hprog.left_cursor, hcl, Nat.add_assoc]
        exact localEntries_slice h.input (m + l) b,
      hprog.output, hprog.out_cursor,
      by
        rw [hprog.left_cursor]
        omega,
      by rw [hcl, h.width_eq], by rw [hcr, hcl, h.width_eq],
      by
        rw [hcl, hcr, hprog.left_cursor]
        omega,
      by
        rw [hcl, hcr, hprog.out_cursor]
        omega,
      by
        rw [hcl, hcr, hprog.left_cursor, hprog.out_cursor]
        rcases hbuf_sep with h₁ | h₂ <;> omega,
      fun i hi => h.source_indices i (passPair_indices (l := l) (r := b) hprog.prefix_stable
        (by simpa only [List.append_assoc] using hi))⟩
  -- Phase 2: execute `mergePair` and advance the `StableMergePrefix` invariant by one pair.
  have hremLe : x.scalars remain ≤ 5 * keys.length + 2 := by
    change r ≤ _
    omega
  obtain ⟨y, hy, hp⟩ := mergePair_both hpairContents hz ho ht hremLe
  have hslen : tail.length = l + b := by
    have hpermLen : tail.length = (L ++ R).length := (List.merge_perm_append _).length_eq
    rw [hpermLen, List.length_append, hcl, hcr]
  have hm : m = q * (2 * W) :=
    hprog.emitted_len.trans (Nat.min_eq_right (le_of_not_gt fun hlt =>
      absurd (hprog.emitted_len.trans (Nat.min_eq_left hlt.le))
        (hlen ▸ Nat.lt_add_of_pos_right hr).ne))
  have hnewlen : (emitted ++ tail).length = m + l + b := by
    rw [List.length_append, hslen]
    omega
  have hnewq : (emitted ++ tail).length = min n ((q + 1) * (2 * W)) := by
    rw [hnewlen, Nat.add_assoc m l b, hpair, Nat.add_mul, ← hm, Nat.one_mul,
      ← Nat.add_min_add_left, hlen]
  have hpre : StableMergePrefix keys source (2 * W) (m + l + b) (emitted ++ tail) :=
    stableMergePrefix_step h.source_length hstable hprog.prefix_stable hm (mid := m + l)
      (by rw [← Nat.add_min_add_left, hlen])
      (by
        rw [Nat.add_assoc, hpair, ← Nat.add_min_add_left, hlen]
        clear h hprog hcl hcr hb hpairContents hy hp hslen hm hnewlen hnewq
        dsimp only [l]
        omega)
      (by simp only [tail, L, R, m, Nat.add_sub_cancel_left])
  -- Phase 3: preserve source entries outside the written slice and re-pack `LocalPassModel`.
  have hlOut := hp.out_cursor
  rw [hcl, hcr, hprog.out_cursor] at hlOut
  have hlLeft := hp.left_cursor
  rw [hcl, hcr, hprog.left_cursor] at hlLeft
  refine ⟨y, h.width_eq ▸ hy,
    ⟨hp.keys_mem, by simpa only [LocalBuffers, hp.source, hp.destination] using hb,
      ?_, h.source_length, h.source_indices, hp.frame.width_eq.trans h.width_eq,
      ⟨emitted ++ tail, q + 1, hp.destination.symm ▸ hp.output, ?_, hnewq,
        by
          rw [hp.source, hnewlen, hlLeft]
          omega,
        by
          rw [hp.destination, hnewlen, hlOut]
          omega,
        hnewlen.symm ▸ hpre⟩⟩,
    hp.frame, h.width_eq ▸ hp.remain_eq⟩
  · rw [hp.source]
    intro j hj
    obtain ⟨a, k, ha, hk, hv, href⟩ := h.input j hj
    have hjn : j < keys.length := hj.trans_le h.source_length.le
    have hmem := hp.memory a (hbuf_sep.elim
      (fun h1 => .inl (by linarith [ha, hjn, hprog.out_cursor]))
      (fun h2 => .inr (by linarith [ha, hlOut, hlen, hpair, Nat.min_le_left r (2 * W)])))
    exact ⟨a, k, ha, hk, hmem.1.trans hv, hmem.2.trans href⟩
  · rw [hp.remain_eq, h.width_eq, hnewlen, Nat.add_assoc m l b, hpair, Nat.add_assoc]
    clear h hprog hcl hcr hb hpairContents hy hp hslen hm hnewlen hnewq hpre hlOut hlLeft
    omega

/-- Invariant held between bottom-up merge passes: the active source buffer stores a permutation
of `List.range keys.length` partitioned into stable sorted runs of length `width`. -/
structure LocalSortContents (keys : List ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  /-- Input keys remain intact in `[0, n)`. -/
  keys_mem : LocalKeyMem keys x
  /-- `src` and `dst` occupy the two disjoint merge buffers. -/
  buffers : LocalBuffers keys.length x
  /-- Active `src` buffer holds a stable-run permutation of `List.range keys.length`. -/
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
  -- Phase 1: initialize pass cursors (`remain := len`, `left := src`, `out := dst`).
  obtain ⟨source, hse, hperm, hstable⟩ := hi.entries
  let W : ℕ := x.scalars width
  let a := (Op.copyData remain len).eval x
  let b := (Op.copyAddr left src).eval a
  let c := (Op.copyAddr out dst).eval b
  have hc (r : Fin 11) (hr : r ≠ remain) : c.scalars r = x.scalars r :=
    Function.update_of_ne hr _ _
  have hcr : c.scalars remain = keys.length := by
    simp [c, b, a, Op.eval, hl]
  have hs : c.addr src = x.addr src := by update_simp [c, b, a, Op.eval]
  have hd' : c.addr dst = x.addr dst := by update_simp [c, b, a, Op.eval]
  have hcl : c.addr left = x.addr src := by update_simp [c, b, a, Op.eval]
  have hco : c.addr out = x.addr dst := rfl
  have hmodel : LocalPassModel keys source W c :=
    ⟨hi.keys_mem, by simpa only [LocalBuffers, hs, hd'] using hi.buffers, hs.symm ▸ hse,
      by simpa using hperm.length_eq, fun i hi => List.mem_range.mp (hperm.subset hi),
      hc width (by decide), ⟨[], 0, fun _ hj => by simp at hj, by simp [hcr], by simp,
        by simp [hcl, hs], by simp [hco, hd'], stableMergePrefix_empty keys source _⟩⟩
  -- Phase 2: iterate `mergePair` via potential function until `remain = 0`.
  let Inv (z : MachineState (3 * keys.length)) :=
    LocalPassModel keys source W z ∧ PassFrame c z
  have hcz : c.scalars zero = 0 := (hc zero (by decide)).trans hz
  have hco1 : c.scalars one = 1 := (hc one (by decide)).trans ho
  have hct2 : c.scalars two = 2 := (hc two (by decide)).trans ht
  obtain ⟨d, hd, ⟨hoModel, hcf⟩, hstop⟩ := BothWithin.loopUntil_potential remain one mergePair Inv
    (fun z => 19 * z.scalars remain + 16 * pairs (z.scalars remain) W)
    (fun z => 22 * z.scalars remain + 16 * pairs (z.scalars remain) W)
    (fun z ⟨hm, hpf⟩ hnt => by
      have hpos : 0 < (z.scalars remain : ℕ) := by
        rw [hpf.one_eq, hco1] at hnt
        exact Nat.le_of_not_gt hnt
      obtain ⟨u, hu, hmu, hfu, hrem⟩ := localPassModel_step hm
        (hpf.zero_eq.trans hcz) (hpf.one_eq.trans hco1) (hpf.two_eq.trans hct2) hpos hstable
      have hpa := pairs_step hpos hw
      let r : ℕ := z.scalars remain
      refine ⟨u, _, _, hu, ⟨hmu, hpf.trans hfu⟩, ?_, ?_⟩
      · rw [hrem, hpa]
        change 19 * min r (2 * W) + 14 + 2 + (19 * (r - 2 * W) + 16 * pairs (r - 2 * W) W) ≤
          19 * r + 16 * (pairs (r - 2 * W) W + 1)
        omega
      · rw [hrem, hpa]
        change 22 * min r (2 * W) + 14 + 2 + (22 * (r - 2 * W) + 16 * pairs (r - 2 * W) W) ≤
          22 * r + 16 * (pairs (r - 2 * W) W + 1)
        omega)
    ⟨hmodel, PassFrame.refl c⟩
  -- Phase 3: swap `src` and `dst`, double `width`, and close the pass invariant.
  have hrem0 : d.scalars remain = 0 := Nat.lt_one_iff.mp ((hcf.one_eq.trans hco1) ▸ hstop)
  obtain ⟨output, _, hprog⟩ := hoModel.progress
  have hLen : output.length = keys.length := by
    have houtLen := hprog.remain_add
    rw [hrem0, Nat.add_zero] at houtLen
    exact houtLen
  have hper : output.Perm source := by
    have h := hprog.prefix_stable.perm
    rw [hLen, ← hoModel.source_length, List.take_length] at h
    exact h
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
  have hsrc : y.addr src = d.addr dst := by update_simp [y, d₃, d₂, d₁, Op.eval]
  have hdst : y.addr dst = d.addr src := by update_simp [y, d₃, d₂, d₁, Op.eval]
  have hyw : y.scalars width = 2 * W := by
    change (d.scalars width : ℕ) + (d.scalars width : ℕ) = 2 * W
    rw [hdw, two_mul]
  have hysc (r : Fin 11) (hr : r ≠ width) : y.scalars r = d.scalars r :=
    Function.update_of_ne hr _ _
  have hrun := (both_copyData remain len x).seq
    ((both_copyAddr left src a).seq ((both_copyAddr out dst b).seq (hd.seq hfin)))
  refine ⟨y,
    hrun.mono
      (by
        rw [hcr]
        dsimp only [W]
        omega)
      (by
        rw [hcr]
        dsimp only [W]
        omega),
    ⟨hoModel.keys_mem, ?_,
      ⟨output, hsrc.symm ▸ hprog.output, hper.trans hperm, hyw.symm ▸ hprog.prefix_stable.runs⟩⟩,
    (hysc zero (by decide)).trans (hcf.zero_eq.trans hcz),
    (hysc one (by decide)).trans (hcf.one_eq.trans hco1),
    (hysc two (by decide)).trans (hcf.two_eq.trans hct2),
    (hysc len (by decide)).trans (hcf.len_eq.trans ((hc len (by decide)).trans hl)), hyw⟩
  unfold LocalBuffers
  rw [hsrc, hdst]
  rcases hoModel.buffers with h | h
  · exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inl ⟨h.2, h.1⟩

/-! ### Initial buffer population -/

/-- Loop invariant for `initEntries`: the initialized prefix `[0, n - remain)` occupies the
beginning of the primary buffer `[n, 2 * n)`. -/
structure LocalInitInv (keys : List ℕ) (hn : 0 < keys.length)
    (x : MachineState (3 * keys.length)) : Prop where
  /-- `remain` never exceeds `keys.length`. -/
  remain_le : x.scalars remain ≤ keys.length
  /-- Scalars outside `{remain, lvalue}` match `inputState keys`. -/
  scalars : ∀ r, r ≠ remain → r ≠ lvalue → x.scalars r = (inputState keys).scalars r
  /-- `src` matches `inputState keys`. -/
  src : x.addr Internal.src = (inputState keys).addr Internal.src
  /-- `dst` matches `inputState keys`. -/
  dst : x.addr Internal.dst = (inputState keys).addr Internal.dst
  /-- `key` cursor sits at `keys.length - remain`. -/
  key : x.addr Internal.key = some ⟨keys.length - x.scalars remain, by omega⟩
  /-- `out` cursor sits at `keys.length + (keys.length - remain)`. -/
  out : x.addr Internal.out =
    some ⟨keys.length + (keys.length - x.scalars remain), by omega⟩
  /-- Input keys in `[0, n)` remain intact. -/
  keys_eq : ∀ i : Fin keys.length, x.values ⟨i.val, by omega⟩ = keys[i]
  /-- Initialized prefix entries hold their own index `i`. -/
  values : ∀ i : Fin keys.length, i.val < keys.length - x.scalars remain →
    x.values ⟨keys.length + i.val, by omega⟩ = i.val
  /-- Initialized prefix entries reference key cell `i`. -/
  refs : ∀ i : Fin keys.length, i.val < keys.length - x.scalars remain →
    x.refs ⟨keys.length + i.val, by omega⟩ = some ⟨i.val, by omega⟩

theorem initEntries_both (keys : List ℕ) (hn : 0 < keys.length) :
    ∃ y, BothWithin keys.length initEntries (inputState keys) y
        (8 * keys.length + 3) (9 * keys.length + 3) ∧
      y.scalars remain = 0 ∧ LocalInitInv keys hn y := by
  let n := keys.length
  let x := inputState keys
  let a := (Op.copyAddr out src).eval x
  let b := (Op.copyData remain len).eval a
  have hbr : b.scalars remain = n := by
    simp [b, a, Op.eval, x, inputState, n]
  have hone (z : MachineState (3 * n)) (hz : LocalInitInv keys hn z) : z.scalars one = 1 :=
    (hz.scalars one (by decide) (by decide)).trans rfl
  -- Phase 1: prove one iteration of `initStep` preserves `LocalInitInv` and decrements `remain`.
  have hstep (z : MachineState (3 * n)) (hz : LocalInitInv keys hn z) (hp : 0 < z.scalars remain) :
      ∃ y, BothWithin n initStep z y 6 7 ∧ LocalInitInv keys hn y ∧
        y.scalars remain = z.scalars remain - 1 := by
    let rem : ℕ := z.scalars remain
    let k : ℕ := n - rem
    have hzrem : rem ≤ n := hz.remain_le
    have hremPos : 0 < rem := hp
    have hk : k < n := Nat.sub_lt hn hremPos
    let ka : Fin (3 * n) := ⟨k, by omega⟩
    let oa : Fin (3 * n) := ⟨n + k, by omega⟩
    let c := (Op.scalar (M := model) .sub lvalue len remain).eval z
    have hcLen : z.scalars len = n := (hz.scalars len (by decide) (by decide)).trans rfl
    have hcVal : c.scalars lvalue = k := by
      simp [c, Op.eval, model, hcLen, k, rem]
    have hbc := both_scalar .sub lvalue len remain z (by
      exact (Nat.sub_le (z.scalars len : ℕ) _).trans (by
        rw [hcLen]
        omega))
    have h1c : c.scalars one = 1 := by update_simp [c, Op.eval] using hone z hz
    have h2in : (inputState keys).scalars two = 2 := rfl
    have h2c : c.scalars two = 2 := by
      update_simp [c, Op.eval] using (hz.scalars two (by decide) (by decide)).trans h2in
    obtain ⟨hd, hws⟩ := writeEntry_both key key c (a := oa) (h := ka)
      hz.out hz.key (by decide) (by simp [oa]) h1c h2c (by simp [ka, hk])
    let d := writeEntryState key key c
    let y := (Op.scalar (M := model) .sub remain remain one).eval d
    have hby := both_scalar .sub remain remain one d (by
      update_simp [d, hws.scalars, c, Op.eval]
      exact (Nat.sub_le rem _).trans (hzrem.trans (by omega)))
    have hr : y.scalars remain = rem - 1 := by
      change (d.scalars remain : ℕ) - (d.scalars one : ℕ) = rem - 1
      update_simp [d, hws.scalars, c, Op.eval]
      rw [hone z hz]
    have hik : n - y.scalars remain = k + 1 := by
      rw [hr]
      dsimp only [k]
      omega
    have hne_oa (i : Fin keys.length) (hi' : i.val ≠ k) :
        (⟨n + i.val, by omega⟩ : Fin (3 * n)) ≠ oa := by
      intro eq
      have hval := congrArg Fin.val eq
      simp only [oa] at hval
      omega
    refine ⟨y, hbc.seq (hd.seq hby), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hr⟩
    · change (y.scalars remain : ℕ) ≤ n
      rw [hr]
      exact (Nat.sub_le rem 1).trans hzrem
    · intro r h₁ h₂
      change Function.update d.scalars remain _ r = _
      dsimp only [d]
      rw [Function.update_of_ne h₁, hws.scalars]
      simp only [c, Op.eval, Function.update_of_ne h₂]
      exact hz.scalars r h₁ h₂
    · update_simp [y, d, Op.eval, hws.addr] using hz.src
    · update_simp [y, d, Op.eval, hws.addr] using hz.dst
    · have hkLt : k + 1 < 3 * n := by omega
      simp only [y, d, Op.eval, hws.addr, Function.update_self, Direction.move, ka,
        dite_eq_left hkLt]
      exact congrArg some (Fin.ext hik.symm)
    · have hoLt : n + k + 1 < 3 * n := by omega
      update_simp [y, d, Op.eval, hws.addr]
      simp only [Direction.move, oa, dite_eq_left hoLt]
      exact congrArg some (Fin.ext (by
        change n + k + 1 = n + (n - y.scalars remain)
        rw [hik, Nat.add_assoc]))
    · intro i
      simp only [y, d, Op.eval, hws.values]
      rw [Function.update_of_ne (fun eq => by
        have hval := congrArg Fin.val eq
        simp only [oa] at hval
        omega)]
      exact hz.keys_eq i
    · intro i hi
      simp only [y, d, Op.eval, hws.values, hcVal]
      by_cases hi' : i.val = k
      · rw [Fin.ext (by simp [oa, hi'] : (⟨n + i.val, by omega⟩ : Fin (3 * n)).val = oa.val),
          Function.update_self, hi']
      · rw [Function.update_of_ne (hne_oa i hi')]
        exact hz.values i (by omega)
    · intro i hi
      simp only [y, d, Op.eval, hws.refs]
      by_cases hi' : i.val = k
      · have hckey : c.addr key = some ka := hz.key
        rw [Fin.ext (by simp [oa, hi'] : (⟨n + i.val, by omega⟩ : Fin (3 * n)).val = oa.val),
          Function.update_self, hckey]
        exact congrArg some (Fin.ext hi'.symm)
      · rw [Function.update_of_ne (hne_oa i hi')]
        exact hz.refs i (by omega)
  -- Phase 2: establish the base invariant after `out := src; remain := len` and run countdown.
  have hb : LocalInitInv keys hn b := by
    refine ⟨hbr.le, fun r h₁ _ => Function.update_of_ne h₁ _ _,
      by update_simp [b, a, x, Op.eval],
      by update_simp [b, a, x, Op.eval],
      by
        have hne : key ≠ out := by decide
        simp [b, a, Op.eval, Function.update_of_ne hne, x, inputState, hn],
      by simp [b, a, Op.eval, x, inputState, hn],
      fun i => by simp [b, a, Op.eval, x, inputState, i.isLt],
      fun i hi => ?_, fun i hi => ?_⟩
    · rw [hbr, Nat.sub_self] at hi
      omega
    · rw [hbr, Nat.sub_self] at hi
      omega
  obtain ⟨y, hy, hinv, hrem⟩ :=
    BothWithin.countdown remain initStep (LocalInitInv keys hn) hone hstep hb
  exact ⟨y,
    ((both_copyAddr out src x).seq ((both_copyData remain len a).seq hy)).mono
      (by
        rw [hbr]
        omega)
      (by
        rw [hbr]
        omega),
    hrem, hinv⟩

/-! ### Outer run-doubling loop and permutation readback -/

/-- Remaining instruction budget from run width `2 ^ k` onward (`p = 19` local, `p = 22` Word RAM).
The quotient term bounds the remaining geometric sum of pair counts. -/
def outerBudget (p n k : ℕ) : ℕ :=
  (Nat.clog 2 n - k) * (p * n + 26) + 16 * ((n - 1) / 2 ^ k) + 2

private theorem outerBudget_step {p n k : ℕ} (hn : 0 < n) (hk : k < Nat.clog 2 n) :
    (p * n + 16 * pairs n (2 ^ k) + 8) + 2 + outerBudget p n (k + 1) ≤ outerBudget p n k := by
  let q := (n - 1) / 2 ^ k
  have hdiv : (n - 1) / (2 * 2 ^ k) = q / 2 := by
    rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ, Nat.mul_comm]
  have hstep : Nat.clog 2 n - k = (Nat.clog 2 n - (k + 1)) + 1 := by omega
  unfold outerBudget
  rw [hstep, Nat.add_mul, hpow, hdiv]
  simp only [pairs, ite_eq_right hn.ne', hdiv, Nat.one_mul]
  omega

theorem outer_both {keys : List ℕ} {k : ℕ} {x : MachineState (3 * keys.length)}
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
      have hwPos : 0 < x.scalars width := by
        rw [hw]
        positivity
      obtain ⟨z, hzExec, hzs, hz0, hz1, hz2, hzl, hzw⟩ :=
        mergePass_both hi hl hz ho ht hwPos (by rwa [hl] at hlt)
      have hpow : z.scalars width = 2 ^ (k + 1) := by
        rw [hzw, hw, pow_succ, Nat.mul_comm]
      obtain ⟨y, hy, hys, hyw⟩ := ih _ (by omega) hzs hzl hz0 hz1 hz2 hpow rfl
      have hbL := outerBudget_step (p := 19) (Nat.zero_lt_of_lt hpowLt) hk
      have hbW := outerBudget_step (p := 22) (Nat.zero_lt_of_lt hpowLt) hk
      have hleL : 19 * keys.length + 16 * pairs keys.length (x.scalars width) + 8 +
          outerBudget 19 keys.length (k + 1) + 2 ≤ outerBudget 19 keys.length k := by
        rw [hw]
        omega
      have hleW : 22 * keys.length + 16 * pairs keys.length (x.scalars width) + 8 +
          outerBudget 22 keys.length (k + 1) + 2 ≤ outerBudget 22 keys.length k := by
        rw [hw]
        omega
      exact ⟨y, (BothWithin.loop_iter hlt hzExec hy).mono hleL hleW, hys, hyw⟩
    · have hexitL : 2 ≤ outerBudget 19 keys.length k := by
        unfold outerBudget
        omega
      have hexitW : 2 ≤ outerBudget 22 keys.length k := by
        unfold outerBudget
        omega
      have hge : keys.length ≤ x.scalars width := by
        rw [hl] at hlt
        exact Nat.le_of_not_gt hlt
      exact ⟨x, (BothWithin.loop_exit hlt).mono hexitL hexitW, hi, hge⟩

theorem localEntries_permutation {n : ℕ}
    {x : MachineState (3 * n)} {indices : List ℕ}
    (h : LocalEntries x (localPos (x.addr src)) indices) (hlen : indices.length = n) :
    permutation x = indices := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnil : indices = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    unfold permutation
    cases x.addr resultReg <;> rfl
  · cases hs : x.addr src with
    | none =>
      obtain ⟨a, _, ha, _, _, _⟩ := h 0 (hlen ▸ hn)
      have haLt := a.isLt
      rw [hs] at ha
      change a.val = 3 * n + 0 at ha
      omega
    | some base =>
      unfold permutation
      have hrange : List.range n = List.range indices.length := congrArg List.range hlen.symm
      have hres : x.addr resultReg = some base := hs
      rw [hres]
      simp only [Option.elim_some, hrange]
      calc
        _ = (List.range indices.length).filterMap (indices[·]?) := by
          simp only [List.filterMap_eq_flatMap_toList]
          apply List.flatMap_congr
          intro i hi
          apply congrArg Option.toList
          have hi' := List.mem_range.mp hi
          obtain ⟨a, k, ha, hk, hv, _⟩ := h i hi'
          rw [hs] at ha
          change a.val = base.val + i at ha
          have hb : base.val + i < 3 * n := ha ▸ a.isLt
          have hfin : (⟨base.val + i, hb⟩ : Fin (3 * n)) = a := Fin.ext ha.symm
          rw [dite_eq_left hb, List.getElem?_eq_getElem hi', hfin, hv, hk]
        _ = indices := List.filterMap_range_getElem?

end Cslib.Algorithms.WordRAM.MergeSort.LocalRef.Internal
