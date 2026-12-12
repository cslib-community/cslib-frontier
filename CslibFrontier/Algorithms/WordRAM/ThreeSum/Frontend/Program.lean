/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.RadixSort.Deduplicate
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.Parameters
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Frontend.Layout
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame

/-!
# Native distinct-position frontend programs and single-array execution

This module defines the native scalar key selection, compacting scan, descriptor/array builder,
and complete 128-register initialized-input frontend program, together with charged execution
theorems for selection, compact scans, and individual array/descriptor iterations.

All arithmetic is unsigned. Radix uses registers 0–15, frontend locals use 16–63, the parameter
program uses 64–87, and registers 88–90 return descriptor base, descriptor count, and heap end.
Each descriptor has six words `(length, pointer)` for its three compact injective arrays of
capacity `n + 1`, including the singleton zeros required when `n = 0`.

## Main definitions

* `Select.program`: concrete selection and transformation instructions.
* `Scan.program`: charged compact selection from the radix output.
* `Arrays.program`: native enumeration and descriptor construction.
* `program`: parameters, explicit-bit radix deduplication, and all frontend arrays.

## Main results

* `Select.exec`: complete native scalar selection with decoding, both label bits, and doubling.
* `Scan.exec`: complete compact scan with exact memory frame.
* `Arrays.pick_exec`, `Arrays.body_exec`: single-array selection, descriptor writes, and frame.
-/

@[expose] public section

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Frontend

open Cslib.WordRAM

namespace Select

/-- Magnitude bound, followed by two bit positions, selected digit and scan mode. -/
abbrev magnitude : Fin 48 := 0
@[inherit_doc magnitude] abbrev beta : Fin 48 := 1
@[inherit_doc magnitude] abbrev beta' : Fin 48 := 2
@[inherit_doc magnitude] abbrev digit : Fin 48 := 3
@[inherit_doc magnitude] abbrev mode : Fin 48 := 4
/-- Input key; replaced by its selected output value. -/
abbrev key : Fin 48 := 5
/-- Full input multiplicity, read without truncation. -/
abbrev count : Fin 48 := 6
/-- Small constants installed by the scan. -/
abbrev zero : Fin 48 := 7
@[inherit_doc zero] abbrev one : Fin 48 := 8
@[inherit_doc zero] abbrev two : Fin 48 := 9
@[inherit_doc zero] abbrev three : Fin 48 := 10
@[inherit_doc zero] abbrev four : Fin 48 := 11
@[inherit_doc zero] abbrev five : Fin 48 := 12
/-- Scratch registers for decoding and label digits. -/
abbrev sign : Fin 48 := 13
@[inherit_doc sign] abbrev label : Fin 48 := 14
@[inherit_doc sign] abbrev bitA : Fin 48 := 15
@[inherit_doc sign] abbrev bitB : Fin 48 := 16
/-- Selection flag, either zero or one. -/
abbrev take : Fin 48 := 17
/-- Magnitude temporary. -/
abbrev absolute : Fin 48 := 18

/-- Explicit native sign/magnitude decoding, shifted label and binary digit computation. -/
def labels : Code .standard 48 := ram[
  sign ← key % two; absolute ← key / two; label ← magnitude + magnitude;
  if sign = zero then [ label ← label + absolute ] else [ label ← label - absolute ];
  bitA ← label >>> beta; bitA ← bitA % two;
  bitB ← label >>> beta'; bitB ← bitB % two ]

/-- A no-op used by unsuccessful selections. -/
def skip : Code .standard 48 := ram[ take ← take ]

/-- Select one of the six finite scan modes and perform the repeated-value transformation. -/
def choose : Code .standard 48 := ram[
  take ← #0;
  if mode = zero then [
    if bitA = digit then [ take ← one ] else [ ⟪skip⟫ ]
  ] else [ if mode = one then [
    if bitA = digit then [ ⟪skip⟫ ] else [
      if bitB = zero then [ take ← one ] else [ ⟪skip⟫ ] ]
  ] else [ if mode = two then [
    if bitA = digit then [ ⟪skip⟫ ] else [
      if bitB = one then [ take ← one ] else [ ⟪skip⟫ ] ]
  ] else [ if mode = three then [
    if key = zero then [ ⟪skip⟫ ] else [
      if count < two then [ ⟪skip⟫ ] else [ take ← one ] ];
    key ← key + key; key ← key - sign
  ] else [ if mode = four then [
    if key = zero then [
      if count < three then [ ⟪skip⟫ ] else [ take ← one ]
    ] else [ ⟪skip⟫ ]
  ] else [ if mode = five then [ take ← one ] else [ ⟪skip⟫ ] ] ] ] ] ] ]

/-- Every decoding, arithmetic, branch and selection instruction is part of this code. -/
def program : Code .standard 48 := .seq labels choose

/-- This scalar program never reads the physical word width. -/
theorem not_readsWidth : ¬program.ReadsWidth := by decide

/-- Registers below the decoding scratch are preserved by label calculation. -/
theorem labels_preserves (j : Fin 48) (hj : j.val ≤ 12) : labels.Preserves j := by
  have hne (k : Fin 48) (hk : 13 ≤ k.val) : (some k : Option (Fin 48)) ≠ some j := by
    intro h
    have := congrArg Fin.val (Option.some.inj h)
    omega
  simp only [labels, Code.Preserves, Op.dest]
  exact ⟨hne sign (by decide), hne absolute (by decide), hne label (by decide),
    ⟨hne label (by decide), hne label (by decide)⟩, hne bitA (by decide),
    hne bitA (by decide), hne bitB (by decide), hne bitB (by decide)⟩

/-- Selection preserves all caller parameters, constants and scan registers. -/
theorem preserves (j : Fin 48) (hj : (j.val ≤ 12 ∧ j.val ≠ 5) ∨ 19 ≤ j.val) :
    program.Preserves j := by
  have hne (k : Fin 48) (hk : k.val = 5 ∨ 13 ≤ k.val ∧ k.val ≤ 18) :
      (some k : Option (Fin 48)) ≠ some j := by
    intro h
    have := congrArg Fin.val (Option.some.inj h)
    omega
  simp only [program, labels, choose, skip, Code.Preserves, Op.bin, Op.dest]
  repeat' constructor
  all_goals exact hne _ (by decide)

/-- Decoding and both binary digits cost at most eleven native instructions. -/
theorem labels_exec {w : ℕ} (x : Data 48)
    (hz : x.regs zero = 0) (h2 : x.regs two = 2)
    (hkey : Fits w (x.regs key))
    (habs : x.regs key / 2 ≤ 2 * x.regs magnitude)
    (hfit : Fits w (4 * x.regs magnitude + 2)) :
    ∃ y, ExecWithin w labels x y 11 ∧
      y.regs sign = x.regs key % 2 ∧
      y.regs label = Math.label (x.regs magnitude) (x.regs key) ∧
      y.regs bitA = (Math.label (x.regs magnitude) (x.regs key) >>> x.regs beta) % 2 ∧
      y.regs bitB = (Math.label (x.regs magnitude) (x.regs key) >>> x.regs beta') % 2 ∧
      y.mem = x.mem := by
  wram_exec (disch := first | fits | exact Fits.of_le (by fits) (Nat.shiftRight_le _ _) | omega)
    [labels, hz, h2] <;>
  · wram_simp
    simp [Math.label, *, two_mul]

/-- Selection from already computed digits, with the full repeated-value count. -/
theorem choose_exec {w : ℕ} (x : Data 48)
    (hz : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (h3 : x.regs three = 3) (h4 : x.regs four = 4) (h5 : x.regs five = 5)
    (hs : x.regs sign = x.regs key % 2)
    (hfit : Fits w (2 * x.regs key)) (hsmall : Fits w 5) :
    ∃ y, ExecWithin w choose x y 20 ∧
      y.regs take = (Math.flag (x.regs bitA) (x.regs bitB) (x.regs digit)
        (x.regs mode) (x.regs key, x.regs count)).toNat ∧
      y.regs key = Math.value (x.regs mode) (x.regs key) ∧ y.mem = x.mem := by
  wram_exec [choose, skip, hz, h1, h2, h3, h4, h5, hs] <;>
  · wram_simp
    simp [Math.flag, Math.value, Math.twice, two_mul, Bool.toNat, *]

/-- Complete native scalar selection. Its cost includes decoding, both label bits and doubling. -/
theorem exec {w : ℕ} (x : Data 48)
    (hz : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (h3 : x.regs three = 3) (h4 : x.regs four = 4) (h5 : x.regs five = 5)
    (hkey : Fits w (x.regs key)) (habs : x.regs key / 2 ≤ 2 * x.regs magnitude)
    (hfit : Fits w (4 * x.regs magnitude + 2))
    (hdouble : Fits w (2 * x.regs key)) (hsmall : Fits w 5) :
    ∃ y, ExecWithin w program x y 31 ∧
      y.regs take = (Math.keep (x.regs magnitude) (x.regs beta) (x.regs beta')
        (x.regs digit) (x.regs mode) (x.regs key, x.regs count)).toNat ∧
      y.regs key = Math.value (x.regs mode) (x.regs key) ∧ y.mem = x.mem := by
  wram_exec [program]
  wram_call (labels_exec x hz h2 hkey habs hfit) framed with v m ⟨hus, _, hua, hub, hum⟩
  wram_call (choose_exec _ ..) framed [hz, h1, h2, h3, h4, h5, hus] with v₁ m₁ ⟨hyt, hyk, hym⟩
  exact ⟨by simpa only [Math.keep, hua, hub] using hyt, hyk, hym.trans hum⟩

end Select
end Cslib.Algorithms.WordRAM.ThreeSum.Frontend

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Frontend.Scan

open Cslib.WordRAM Select

/-- Key pointer, count pointer and number of distinct keys. -/
abbrev keys : Fin 48 := 20
@[inherit_doc keys] abbrev counts : Fin 48 := 21
@[inherit_doc keys] abbrev len : Fin 48 := 22
/-- Output pointer, input cursor and output length. -/
abbrev dst : Fin 48 := 23
@[inherit_doc dst] abbrev idx : Fin 48 := 24
@[inherit_doc dst] abbrev out : Fin 48 := 25
/-- Address scratch. -/
abbrev addr : Fin 48 := 26

/-- Load one full key/count pair, compute its selection, optionally append, and advance. -/
def body : Code .standard 48 :=
  .seq (ram[ addr ← keys + idx; key ← *addr; addr ← counts + idx; count ← *addr ])
    (.seq Select.program (ram[
      if take = one then [ addr ← dst + out; *addr ← key; out ← out + one ]
        else [ addr ← addr ]; idx ← idx + one ]))

/-- Reset both cursors and scan all distinct keys. -/
def program : Code .standard 48 :=
  .seq (ram[ idx ← #0; out ← #0 ]) (.loop (.lt idx len) body)

/-- One charged compacting iteration. -/
theorem step {w : ℕ} (x : Data 48)
    (hz : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (h3 : x.regs three = 3) (h4 : x.regs four = 4) (h5 : x.regs five = 5)
    (hsmall : Fits w 5)
    (hkaddr : Fits w (x.regs keys + x.regs idx))
    (hcaddr : Fits w (x.regs counts + x.regs idx))
    (hdaddr : Fits w (x.regs dst + x.regs out))
    (hi : Fits w (x.regs idx + 1)) (ho : Fits w (x.regs out + 1))
    (hkey : Fits w (x.mem (x.regs keys + x.regs idx)))
    (habs : x.mem (x.regs keys + x.regs idx) / 2 ≤ 2 * x.regs magnitude)
    (hfit : Fits w (4 * x.regs magnitude + 2))
    (hdouble : Fits w (2 * x.mem (x.regs keys + x.regs idx))) :
    let p := (x.mem (x.regs keys + x.regs idx), x.mem (x.regs counts + x.regs idx))
    let k := Math.keep (x.regs magnitude) (x.regs beta) (x.regs beta')
      (x.regs digit) (x.regs mode) p
    ∃ y, ExecWithin w body x y 41 ∧
      y.regs idx = x.regs idx + 1 ∧ y.regs out = x.regs out + k.toNat ∧
      y.mem = (if k then Function.update x.mem (x.regs dst + x.regs out)
        (Math.value (x.regs mode) p.1) else x.mem) := by
  dsimp only
  have hv : Fits w (Math.value (x.regs mode) (x.mem (x.regs keys + x.regs idx))) := by
    dsimp only [Math.value, Math.twice]
    split_ifs
    · exact hdouble.of_le (Nat.sub_le _ _)
    · exact hkey
  wram_exec [body]
  wram_call (Select.exec _ ..) framed [hz, h1, h2, h3, h4, h5] with v m ⟨hut, hyk, hym⟩
  wram_exec [hut, hyk, hym, h1, hv] <;>
  · wram_simp [hyk, hym]
    cases hk : Math.keep (x.regs magnitude) (x.regs beta) (x.regs beta')
      (x.regs digit) (x.regs mode)
      (x.mem (x.regs keys + x.regs idx), x.mem (x.regs counts + x.regs idx)) <;>
      simp_all

/-- Complete compact scan, with arbitrary old output/scratch memory and an exact memory frame.
The source key/count blocks precede the output; their contents and all caller registers that
the body does not write are retained. -/
theorem exec {w : ℕ} (rs : List (ℕ × ℕ)) (x : Data 48)
    (hn : x.regs len = rs.length)
    (hz : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (h3 : x.regs three = 3) (h4 : x.regs four = 4) (h5 : x.regs five = 5)
    (hk : Block.HoldsList (x.regs keys) (rs.map Prod.fst) x.mem)
    (hc : Block.HoldsList (x.regs counts) (rs.map Prod.snd) x.mem)
    (hkey : ∀ p ∈ rs, Fits w p.1)
    (habs : ∀ p ∈ rs, p.1 / 2 ≤ 2 * x.regs magnitude)
    (hdouble : ∀ p ∈ rs, Fits w (2 * p.1))
    (hfit : Fits w (4 * x.regs magnitude + 2)) (hsmall : Fits w 5)
    (hka : Fits w (x.regs keys + rs.length))
    (hca : Fits w (x.regs counts + rs.length))
    (hda : Fits w (x.regs dst + rs.length + 1))
    (hkd : x.regs keys + rs.length ≤ x.regs dst)
    (hcd : x.regs counts + rs.length ≤ x.regs dst) :
    ∃ y, ExecWithin w program x y (43 * rs.length + 4) ∧
      Block.HoldsList (x.regs dst)
        (Math.select (x.regs magnitude) (x.regs beta) (x.regs beta')
          (x.regs digit) (x.regs mode) rs) y.mem ∧
      y.regs out = (Math.select (x.regs magnitude) (x.regs beta) (x.regs beta')
          (x.regs digit) (x.regs mode) rs).length ∧
      Modifies (Block.mk (x.regs dst) rs.length).footprint x.mem y.mem ∧
      (∀ j, body.Preserves j → y.regs j = x.regs j) := by
  let selected (i : ℕ) := Math.select (x.regs magnitude) (x.regs beta) (x.regs beta')
    (x.regs digit) (x.regs mode) (rs.take i)
  have hselected (i : ℕ) : (selected i).length ≤ min i rs.length :=
    (Math.length_select_le _ _ _ _ _ _).trans_eq List.length_take
  wram_exec [program]
  wram_fold (fun rest y =>
      y.regs idx + rest.length = rs.length ∧
      y.regs out = (selected (y.regs idx)).length ∧
      Block.HoldsList (x.regs dst) (selected (y.regs idx)) y.mem ∧
      Modifies (Block.mk (x.regs dst) rs.length).footprint x.mem y.mem)
    over (List.replicate rs.length ()) cost (fun _ => 41)
  case init =>
    wram_simp [selected, Math.select, List.take_zero, List.filter_nil, List.map_nil,
      List.length_nil, Block.holdsList_nil]
    exact ⟨List.length_replicate, Modifies.refl _ _⟩
  case exit => rintro v m ⟨hi, -⟩; omega
  case step =>
    rintro _ as v m ⟨hi, hout, hacc, hframe⟩
    have hilt : v idx < rs.length := by omega
    refine ⟨by omega, ?_⟩
    have hlow (a : ℕ) (ha : a < x.regs dst) : m a = x.mem a :=
      hframe a (by simp only [Block.mem_footprint, Block.Owns]; omega)
    have hgetk : m (x.regs keys + v idx) = rs[v idx].1 := by
      rw [hlow _ (by omega)]
      exact (hk.get _ (by simpa using hilt)).trans (List.getElem_map _)
    have hgetc : m (x.regs counts + v idx) = rs[v idx].2 := by
      rw [hlow _ (by omega)]
      exact (hc.get _ (by simpa using hilt)).trans (List.getElem_map _)
    have hu : v out ≤ v idx := hout ▸ (hselected _).trans (min_le_left _ _)
    wram_call (step _ (by wram_simp [hz]) (by wram_simp [h1]) (by wram_simp [h2])
        (by wram_simp [h3]) (by wram_simp [h4]) (by wram_simp [h5]) hsmall
        (by wram_simp; exact hka.of_le (by omega)) (by wram_simp; exact hca.of_le (by omega))
        (by wram_simp; fits) (by wram_simp; fits) (by wram_simp; fits)
        (by wram_simp [hgetk]; exact hkey _ (List.getElem_mem hilt))
        (by wram_simp [hgetk]; exact habs _ (List.getElem_mem hilt))
        (by wram_simp; exact hfit)
        (by wram_simp [hgetk]; exact hdouble _ (List.getElem_mem hilt)))
      with z ⟨hzi, hzo, hzm⟩
    wram_simp [hgetk, hgetc] at hzi hzo hzm
    let k := Math.keep (x.regs magnitude) (x.regs beta) (x.regs beta')
      (x.regs digit) (x.regs mode) rs[v idx]
    change z.regs out = v out + k.toNat at hzo
    change z.mem = (if k then Function.update m (x.regs dst + v out)
      (Math.value (x.regs mode) rs[v idx].1) else m) at hzm
    have hsuc : selected (v idx + 1) = selected (v idx) ++
        (if k then [Math.value (x.regs mode) rs[v idx].1] else []) := by
      simp only [selected, List.take_succ_eq_append_getElem hilt, Math.select, List.filter_append,
        List.map_append, List.filter_cons, List.filter_nil]
      split_ifs <;> rfl
    refine ⟨le_rfl, by omega, ?_, ?_, ?_⟩
    · rw [hzi, hsuc, List.length_append, hzo, hout]; cases k <;> simp
    · rw [hzi, hsuc, hzm]
      by_cases htake : k = true
      · simp only [htake, ↓reduceIte, hout]; exact hacc.append_one _
      · simpa only [htake, Bool.false_eq_true, ↓reduceIte, List.append_nil] using hacc
    · intro a hnot
      have hne : a ≠ x.regs dst + v out := fun ha =>
        hnot (by simp only [Block.mem_footprint, Block.Owns]; omega)
      rw [hzm]
      split_ifs <;> simp only [Function.update_of_ne hne, hframe a hnot]
  case post =>
    rintro v m ⟨hi, hout, hacc, hframe⟩
    rw [hi] at hout hacc
    refine ⟨by simp only [List.map_const', List.sum_replicate, List.length_replicate,
        Nat.nsmul_eq_mul]; omega,
      by simpa only [selected, List.take_length] using hacc,
      by simpa only [selected, List.take_length] using hout, hframe, fun j hj => ?_⟩
    have hji : j ≠ idx := fun h => (by decide : ¬body.Preserves idx) (h ▸ hj)
    have hjo : j ≠ out := fun h => (by decide : ¬body.Preserves out) (h ▸ hj)
    rw [Data.havoc_regs_of_preserves hj]; wram_simp [hji, hjo]

end Cslib.Algorithms.WordRAM.ThreeSum.Frontend.Scan

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Frontend

open Cslib.WordRAM

namespace Arrays

open Select Scan

/-- Original input length and label-bit budget. -/
abbrev inputLen : Fin 48 := 27
@[inherit_doc inputLen] abbrev digits : Fin 48 := 28
/-- Number of split triples, total triple count and total array count. -/
abbrev splits : Fin 48 := 29
@[inherit_doc splits] abbrev triples : Fin 48 := 30
@[inherit_doc splits] abbrev arrays : Fin 48 := 31
/-- Capacity per compact array. -/
abbrev capacity : Fin 48 := 32
/-- Next payload address. -/
abbrev heap : Fin 48 := 33
/-- Descriptor table base. -/
abbrev descriptors : Fin 48 := 34
/-- Current array index, current triple and slot. -/
abbrev current : Fin 48 := 35
@[inherit_doc current] abbrev triple : Fin 48 := 36
@[inherit_doc current] abbrev slot : Fin 48 := 37
/-- Arithmetic temporary and final heap endpoint. -/
abbrev temp : Fin 48 := 38
@[inherit_doc temp] abbrev heapEnd : Fin 48 := 39

/-- Write the singleton-zero array, including on empty input. -/
def singleton : Code .standard 48 := ram[ *dst ← zero; out ← one ]

/-- Compute the exact array selection mode for the two multiplicity triples. -/
def extra : Code .standard 48 := ram[
  if triple = splits then [
    if slot = zero then [ mode ← three; ⟪Scan.program⟫ ] else [
      if slot = one then [ ⟪singleton⟫ ] else [ mode ← five; ⟪Scan.program⟫ ] ]
  ] else [
    if slot = zero then [ mode ← four; ⟪Scan.program⟫ ] else [ ⟪singleton⟫ ] ] ]

/-- Decode `β`, then `β'`, then `[false,true]`, and scan the indicated one of three arrays. -/
def splitSetup : Code .standard 48 := ram[
  beta ← triple / two; beta' ← beta % digits; beta ← beta / digits;
  digit ← triple % two; mode ← slot ]

/-- Split setup followed by the complete compacting scan. -/
def split : Code .standard 48 := .seq splitSetup Scan.program

/-- Native choice between the split prefix and the two multiplicity triples. -/
def pick : Code .standard 48 := .branch (.lt triple splits) split extra

/-- Write a compact array's two descriptor words and advance the allocation cursor. -/
def writeDescriptor : Code .standard 48 := ram[
  addr ← current + current; addr ← addr + descriptors; *addr ← out;
  addr ← addr + one; *addr ← dst;
  heap ← heap + capacity; current ← current + one ]

/-- One complete array and its two descriptor words. -/
def body : Code .standard 48 :=
  .seq (ram[ triple ← current / three; slot ← current % three; dst ← heap ])
    (.seq pick writeDescriptor)

/-- Initialize every constant, layout and cursor, then enumerate every array, including empties. -/
def setup : Code .standard 48 := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3; four ← #4; five ← #5;
  beta ← #0; beta' ← #0; digit ← #0;
  capacity ← inputLen + one;
  splits ← digits * digits; splits ← splits * two;
  triples ← splits + two; arrays ← triples * three;
  temp ← arrays * two; heap ← descriptors + temp;
  temp ← arrays * capacity; heapEnd ← heap + temp;
  current ← #0 ]

/-- Setup and all array iterations. -/
def program : Code .standard 48 := .seq setup (.loop (.lt current arrays) body)

end Arrays

/-- Embed the 24-register parameter program above both native kernels. -/
def parameterRegisters (i : Fin 24) : Fin 128 := ⟨64 + i.val, by omega⟩
/-- Embed the 16-register radix program in the low registers. -/
def radixRegisters (i : Fin 16) : Fin 128 := ⟨i.val, by omega⟩
/-- Embed the 48-register frontend program between radix and parameters. -/
def arrayRegisters (i : Fin 48) : Fin 128 := ⟨16 + i.val, by omega⟩

/-- Final descriptor base, descriptor count and one-past-end payload address. -/
abbrev descriptorBase : Fin 128 := 88
@[inherit_doc descriptorBase] abbrev descriptorCount : Fin 128 := 89
@[inherit_doc descriptorBase] abbrev heapEnd : Fin 128 := 90

/-- Setup for the lower-level sorter with the magnitude-derived bit bound, never physical width. -/
def radixSetup : Code .standard 128 :=
  let n := parameterRegisters ChanHe.Parameters.len
  let B := parameterRegisters ChanHe.Parameters.digits
  let radixLen := radixRegisters RadixSort.len
  let radixSrc := radixRegisters RadixSort.src
  let radixDst := radixRegisters RadixSort.dst
  let radixBits := radixRegisters RadixSort.bits
  ram[
  radixLen ← n; radixSrc ← #1; radixDst ← radixLen + radixSrc; radixBits ← B ]

/-- Transfer actual parameters and radix outputs into the concrete frontend ABI. -/
def arraySetup : Code .standard 128 :=
  let n := parameterRegisters ChanHe.Parameters.len
  let U := parameterRegisters ChanHe.Parameters.magnitude
  let B := parameterRegisters ChanHe.Parameters.digits
  let distinct := radixRegisters Deduplicate.out
  let len := arrayRegisters Scan.len
  let mag := arrayRegisters Select.magnitude
  let inputLen := arrayRegisters Arrays.inputLen
  let digits := arrayRegisters Arrays.digits
  let keys := arrayRegisters Scan.keys
  let counts := arrayRegisters Scan.counts
  let descriptors := arrayRegisters Arrays.descriptors
  let one := arrayRegisters Select.one
  ram[
    len ← distinct; mag ← U; inputLen ← n; digits ← B; one ← #1;
    keys ← n + n; keys ← keys + one;
    counts ← keys + n; descriptors ← counts + n ]

/-- Return metadata while preserving parameter outputs and full radix key/count arrays. -/
def finish : Code .standard 128 :=
  let base := arrayRegisters Arrays.descriptors
  let count := arrayRegisters Arrays.triples
  let endpoint := arrayRegisters Arrays.heapEnd
  ram[ descriptorBase ← base; descriptorCount ← count; heapEnd ← endpoint ]

/-- Native frontend after the existing complete parameter program. -/
def construct : Code .standard 128 :=
  .seq radixSetup (.seq (RadixSort.deduplicateCode.rename radixRegisters)
    (.seq arraySetup (.seq (Arrays.program.rename arrayRegisters) finish)))

/-- One finite native program for each fixed polynomial magnitude exponent. -/
def program (κ : ℕ) : Code .standard 128 :=
  .seq ((ChanHe.Parameters.program κ).rename parameterRegisters) construct

end Cslib.Algorithms.WordRAM.ThreeSum.Frontend

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Frontend.Arrays

open Cslib.WordRAM Select Scan

/-- Local arithmetic budget covers array addresses, native labels and loop setup. -/
def budget (l : Layout) (U : ℕ) : ℕ := l.endpoint + 8 * U + 8 * l.digits + 64

/-- The hypotheses of a concrete compact scan, before choosing its bit coordinates and mode. -/
structure ScanReady (w : ℕ) (rs : List (ℕ × ℕ)) (x : Data 48) : Prop where
  /-- The source length is the distinct-key count. -/
  length : x.regs len = rs.length
  /-- Native small constants. -/
  constants : x.regs zero = 0 ∧ x.regs one = 1 ∧ x.regs two = 2 ∧
    x.regs three = 3 ∧ x.regs four = 4 ∧ x.regs five = 5
  /-- Both radix arrays have exact contents. -/
  keys : Block.HoldsList (x.regs Scan.keys) (rs.map Prod.fst) x.mem
  counts : Block.HoldsList (x.regs Scan.counts) (rs.map Prod.snd) x.mem
  /-- Every key and the native label arithmetic fit. -/
  words : ∀ p ∈ rs, Fits w p.1
  absolute : ∀ p ∈ rs, p.1 / 2 ≤ 2 * x.regs magnitude
  double : ∀ p ∈ rs, Fits w (2 * p.1)
  labels : Fits w (4 * x.regs magnitude + 2)
  small : Fits w 5
  /-- Source and output endpoints fit. -/
  keyAddress : Fits w (x.regs Scan.keys + rs.length)
  countAddress : Fits w (x.regs Scan.counts + rs.length)
  outputAddress : Fits w (x.regs dst + rs.length + 1)
  /-- Both source blocks precede the output. -/
  keysBefore : x.regs Scan.keys + rs.length ≤ x.regs dst
  countsBefore : x.regs Scan.counts + rs.length ≤ x.regs dst

/-- Parameters changed by split/mode setup. -/
def ScanParametersPreserved (x y : Data 48) : Prop :=
  y.mem = x.mem ∧ ∀ j, j.val < 27 → j ≠ beta → j ≠ beta' → j ≠ digit → j ≠ mode →
    y.regs j = x.regs j

/-- A mode/bit setup preserves every actual scan precondition. -/
theorem ScanReady.transfer {w : ℕ} {rs : List (ℕ × ℕ)} {x y : Data 48}
    (h : ScanReady w rs x) (he : ScanParametersPreserved x y) : ScanReady w rs y := by
  obtain ⟨hm, hr⟩ := he
  struct_frame h
  all_goals rwa [hm, hr _ (by decide) (by decide) (by decide) (by decide) (by decide)]

/-- Invoke the proved native scan from its actual arithmetic/layout context. -/
theorem ScanReady.exec {w : ℕ} {rs : List (ℕ × ℕ)} {x : Data 48}
    (h : ScanReady w rs x) :
    ∃ y, ExecWithin w Scan.program x y (43 * rs.length + 4) ∧
      Block.HoldsList (x.regs dst) (Math.select (x.regs magnitude) (x.regs beta)
        (x.regs beta') (x.regs digit) (x.regs mode) rs) y.mem ∧
      y.regs out = (Math.select (x.regs magnitude) (x.regs beta)
        (x.regs beta') (x.regs digit) (x.regs mode) rs).length ∧
      Modifies (Block.mk (x.regs dst) rs.length).footprint x.mem y.mem ∧
      (∀ j, Scan.body.Preserves j → y.regs j = x.regs j) :=
  Scan.exec rs x h.length h.constants.1 h.constants.2.1 h.constants.2.2.1
    h.constants.2.2.2.1 h.constants.2.2.2.2.1 h.constants.2.2.2.2.2
    h.keys h.counts h.words h.absolute h.double h.labels h.small h.keyAddress
    h.countAddress h.outputAddress h.keysBefore h.countsBefore

private theorem exec_singleton {w : ℕ} (x : Data 48) (rs : List (ℕ × ℕ))
    (h : ScanReady w rs x) :
    ∃ y, ExecWithin w singleton x y 2 ∧
      Block.HoldsList (x.regs dst) [0] y.mem ∧ y.regs out = 1 ∧
      Modifies (Block.mk (x.regs dst) (rs.length + 1)).footprint x.mem y.mem := by
  wram_exec * [singleton, h.constants.1, h.constants.2.1]
  wram_simp
  refine ⟨fun i => by simp [Block.read], fun a ha => ?_⟩
  apply Function.update_of_ne (fun he => ha ?_)
  simp only [Block.mem_footprint, Block.Owns]; omega

/-- Select exactly the array named by one physical slot. Every split/multiplicity setup is
executed; the width and label budget are scalar runtime values, independent of code size. -/
theorem pick_exec {w U Λ j : ℕ} (x : Data 48) (rs : List (ℕ × ℕ))
    (h : ScanReady w rs x) (hU : x.regs magnitude = U)
    (hΛ : x.regs digits = Λ) (hs : x.regs splits = 2 * Λ ^ 2)
    (ht : x.regs triple = j / 3) (hslot : x.regs slot = j % 3)
    (hjfit : Fits w j) :
    ∃ y, ExecWithin w pick x y (43 * rs.length + 20) ∧
      Block.HoldsList (x.regs dst) (Math.array U Λ rs j) y.mem ∧
      y.regs out = (Math.array U Λ rs j).length ∧
      Modifies (Block.mk (x.regs dst) (rs.length + 1)).footprint x.mem y.mem := by
  obtain ⟨hz, h1, h2, h3, h4, h5⟩ := h.constants
  have frame {mem : ℕ → ℕ}
      (hf : Modifies (Block.mk (x.regs dst) rs.length).footprint x.mem mem) :
      Modifies (Block.mk (x.regs dst) (rs.length + 1)).footprint x.mem mem :=
    fun a ha => hf a fun hmem => ha (by
      simp only [Block.mem_footprint, Block.Owns] at hmem ⊢; omega)
  have hsmall := h.small
  unfold pick split splitSetup extra
  by_cases hsplit : j / 3 < 2 * Λ ^ 2
  · have hΛpos : 0 < Λ := by nlinarith
    have hmod_le : j / 3 / 2 % Λ ≤ j := (Nat.mod_le _ _).trans (by omega)
    have hdiv_le : j / 3 / 2 / Λ ≤ j := (Nat.div_le_self _ _).trans (by omega)
    wram_exec * [h2, hsplit]
    wram_call (ScanReady.exec (h.transfer (y := _)
      ⟨rfl, fun i _ hb hb' hv hm => by wram_simp [hb, hb', hv, hm]⟩))
      with y ⟨hm, ho, hf, _⟩
    have he : Math.array U Λ rs j = Math.select U (j / 3 / 2 / Λ)
        (j / 3 / 2 % Λ) (j / 3 % 2) (j % 3) rs := by
      simp [Math.array, Math.mode, Math.beta, Math.beta', Math.digit, hsplit,
        show j % 3 ≠ 6 by omega]
    wram_simp [hU, ← he] at hm ho
    exact ⟨by omega, hm, ho, frame hf⟩
  · let post (p : ℕ → Prop) (y : Data 48) (t : ℕ) : Prop :=
      p t ∧
        Block.HoldsList (x.regs dst) (Math.array U Λ rs j) y.mem ∧
        y.regs out = (Math.array U Λ rs j).length ∧
        Modifies (Block.mk (x.regs dst) (rs.length + 1)).footprint x.mem y.mem
    have runExtra (m : ℕ) {p : ℕ → Prop}
        (hp : ∀ t ≤ 43 * rs.length + 4, p t)
        (he : Math.array U Λ rs j =
          Math.select U (x.regs beta) (x.regs beta') (x.regs digit) m rs) :
        WP w Scan.program (x.set mode m) (post p) := by
      wram_call (ScanReady.exec (h.transfer ⟨rfl, fun _ _ _ _ _ hm => by wram_simp [hm]⟩))
        with y ⟨hm, ho, hf, _⟩
      wram_simp [hU, ← he] at hm ho hf
      exact ⟨hp _ (by omega), hm, ho, frame hf⟩
    have runSingle {p : ℕ → Prop} (hp : ∀ t ≤ 2, p t)
        (he : Math.array U Λ rs j = [0]) :
        WP w singleton x (post p) := by
      wram_call (exec_singleton x rs h) with y ⟨hm, ho, hf⟩
      exact ⟨hp _ (by omega), he ▸ hm, by simpa only [he, List.length_singleton] using ho, hf⟩
    wram_exec * [hz, h1, h3, h4, h5, hsplit]
    · apply runExtra 3 <;> [omega; simp [Math.array, Math.mode, Math.select_extra, *]]
    · apply runSingle <;> [omega; simp [Math.array, Math.mode, *]]
    · apply runExtra 5 <;> [omega; simp [Math.array, Math.mode, Math.select_extra, *]]
    · apply runExtra 4 <;> [omega; simp [Math.array, Math.mode, Math.select_extra, *]]
    · apply runSingle <;> [omega; simp [Math.array, Math.mode, *]]

/-- One complete array, its exact descriptor words, allocation advance and local frame. -/
theorem body_exec {w U Λ j : ℕ} (x : Data 48) (rs : List (ℕ × ℕ))
    (hready : ScanReady w rs (x.set dst (x.regs heap)))
    (hU : x.regs magnitude = U) (hΛ : x.regs digits = Λ)
    (hs : x.regs splits = 2 * Λ ^ 2) (hj : x.regs current = j)
    (hcap : rs.length + 1 ≤ x.regs capacity)
    (hbefore : x.regs descriptors + 2 * j + 2 ≤ x.regs heap)
    (ha : Fits w (x.regs descriptors + 2 * j + 2))
    (hh : Fits w (x.regs heap + x.regs capacity)) (hi : Fits w (j + 1)) :
    ∃ y, ExecWithin w body x y (43 * rs.length + 30) ∧
      y.regs current = j + 1 ∧ y.regs heap = x.regs heap + x.regs capacity ∧
      y.mem (x.regs descriptors + 2 * j) = (Math.array U Λ rs j).length ∧
      y.mem (x.regs descriptors + 2 * j + 1) = x.regs heap ∧
      Block.HoldsList (x.regs heap) (Math.array U Λ rs j) y.mem ∧
      (∀ a, (a < x.regs heap ∨ x.regs heap + x.regs capacity ≤ a) →
        a ≠ x.regs descriptors + 2 * j → a ≠ x.regs descriptors + 2 * j + 1 →
        y.mem a = x.mem a) := by
  have h1 : x.regs one = 1 := by simpa +decide using hready.constants.2.1
  have h3 : x.regs three = 3 := by simpa +decide using hready.constants.2.2.2.1
  have hj3_le : j % 3 ≤ j + 1 := (Nat.mod_le _ _).trans (by omega)
  unfold body writeDescriptor
  wram_exec * [h3]
  have hr : ScanReady w rs (((x.set triple (j / 3)).set slot (j % 3)).set dst (x.regs heap)) := by
    struct_frame hready
  wram_call (pick_exec (U := U) (Λ := Λ) (j := j) _ rs hr ..) framed [hU, hΛ, hs]
    with v m ⟨hmem, hout, hf⟩
  wram_exec * [h1]
  have haddr : j + j + x.regs descriptors = x.regs descriptors + 2 * j := by omega
  wram_simp [haddr, hout]
  refine ⟨by ram_keep hmem, fun b hb hb0 hb1 => ?_⟩
  wram_simp [hb0, hb1]
  exact hf b fun hfp => by simp only [Block.mem_footprint, Block.Owns] at hfp; omega

end Cslib.Algorithms.WordRAM.ThreeSum.Frontend.Arrays

end
