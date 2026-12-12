/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Yates
public import CslibFrontier.Computability.WordRAM.Notation
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Algorithms.SAT.F2PolySystemSAT.Basic
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# In-Place Word-RAM `𝔽₂` Fast Möbius Transform Subroutine

Parametric in-place `𝔽₂` Fast Möbius / Zeta Transform (`f2FmtSub`) on `Cslib.WordRAM`
(`Code .standard r`). Given an `11`-tuple of distinct registers holding `0`, `1`, a table base
address `base`, the table length `2 ^ k`, and seven scratch registers, `f2FmtSub` transforms any
`0/1` table `t : Vector (ZMod 2) (2 ^ k)` stored at `[base, base + 2 ^ k)` in place to
`Yates.zeta t` within `15 * k * 2 ^ k + 3` instructions.

## Main definitions

* `Cslib.Algorithms.SAT.LptwyInternal.f2FmtSub`: register-parametric in-place `𝔽₂` butterfly
  subroutine on `Code .standard`.
* `Cslib.Algorithms.SAT.LptwyInternal.FmtSlicePost`: `Prop`-valued completed-table memory and
  framing structure for `f2FmtSub_spec`.

## Main results

* `Cslib.Algorithms.SAT.LptwyInternal.f2FmtSub_spec`: exact correctness and `O((k + 1) * 2 ^ k)`
  instruction bound for `f2FmtSub`, with full memory and register framing.

## Implementation notes

* Over `ZMod 2`, coordinate-wise addition in `Yates.pass 1 i` is bitwise XOR (`^^^`) on `.val`,
  avoiding modular reductions and keeping every intermediate word within `base + 2 ^ k + 1`.
* This module is imported privately by `WordRAMEval`, `WordRAMSubroutines`, and `WordRAMProgram`,
  keeping internal Word-RAM code and framing structures out of the public API of
  `CslibFrontier.Algorithms.SAT.F2PolySystemSAT`.

## References

* [A. Björklund, T. Husfeldt, M. Koivisto, *Set Partitioning via
  Inclusion–Exclusion*][BjorklundHusfeldtKoivisto2009]
-/

public section

namespace Cslib.Algorithms.SAT.LptwyInternal

open Cslib Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Yates Cslib.WordRAM

/-! ### Bitwise, Register, and Butterfly Helpers -/

/-- Any `ZMod 2` XOR fits in word width `w` whenever `1` fits. -/
theorem fits_zmod2_xor {w : ℕ} (a b : ZMod 2) (h1 : Fits w 1) : Fits w (a.val ^^^ b.val) := by
  rw [← zmod2_val_add_eq_xor]
  fits [zmod2_val_le_one (a + b)]

/-- Writing a register at index `reg` preserves every lower-numbered register `i < reg`. -/
theorem set_regs_of_lt {r : ℕ} {s : Data r} {reg i : Fin r} {v : ℕ}
    (h : i.val < reg.val) : (s.set reg v).regs i = s.regs i :=
  (Data.set_regs s reg v).symm ▸ Function.update_of_ne (fun heq => Nat.lt_irrefl _ (heq ▸ h)) _ _

private theorem zmod2_yates_pass_getElem {k : ℕ} (i : Fin k) (t : Vector (ZMod 2) (2 ^ k))
    (idx : ℕ) (hidx : idx < 2 ^ k) :
    (Yates.pass (1 : ℕ) i t)[idx] =
      if idx.testBit i.val then
        t[idx] + t[idx ^^^ 2 ^ i.val]'(Nat.xor_lt_two_pow hidx
          (Nat.pow_lt_pow_right (by decide) i.isLt))
      else t[idx] := by
  simp only [Yates.pass, Vector.getElem_ofFn, one_smul]

private theorem foldl_pass_take_succ {k : ℕ} (t : Vector (ZMod 2) (2 ^ k)) (i : ℕ) (hi : i < k) :
    ((List.finRange k).take (i + 1)).foldl (fun acc c => Yates.pass (1 : ℕ) c acc) t =
      Yates.pass (1 : ℕ) ⟨i, hi⟩
        (((List.finRange k).take i).foldl (fun acc c => Yates.pass (1 : ℕ) c acc) t) := by
  have hlen : i < (List.finRange k).length := by
    simp only [List.length_finRange]
    exact hi
  have htake : (List.finRange k).take (i + 1) = (List.finRange k).take i ++ [⟨i, hi⟩] := by
    rw [List.take_succ_eq_append_getElem hlen]
    simp only [List.getElem_finRange, Fin.cast_mk]
  rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem nodup_ne_at {α : Type*} {L : List α} (hnd : L.Nodup)
    {i j : ℕ} {a b : α} (hi : L[i]? = some a) (hj : L[j]? = some b) (hij : i ≠ j) : a ≠ b := by
  have hget {k : ℕ} {x : α} (hk : L[k]? = some x) : ∃ h : k < L.length, L[k]'h = x := by
    by_cases h : k < L.length
    · rw [List.getElem?_eq_getElem h] at hk
      exact ⟨h, Option.some.inj hk⟩
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hk
      cases hk
  obtain ⟨hi', rfl⟩ := hget hi
  obtain ⟨hj', rfl⟩ := hget hj
  exact fun heq => hij (hnd.getElem_inj_iff.mp heq)

private theorem nodup_notMem_drop {α : Type*} {L : List α} (hnd : L.Nodup)
    {m p : ℕ} {a : α} (hp : p < m) (ha : L[p]? = some a) : a ∉ L.drop m := by
  intro hmem
  obtain ⟨q, hq, hget⟩ := List.getElem_of_mem hmem
  rw [List.getElem_drop] at hget
  have hq' : m + q < L.length := by
    rw [List.length_drop] at hq
    omega
  exact nodup_ne_at hnd ha (by rw [List.getElem?_eq_getElem hq', hget]) (by omega) rfl

/-! ### In-Place `𝔽₂` Butterfly Program and Framing Structures -/

/-- Inner butterfly body of `f2FmtSub` (8 instructions per pair). -/
@[expose] def f2FmtInnerBody {r : ℕ}
    (one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal : Fin r) : Code .standard r := ram[
  loAddr ← blkReg + jReg;
  loAddr ← baseReg + loAddr;
  hiAddr ← loAddr + stepReg;
  aVal ← *loAddr;
  bVal ← *hiAddr;
  bVal ← bVal ^^^ aVal;
  *hiAddr ← bVal;
  jReg ← jReg + one ]

/-- Middle butterfly loop body of `f2FmtSub` (one `2 * step` aligned block). -/
@[expose] def f2FmtMidBody {r : ℕ}
    (zero one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal : Fin r) :
    Code .standard r := ram[
  jReg ← zero;
  ⟪.loop (.lt jReg stepReg)
    (f2FmtInnerBody one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal)⟫;
  blkReg ← blkReg + stepReg;
  blkReg ← blkReg + stepReg ]

/-- Outer butterfly loop body of `f2FmtSub` (one coordinate pass `step = 2 ^ i`). -/
@[expose] def f2FmtOuterBody {r : ℕ}
    (zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal : Fin r) :
    Code .standard r := ram[
  blkReg ← zero;
  ⟪.loop (.lt blkReg powNReg)
    (f2FmtMidBody zero one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal)⟫;
  stepReg ← stepReg + stepReg ]

/-- Reusable parametric in-place `𝔽₂` Fast Möbius Transform subroutine on `Code .standard`.
Given `regs zero = 0`, `regs one = 1`, `regs baseReg = base`, `regs powNReg = 2 ^ k`, transforms
the `0/1` table `t` stored at `[base, base + 2 ^ k)` in place to `Yates.zeta t` in at most
`15 * k * 2 ^ k + 3` instructions. -/
@[expose] def f2FmtSub {r : ℕ}
    (zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal : Fin r) :
    Code .standard r := ram[
  stepReg ← one;
  ⟪.loop (.lt stepReg powNReg)
    (f2FmtOuterBody zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal)⟫ ]

/-- Partial-pass memory invariant during coordinate pass `i`: every even index (`bit i = 0`) still
holds `t`, while odd indices (`bit i = 1`) hold `Yates.pass 1 ⟨i, hi⟩ t` strictly below `bound`
and `t` from `bound` onward. -/
private structure FmtPassMem {k i : ℕ} (hi : i < k) (base bound : ℕ)
    (t : Vector (ZMod 2) (2 ^ k)) (mem : ℕ → ℕ) : Prop where
  /-- Indices with bit `i` clear remain untouched throughout pass `i`. -/
  lo : ∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = false →
    mem (base + idx) = (t[idx]).val
  /-- Indices with bit `i` set are updated strictly below `bound` and untouched at `≥ bound`. -/
  hi_split : ∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = true →
    mem (base + idx) =
      if idx < bound then ((Yates.pass (1 : ℕ) ⟨i, hi⟩ t)[idx]).val else (t[idx]).val

/-- Combined partial-pass memory, outside-slice memory framing, and register framing between initial
state `x` and state `y`. -/
private structure FmtPassPost {r k i : ℕ} (hi : i < k) (base bound : ℕ)
    (t : Vector (ZMod 2) (2 ^ k)) (modified : List (Fin r)) (x y : Data r) : Prop where
  /-- Current partial-pass memory state at `[base, base + 2 ^ k)`. -/
  pass_mem : FmtPassMem hi base bound t y.mem
  /-- Memory outside `[base, base + 2 ^ k)` is preserved from `x`. -/
  mem_outside : ∀ a, ¬(base ≤ a ∧ a < base + 2 ^ k) → y.mem a = x.mem a
  /-- Registers outside `modified` are preserved from `x`. -/
  regs_preserved : ∀ reg : Fin r, reg ∉ modified → y.regs reg = x.regs reg

/-- Completed-table memory and framing postcondition: `[base, base + 2 ^ k)` holds `t`, memory
outside the slice is unchanged from `x`, and registers outside `modified` are preserved. -/
structure FmtSlicePost {r k : ℕ} (base : ℕ)
    (t : Vector (ZMod 2) (2 ^ k)) (modified : List (Fin r)) (x y : Data r) : Prop where
  /-- Table entries stored at `[base, base + 2 ^ k)` match `t`. -/
  mem_table : ∀ (idx : ℕ) (hidx : idx < 2 ^ k), y.mem (base + idx) = (t[idx]).val
  /-- Memory outside `[base, base + 2 ^ k)` is preserved from `x`. -/
  mem_outside : ∀ a, ¬(base ≤ a ∧ a < base + 2 ^ k) → y.mem a = x.mem a
  /-- Registers outside `modified` are preserved from `x`. -/
  regs_preserved : ∀ reg : Fin r, reg ∉ modified → y.regs reg = x.regs reg

/-! ### Butterfly Loop Specifications -/

section ButterflySpecs

variable {r w k i base : ℕ}
variable {zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal : Fin r}

private theorem f2FmtInnerBody_spec {q j : ℕ}
    (hnd : [zero, one, baseReg, powNReg, stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal].Nodup)
    (hi : i < k) (hq : 2 * q * 2 ^ i + 2 * 2 ^ i ≤ 2 ^ k) (hjlt : j < 2 ^ i)
    (t : Vector (ZMod 2) (2 ^ k)) (y : Data r)
    (h1 : y.regs one = 1) (hb : y.regs baseReg = base)
    (hs : y.regs stepReg = 2 ^ i) (hbl : y.regs blkReg = 2 ^ i * (2 * q)) (hj : y.regs jReg = j)
    (hpm : FmtPassMem hi base (2 ^ i * (2 * q + 1) + j) t y.mem)
    (hfit : Fits w (base + 2 ^ k + 1)) :
    ∃ y', ExecWithin w
        (f2FmtInnerBody one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal) y y' 8 ∧
      y'.regs jReg = j + 1 ∧
      FmtPassPost hi base (2 ^ i * (2 * q + 1) + (j + 1)) t [jReg, loAddr, hiAddr, aVal, bVal]
        y y' := by
  have hne := @nodup_ne_at _ _ hnd
  set loIdx := 2 ^ i * (2 * q) + j
  set hiIdx := loIdx + 2 ^ i
  have hhi_eq : hiIdx = 2 ^ i * (2 * q + 1) + j := by
    dsimp only [hiIdx, loIdx]
    ring
  have hmul_comm : 2 * q * 2 ^ i = 2 ^ i * (2 * q) := by ring
  have hlo_lt : loIdx < 2 ^ k := by omega
  have hhi_lt : hiIdx < 2 ^ k := by omega
  have hhi_bit : hiIdx.testBit i = true :=
    hhi_eq ▸ by simpa using (Yates.testBit_even_odd_block (q := q) hjlt i).2
  have hlo_mem : y.mem (base + loIdx) = (t[loIdx]).val :=
    hpm.lo loIdx hlo_lt (by simpa using (Yates.testBit_even_odd_block (q := q) hjlt i).1)
  have hhi_mem : y.mem (base + hiIdx) = (t[hiIdx]).val := by
    rw [hpm.hi_split hiIdx hhi_lt hhi_bit, ite_eq_right (by omega)]
  -- The XOR update matches `Yates.pass 1 ⟨i, hi⟩ t` at `hiIdx`.
  have hxor_val : (t[hiIdx]).val ^^^ (t[loIdx]).val =
      ((Yates.pass (1 : ℕ) ⟨i, hi⟩ t)[hiIdx]).val := by
    rw [← zmod2_val_add_eq_xor, zmod2_yates_pass_getElem ⟨i, hi⟩ t hiIdx hhi_lt,
      ite_eq_left hhi_bit]
    have hxor_idx : hiIdx ^^^ 2 ^ i = loIdx := hhi_eq ▸ Yates.xor_two_pow_of_block hjlt
    congr 1
    simp only [hxor_idx]
  have hxor_fit : Fits w (t[hiIdx].val ^^^ t[loIdx].val) :=
    fits_zmod2_xor t[hiIdx] t[loIdx] (by fits)
  have hne_ab : aVal ≠ bVal := hne (i := 9) (j := 10) rfl rfl (by decide)
  have hne_lo_hi : loAddr ≠ hiAddr := hne (i := 7) (j := 8) rfl rfl (by decide)
  have hne_hi_a : hiAddr ≠ aVal := hne (i := 8) (j := 9) rfl rfl (by decide)
  have hne_hi_b : hiAddr ≠ bVal := hne (i := 8) (j := 10) rfl rfl (by decide)
  have hne_j_lo : jReg ≠ loAddr := hne (i := 6) (j := 7) rfl rfl (by decide)
  have hne_j_hi : jReg ≠ hiAddr := hne (i := 6) (j := 8) rfl rfl (by decide)
  have hne_j_a : jReg ≠ aVal := hne (i := 6) (j := 9) rfl rfl (by decide)
  have hne_j_b : jReg ≠ bVal := hne (i := 6) (j := 10) rfl rfl (by decide)
  have hne_1_lo : one ≠ loAddr := hne (i := 1) (j := 7) rfl rfl (by decide)
  have hne_1_hi : one ≠ hiAddr := hne (i := 1) (j := 8) rfl rfl (by decide)
  have hne_1_a : one ≠ aVal := hne (i := 1) (j := 9) rfl rfl (by decide)
  have hne_1_b : one ≠ bVal := hne (i := 1) (j := 10) rfl rfl (by decide)
  have hne_b_lo : baseReg ≠ loAddr := hne (i := 2) (j := 7) rfl rfl (by decide)
  have hne_s_lo : stepReg ≠ loAddr := hne (i := 4) (j := 7) rfl rfl (by decide)
  have hbase_hi : base + loIdx + 2 ^ i = base + hiIdx := by
    dsimp only [hiIdx]
    omega
  -- Symbolically execute the 8 butterfly instructions.
  wram_exec (disch := first | assumption | fits | omega)
    [f2FmtInnerBody, hj, h1, hb, hs, hbl,
      show base + (2 ^ i * (2 * q) + j) = base + loIdx from rfl,
      hbase_hi, hlo_mem, hhi_mem]
  refine ⟨by simp only [Data.set_regs, Data.write_regs, Function.update_self],
    ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · intro idx hidx hbit
    have hne' : base + idx ≠ base + hiIdx := fun heq => by
      have hidx_eq := Nat.add_left_cancel heq
      rw [hidx_eq, hhi_bit] at hbit
      exact Bool.false_ne_true hbit.symm
    simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne']
    exact hpm.lo idx hidx hbit
  · intro idx hidx hbit
    simp only [Data.set_mem, Data.write_mem]
    by_cases heq : idx = hiIdx
    · subst heq
      rw [Function.update_self, hxor_val, ite_eq_left (by omega)]
    · rw [Function.update_of_ne (fun h => heq (Nat.add_left_cancel h)), hpm.hi_split idx hidx hbit]
      have hlt_iff : idx < 2 ^ i * (2 * q + 1) + j ↔ idx < 2 ^ i * (2 * q + 1) + (j + 1) := by
        omega
      simp only [hlt_iff]
  · intro a ha
    simp only [Data.set_mem, Data.write_mem, Function.update_of_ne (by omega : a ≠ base + hiIdx)]
  · intro reg hnotmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotmem
    obtain ⟨hnj, hnlo, hnhi, hna, hnb⟩ := hnotmem
    update_simp

private theorem f2FmtInner_spec {q : ℕ}
    (hnd : [zero, one, baseReg, powNReg, stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal].Nodup)
    (hi : i < k) (hq : 2 * q * 2 ^ i + 2 * 2 ^ i ≤ 2 ^ k)
    (t : Vector (ZMod 2) (2 ^ k)) (x : Data r)
    (ho : x.regs one = 1) (hbase : x.regs baseReg = base)
    (hstep : x.regs stepReg = 2 ^ i) (hblk : x.regs blkReg = 2 ^ i * (2 * q))
    (hj0 : x.regs jReg = 0)
    (hpm : FmtPassMem hi base (2 ^ i * (2 * q)) t x.mem)
    (hfit : Fits w (base + 2 ^ k + 1)) :
    ∃ y, ExecWithin w
        (.loop (.lt jReg stepReg)
          (f2FmtInnerBody one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal))
        x y (10 * 2 ^ i + 2) ∧
      FmtPassPost hi base (2 ^ i * (2 * (q + 1))) t [jReg, loAddr, hiAddr, aVal, bVal] x y := by
  let P (j : ℕ) (y : Data r) : Prop :=
    FmtPassPost hi base (2 ^ i * (2 * q + 1) + j) t [jReg, loAddr, hiAddr, aVal, bVal] x y
  -- No odd index lies in `[2 ^ i * (2 * q), 2 ^ i * (2 * q + 1))`, so the initial invariant holds.
  have hP0 : P (x.regs jReg) x := by
    rw [hj0]
    refine ⟨⟨hpm.lo, fun idx hidx hbit => ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [hpm.hi_split idx hidx hbit]
    have hiff : idx < 2 ^ i * (2 * q) ↔ idx < 2 ^ i * (2 * q + 1) + 0 := by
      have hexp : 2 ^ i * (2 * q + 1) = 2 ^ i * (2 * q) + 2 ^ i := by ring
      refine ⟨fun h => by omega, fun h => by_contra fun hge => ?_⟩
      have hbf : (2 ^ i * (2 * q) + (idx - 2 ^ i * (2 * q))).testBit i = false := by
        simpa using (Yates.testBit_even_odd_block (i := i) (q := q)
          (j := idx - 2 ^ i * (2 * q)) (by omega) i).1
      have hidx_eq : 2 ^ i * (2 * q) + (idx - 2 ^ i * (2 * q)) = idx := by omega
      rw [hidx_eq, hbit] at hbf
      exact Bool.false_ne_true hbf.symm
    simp only [hiff]
  have hstart : x.regs jReg ≤ 2 ^ i := by
    rw [hj0]
    exact Nat.zero_le _
  obtain ⟨y, hy, hPy, _⟩ :=
    ExecWithin.loop_count (B := .standard) (w := w) (N := 2 ^ i) (T := 8) P
      (fun y hP => (hP.regs_preserved stepReg (nodup_notMem_drop hnd (m := 6) (p := 4)
        (by decide) rfl)).trans hstep)
      (fun y hP hjlt => by
        obtain ⟨y', hy', hj', hP'⟩ :=
          f2FmtInnerBody_spec hnd hi hq hjlt t y
            ((hP.regs_preserved one (nodup_notMem_drop hnd (m := 6) (p := 1)
              (by decide) rfl)).trans ho)
            ((hP.regs_preserved baseReg (nodup_notMem_drop hnd (m := 6) (p := 2)
              (by decide) rfl)).trans hbase)
            ((hP.regs_preserved stepReg (nodup_notMem_drop hnd (m := 6) (p := 4)
              (by decide) rfl)).trans hstep)
            ((hP.regs_preserved blkReg (nodup_notMem_drop hnd (m := 6) (p := 5)
              (by decide) rfl)).trans hblk)
            rfl hP.pass_mem hfit
        exact ⟨y', hy',
          ⟨hP'.pass_mem,
            fun a ha => (hP'.mem_outside a ha).trans (hP.mem_outside a ha),
            fun reg hr => (hP'.regs_preserved reg hr).trans (hP.regs_preserved reg hr)⟩,
          hj'⟩)
      hstart hP0
  have hcost : (2 ^ i - x.regs jReg) * (8 + 2) + 2 ≤ 10 * 2 ^ i + 2 := by
    rw [hj0]
    omega
  have hbound_eq : 2 ^ i * (2 * q + 1) + 2 ^ i = 2 ^ i * (2 * (q + 1)) := by ring
  refine ⟨y, hy.mono hcost, ⟨⟨hPy.pass_mem.lo, fun idx hidx hbit => ?_⟩,
    hPy.mem_outside, hPy.regs_preserved⟩⟩
  rw [hPy.pass_mem.hi_split idx hidx hbit, hbound_eq]

private theorem f2FmtMidBody_spec {q : ℕ}
    (hnd : [zero, one, baseReg, powNReg, stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal].Nodup)
    (hi : i < k) (hq : 2 * q * 2 ^ i + 2 * 2 ^ i ≤ 2 ^ k)
    (t : Vector (ZMod 2) (2 ^ k)) (s : Data r)
    (hz : s.regs zero = 0) (ho : s.regs one = 1) (hbase : s.regs baseReg = base)
    (hstep : s.regs stepReg = 2 ^ i) (hblk : s.regs blkReg = 2 ^ i * (2 * q))
    (hpm : FmtPassMem hi base (2 ^ i * (2 * q)) t s.mem)
    (hfit : Fits w (base + 2 ^ k + 1)) :
    ∃ s3, ExecWithin w
        (f2FmtMidBody zero one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal)
        s s3 (10 * 2 ^ i + 5) ∧
      s3.regs blkReg = 2 ^ i * (2 * (q + 1)) ∧
      FmtPassPost hi base (2 ^ i * (2 * (q + 1))) t
        [blkReg, jReg, loAddr, hiAddr, aVal, bVal] s s3 := by
  have hne := @nodup_ne_at _ _ hnd
  have hmul_c : 2 * q * 2 ^ i = 2 ^ i * (2 * q) := by ring
  wram_exec [f2FmtMidBody, hz]
  refine WP.of_spec (f2FmtInner_spec hnd hi hq t _
      (by
        rw [Data.set_regs, Function.update_of_ne (hne (i := 1) (j := 6) rfl rfl (by decide)), ho])
      (by
        rw [Data.set_regs, Function.update_of_ne (hne (i := 2) (j := 6) rfl rfl (by decide)),
          hbase])
      (by
        rw [Data.set_regs, Function.update_of_ne (hne (i := 4) (j := 6) rfl rfl (by decide)),
          hstep])
      (by
        rw [Data.set_regs, Function.update_of_ne (hne (i := 5) (j := 6) rfl rfl (by decide)), hblk])
      (by rw [Data.set_regs, Function.update_self]) hpm hfit)
    fun s2 hs2 => ?_
  have hblk_s2 : s2.regs blkReg = 2 ^ i * (2 * q) :=
    (hs2.regs_preserved blkReg (nodup_notMem_drop hnd (m := 6) (p := 5) (by decide) rfl)).trans (by
      rw [Data.set_regs, Function.update_of_ne (hne (i := 5) (j := 6) rfl rfl (by decide)), hblk])
  have hstep_s2 : s2.regs stepReg = 2 ^ i :=
    (hs2.regs_preserved stepReg (nodup_notMem_drop hnd (m := 6) (p := 4) (by decide) rfl)).trans (by
      rw [Data.set_regs, Function.update_of_ne (hne (i := 4) (j := 6) rfl rfl (by decide)), hstep])
  have hne_sb : stepReg ≠ blkReg := hne (i := 4) (j := 5) rfl rfl (by decide)
  wram_exec (disch := first | assumption | fits | omega) [hblk_s2, hstep_s2]
  refine ⟨?_, ⟨hs2.pass_mem, hs2.mem_outside, fun reg hnotmem => ?_⟩⟩
  · rw [Data.set_regs, Function.update_self]
    ring
  · rw [List.mem_cons, not_or] at hnotmem
    obtain ⟨hnblk, hrest⟩ := hnotmem
    simp only [Data.set_regs, Function.update_of_ne hnblk]
    refine (hs2.regs_preserved reg hrest).trans ?_
    rw [List.mem_cons, not_or] at hrest
    rw [Data.set_regs, Function.update_of_ne hrest.left]

private theorem f2FmtMidLoop_spec
    (hnd : [zero, one, baseReg, powNReg, stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal].Nodup)
    (hi : i < k) (t : Vector (ZMod 2) (2 ^ k)) (x : Data r)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hbase : x.regs baseReg = base)
    (hpow : x.regs powNReg = 2 ^ k) (hstep : x.regs stepReg = 2 ^ i)
    (hfit : Fits w (base + 2 ^ k + 1)) :
    ∀ (rem q : ℕ) (s : Data r),
      q + rem = 2 ^ (k - 1 - i) →
      s.regs blkReg = 2 ^ i * (2 * q) →
      FmtPassPost hi base (2 ^ i * (2 * q)) t
        [blkReg, jReg, loAddr, hiAddr, aVal, bVal] x s →
      ∃ y, ExecWithin w
          (.loop (.lt blkReg powNReg)
            (f2FmtMidBody zero one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal))
          s y (rem * (10 * 2 ^ i + 7) + 2) ∧
        FmtSlicePost base (Yates.pass (1 : ℕ) ⟨i, hi⟩ t)
          [blkReg, jReg, loAddr, hiAddr, aVal, bVal] x y := by
  set Q := 2 ^ (k - 1 - i)
  have hQ_eq : Q * (2 * 2 ^ i) = 2 ^ k := by
    dsimp only [Q]
    rw [mul_comm 2 (2 ^ i), ← mul_assoc, ← pow_add, ← pow_succ]
    congr 1
    omega
  intro rem
  induction rem with
  | zero =>
    intro q s hq hblk hPs
    have hqQ : q = Q := by omega
    have hpow_s : s.regs powNReg = 2 ^ k :=
      (hPs.regs_preserved powNReg (nodup_notMem_drop hnd (m := 5) (p := 3)
        (by decide) rfl)).trans hpow
    have hblk_eq : s.regs blkReg = 2 ^ k := by
      rw [hblk, hqQ]
      linarith [hQ_eq]
    have hcond : ¬(Cond.lt blkReg powNReg).Holds s := by
      rw [Cond.holds_lt, hblk_eq, hpow_s]
      exact lt_irrefl _
    refine ⟨s, (ExecWithin.loop_exit hcond).mono (by omega),
      ⟨fun idx hidx => ?_, hPs.mem_outside, hPs.regs_preserved⟩⟩
    by_cases hbit : idx.testBit i = true
    · have hlt_bound : idx < 2 ^ i * (2 * q) := by
        rw [hqQ]
        linarith [hQ_eq]
      rw [hPs.pass_mem.hi_split idx hidx hbit, ite_eq_left hlt_bound]
    · rw [hPs.pass_mem.lo idx hidx (Bool.eq_false_iff.mpr hbit),
        zmod2_yates_pass_getElem ⟨i, hi⟩ t idx hidx, ite_eq_right hbit]
  | succ rem ih =>
    intro q s hq hblk hPs
    have hq_le : 2 * q * 2 ^ i + 2 * 2 ^ i ≤ 2 ^ k := by
      have hmul := Nat.mul_le_mul_right (2 * 2 ^ i) (show q + 1 ≤ Q by omega)
      linarith [hQ_eq]
    have hmul_c : 2 * q * 2 ^ i = 2 ^ i * (2 * q) := by ring
    have hpow_s : s.regs powNReg = 2 ^ k :=
      (hPs.regs_preserved powNReg (nodup_notMem_drop hnd (m := 5) (p := 3)
        (by decide) rfl)).trans hpow
    have hcond : (Cond.lt blkReg powNReg).Holds s := by
      have hpos : 0 < 2 ^ i := by positivity
      rw [Cond.holds_lt, hblk, hpow_s]
      omega
    obtain ⟨s3, hs3_exec, hs3_blk, hs3_post⟩ :=
      f2FmtMidBody_spec hnd hi hq_le t s
        ((hPs.regs_preserved zero (nodup_notMem_drop hnd (m := 5) (p := 0)
          (by decide) rfl)).trans hz)
        ((hPs.regs_preserved one (nodup_notMem_drop hnd (m := 5) (p := 1)
          (by decide) rfl)).trans ho)
        ((hPs.regs_preserved baseReg (nodup_notMem_drop hnd (m := 5) (p := 2)
          (by decide) rfl)).trans hbase)
        ((hPs.regs_preserved stepReg (nodup_notMem_drop hnd (m := 5) (p := 4)
          (by decide) rfl)).trans hstep)
        hblk hPs.pass_mem hfit
    obtain ⟨y, hy_exec, hy_post⟩ :=
      ih (q + 1) s3 (by omega) hs3_blk
        ⟨hs3_post.pass_mem,
          fun a ha => (hs3_post.mem_outside a ha).trans (hPs.mem_outside a ha),
          fun reg hr => (hs3_post.regs_preserved reg hr).trans (hPs.regs_preserved reg hr)⟩
    have hcost : (10 * 2 ^ i + 5) + (rem * (10 * 2 ^ i + 7) + 2) + 2 ≤
        (rem + 1) * (10 * 2 ^ i + 7) + 2 := by
      ring_nf
      omega
    exact ⟨y, (ExecWithin.loop_iter hcond hs3_exec hy_exec).mono hcost, hy_post⟩

private theorem f2FmtMid_spec
    (hnd : [zero, one, baseReg, powNReg, stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal].Nodup)
    (hi : i < k) (t : Vector (ZMod 2) (2 ^ k)) (x : Data r)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hbase : x.regs baseReg = base)
    (hpow : x.regs powNReg = 2 ^ k) (hstep : x.regs stepReg = 2 ^ i) (hblk0 : x.regs blkReg = 0)
    (hmem : ∀ (idx : ℕ) (hidx : idx < 2 ^ k), x.mem (base + idx) = (t[idx]).val)
    (hfit : Fits w (base + 2 ^ k + 1)) :
    ∃ y, ExecWithin w
        (.loop (.lt blkReg powNReg)
          (f2FmtMidBody zero one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal))
        x y (12 * 2 ^ k + 2) ∧
      FmtSlicePost base (Yates.pass (1 : ℕ) ⟨i, hi⟩ t)
        [blkReg, jReg, loAddr, hiAddr, aVal, bVal] x y := by
  set Q := 2 ^ (k - 1 - i)
  have hQ_eq : Q * (2 * 2 ^ i) = 2 ^ k := by
    dsimp only [Q]
    rw [mul_comm 2 (2 ^ i), ← mul_assoc, ← pow_add, ← pow_succ]
    congr 1
    omega
  obtain ⟨y, hy_exec, hy_post⟩ :=
    f2FmtMidLoop_spec hnd hi t x hz ho hbase hpow hstep hfit Q 0 x (by omega)
      (by simp only [hblk0, mul_zero])
      ⟨⟨fun idx hidx _ => hmem idx hidx,
        fun idx hidx _ => by simp only [mul_zero, Nat.not_lt_zero, ↓reduceIte, hmem idx hidx]⟩,
        fun _ _ => rfl, fun _ _ => rfl⟩
  have hQ_le : Q ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨y, hy_exec.mono (by nlinarith [hQ_eq]), hy_post⟩

private theorem f2FmtOuterBody_spec
    (hnd : [zero, one, baseReg, powNReg, stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal].Nodup)
    (hilt : i < k) (t : Vector (ZMod 2) (2 ^ k)) (s : Data r)
    (hz : s.regs zero = 0) (ho : s.regs one = 1) (hbase : s.regs baseReg = base)
    (hpow : s.regs powNReg = 2 ^ k) (hstep : s.regs stepReg = 2 ^ i)
    (hms : ∀ (idx : ℕ) (hidx : idx < 2 ^ k), s.mem (base + idx) =
      ((((List.finRange k).take i).foldl (fun acc c => Yates.pass (1 : ℕ) c acc) t)[idx]).val)
    (hfit : Fits w (base + 2 ^ k + 1)) :
    ∃ s3, ExecWithin w
        (f2FmtOuterBody zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal)
        s s3 (12 * 2 ^ k + 4) ∧
      s3.regs stepReg = 2 ^ (i + 1) ∧
      FmtSlicePost base
        (((List.finRange k).take (i + 1)).foldl (fun acc c => Yates.pass (1 : ℕ) c acc) t)
        [stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal] s s3 := by
  have hne := @nodup_ne_at _ _ hnd
  wram_exec [f2FmtOuterBody, hz]
  have hupd {reg : Fin r} {p : ℕ} (hp : p < 5) (hr : [zero, one, baseReg, powNReg, stepReg,
      blkReg, jReg, loAddr, hiAddr, aVal, bVal][p]? = some reg) :
      (s.set blkReg 0).regs reg = s.regs reg :=
    (Data.set_regs s blkReg 0).symm ▸
      Function.update_of_ne (hne (j := 5) hr rfl (by omega)) _ _
  refine WP.of_spec (f2FmtMid_spec hnd hilt
      (((List.finRange k).take i).foldl (fun acc c => Yates.pass (1 : ℕ) c acc) t) _
      ((hupd (p := 0) (by decide) rfl).trans hz)
      ((hupd (p := 1) (by decide) rfl).trans ho)
      ((hupd (p := 2) (by decide) rfl).trans hbase)
      ((hupd (p := 3) (by decide) rfl).trans hpow)
      ((hupd (p := 4) (by decide) rfl).trans hstep)
      (by rw [Data.set_regs, Function.update_self]) hms hfit)
    fun s2 hs2 => ?_
  have hstep_s2 : s2.regs stepReg = 2 ^ i :=
    (hs2.regs_preserved stepReg (nodup_notMem_drop hnd (m := 5) (p := 4) (by decide) rfl)).trans
      ((hupd (p := 4) (by decide) rfl).trans hstep)
  have hle : 2 ^ i + 2 ^ i ≤ 2 ^ k := by
    rw [← Nat.two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  wram_exec (disch := first | assumption | fits | omega) [hstep_s2]
  refine ⟨?_, ⟨fun idx hidx => ?_, hs2.mem_outside, fun reg hnotmem => ?_⟩⟩
  · rw [Data.set_regs, Function.update_self, pow_succ]
    omega
  · rw [foldl_pass_take_succ t i hilt]
    exact hs2.mem_table idx hidx
  · rw [List.mem_cons, not_or] at hnotmem
    obtain ⟨hnstep, hrest⟩ := hnotmem
    rw [Data.set_regs, Function.update_of_ne hnstep]
    refine (hs2.regs_preserved reg hrest).trans ?_
    rw [List.mem_cons, not_or] at hrest
    rw [Data.set_regs, Function.update_of_ne hrest.left]

private theorem f2FmtOuterLoop_spec
    (hnd : [zero, one, baseReg, powNReg, stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal].Nodup)
    (t : Vector (ZMod 2) (2 ^ k)) (x : Data r)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hbase : x.regs baseReg = base) (hpow : x.regs powNReg = 2 ^ k)
    (hfit : Fits w (base + 2 ^ k + 1)) :
    ∀ (rem i : ℕ) (s : Data r),
      i + rem = k → s.regs stepReg = 2 ^ i →
      FmtSlicePost base
        (((List.finRange k).take i).foldl (fun acc c => Yates.pass (1 : ℕ) c acc) t)
        [stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal] x s →
      ∃ y, ExecWithin w (.loop (.lt stepReg powNReg)
          (f2FmtOuterBody zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal))
          s y (rem * (12 * 2 ^ k + 6) + 2) ∧
        FmtSlicePost base (Yates.zeta t)
          [stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal] x y := by
  intro rem
  induction rem with
  | zero =>
    intro i s hi hstep hPs
    have hik : i = k := by omega
    have hpow_s : s.regs powNReg = 2 ^ k :=
      (hPs.regs_preserved powNReg (nodup_notMem_drop hnd (m := 4) (p := 3)
        (by decide) rfl)).trans hpow
    have hcond : ¬(Cond.lt stepReg powNReg).Holds s := by
      rw [Cond.holds_lt, hstep, hik, hpow_s]
      exact lt_irrefl _
    refine ⟨s, (ExecWithin.loop_exit hcond).mono (by omega),
      ⟨fun idx hidx => ?_, hPs.mem_outside, hPs.regs_preserved⟩⟩
    have hlen : (List.finRange k).length ≤ k := by
      simp only [List.length_finRange]
      exact le_rfl
    rw [hPs.mem_table idx hidx, hik, List.take_of_length_le hlen]
    rfl
  | succ rem ih =>
    intro i s hi hstep hPs
    have hilt : i < k := by omega
    have hpow_s : s.regs powNReg = 2 ^ k :=
      (hPs.regs_preserved powNReg (nodup_notMem_drop hnd (m := 4) (p := 3)
        (by decide) rfl)).trans hpow
    have hcond : (Cond.lt stepReg powNReg).Holds s := by
      rw [Cond.holds_lt, hstep, hpow_s]
      exact Nat.pow_lt_pow_right (by decide) hilt
    obtain ⟨s3, hs3_exec, hs3_step, hs3_post⟩ :=
      f2FmtOuterBody_spec hnd hilt t s
        ((hPs.regs_preserved zero (nodup_notMem_drop hnd (m := 4) (p := 0)
          (by decide) rfl)).trans hz)
        ((hPs.regs_preserved one (nodup_notMem_drop hnd (m := 4) (p := 1)
          (by decide) rfl)).trans ho)
        ((hPs.regs_preserved baseReg (nodup_notMem_drop hnd (m := 4) (p := 2)
          (by decide) rfl)).trans hbase)
        hpow_s hstep hPs.mem_table hfit
    obtain ⟨y, hy_exec, hy_post⟩ :=
      ih (i + 1) s3 (by omega) hs3_step
        ⟨hs3_post.mem_table,
          fun a ha => (hs3_post.mem_outside a ha).trans (hPs.mem_outside a ha),
          fun reg hr => (hs3_post.regs_preserved reg hr).trans (hPs.regs_preserved reg hr)⟩
    have hcost : (12 * 2 ^ k + 4) + (rem * (12 * 2 ^ k + 6) + 2) + 2 ≤
        (rem + 1) * (12 * 2 ^ k + 6) + 2 := by
      ring_nf
      omega
    exact ⟨y, (ExecWithin.loop_iter hcond hs3_exec hy_exec).mono hcost, hy_post⟩

/-- **Exact Word-RAM specification of `f2FmtSub` (`O((k + 1) * 2 ^ k)` instructions):**
transforms `t : Vector (ZMod 2) (2 ^ k)` stored at `[base, base + 2 ^ k)` in place to
`Yates.zeta t` within `15 * k * 2 ^ k + 3` instructions, preserving memory outside
`[base, base + 2 ^ k)` and all registers outside `{stepReg, blkReg, jReg, loAddr, hiAddr, aVal,
bVal}`. -/
theorem f2FmtSub_spec
    (hnd : [zero, one, baseReg, powNReg, stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal].Nodup)
    (t : Vector (ZMod 2) (2 ^ k)) (x : Data r)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hbase : x.regs baseReg = base) (hpow : x.regs powNReg = 2 ^ k)
    (hmem : ∀ (idx : ℕ) (hidx : idx < 2 ^ k), x.mem (base + idx) = (t[idx]).val)
    (hfit : Fits w (base + 2 ^ k + 1)) :
    ∃ y, ExecWithin w
        (f2FmtSub zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal)
        x y (15 * k * 2 ^ k + 3) ∧
      FmtSlicePost base (Yates.zeta t)
        [stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal] x y := by
  wram_exec [f2FmtSub, ho]
  refine WP.of_spec (f2FmtOuterLoop_spec hnd t x hz ho hbase hpow hfit k 0 (x.set stepReg 1)
      (by omega) (by rw [Data.set_regs, Function.update_self, pow_zero])
      ⟨hmem, fun _ _ => rfl, fun reg hnotmem => by
        rw [List.mem_cons, not_or] at hnotmem
        rw [Data.set_regs, Function.update_of_ne hnotmem.left]⟩)
    fun y hy => ⟨?_, hy⟩
  cases k with
  | zero => omega
  | succ k' =>
    have hpow_ge := Nat.one_le_two_pow (n := k')
    rw [pow_succ]
    nlinarith

end ButterflySpecs

end Cslib.Algorithms.SAT.LptwyInternal
