/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Palindrome.Manacher
public import CslibFrontier.Computability.WordRAM.ListOutput

import CslibFrontier.Computability.WordRAM.Copy
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Manacher's Algorithm in Linear Time on the Word RAM

This module implements Manacher's algorithm (`[Manacher1975]`; all-centers formulation as in
`[ApostolicoBreslauerGalil1995]`, Section 1) as fixed `Basis.standard` word-RAM programs over word
arrays (`State.init xs`), proving linear `O(|xs|)` instruction bounds:

* `radiiCode` and `radiiProgram` compute the length-prefixed list of all `2 * |xs| + 1` maximal
  palindromic radii `(manacher xs.toArray).toList` at address `|xs| + 1` within `87 * |xs| + 16`
  instructions whenever `Fits w (3 * |xs| + 2)` and `InputFits w xs` hold.
* `longestCode` and `longestProgram` additionally scan the computed radii to locate
  `bestCenter xs` and `longestPalindromeSpan xs.toArray` in registers `(regl, regr)` and copy the
  factor to a length-prefixed block at address `3 * |xs| + 3`, returning `longestPalindrome xs`
  within `116 * |xs| + 37` instructions whenever `Fits w (4 * |xs| + 4)` and `InputFits w xs` hold.

Every mirror index computation, array read and write, character load and equality test, argmax
comparison, output copy, loop test, and final `halt` is charged by the machine semantics. The
linear bound for the main loop uses `WP.loop_potential` with potential
`11 * (|xs| - R) + 38 * (2 * |xs| + 1 - c)`, paying for each successful outward character match by
the strictly advancing right endpoint `R` of the furthest palindrome seen so far.

## Main definitions

* `Cslib.Algorithms.WordRAM.Manacher.Reg.regl`, `Reg.regr`, `Reg.out`: output span and
  array-header registers (`Fin 16`).
* `Cslib.Algorithms.WordRAM.Manacher.radiiCode`, `radiiProgram`: structured and flat programs
  computing all `2 * |xs| + 1` maximal palindromic radii.
* `Cslib.Algorithms.WordRAM.Manacher.longestCode`, `longestProgram`: structured and flat programs
  computing `longestPalindromeSpan xs.toArray` and `longestPalindrome xs`.

## Main results

* `Cslib.Algorithms.WordRAM.Manacher.radiiCode_exec`, `radiiProgram_computesListInTime`: all
  maximal palindromic radii in `87 * |xs| + 16` word-RAM instructions at widths fitting
  `3 * |xs| + 2`.
* `Cslib.Algorithms.WordRAM.Manacher.longestCode_exec`, `longestProgram_computesListInTime`:
  longest palindromic span and factor in `116 * |xs| + 37` word-RAM instructions at widths fitting
  `4 * |xs| + 4`.

## References

* [G. Manacher, *A New Linear-Time "On-Line" Algorithm for Finding the Smallest Initial
  Palindrome of a String*][Manacher1975]
* [A. Apostolico, D. Breslauer, and Z. Galil, *Parallel detection of all palindromes in a
  string*][ApostolicoBreslauerGalil1995]
-/

public section

namespace Cslib.Algorithms.WordRAM.Manacher

open Cslib.WordRAM
open Cslib.Algorithms.Lean.Palindrome

/-! ## Registers and programs -/

namespace Reg

/-- Constant zero (`0`). -/
private abbrev zero : Fin 16 := 0
/-- Constant one (`1`). -/
private abbrev one : Fin 16 := 1
/-- Constant two (`2`). -/
private abbrev two : Fin 16 := 2
/-- Input word length `n = |xs|`. -/
private abbrev len : Fin 16 := 3
/-- Number of centers `2 * n + 1`. -/
private abbrev limit : Fin 16 := 4
/-- Base address `n + 2` of the radii entries `rad[0 .. 2 * n]`. -/
private abbrev radBase : Fin 16 := 5
/-- Current center `c`. -/
private abbrev regc : Fin 16 := 6
/-- Center `C` whose maximal palindrome reaches furthest right so far. -/
private abbrev regC : Fin 16 := 7
/-- Right endpoint `R = (C + 1) / 2 + radius xs C` of the furthest palindrome. -/
private abbrev regR : Fin 16 := 8
/-- Left extension cursor `l` (1-indexed input address), and output span `start`. -/
abbrev regl : Fin 16 := 9
/-- Right extension cursor `r` (0-indexed input position), and output span `stop`. -/
abbrev regr : Fin 16 := 10
/-- Extension count `ext`, and best palindrome length in the argmax scan. -/
private abbrev ext : Fin 16 := 11
/-- Inner-loop flag `go`, and best center `bestCenter` in the argmax scan. -/
private abbrev go : Fin 16 := 12
/-- Scratch register `t0`. -/
private abbrev t0 : Fin 16 := 13
/-- Scratch register `t1`. -/
private abbrev t1 : Fin 16 := 14
/-- Address register `out` of the length-prefixed output array. -/
abbrev out : Fin 16 := 15

end Reg

open Reg

/-- Initialize constants, read input length `n`, write the radii header `2 * n + 1` at `n + 1`,
store `rad[0] = 0` at `n + 2`, and start at center `c = 1` with `C = 0`, `R = 0`. -/
private def radiiSetup : Code .standard 16 := ram[
  zero ← #0;
  one ← #1;
  two ← #2;
  len ← *zero;
  limit ← two * len;
  limit ← limit + one;
  out ← len + one;
  *out ← limit;
  radBase ← out + one;
  *radBase ← zero;
  regc ← one;
  regC ← zero;
  regR ← zero ]

/-- One step of the outward character-extension loop. In `Data.init xs`, `xs[l - 1]` is at address
`l` when `0 < l`, and `xs[r]` is at address `r + 1`. -/
private def extBody : Code .standard 16 := ram[
  if zero < regl then [
    if regr < len then [
      t0 ← regr + one;
      t1 ← *regl;
      t0 ← *t0;
      if t1 = t0 then [
        regl ← regl - one;
        regr ← regr + one;
        ext ← ext + one
      ] else [
        go ← #0
      ]
    ] else [
      go ← #0
    ]
  ] else [
    go ← #0
  ] ]

/-- Outward character-extension loop starting from `[regl, regr)`. -/
private def extLoop : Code .standard 16 := ram[
  ext ← #0;
  go ← #1;
  while zero < go do [ ⟪extBody⟫ ] ]

/-- Process center `regc`: compute mirror center `2 * C - c = C - (c - C)`, look up `m = rad[2C-c]`
and truncation `b = R - (c + 1) / 2`, and either copy `m` or extend outward and advance `(C, R)`. -/
private def manacherBody : Code .standard 16 := ram[
  t0 ← regc - regC;
  t0 ← regC - t0;
  ⟪readAt t1 t0 radBase t0⟫;
  t1 ← regc + one;
  t1 ← t1 / two;
  t1 ← regR - t1;
  if t0 < t1 then [
    ⟪writeAt regl radBase regc t0⟫;
    regc ← regc + one
  ] else [
    regl ← regc / two;
    regl ← regl - t1;
    regr ← regc + one;
    regr ← regr / two;
    regr ← regr + t1;
    ⟪extLoop⟫;
    t0 ← regc + one;
    t0 ← t0 / two;
    t0 ← regr - t0;
    ⟪writeAt t1 radBase regc t0⟫;
    regC ← regc;
    regR ← regr;
    regc ← regc + one
  ] ]

/-- Structured program computing all `2 * |xs| + 1` maximal palindromic radii as a length-prefixed
array at address `out = |xs| + 1`. -/
def radiiCode : Code .standard 16 :=
  .seq radiiSetup (.loop (.lt regc limit) manacherBody)

/-- Flat program returning all `2 * |xs| + 1` maximal palindromic radii via `ExecutesList`. -/
def radiiProgram : Program .standard 16 := radiiCode.program out

/-- Body of the linear scan computing `bestCenter xs` across centers `1, …, 2 * n`. -/
private def argmaxBody : Code .standard 16 := ram[
  ⟪readAt t1 t0 radBase regc⟫;
  t0 ← two * t0;
  t1 ← regc % two;
  t0 ← t0 + t1;
  if ext < t0 then [
    ext ← t0;
    go ← regc
  ] else [
    ext ← ext
  ];
  regc ← regc + one ]

/-- Injective bank embedding `ArrayCopy`'s seven registers into `Fin 16`, keeping `regl`, `regr`,
and `out` outside the bank. -/
private def copyBank : Fin 7 → Fin 16 := ![t1, regC, t0, regc, regR, ext, one]

/-- Scan the radii array at `radBase` for `bestCenter`, compute `longestPalindromeSpan` in
`(regl, regr)`, and copy `xs[regl .. regr)` to a length-prefixed block at `out = 3 * |xs| + 3`. -/
private def extractLongestCode : Code .standard 16 :=
  .seq (ram[ go ← zero; ext ← zero; regc ← one ]) <|
  .seq (.loop (.lt regc limit) argmaxBody) <|
  .seq (ram[
    ⟪readAt t1 t0 radBase go⟫;
    regl ← go / two;
    regl ← regl - t0;
    regr ← go + one;
    regr ← regr / two;
    regr ← regr + t0;
    out ← radBase + limit;
    t0 ← regr - regl;
    *out ← t0;
    t1 ← one + regl;
    regC ← out + one ])
  (ArrayCopy.program.rename copyBank)

/-- Structured program computing both `longestPalindromeSpan xs.toArray` in `(regl, regr)` and
`longestPalindrome xs` as a length-prefixed list at `out`. -/
def longestCode : Code .standard 16 := .seq radiiCode extractLongestCode

/-- Flat program returning `longestPalindrome xs` via `ExecutesList`. -/
def longestProgram : Program .standard 16 := longestCode.program out

/-! ## Execution of the extension loop -/

private theorem extLoop_spec {w : ℕ} (xs : List ℕ) (hw : Fits w (xs.length + 1))
    (x : Data 16)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hlen : x.regs len = xs.length)
    (hl : x.regs regl ≤ xs.length) (hxs : Block.HoldsList 1 xs x.mem) :
    ∃ y, ExecWithin w extLoop x y
        (11 * extend xs.toArray (x.regs regl) (x.regs regr) + 14) ∧
      y.regs regr = x.regs regr + extend xs.toArray (x.regs regl) (x.regs regr) ∧
      y.mem = x.mem := by
  let l₀ := x.regs regl
  let r₀ := x.regs regr
  let e := extend xs.toArray l₀ r₀
  let I (st : Data 16) : Prop :=
    st.regs ext + st.regs regl = l₀ ∧
    st.regs regr + extend xs.toArray (st.regs regl) (st.regs regr) = r₀ + e ∧
    (st.regs go = 0 → extend xs.toArray (st.regs regl) (st.regs regr) = 0) ∧
    st.regs go ≤ 1 ∧ st.mem = x.mem
  let Φ (st : Data 16) : ℕ :=
    11 * extend xs.toArray (st.regs regl) (st.regs regr) + 10 * st.regs go
  refine WP.exists_execWithin ?_
  wram_exec * [extLoop]
  refine WP.loop_potential I Φ ?_ ?_ ?_
  · refine ⟨by wram_simp [l₀], by wram_simp [l₀, r₀, e],
      fun h => by wram_simp at h, by wram_simp, rfl⟩
  · intro v m ⟨hext_sum, hr_sum, _, hgo_le, hmem⟩ hc_go
    wram_simp [Cond.holds_lt, hz] at hc_go
    wram_simp at hext_sum hr_sum hgo_le hmem
    have hgo_eq : v go = 1 := by omega
    have hstop_branch {z : Data 16} {t : ℕ} (ht : t ≤ 8)
        (h0 : extend xs.toArray (v regl) (v regr) = 0)
        (hz : z.regs regl = v regl ∧ z.regs regr = v regr ∧ z.regs ext = v ext ∧
          z.regs go = 0 ∧ z.mem = x.mem) :
        I z ∧ t + 2 + Φ z ≤ Φ (((x.set ext 0).set go 1).havoc extBody v m) := by
      obtain ⟨hzl, hzr, hze, hzg, hzm⟩ := hz
      refine ⟨⟨by omega, by rw [hzl, hzr, hr_sum], fun _ => by rw [hzl, hzr, h0],
        by omega, hzm⟩, ?_⟩
      wram_simp [Φ, hzl, hzr, hzg, hgo_eq, h0]
      omega
    cases hv : v regl with
    | zero =>
      wram_exec * [extBody, hv, hmem]
      exact hstop_branch (by omega) (by simp only [hv, extend]) (by wram_simp [hv, hmem])
    | succ l =>
      by_cases hrr : v regr < xs.length
      · have hl_lt : l < xs.length := by omega
        have hL : x.mem (l + 1) = xs[l] := by simpa only [Nat.add_comm 1 l] using hxs.get l hl_lt
        have hR : x.mem (v regr + 1) = xs[v regr] := by
          simpa only [Nat.add_comm 1 (v regr)] using hxs.get (v regr) hrr
        have hext_def : extend xs.toArray (v regl) (v regr) =
            if xs[l] = xs[v regr] then extend xs.toArray l (v regr + 1) + 1 else 0 := by
          simp only [hv, extend, List.size_toArray, hrr, hl_lt, and_self, ↓reduceDIte,
            List.getElem_toArray]
        wram_exec * [extBody, hv, hmem, hrr, hL, hR]
        · simp only [hc, ↓reduceIte] at hext_def
          wram_simp [I, Φ, hgo_eq, hext_def, hmem, Nat.succ_sub_one]
          exact ⟨⟨by omega, by omega, False.elim⟩, by omega⟩
        · simp only [hc, ↓reduceIte] at hext_def
          exact hstop_branch le_rfl hext_def (by wram_simp [hv, hmem])
      · have h0 : extend xs.toArray (v regl) (v regr) = 0 := by
          simp only [hv, extend, List.size_toArray, hrr, false_and, ↓reduceDIte]
        wram_exec * [extBody, hv, hmem, hrr]
        exact hstop_branch (by omega) h0 (by wram_simp [hv, hmem])
  · intro v m ⟨_, hr_sum, hdone, _, hmem⟩ hstop
    wram_simp [Cond.holds_lt, hz] at hstop
    wram_simp [l₀, r₀, e] at hr_sum hdone hmem ⊢
    have h0 := hdone (by omega)
    exact ⟨by wram_simp [Φ, l₀, r₀, e, le_rfl], by omega, hmem⟩

/-! ## Execution of the main Manacher loop -/

private structure RadiiRegs (n : ℕ) (x : Data 16) : Prop where
  zero_eq : x.regs zero = 0
  one_eq : x.regs one = 1
  two_eq : x.regs two = 2
  len_eq : x.regs len = n
  limit_eq : x.regs limit = 2 * n + 1
  radBase_eq : x.regs radBase = n + 2

private structure RadiiInv (xs : List ℕ) (y : Data 16) : Prop where
  c_le : y.regs regc ≤ 2 * xs.length + 1
  C_lt_c : y.regs regC < y.regs regc
  R_eq : y.regs regR = (y.regs regC + 1) / 2 + radius xs (y.regs regC)
  input_holds : Block.HoldsList 1 xs y.mem
  hdr_eq : y.mem (xs.length + 1) = 2 * xs.length + 1
  rad_holds : ∀ j < y.regs regc, y.mem (xs.length + 2 + j) = radius xs j

private def radiiPotential (n : ℕ) (y : Data 16) : ℕ :=
  11 * (n - y.regs regR) + 38 * (2 * n + 1 - y.regs regc)

private theorem manacherBody_spec {w : ℕ} (xs : List ℕ) (hw : Fits w (3 * xs.length + 2))
    (x : Data 16) (hr : RadiiRegs xs.length x) (hx : RadiiInv xs x)
    (hc : (Cond.lt regc limit).Holds x) :
    WP w manacherBody x fun y T =>
      RadiiInv xs y ∧ T + 2 + radiiPotential xs.length y ≤ radiiPotential xs.length x := by
  have hc_lt : x.regs regc < 2 * xs.length + 1 := by
    simpa only [Cond.holds_lt, hr.limit_eq] using hc
  have hCc : x.regs regC < x.regs regc := hx.C_lt_c
  have hR_eq : x.regs regR = (x.regs regC + 1) / 2 + radius xs (x.regs regC) := hx.R_eq
  have hRn : x.regs regR ≤ xs.length := by
    rw [hR_eq]
    exact add_radius_le_length xs (by omega)
  have hmirror_idx : x.regs regC - (x.regs regc - x.regs regC) = 2 * x.regs regC - x.regs regc := by
    omega
  have hrad_m : x.mem (xs.length + 2 + (2 * x.regs regC - x.regs regc)) =
      radius xs (2 * x.regs regC - x.regs regc) :=
    hx.rad_holds _ (by omega)
  have hmirror := min_radius_mirror (w := xs) (C := x.regs regC) (c := x.regs regc)
    (by omega) hx.R_eq hRn
  have hinv {z : Data 16} (hzc : z.regs regc = x.regs regc + 1)
      (hzC : z.regs regC ≤ x.regs regc)
      (hzR : z.regs regR = (z.regs regC + 1) / 2 + radius xs (z.regs regC))
      (hzmem : z.mem = Function.update x.mem (xs.length + 2 + x.regs regc)
        (radius xs (x.regs regc))) : RadiiInv xs z := by
    refine ⟨by omega, by omega, hzR, ?_, ?_, ?_⟩
    · rw [hzmem]
      ram_keep hx.input_holds
    · rw [hzmem, Function.update_of_ne (by omega)]
      exact hx.hdr_eq
    · intro j hj
      rw [hzmem]
      by_cases hjc : j = x.regs regc
      · subst hjc
        simp
      · rw [Function.update_of_ne (by omega)]
        exact hx.rad_holds j (by omega)
  wram_exec * [manacherBody, readAt, writeAt, hmirror_idx, hrad_m]
  · have hrad_c : radius xs (x.regs regc) = radius xs (2 * x.regs regC - x.regs regc) := by omega
    refine ⟨hinv (by wram_simp) (by wram_simp [Nat.le_of_lt hCc]) (by wram_simp [hx.R_eq])
      (by wram_simp [Data.set_mem, Data.write_mem, hrad_c]), ?_⟩
    unfold radiiPotential
    wram_simp
    omega
  · let b := x.regs regR - (x.regs regc + 1) / 2
    have hrad_c_le : (x.regs regc + 1) / 2 + radius xs (x.regs regc) ≤ xs.length :=
      add_radius_le_length xs (by omega)
    have hbe : b + extend xs.toArray (x.regs regc / 2 - b) ((x.regs regc + 1) / 2 + b) =
        radius xs (x.regs regc) := by
      simpa only [List.toList_toArray] using
        add_extend (w := xs.toArray) (c := x.regs regc) (by omega : b ≤ radius xs (x.regs regc))
    wram_call (extLoop_spec xs (hw.of_le (by omega)) ..) framed
      [hr.zero_eq, hr.one_eq, hr.len_eq, hx.input_holds] with v m ⟨hv_r, hm_eq⟩
    have hv_r' : v regr = (x.regs regc + 1) / 2 + radius xs (x.regs regc) := by
      dsimp only [b] at hbe
      rw [hR_eq] at hbe
      omega
    have hsub_rad : v regr - (x.regs regc + 1) / 2 = radius xs (x.regs regc) := by omega
    wram_exec * [writeAt, hv_r', hsub_rad]
    refine ⟨hinv (by wram_simp) (by wram_simp [le_rfl]) (by wram_simp [hv_r'])
      (by wram_simp [Data.set_mem, Data.write_mem, Data.havoc_mem, hm_eq, hsub_rad]), ?_⟩
    unfold radiiPotential
    wram_simp [hv_r']
    omega

private theorem radiiCode_inv_exec {w : ℕ} (xs : List ℕ) (hw : Fits w (3 * xs.length + 2)) :
    ∃ y, ExecWithin w radiiCode (Data.init xs) y (87 * xs.length + 15) ∧
      RadiiRegs xs.length y ∧ y.regs out = xs.length + 1 ∧
      Block.HoldsList 1 xs y.mem ∧
      y.mem (xs.length + 1) = 2 * xs.length + 1 ∧
      ∀ j < 2 * xs.length + 1, y.mem (xs.length + 2 + j) = radius xs j := by
  have hs_init : Block.HoldsList 1 xs (Data.init xs : Data 16).mem :=
    (outputList_eq_iff.mp (outputList_init xs)).2
  refine WP.exists_execWithin ?_
  wram_exec * [radiiCode, radiiSetup, Data.init_regs, Data.init_mem_zero]
  refine WP.loop_potential (RadiiInv xs) (radiiPotential xs.length) ?_ ?_ ?_
  · refine ⟨by wram_simp, by wram_simp, ?_, ?_, ?_, ?_⟩
    · have := radius_le_half xs 0
      wram_simp
      omega
    · wram_simp [Data.set_mem, Data.write_mem]
      ram_keep hs_init
    · wram_simp [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega), Function.update_self]
    · intro j hj
      wram_simp at hj
      obtain rfl : j = 0 := by omega
      have := radius_le_half xs 0
      wram_simp [Data.set_mem, Data.write_mem]
      rw [show xs.length + 2 + 0 = xs.length + 1 + 1 by omega, Function.update_self]
      omega
  · intro v m hinv hc
    exact manacherBody_spec xs hw _ (by regs_frame) hinv hc
  · intro v m hinv hstop
    have hc_end : v regc = 2 * xs.length + 1 := by
      have := hinv.c_le
      wram_simp [Cond.holds_lt] at hstop this
      omega
    refine ⟨?_, by regs_frame, by regs_frame, hinv.input_holds, hinv.hdr_eq, ?_⟩
    · unfold radiiPotential
      wram_simp
      omega
    · intro j hj
      apply hinv.rad_holds
      wram_simp [hc_end]
      exact hj

/-- **All-centers Manacher on the word RAM.** Starting from `Data.init xs` at any word width `w`
with `Fits w (3 * xs.length + 2)`, `radiiCode` executes within `87 * xs.length + 15` instructions
and writes `(manacher xs.toArray).toList` as the length-prefixed array at
`y.regs out = xs.length + 1`, preserving the input block `[1, 1 + xs.length)`. -/
theorem radiiCode_exec {w : ℕ} (xs : List ℕ) (hw : Fits w (3 * xs.length + 2)) :
    ∃ y, ExecWithin w radiiCode (Data.init xs) y (87 * xs.length + 15) ∧
      outputList y.mem (y.regs out) = (manacher xs.toArray).toList ∧
      y.regs out = xs.length + 1 ∧
      Fits w (y.regs out + (manacher xs.toArray).toList.length) ∧
      Block.HoldsList 1 xs y.mem := by
  obtain ⟨y, hy_exec, _, hy_out, hy_in, hy_hdr, hy_rad⟩ := radiiCode_inv_exec xs hw
  have hlen_rad : (manacher xs.toArray).toList.length = 2 * xs.length + 1 := by
    rw [Array.length_toList, size_manacher, List.size_toArray]
  refine ⟨y, hy_exec, ?_, hy_out, ?_, hy_in⟩
  · rw [hy_out, outputList_eq_iff]
    refine ⟨by rw [hy_hdr, hlen_rad], fun i => ?_⟩
    have hi : i.val < 2 * xs.length + 1 := by simpa only [hlen_rad] using i.isLt
    have hi' : i.val < (manacher xs.toArray).size := by
      rw [size_manacher, List.size_toArray]
      exact hi
    change y.mem (xs.length + 1 + 1 + i.val) = (manacher xs.toArray).toList[i.val]
    rw [show xs.length + 1 + 1 + i.val = xs.length + 2 + i.val by omega,
      hy_rad i.val hi, Array.getElem_toList, getElem_manacher xs.toArray hi']
  · rw [hy_out, hlen_rad]
    exact hw.of_le (by omega)

/-- `radiiProgram` computes `(manacher xs.toArray).toList` in `87 * |xs| + 16` instructions on
every fitting word array at every word width fitting `3 * |xs| + 2`. -/
theorem radiiProgram_computesListInTime :
    radiiProgram.ComputesListInTime (fun _ xs => xs) (fun xs _ => 87 * xs.length + 16)
      (fun xs w => Fits w (3 * xs.length + 2)) (fun xs => (manacher xs.toArray).toList) :=
  radiiCode.computesListInTime_program out fun xs _ hw _ => by
    obtain ⟨y, hexec, hout, _, hfit, _⟩ := radiiCode_exec xs hw
    exact ⟨y, hexec, hout, hfit⟩

/-! ## Longest palindromic span and factor -/

private theorem extractLongestCode_spec {w : ℕ} (xs : List ℕ) (hw : Fits w (4 * xs.length + 4))
    (y₁ : Data 16)
    (hz : y₁.regs zero = 0) (ho : y₁.regs one = 1) (h2 : y₁.regs two = 2)
    (hlim : y₁.regs limit = 2 * xs.length + 1) (hrb : y₁.regs radBase = xs.length + 2)
    (hxs : Block.HoldsList 1 xs y₁.mem)
    (hrad : ∀ j < 2 * xs.length + 1, y₁.mem (xs.length + 2 + j) = radius xs j) :
    ∃ y, ExecWithin w extractLongestCode y₁ y (29 * xs.length + 21) ∧
      y.regs regl = (longestPalindromeSpan xs.toArray).start ∧
      y.regs regr = (longestPalindromeSpan xs.toArray).stop ∧
      outputList y.mem (y.regs out) = longestPalindrome xs ∧
      y.regs out = 3 * xs.length + 3 ∧
      Fits w (y.regs out + (longestPalindrome xs).length) ∧
      Block.HoldsList 1 xs y.mem := by
  let f : ℕ → ℕ := fun i => 2 * radius xs i + i % 2
  let P (j : ℕ) (s : Data 16) : Prop :=
    s.mem = y₁.mem ∧ (List.range j).argmax f = some (s.regs go) ∧ s.regs ext = f (s.regs go)
  refine WP.exists_execWithin ?_
  wram_exec * [extractLongestCode]
  refine WP.loop_count (N := 2 * xs.length + 1) (T := 9) P (by decide) (by wram_simp [hlim])
    (by wram_simp) ?_ ?_ ?_
  · refine ⟨rfl, by wram_simp [List.range_one, List.argmax_singleton], ?_⟩
    have := radius_le_half xs 0
    wram_simp [f]
    omega
  · intro j hj v m hidx ⟨hmem, harg, hext_eq⟩
    wram_simp at hidx hmem harg hext_eq
    have hhalf_j := radius_le_half xs j
    wram_exec * [argmaxBody, readAt, hidx, hmem, hrad j hj]
    all_goals
      rw [hext_eq] at hc
      wram_simp [P, hmem]
      simp [List.range_succ, List.argmax_concat, harg, hc, hext_eq, f]
  · intro v m _ ⟨hy₃_mem, hy₃_arg, _⟩
    wram_simp at hy₃_mem hy₃_arg
    have hbest_eq : v go = bestCenter xs := by
      rw [bestCenter, show (List.range (2 * xs.length + 1)).argmax _ = some (v go) from hy₃_arg,
        Option.getD_some]
    let bc := bestCenter xs
    let bk := radius xs bc
    have hbc_le : bc ≤ 2 * xs.length := bestCenter_le xs
    have hbk_half : bk ≤ bc / 2 := radius_le_half xs bc
    have hbk_len : (bc + 1) / 2 + bk ≤ xs.length := add_radius_le_length xs hbc_le
    let st := bc / 2 - bk
    let sp := (bc + 1) / 2 + bk
    have hst_eq : st = (longestPalindromeSpan xs.toArray).start := by
      rw [start_longestPalindromeSpan, List.toList_toArray]
    have hsp_eq : sp = (longestPalindromeSpan xs.toArray).stop := by
      rw [stop_longestPalindromeSpan, List.toList_toArray]
    have hrad_bc : m (xs.length + 2 + bestCenter xs) = bk := hy₃_mem ▸ hrad bc (by omega)
    have hout_addr : xs.length + 2 + (2 * xs.length + 1) = 3 * xs.length + 3 := by omega
    wram_exec * [readAt, hbest_eq, hrad_bc, hout_addr]
    wram_call (ArrayCopy.exec (w := w)) renamed with y ⟨⟨hy_mem, _⟩, _⟩
    wram_simp [copyBank, Data.set_mem, Data.write_mem, Data.havoc_mem, hy₃_mem] at hy_mem
    have ⟨hy_regl, hy_regr, hy_out⟩ :
        y.regs regl = st ∧ y.regs regr = sp ∧ y.regs out = 3 * xs.length + 3 := by regs_frame
    have hextract_eq : xs.extract st sp = longestPalindrome xs := by
      simpa only [List.toList_toArray] using
        (hst_eq ▸ hsp_eq ▸ extract_longestPalindromeSpan xs.toArray)
    have hlen_ext : (xs.extract st sp).length = sp - st := by
      rw [List.extract_eq_take_drop, List.length_take, List.length_drop]
      omega
    have hframe : ∀ a, a < 3 * xs.length + 3 → y.mem a = y₁.mem a := fun a ha => by
      rw [hy_mem, ArrayCopy.copyPrefix_outside (by omega), Function.update_of_ne (by omega)]
    refine ⟨?_, hy_regl.trans hst_eq, hy_regr.trans hsp_eq, ?_, hy_out, ?_,
      by ram_keep hxs using hframe⟩
    · wram_simp [copyBank]
      omega
    · rw [hy_out, ← hextract_eq, outputList_eq_iff]
      refine ⟨?_, fun i => ?_⟩
      · rw [hy_mem, ArrayCopy.copyPrefix_outside (by omega), hlen_ext, Function.update_self]
      · have hi : i.val < sp - st := by simpa only [hlen_ext] using i.isLt
        change y.mem (3 * xs.length + 3 + 1 + i.val) = (xs.extract st sp)[i.val]
        rw [hy_mem, ArrayCopy.copyPrefix_read hi, Function.update_of_ne (by omega),
          show 1 + st + i.val = 1 + (st + i.val) by omega, hxs.get (st + i.val) (by omega)]
        simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
    · rw [hy_out, ← hextract_eq, hlen_ext]
      exact hw.of_le (by omega)

/-- **Longest palindromic span and factor on the word RAM.** Starting from `Data.init xs` at any
word width `w` with `Fits w (4 * xs.length + 4)`, `longestCode` executes within
`116 * xs.length + 36` instructions, leaving `(longestPalindromeSpan xs.toArray).start` in `regl`,
`(longestPalindromeSpan xs.toArray).stop` in `regr`, and `longestPalindrome xs` as the
length-prefixed array at `y.regs out = 3 * xs.length + 3`, while preserving `xs` at `1 .. |xs|`. -/
theorem longestCode_exec {w : ℕ} (xs : List ℕ) (hw : Fits w (4 * xs.length + 4)) :
    ∃ y, ExecWithin w longestCode (Data.init xs) y (116 * xs.length + 36) ∧
      y.regs regl = (longestPalindromeSpan xs.toArray).start ∧
      y.regs regr = (longestPalindromeSpan xs.toArray).stop ∧
      outputList y.mem (y.regs out) = longestPalindrome xs ∧
      y.regs out = 3 * xs.length + 3 ∧
      Fits w (y.regs out + (longestPalindrome xs).length) ∧
      Block.HoldsList 1 xs y.mem := by
  obtain ⟨y₁, hradii, hy₁_r, _, hy₁_in, _, hy₁_rad⟩ := radiiCode_inv_exec xs (hw.of_le (by omega))
  obtain ⟨y, hext, hst, hsp, hout, hout_eq, hfit, hhold⟩ :=
    extractLongestCode_spec xs hw y₁ hy₁_r.zero_eq hy₁_r.one_eq hy₁_r.two_eq hy₁_r.limit_eq
      hy₁_r.radBase_eq hy₁_in hy₁_rad
  exact ⟨y, (hradii.seq hext).mono (by omega), hst, hsp, hout, hout_eq, hfit, hhold⟩

/-- `longestProgram` computes `longestPalindrome xs` in `116 * |xs| + 37` instructions on every
fitting word array at every word width fitting `4 * |xs| + 4`. -/
theorem longestProgram_computesListInTime :
    longestProgram.ComputesListInTime (fun _ xs => xs) (fun xs _ => 116 * xs.length + 37)
      (fun xs w => Fits w (4 * xs.length + 4)) longestPalindrome :=
  longestCode.computesListInTime_program out fun xs _ hw _ => by
    obtain ⟨y, hexec, _, _, hout, _, hfit, _⟩ := longestCode_exec xs hw
    exact ⟨y, hexec, hout, hfit⟩

end Cslib.Algorithms.WordRAM.Manacher
