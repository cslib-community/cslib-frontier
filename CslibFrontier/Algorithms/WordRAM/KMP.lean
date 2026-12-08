/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.KMP.Search
public import CslibFrontier.Algorithms.WordRAM.PatternTextInput
public import CslibFrontier.Computability.WordRAM.ListOutput

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame

/-!
# Knuth–Morris–Pratt String Matching in Linear Time on the Word RAM

This module implements the Knuth–Morris–Pratt (`[KnuthMorrisPratt1977]`, Sections 1–2;
`[CLRS2009]`, Section 32.4) failure-table construction and exact pattern matcher as fixed
`Basis.standard` word-RAM programs over word sequences, proving linear `O(|p|)` and
`O(|p| + |t|)` instruction bounds:

* `prefixCode` and `prefixProgram` take a pattern `p : List ℕ` in `State.init p` layout and write
  the length-prefixed failure table `(computePrefix p.toArray).toList` at address `|p| + 1` within
  `31 * |p| + 10` instructions (`31 * |p| + 9` before `halt`) whenever `Fits w (2 * |p| + 1)` and
  `InputFits w p` hold.
* `searchCode` and `searchProgram` take a `PatternTextInput` `(pat, txt)` encoded as
  `[|pat|, |txt|] ++ pat ++ txt` in `State.init`, construct the failure table at
  `3 + |pat| + |txt|` when `pat ≠ []`, and write the length-prefixed list of all exact match shifts
  `kmpMatchesList pat txt` at address `3 + 2 * |pat| + |txt|` within
  `31 * |pat| + 37 * |txt| + 23` instructions (`+ 22` before `halt`) whenever
  `Fits w (2 * |pat| + 2 * |txt| + 4)` and `InputFits w I.encode` hold.

Every index calculation, memory load and store, character comparison, fallback transition, match
recording step, loop test, and final `halt` is charged by the machine semantics. Both the
failure-table loop and the text-scanning loop use `WP.loop_potential` with matched-prefix
potential `10 * k`, charging each `10`-instruction fallback step against the strict decrease
`pi[k - 1] ≤ k - 1`.

## Main definitions

* `Cslib.Algorithms.WordRAM.KMP.Reg.out`: output register (`Fin 15`) holding the returned
  length-prefixed array address.
* `Cslib.Algorithms.WordRAM.KMP.prefixCode`, `prefixProgram`: structured and flat programs
  computing `(computePrefix p.toArray).toList`.
* `Cslib.Algorithms.WordRAM.KMP.searchCode`, `searchProgram`: structured and flat programs
  computing `kmpMatchesList I.pat I.txt`.

## Main results

* `Cslib.Algorithms.WordRAM.KMP.prefixCode_exec`, `prefixProgram_computesListInTime`: failure-table
  construction in `31 * |p| + 10` word-RAM instructions at widths fitting `2 * |p| + 1`.
* `Cslib.Algorithms.WordRAM.KMP.searchCode_exec`, `searchProgram_computesListInTime`: end-to-end
  KMP pattern search in `31 * |pat| + 37 * |txt| + 23` word-RAM instructions at widths fitting
  `2 * |pat| + 2 * |txt| + 4`.

## References

* [D. E. Knuth, J. H. Morris, Jr., and V. R. Pratt, *Fast Pattern Matching in
  Strings*][KnuthMorrisPratt1977]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*,
  3rd ed., Section 32.4][CLRS2009]
-/

public section

namespace Cslib.Algorithms.WordRAM.KMP

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP

/-! ## Registers -/

namespace Reg

private abbrev zero : Fin 15 := 0
private abbrev one : Fin 15 := 1
private abbrev patBase : Fin 15 := 2
private abbrev patLen : Fin 15 := 3
private abbrev txtBase : Fin 15 := 4
private abbrev txtLen : Fin 15 := 5
private abbrev piBase : Fin 15 := 6
private abbrev regidx : Fin 15 := 7
private abbrev regk : Fin 15 := 8
private abbrev regch : Fin 15 := 9
private abbrev outCnt : Fin 15 := 10
private abbrev go : Fin 15 := 11
private abbrev t0 : Fin 15 := 12
private abbrev t1 : Fin 15 := 13
/-- Address register `out` of the length-prefixed output array. -/
abbrev out : Fin 15 := 14

end Reg

open Reg

/-! ## Programs -/

/-- One iteration of the KMP fallback loop: stops when `regk = 0` or `pat[regk] = regch`, and
otherwise replaces `regk` with `pi[regk - 1]`. -/
private def fallbackBody : Code .standard 15 := ram[
  if zero < regk then [
    t0 ← patBase + regk;
    t0 ← *t0;
    if t0 = regch then [
      go ← #0
    ] else [
      t0 ← regk - one;
      t0 ← piBase + t0;
      regk ← *t0
    ]
  ] else [
    go ← #0
  ] ]

/-- Shared KMP automaton step updating `regk` on character `regch`. -/
private def advanceCode : Code .standard 15 := ram[
  go ← #1;
  while zero < go do [ ⟪fallbackBody⟫ ];
  t0 ← patBase + regk;
  t0 ← *t0;
  if t0 = regch then [
    regk ← regk + one
  ] else [
    regk ← #0
  ] ]

/-- One step of failure-table construction at pattern index `regidx` (`1 ≤ regidx < patLen`). -/
private def prefixBody : Code .standard 15 :=
  .seq (ram[ t0 ← patBase + regidx; regch ← *t0 ])
    (.seq advanceCode (ram[ t0 ← piBase + regidx; *t0 ← regk; regidx ← regidx + one ]))

/-- Construct the failure table of a nonempty pattern `pat` (`0 < patLen`) at `piBase`. -/
private def buildPrefixNonempty : Code .standard 15 :=
  .seq (ram[ *piBase ← zero; regidx ← one; regk ← zero ])
    (.loop (.lt regidx patLen) prefixBody)

/-- Structured program computing `(computePrefix p.toArray).toList` as a length-prefixed array at
`out = |p| + 1` from `Data.init p`. -/
def prefixCode : Code .standard 15 :=
  .seq (ram[
    zero ← #0;
    one ← #1;
    patLen ← *zero;
    patBase ← one;
    out ← patLen + one;
    *out ← patLen ])
  (.branch (.lt zero patLen)
    (.seq (ram[ piBase ← out + one ]) buildPrefixNonempty)
    (ram[ regk ← zero ]))

/-- Flat program computing `(computePrefix p.toArray).toList` via `ExecutesList`. -/
def prefixProgram : Program .standard 15 := prefixCode.program out

/-- Body writing `List.range (txtLen + 1)` at `out + 1` when the pattern is empty. -/
private def emptyPatBody : Code .standard 15 := ram[
  t0 ← out + one;
  t0 ← t0 + regidx;
  *t0 ← regidx;
  regidx ← regidx + one ]

/-- Empty-pattern branch writing `List.range (txtLen + 1)` as a length-prefixed array at `out`. -/
private def emptyPatCode : Code .standard 15 :=
  .seq (ram[ t1 ← txtLen + one; *out ← t1; regidx ← zero ])
    (.loop (.lt regidx t1) emptyPatBody)

/-- Post-advance match check and state update in `searchBody`. -/
private def searchPostBranch : Code .standard 15 := ram[
  if regk = patLen then [
    regidx ← regidx + one;
    t0 ← regidx - patLen;
    outCnt ← outCnt + one;
    t1 ← out + outCnt;
    *t1 ← t0;
    t0 ← patLen - one;
    t0 ← piBase + t0;
    regk ← *t0
  ] else [
    regidx ← regidx + one
  ] ]

/-- One step of the KMP text scan at text index `regidx` (`0 ≤ regidx < txtLen`). -/
private def searchBody : Code .standard 15 :=
  .seq (ram[ t0 ← txtBase + regidx; regch ← *t0 ])
    (.seq advanceCode searchPostBranch)

/-- Nonempty-pattern KMP search: build `pi` at `piBase`, scan `txt`, and write `outCnt` at `out`. -/
private def nonemptyPatCode : Code .standard 15 :=
  .seq buildPrefixNonempty <|
  .seq (ram[ outCnt ← zero; regidx ← zero; regk ← zero ]) <|
  .seq (.loop (.lt regidx txtLen) searchBody)
    (ram[ *out ← outCnt ])

/-- Setup pointers and lengths from `Data.init I.encode`. -/
private def searchSetup : Code .standard 15 := ram[
  zero ← #0;
  one ← #1;
  patLen ← *one;
  t0 ← #2;
  txtLen ← *t0;
  patBase ← #3;
  txtBase ← patBase + patLen;
  piBase ← txtBase + txtLen;
  out ← piBase + patLen ]

/-- Structured program computing `kmpMatchesList I.pat I.txt` as a length-prefixed array at
`out = 3 + 2 * |I.pat| + |I.txt|` from `Data.init I.encode`. -/
def searchCode : Code .standard 15 :=
  .seq searchSetup (.branch (.lt zero patLen) nonemptyPatCode emptyPatCode)

/-- Flat program computing `kmpMatchesList I.pat I.txt` via `ExecutesList`. -/
def searchProgram : Program .standard 15 := searchCode.program out

/-! ## Amortized execution of `advanceCode` -/

private theorem while_fallback_spec {w : ℕ} (pat : List ℕ) (pi : Array ℕ)
    (hdec : IsDecreasingTable pi) :
    ∀ (k : ℕ) (x : Data 15),
      x.regs zero = 0 →
      x.regs one = 1 →
      x.regs go = 1 →
      x.regs regk = k →
      k < pat.length →
      k ≤ pi.size →
      Fits w (x.regs patBase + pat.length) →
      Fits w (x.regs piBase + pi.size) →
      Block.HoldsList (x.regs patBase) pat x.mem →
      Block.HoldsList (x.regs piBase) pi.toList x.mem →
      WP w (.loop (.lt zero go) fallbackBody) x fun y T =>
        T + 10 * y.regs regk ≤ 10 * k + 9 ∧
        ∃ hk' : y.regs regk < pat.length,
          (if pat[y.regs regk]'hk' = x.regs regch then y.regs regk + 1 else 0) =
            advance pat.toArray pi k (x.regs regch) ∧
          y.mem = x.mem := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x hz ho hgo hk hk_lt hk_pi hf_pat hf_pi hpat hpi
    refine WP.loop_iter (by simp only [Cond.holds_lt, hz, hgo]; omega) ?_
    have hk_arr : k < pat.toArray.size := by simpa only [List.size_toArray] using hk_lt
    by_cases hk0 : k = 0
    · subst hk0
      wram_exec * [fallbackBody]
      refine WP.loop_exit (by wram_simp [Cond.holds_lt, *]) ⟨by wram_simp [hk],
        by wram_simp [hk, hk_lt], ?_, rfl⟩
      wram_simp [hk]
      rw [advance]
      simp only [hk_arr, ↓reduceDIte, List.getElem_toArray, ↓reduceIte]
    · have hpi_idx : k - 1 < pi.size := by omega
      have hread_pi : x.mem (x.regs piBase + (k - 1)) = pi[k - 1]'hpi_idx :=
        (hpi.get (k - 1) (by simpa only [Array.length_toList] using hpi_idx)).trans
          (Array.getElem_toList _)
      wram_exec * [fallbackBody, hpat.get k hk_lt, hread_pi]
      · refine WP.loop_exit (by wram_simp [Cond.holds_lt, *]) ⟨by wram_simp [hk]; omega,
          by wram_simp [hk, hk_lt], ?_, rfl⟩
        wram_simp [hk, hc]
        rw [advance]
        simp only [hk_arr, ↓reduceDIte, List.getElem_toArray, hc, ↓reduceIte]
      · have hk'_lt : pi[k - 1]'hpi_idx < k := Nat.lt_of_le_of_lt (hdec _ hpi_idx) (by omega)
        wram_call (ih (pi[k - 1]'hpi_idx) hk'_lt) with y T' ⟨hpot, hk_y, hadv, hmem⟩
        refine ⟨by omega, hk_y, ?_, hmem⟩
        wram_simp at hadv
        rw [hadv]
        conv_rhs => rw [advance]
        simp only [hk_arr, ↓reduceDIte, List.getElem_toArray, hc, ↓reduceIte, hk0, hpi_idx, hk'_lt]

private theorem advanceCode_spec {w : ℕ} (pat : List ℕ) (pi : Array ℕ)
    (hdec : IsDecreasingTable pi) (x : Data 15)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hk_lt : x.regs regk < pat.length) (hk_pi : x.regs regk ≤ pi.size)
    (hf_pat : Fits w (x.regs patBase + pat.length))
    (hf_pi : Fits w (x.regs piBase + pi.size))
    (hpat : Block.HoldsList (x.regs patBase) pat x.mem)
    (hpi : Block.HoldsList (x.regs piBase) pi.toList x.mem) :
    ∃ y, ExecWithin w advanceCode x y
        (10 * x.regs regk + 24 - 10 * advance pat.toArray pi (x.regs regk) (x.regs regch)) ∧
      y.regs regk = advance pat.toArray pi (x.regs regk) (x.regs regch) ∧
      y.regs regk ≤ x.regs regk + 1 ∧
      y.mem = x.mem := by
  refine WP.exists_execWithin ?_
  wram_exec * [advanceCode]
  wram_call (while_fallback_spec pat pi hdec (x.regs regk)) with y₁ T₁ ⟨hpot₁, hk₁_lt, hadv₁, hmem₁⟩
  wram_simp at hadv₁ hmem₁
  have hread₁ : y₁.mem (x.regs patBase + y₁.regs regk) = pat[y₁.regs regk] :=
    hmem₁ ▸ hpat.get (y₁.regs regk) hk₁_lt
  wram_exec * [hread₁]
  · refine ⟨?_, by wram_simp [← hadv₁, hc], by wram_simp; omega, hmem₁⟩
    rw [← hadv₁]
    simp only [hc, ↓reduceIte]
    omega
  · refine ⟨?_, by wram_simp [← hadv₁, hc], by wram_simp, hmem₁⟩
    rw [← hadv₁]
    simp only [hc, ↓reduceIte]
    omega

/-! ## Execution of `buildPrefixNonempty` and `prefixCode` -/

private def prefixPotential (m : ℕ) (s : Data 15) : ℕ :=
  10 * s.regs regk + 31 * (m - s.regs regidx)

private theorem buildPrefixNonempty_spec {w : ℕ} (pat : List ℕ) (hpos : 0 < pat.length)
    (x : Data 15)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hlen : x.regs patLen = pat.length)
    (hf_pat : Fits w (x.regs patBase + pat.length))
    (hf_pi : Fits w (x.regs piBase + (pat.length - 1)))
    (hpat : Block.HoldsList (x.regs patBase) pat x.mem)
    (hdisj : x.regs patBase + pat.length ≤ x.regs piBase) :
    ∃ y, ExecWithin w buildPrefixNonempty x y (31 * (pat.length - 1) + 5) ∧
      Block.HoldsList (x.regs piBase) (computePrefix pat.toArray).toList y.mem ∧
      (∀ a, (a < x.regs piBase ∨ x.regs piBase + pat.length ≤ a) → y.mem a = x.mem a) := by
  let pib := x.regs piBase
  let I (s : Data 15) : Prop :=
    1 ≤ s.regs regidx ∧ s.regs regidx ≤ pat.length ∧
      s.regs regk = borderLen pat (s.regs regidx) ∧
      (∀ j < s.regs regidx, s.mem (pib + j) = borderLen pat (j + 1)) ∧
      (∀ a, (a < pib ∨ pib + pat.length ≤ a) → s.mem a = x.mem a)
  refine WP.exists_execWithin ?_
  wram_exec * [buildPrefixNonempty]
  refine WP.loop_potential I (prefixPotential pat.length) ?_ ?_ ?_
  · wram_simp [I, Data.set_mem, Data.write_mem]
    refine ⟨hpos, (borderLen_one pat).symm, fun j hj => ?_, fun a ha =>
      Function.update_of_ne (by omega) _ _⟩
    obtain rfl : j = 0 := by omega
    simp only [pib, Nat.add_zero, Function.update_self, Nat.zero_add, borderLen_one]
  · intro v m hinv hc
    wram_simp [I, Cond.holds_lt, hlen, Data.havoc_mem] at hinv hc
    obtain ⟨hq_pos, _, sk, spi_holds, smem_fr⟩ := hinv
    set q := v regidx
    have hk_lt_q : v regk < q := sk ▸ borderLen_lt (by omega) (List.ne_nil_of_length_pos hpos)
    have hs_pat : Block.HoldsList (x.regs patBase) pat m := by ram_keep hpat using smem_fr
    let pi_q : Array ℕ := Array.ofFn (n := q) fun j => borderLen pat (j.val + 1)
    have hpi_q_sz : pi_q.size = q := Array.size_ofFn
    have hpi_q_tab : IsPrefixTableFor pat.toArray pi_q :=
      ⟨by rw [hpi_q_sz, List.size_toArray]; omega, fun j hj => by
        rw [Array.getElem_ofFn, List.toList_toArray]⟩
    have hs_pi : Block.HoldsList pib pi_q.toList m := fun i => by
      have hi_q : i.val < q := by simpa only [Array.length_toList, hpi_q_sz] using i.isLt
      change m (pib + i.val) = pi_q.toList[i.val]
      rw [spi_holds i.val hi_q, Array.getElem_toList, Array.getElem_ofFn]
    wram_exec * [prefixBody, hs_pat.get q hc]
    wram_call (advanceCode_spec pat pi_q hpi_q_tab.isDecreasingTable _ ..)
      framed [hz, ho, hpi_q_sz, hs_pat, hs_pi] with v' m' ⟨hadv_k, hadv_le, hadv_mem⟩
    have hk'_eq : advance pat.toArray pi_q (v regk) pat[q] = borderLen pat (v regidx + 1) := by
      rw [advance_eq_nextLen pat[q] hpi_q_tab (by rw [hpi_q_sz]; omega)
        (by rw [List.size_toArray]; omega), List.toList_toArray, sk, ← borderLen_succ hq_pos hc]
    have hread_q : m (x.regs patBase + v regidx) = pat[q] := hs_pat.get q hc
    rw [hread_q, hk'_eq] at hadv_k
    rw [hadv_k] at hadv_le
    wram_exec *
    wram_simp [I, prefixPotential, pib, Data.set_mem, Data.write_mem, hread_q, hadv_k, hadv_mem,
      hk'_eq]
    refine ⟨⟨by omega, fun j hj => ?_, fun a ha => ?_⟩, by omega⟩
    · by_cases hjq : j = q
      · subst hjq
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega)]
        exact spi_holds j (by omega)
    · rw [Function.update_of_ne (by omega)]
      exact smem_fr a ha
  · intro v m hinv hstop
    wram_simp [I, Cond.holds_lt, hlen, Data.havoc_mem] at hinv hstop ⊢
    obtain ⟨_, hq_le, _, hy_pi_holds, hy_mem_fr⟩ := hinv
    have hpot₀ : prefixPotential pat.length
        (((x.write pib 0).set regidx 1).set regk 0) = 31 * (pat.length - 1) := by
      unfold prefixPotential
      wram_simp
    refine ⟨by rw [hpot₀], fun ⟨iv, hiv⟩ => ?_, hy_mem_fr⟩
    have hi_len : iv < pat.length := by
      simpa only [Array.length_toList, computePrefix_size, List.size_toArray] using hiv
    have hi_cp : iv < (computePrefix pat.toArray).size := by
      rw [computePrefix_size, List.size_toArray]
      exact hi_len
    change m (pib + iv) = (computePrefix pat.toArray).toList[iv]'hiv
    rw [hy_pi_holds iv (by omega), Array.getElem_toList,
      getElem_computePrefix pat.toArray iv hi_cp, List.toList_toArray]

/-- **KMP failure-table construction on the word RAM.** Starting from `Data.init p` at any word
width `w` with `Fits w (2 * p.length + 1)`, `prefixCode` executes within `31 * p.length + 9`
instructions and writes `(computePrefix p.toArray).toList` as the length-prefixed array at
`y.regs Reg.out = p.length + 1`, preserving the input block `[1, 1 + p.length)`. -/
theorem prefixCode_exec {w : ℕ} (p : List ℕ) (hw : Fits w (2 * p.length + 1)) :
    ∃ y, ExecWithin w prefixCode (Data.init p) y (31 * p.length + 9) ∧
      outputList y.mem (y.regs out) = (computePrefix p.toArray).toList ∧
      y.regs out = p.length + 1 ∧
      Fits w (y.regs out + (computePrefix p.toArray).toList.length) ∧
      Block.HoldsList 1 p y.mem := by
  have hpat_init : Block.HoldsList 1 p (Data.init p : Data 15).mem :=
    (outputList_eq_iff.mp (outputList_init p)).2
  have hcp_len : (computePrefix p.toArray).toList.length = p.length := by
    rw [Array.length_toList, computePrefix_size, List.size_toArray]
  refine WP.exists_execWithin ?_
  wram_exec * [prefixCode, Data.init_regs, Data.init_mem_zero]
  · wram_call (buildPrefixNonempty_spec p hc _ ..) framed with v m ⟨hy_pi, hy_mem_fr⟩
    · wram_simp [outputList_eq_iff, hcp_len, Data.havoc_mem]
      have hpat₁ : Block.HoldsList 1 p
          (Function.update (Data.init p : Data 15).mem (p.length + 1) p.length) := by
        ram_keep hpat_init
      refine ⟨by omega, ⟨?_, by simpa only [Nat.add_assoc] using hy_pi⟩,
        hw.of_le (by omega), by ram_keep hpat₁ using hy_mem_fr⟩
      rw [hy_mem_fr (p.length + 1) (Or.inl (by omega))]
      wram_simp [Data.set_mem, Data.write_mem]
      exact Function.update_self _ _ _
    · ram_keep hpat_init
  · obtain rfl : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hcp_nil : (computePrefix ([] : List ℕ).toArray).toList = [] :=
      List.eq_nil_of_length_eq_zero (by rw [hcp_len, List.length_nil])
    wram_simp [outputList_eq_iff, hcp_nil, Data.set_mem, Data.write_mem]
    exact ⟨⟨Function.update_self _ _ _, Block.holdsList_nil _ _⟩, hw.of_le (by omega),
      Block.holdsList_nil _ _⟩

/-- `prefixProgram` computes `(computePrefix p.toArray).toList` in `31 * |p| + 10` instructions on
every fitting word array at every word width fitting `2 * |p| + 1`. -/
theorem prefixProgram_computesListInTime :
    prefixProgram.ComputesListInTime (fun _ p => p) (fun p _ => 31 * p.length + 10)
      (fun p w => Fits w (2 * p.length + 1)) (fun p => (computePrefix p.toArray).toList) :=
  prefixCode.computesListInTime_program out fun p _ hw _ => by
    obtain ⟨y, hexec, hout, _, hfit, _⟩ := prefixCode_exec p hw
    exact ⟨y, hexec, hout, hfit⟩

/-! ## Execution of `searchCode` -/

private theorem emptyPatCode_spec {w : ℕ} (txt : List ℕ) (hw : Fits w (2 * txt.length + 4))
    (x : Data 15)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hn : x.regs txtLen = txt.length)
    (hout : x.regs out = 3 + txt.length)
    (htxt : Block.HoldsList 3 txt x.mem) :
    ∃ y, ExecWithin w emptyPatCode x y (6 * txt.length + 11) ∧
      outputList y.mem (y.regs out) = kmpMatchesList [] txt ∧
      (kmpMatchesList [] txt).length = txt.length + 1 ∧
      Block.HoldsList 3 txt y.mem := by
  let P (j : ℕ) (s : Data 15) : Prop :=
    s.mem (3 + txt.length) = txt.length + 1 ∧
      (∀ i < j, s.mem (4 + txt.length + i) = i) ∧
      Block.HoldsList 3 txt s.mem
  refine WP.exists_execWithin ?_
  wram_exec * [emptyPatCode]
  refine WP.loop_count (N := txt.length + 1) (T := 4) P (by decide) (by wram_simp)
    (by wram_simp) ?_ ?_ ?_
  · wram_simp [P, Data.set_mem, Data.write_mem]
    exact ⟨Function.update_self _ _ _, fun _ h => h.elim, by ram_keep htxt⟩
  · intro j hj v m hidx hinv
    wram_simp [P, Data.havoc_mem] at hidx hinv
    obtain ⟨shdr, svals, stxt⟩ := hinv
    wram_exec * [emptyPatBody, hidx]
    wram_simp [P, Data.set_mem, Data.write_mem]
    refine ⟨by rw [Function.update_of_ne (by omega)]; exact shdr, fun i hi => ?_, by ram_keep stxt⟩
    by_cases hij : i = j
    · subst hij
      rw [show 3 + txt.length + 1 + i = 4 + txt.length + i by omega, Function.update_self]
    · rw [Function.update_of_ne (by omega)]
      exact svals i (by omega)
  · intro v m _ hinv
    wram_simp [P, Data.havoc_mem] at hinv
    obtain ⟨hy_hdr, hy_vals, hy_txt⟩ := hinv
    have hmatches_nil : kmpMatchesList ([] : List ℕ) txt = List.range (txt.length + 1) := by
      refine (pairwise_lt_kmpMatchesList [] txt).eq_of_mem_iff List.pairwise_lt_range fun s => ?_
      rw [mem_kmpMatchesList_iff, List.mem_range]
      exact ⟨fun ⟨hle, _⟩ => by omega, fun hlt => ⟨by omega, List.nil_prefix⟩⟩
    wram_simp [outputList_eq_iff, hmatches_nil, Data.havoc_mem, hout]
    refine ⟨by omega, ⟨by rw [hy_hdr, List.length_range], fun i => ?_⟩,
      by rw [List.length_range], hy_txt⟩
    have hi : i.val < txt.length + 1 := by simpa only [List.length_range] using i.isLt
    change m (3 + txt.length + 1 + i.val) = (List.range (txt.length + 1))[i.val]
    rw [show 3 + txt.length + 1 + i.val = 4 + txt.length + i.val by omega, hy_vals i.val hi,
      List.getElem_range]

private def searchPotential (n : ℕ) (s : Data 15) : ℕ :=
  10 * s.regs regk + 37 * (n - s.regs regidx)

private structure SearchRegs (I : PatternTextInput) (s : Data 15) : Prop where
  zero_eq : s.regs zero = 0
  one_eq : s.regs one = 1
  pb_eq : s.regs patBase = 3
  pm_eq : s.regs patLen = I.pat.length
  tb_eq : s.regs txtBase = 3 + I.pat.length
  tn_eq : s.regs txtLen = I.txt.length
  pib_eq : s.regs piBase = 3 + I.pat.length + I.txt.length
  out_eq : s.regs out = 3 + 2 * I.pat.length + I.txt.length

private abbrev matchesUpTo (I : PatternTextInput) (n : ℕ) : List ℕ :=
  (kmpMatchesList I.pat I.txt).filter (· + I.pat.length ≤ n)

private structure SearchInv (I : PatternTextInput) (pi : Array ℕ) (s : Data 15) : Prop where
  idx_le : s.regs regidx ≤ I.txt.length
  oc_le : s.regs outCnt ≤ s.regs regidx
  k_eq : s.regs regk = maxPrefixSuffixUpTo I.pat (I.txt.take (s.regs regidx)) (I.pat.length - 1)
  pat_holds : Block.HoldsList 3 I.pat s.mem
  txt_holds : Block.HoldsList (3 + I.pat.length) I.txt s.mem
  pi_holds : Block.HoldsList (3 + I.pat.length + I.txt.length) pi.toList s.mem
  outCnt_eq : s.regs outCnt = (matchesUpTo I (s.regs regidx)).length
  ms_holds : Block.HoldsList (3 + 2 * I.pat.length + I.txt.length + 1)
    (matchesUpTo I (s.regs regidx)) s.mem

private theorem searchBody_spec {w : ℕ} (I : PatternTextInput) (hp : 0 < I.pat.length)
    (hw : Fits w (2 * I.pat.length + 2 * I.txt.length + 4))
    (pi : Array ℕ) (hpi_sz : pi.size = I.pat.length)
    (hpi_tab : IsPrefixTableFor I.pat.toArray pi) (hpi_dec : IsDecreasingTable pi)
    (s : Data 15) (hrs : SearchRegs I s) (hs : SearchInv I pi s)
    (hc : (Cond.lt regidx txtLen).Holds s) :
    WP w searchBody s fun z T => SearchInv I pi z ∧
      T + 2 + searchPotential I.txt.length z ≤ searchPotential I.txt.length s := by
  have hi_lt : s.regs regidx < I.txt.length := by simpa only [Cond.holds_lt, hrs.tn_eq] using hc
  have hi_arr : s.regs regidx < I.txt.toArray.size := by rw [List.size_toArray]; exact hi_lt
  have hk_lt_m : s.regs regk < I.pat.length :=
    hs.k_eq ▸ (maxPrefixSuffixUpTo_le_bound _ _ _).trans_lt (by omega)
  have hpi_len : pi.toList.length = I.pat.length := by rw [Array.length_toList, hpi_sz]
  have hms_le : (matchesUpTo I (s.regs regidx)).length ≤ s.regs regidx := hs.outCnt_eq ▸ hs.oc_le
  wram_exec * [searchBody, hs.txt_holds.get _ hi_lt]
  wram_call (advanceCode_spec I.pat pi hpi_dec _ ..)
    framed [hrs.zero_eq, hrs.one_eq, hrs.pb_eq, hrs.pib_eq, hpi_sz, hs.pat_holds, hs.pi_holds]
    with v m ⟨hadv_k, hadv_le, hadv_mem⟩
  have hk'_max : v regk =
      maxPrefixSuffixUpTo I.pat (I.txt.take (s.regs regidx + 1)) I.pat.length :=
    hadv_k.trans (advance_eq_maxPrefixSuffixUpTo_take_succ (p := I.pat.toArray) (t := I.txt.toArray)
      (by simpa using hp) (by simpa using hpi_sz) hpi_tab hi_arr hs.k_eq)
  by_cases hfull : v regk = I.pat.length
  · have hpsuf : I.pat.toArray.toList <:+ I.txt.toArray.toList.take (s.regs regidx + 1) := by
      have h :=
        take_maxPrefixSuffixUpTo_isSuffix I.pat (I.txt.take (s.regs regidx + 1)) I.pat.length
      rwa [← hk'_max, hfull, List.take_length] at h
    obtain ⟨hm_le_i1, hmatch_here⟩ := (toList_isSuffix_take_iff_isMatchAt hi_arr).mp hpsuf
    rw [List.size_toArray] at hm_le_i1
    have hpi_idx : I.pat.length - 1 < pi.size := by omega
    have hread_pi : m (3 + I.pat.length + I.txt.length + (I.pat.length - 1)) =
        pi[I.pat.length - 1]'hpi_idx :=
      hadv_mem ▸ (hs.pi_holds.get (I.pat.length - 1) (by omega)).trans (Array.getElem_toList _)
    have hk_reset_le : pi[I.pat.length - 1]'hpi_idx ≤ I.pat.length - 1 := hpi_dec _ hpi_idx
    have hk_reset_eq : pi[I.pat.length - 1]'hpi_idx =
        maxPrefixSuffixUpTo I.pat (I.txt.take (s.regs regidx + 1)) (I.pat.length - 1) := by
      rw [hpi_tab.2 _ hpi_idx, List.toList_toArray, Nat.sub_add_cancel hp,
        ← maxPrefixSuffixUpTo_pred_of_eq_length hp (hk'_max.symm.trans hfull)]
    have hms_succ :
        matchesUpTo I (s.regs regidx + 1) =
          matchesUpTo I (s.regs regidx) ++ [s.regs regidx + 1 - I.pat.length] := by
      refine ((pairwise_lt_kmpMatchesList I.pat I.txt).filter _).eq_of_mem_iff ?_ fun sh => ?_
      · rw [List.pairwise_append]
        refine ⟨(pairwise_lt_kmpMatchesList I.pat I.txt).filter _, List.pairwise_singleton _ _,
          fun a ha b hb => ?_⟩
        simp only [List.mem_filter, List.mem_singleton, decide_eq_true_eq] at ha hb
        omega
      · simp only [List.mem_filter, List.mem_append, List.mem_singleton, decide_eq_true_eq,
          kmpMatchesList, mem_kmpMatches_iff]
        constructor
        · rintro ⟨hm, hle⟩
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · exact Or.inr (Nat.eq_sub_of_add_eq heq)
          · exact Or.inl ⟨hm, by omega⟩
        · rintro (⟨hm, hle⟩ | rfl)
          · exact ⟨hm, by omega⟩
          · exact ⟨hmatch_here, by omega⟩
    wram_exec * [searchPostBranch, hfull, hread_pi]
    refine ⟨?_, ?_⟩
    · constructor <;> wram_simp [Data.set_mem, Data.write_mem, hadv_mem, hk_reset_eq, hms_succ,
        List.length_append, List.length_singleton]
      · omega
      · omega
      · ram_keep hs.pat_holds
      · ram_keep hs.txt_holds
      · ram_keep hs.pi_holds
      · rw [Nat.add_comm (matchesUpTo _ _).length 1, ← Nat.add_assoc]
        exact hs.ms_holds.append_one _
    · unfold searchPotential
      wram_simp
      omega
  · have hk'_lt_m : maxPrefixSuffixUpTo I.pat (I.txt.take (s.regs regidx + 1)) I.pat.length <
        I.pat.length :=
      lt_of_le_of_ne (maxPrefixSuffixUpTo_le_length _ _ _) (hk'_max ▸ hfull)
    have hk'_pred : v regk =
        maxPrefixSuffixUpTo I.pat (I.txt.take (s.regs regidx + 1)) (I.pat.length - 1) := by
      rw [hk'_max, maxPrefixSuffixUpTo_pred_of_lt_length hk'_lt_m]
    have hms_eq : matchesUpTo I (s.regs regidx + 1) = matchesUpTo I (s.regs regidx) := by
      refine List.filter_congr fun sh hsh => ?_
      rw [decide_eq_decide]
      refine ⟨fun hle => ?_, fun hle => by omega⟩
      by_contra hgt
      have hm := (mem_kmpMatches_iff I.pat.toArray I.txt.toArray sh).mp hsh
      have hsuf := (toList_isSuffix_take_iff_isMatchAt (p := I.pat.toArray) hi_arr).mpr
        ⟨by rw [List.size_toArray]; omega,
          by rwa [show s.regs regidx + 1 - I.pat.toArray.size = sh by
            rw [List.size_toArray]; omega]⟩
      have := le_maxPrefixSuffixUpTo (B := I.pat.length) le_rfl le_rfl
        (by simpa only [List.take_length] using hsuf)
      omega
    wram_exec * [searchPostBranch, hfull]
    refine ⟨?_, ?_⟩
    · constructor <;> wram_simp [Data.set_mem, hadv_mem, hk'_pred, hms_eq, hs.outCnt_eq,
        hs.pat_holds, hs.txt_holds, hs.pi_holds, hs.ms_holds]
      all_goals omega
    · unfold searchPotential
      wram_simp
      omega

private theorem nonemptyPatCode_spec {w : ℕ} (I : PatternTextInput) (hp : 0 < I.pat.length)
    (hw : Fits w (2 * I.pat.length + 2 * I.txt.length + 4))
    (x : Data 15) (hrx : SearchRegs I x)
    (hpat : Block.HoldsList 3 I.pat x.mem)
    (htxt : Block.HoldsList (3 + I.pat.length) I.txt x.mem) :
    ∃ y, ExecWithin w nonemptyPatCode x y (31 * I.pat.length + 37 * I.txt.length + 11) ∧
      outputList y.mem (y.regs out) = kmpMatchesList I.pat I.txt ∧
      (kmpMatchesList I.pat I.txt).length ≤ I.txt.length ∧
      Block.HoldsList 3 I.pat y.mem ∧
      Block.HoldsList (3 + I.pat.length) I.txt y.mem := by
  refine WP.exists_execWithin ?_
  unfold nonemptyPatCode
  refine WP.seq ?_
  wram_call (buildPrefixNonempty_spec I.pat hp x ..)
    framed [hrx.zero_eq, hrx.one_eq, hrx.pm_eq, hrx.pb_eq, hrx.pib_eq, hpat]
    with v₁ m₁ ⟨hpi_holds₁, hmem_fr₁⟩
  wram_exec *
  generalize hpi_def : computePrefix I.pat.toArray = pi
  rw [hpi_def] at hpi_holds₁
  have hpi_sz : pi.size = I.pat.length := by rw [← hpi_def, computePrefix_size, List.size_toArray]
  have hpi_tab : IsPrefixTableFor I.pat.toArray pi :=
    hpi_def ▸ (isPrefixTableFor_computePrefix _).2
  have hpi_dec : IsDecreasingTable pi := hpi_def ▸ isDecreasingTable_computePrefix _
  refine WP.loop_potential (SearchInv I pi) (searchPotential I.txt.length) ?_
    (fun _ _ hinv hc => searchBody_spec I hp hw pi hpi_sz hpi_tab hpi_dec _
      (by struct_frame hrx) hinv hc) ?_
  · have hnil : matchesUpTo I 0 = [] :=
      List.filter_eq_nil_iff.mpr fun _ _ => by simp only [decide_eq_true_eq]; omega
    have hk0 : 0 = maxPrefixSuffixUpTo I.pat (I.txt.take 0) (I.pat.length - 1) := by
      have := (take_maxPrefixSuffixUpTo_isSuffix I.pat [] (I.pat.length - 1)).length_le
      simp only [List.take_zero, List.length_take, List.length_nil] at *
      omega
    constructor <;> wram_simp [Data.set_mem, Data.havoc_mem, hnil, List.length_nil, hpi_holds₁,
      Block.holdsList_nil]
    · exact Nat.zero_le _
    · exact hk0
    · ram_keep hpat using hmem_fr₁
    · ram_keep htxt using hmem_fr₁
  · intro v₂ m₂ hy_inv hstop
    obtain ⟨hy_i_le, hy_oc_le, -, hy_pat, hy_txt, -, hy_oc_eq, hy_ms⟩ := hy_inv
    wram_simp [Cond.holds_lt, hrx.tn_eq, Data.havoc_mem] at hstop hy_i_le hy_oc_le hy_pat hy_txt
    wram_simp [Data.havoc_mem] at hy_oc_eq hy_ms
    have hy_i_eq : v₂ regidx = I.txt.length := by omega
    have hms_all : matchesUpTo I I.txt.length = kmpMatchesList I.pat I.txt :=
      List.filter_eq_self.mpr fun sh hsh => by
        have := ((mem_kmpMatches_iff I.pat.toArray I.txt.toArray sh).mp hsh).1
        simp only [List.size_toArray] at this
        exact decide_eq_true this
    rw [hy_i_eq, hms_all] at hy_oc_eq hy_ms
    rw [hy_i_eq] at hy_oc_le
    have hpot₂ : searchPotential I.txt.length
        ((((x.havoc buildPrefixNonempty v₁ m₁).set outCnt 0).set regidx 0).set regk 0) =
        37 * I.txt.length := by
      unfold searchPotential
      wram_simp
    wram_exec *
    wram_simp [outputList_eq_iff, Data.write_mem, Data.havoc_mem, hrx.out_eq, hpot₂]
    exact ⟨⟨by rw [Function.update_self, hy_oc_eq], by ram_keep hy_ms⟩,
      by omega, by ram_keep hy_pat, by ram_keep hy_txt⟩

/-- **End-to-end KMP pattern search on the word RAM.** Starting from `Data.init I.encode` at any
word width `w` with `Fits w (2 * I.pat.length + 2 * I.txt.length + 4)`, `searchCode` executes
within `31 * I.pat.length + 37 * I.txt.length + 22` instructions and writes
`kmpMatchesList I.pat I.txt` as the length-prefixed array at
`y.regs Reg.out = 3 + 2 * I.pat.length + I.txt.length`, preserving the pattern and text blocks at
`[3, 3 + I.pat.length)` and `[3 + I.pat.length, 3 + I.pat.length + I.txt.length)`. -/
theorem searchCode_exec {w : ℕ} (I : PatternTextInput)
    (hw : Fits w (2 * I.pat.length + 2 * I.txt.length + 4)) :
    ∃ y, ExecWithin w searchCode (Data.init I.encode) y
        (31 * I.pat.length + 37 * I.txt.length + 22) ∧
      outputList y.mem (y.regs out) = kmpMatchesList I.pat I.txt ∧
      y.regs out = 3 + 2 * I.pat.length + I.txt.length ∧
      Fits w (y.regs out + (kmpMatchesList I.pat I.txt).length) ∧
      Block.HoldsList 3 I.pat y.mem ∧
      Block.HoldsList (3 + I.pat.length) I.txt y.mem := by
  rcases I with ⟨pat, txt⟩
  obtain ⟨hm1, hm2, -, hpat, htxt⟩ := PatternTextInput.init_blocks ⟨pat, txt⟩ (r := 15)
  dsimp only at hw hpat htxt ⊢
  refine WP.exists_execWithin ?_
  wram_exec * [searchCode, searchSetup, Data.init_regs, hm1, hm2]
  · wram_call (nonemptyPatCode_spec ⟨pat, txt⟩ hc hw _ ..) framed [hpat, htxt] with v m
      ⟨hout_list, hlen_le, hpat', htxt'⟩
    · exact ⟨by omega, hout_list, by omega, hw.of_le (by omega), hpat', htxt'⟩
    · constructor <;> wram_simp
      omega
  · obtain rfl : pat = [] := List.eq_nil_of_length_eq_zero (by omega)
    wram_call (emptyPatCode_spec txt (hw.of_le (by omega)) _ ..) framed [htxt] with v m
      ⟨hout_list, hlen_eq, htxt'⟩
    exact ⟨by omega, hout_list, by omega, hw.of_le (by omega), Block.holdsList_nil _ _, htxt'⟩

/-- `searchProgram` computes `kmpMatchesList I.pat I.txt` in
`31 * |I.pat| + 37 * |I.txt| + 23` instructions on every fitting `PatternTextInput` at every word
width fitting `2 * |I.pat| + 2 * |I.txt| + 4`. -/
theorem searchProgram_computesListInTime :
    searchProgram.ComputesListInTime (fun _ (I : PatternTextInput) => I.encode)
      (fun I _ => 31 * I.pat.length + 37 * I.txt.length + 23)
      (fun I w => Fits w (2 * I.pat.length + 2 * I.txt.length + 4))
      (fun I => kmpMatchesList I.pat I.txt) :=
  searchCode.computesListInTime_program out fun I _ hw _ => by
    obtain ⟨y, hexec, hout, _, hfit, _, _⟩ := searchCode_exec I hw
    exact ⟨y, hexec, hout, hfit⟩

end Cslib.Algorithms.WordRAM.KMP
