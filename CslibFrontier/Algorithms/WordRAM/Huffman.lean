/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import CslibFrontier.Computability.WordRAM.ListOutput

import CslibFrontier.Algorithms.WordRAM.MergeSort
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD

/-!
# Huffman Tree and Codeword-Length Construction on the Word RAM

This module implements van Leeuwen's two-queue Huffman construction ([VanLeeuwen1976]) and
unsorted Huffman coding ([Huffman1952]; [CLRS2009], Section 16.3) as deterministic structured and
compiled programs over `Cslib.WordRAM.Basis.standard`, charging every array load, store, address
calculation, weight addition, comparison, loop test, and final `halt`:

1. **Linear-time `O(n)` construction from pre-sorted weights (`fromSortedCode`,
   `fromSortedProgram`)**: given `n = ws.length` nondecreasing symbol weights `ws : List ℕ` in
   standard Word-RAM input layout (`State.init ws`), runs `n - 1` iterations of van Leeuwen's
   two-queue merge pass directly over the input leaf slice and an internal-node FIFO array, records
   explicit left/right child arrays in memory, propagates root-to-leaf depths in a single reverse
   pass of `n - 1` iterations, and halts within `57 * n + 24` instructions outputting the exact
   per-symbol Huffman codeword-length list via `ExecutesList` whenever `Fits w (6 * n + 2)` and
   `Fits w ws.sum`.
2. **`O(n log n)` construction from arbitrary unsorted weights (`huffmanCode`,
   `huffmanProgram`)**: sorts an index permutation `[0, …, n - 1]` by nondecreasing input weight
   using `Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm`, gathers the sorted weight array,
   invokes the shared two-queue subroutine, and scatters the resulting leaf depths back to the
   original symbol indices within `52 * n * Nat.clog 2 n + 82 * n + 47` instructions whenever
   `Fits w (10 * n + 3)` and `Fits w ws.sum`.

## Main definitions

* `Cslib.Algorithms.WordRAM.Huffman.symWeight`: symbol weight lookup `i ↦ ws[i]` on `Fin ws.length`.
* `Cslib.Algorithms.WordRAM.Huffman.Reg.out`: output register (`Fin 23`) holding the returned
  length-prefixed codeword-length array address.
* `Cslib.Algorithms.WordRAM.Huffman.fromSortedCode`,
  `Cslib.Algorithms.WordRAM.Huffman.fromSortedProgram`: `O(n)` Word-RAM Huffman construction from
  pre-sorted weights.
* `Cslib.Algorithms.WordRAM.Huffman.huffmanCode`,
  `Cslib.Algorithms.WordRAM.Huffman.huffmanProgram`: `O(n log n)` Word-RAM Huffman construction
  from arbitrary unsorted weights.

## Main results

* `Cslib.Algorithms.WordRAM.Huffman.fromSortedCode_exec`,
  `Cslib.Algorithms.WordRAM.Huffman.fromSortedProgram_spec`: `57 * n + 23` structured /
  `57 * n + 24` compiled Word-RAM instruction bounds, input-slice preservation, `ExecutesList`
  codeword-length output, `IsHuffmanBuild` certificate (covering full-tree and `IsPrefixFree`
  optimality for all `n ≥ 1`, with the degenerate `n = 1` case producing `lens = [0]` and
  `CodeTree.leaf 0`), and uniquely decodable feasibility (`IsUniquelyDecodable T.codewordSet`) and
  optimality for `2 ≤ n` on pre-sorted weights at word widths fitting `6 * n + 2` and `ws.sum`.
* `Cslib.Algorithms.WordRAM.Huffman.huffmanCode_exec`,
  `Cslib.Algorithms.WordRAM.Huffman.huffmanProgram_spec`: `52 * n * Nat.clog 2 n + 82 * n + 46`
  structured / `+ 47` compiled Word-RAM instruction bounds, input-slice preservation,
  `ExecutesList` codeword-length output, `IsHuffmanBuild` certificate (with the same `n = 1`,
  `lens = [0]` degeneracy), and uniquely decodable feasibility and optimality for `2 ≤ n` on
  arbitrary weights at word widths fitting `10 * n + 3` and `ws.sum`.

## References

* [VanLeeuwen1976] Jan van Leeuwen, *On the Construction of Huffman Trees*, ICALP 1976, pp. 382–410.
* [Huffman1952] David A. Huffman, *A Method for the Construction of Minimum-Redundancy Codes*, 1952.
* [CLRS2009] Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein,
  *Introduction to Algorithms* (3rd ed.), Section 16.3, 2009.
-/

public section

namespace Cslib.Algorithms.WordRAM.Huffman

open Cslib.WordRAM
open Cslib.Algorithms.Lean.Huffman

/-- Weight of symbol `i : Fin ws.length` in weight list `ws`. -/
@[expose] def symWeight (ws : List ℕ) (i : Fin ws.length) : ℕ := ws[i]

/-! ## Private Arithmetic and Optimality Helpers -/

private theorem map_range_sub_eq_cons {α : Type*} (f : ℕ → α) {i n : ℕ} (hi : i < n) :
    (List.range (n - i)).map (fun d => f (i + d)) =
      f i :: (List.range (n - (i + 1))).map (fun d => f (i + 1 + d)) := by
  have hsub : n - i = (n - (i + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero, Function.comp_def, List.cons.injEq, true_and]
  refine List.map_congr_left fun d _ => ?_
  rw [show i + (d + 1) = i + 1 + d by omega]

private theorem ud_opt_of_huffmanBuild {ws : List ℕ} {T : CodeTree (Fin ws.length)}
    (hbuild : IsHuffmanBuild (symWeight ws) ((List.finRange ws.length).map .leaf) T)
    (hperm : T.leaves.Perm (List.finRange ws.length)) (h2 : 2 ≤ ws.length) :
    InformationTheory.IsUniquelyDecodable T.codewordSet ∧
    ∀ code : Fin ws.length → List Bool,
      Set.InjOn code {a | a ∈ List.finRange ws.length} →
      InformationTheory.IsUniquelyDecodable (code '' {a | a ∈ List.finRange ws.length}) →
      T.weightedPathLength (symWeight ws) ≤
        ((List.finRange ws.length).map fun a => (code a).length * symWeight ws a).sum := by
  have h2_fin : 2 ≤ (List.finRange ws.length).length := by simpa using h2
  exact ⟨T.isUniquelyDecodable_codewordSet_iff.mpr (hperm.length_eq.symm ▸ h2_fin),
    fun code hinj hud =>
      (hbuild.weightedPathLength_le_of_isUniquelyDecodable
        h2_fin (List.nodup_finRange _) (fun _ _ => Nat.zero_le _) hinj hud).2⟩

/-! ## Register File (`Fin 23`) -/

namespace Reg

private abbrev zero : Fin 23 := 0
private abbrev one : Fin 23 := 1
private abbrev len : Fin 23 := 2
private abbrev wtBase : Fin 23 := 3
private abbrev workBase : Fin 23 := 4
private abbrev keyBase : Fin 23 := 5
private abbrev permBase : Fin 23 := 6
private abbrev bufBase : Fin 23 := 7
private abbrev finalOut : Fin 23 := 8
/-- Output register holding the base address of the length-prefixed codeword-length list. -/
abbrev out : Fin 23 := 9
private abbrev nSub1 : Fin 23 := 10
private abbrev i1 : Fin 23 := 11
private abbrev h2 : Fin 23 := 12
private abbrev step : Fin 23 := 13
private abbrev uA : Fin 23 := 14
private abbrev wA : Fin 23 := 15
private abbrev uB : Fin 23 := 16
private abbrev wB : Fin 23 := 17
private abbrev addr : Fin 23 := 18
private abbrev tmp1 : Fin 23 := 19
private abbrev tmp2 : Fin 23 := 20
private abbrev tmp3 : Fin 23 := 21

end Reg

open Reg

private def sortMap (r : Fin 18) : Fin 23 :=
  if r.val = 0 then len
  else if r.val = 1 then keyBase
  else if r.val = 2 then permBase
  else if r.val = 3 then bufBase
  else ⟨r.val + 5, by omega⟩

private theorem sortMap_injective : Function.Injective sortMap := by decide

/-! ## Two-Queue Huffman Core (`O(n)` on pre-sorted weights) -/

private def popOne : Code .standard 23 := ram[
  if i1 < len then [
    if h2 < step then [
      addr ← wtBase + i1; tmp1 ← *addr;
      addr ← workBase + h2; tmp2 ← *addr;
      if tmp2 < tmp1 then [
        uB ← len + h2; wB ← tmp2; h2 ← h2 + one
      ] else [
        uB ← i1; wB ← tmp1; i1 ← i1 + one
      ]
    ] else [
      addr ← wtBase + i1; tmp1 ← *addr;
      uB ← i1; wB ← tmp1; i1 ← i1 + one
    ]
  ] else [
    addr ← workBase + h2; tmp2 ← *addr;
    uB ← len + h2; wB ← tmp2; h2 ← h2 + one
  ] ]

private def mergeTail : Code .standard 23 := ram[
  tmp1 ← wA + wB;
  addr ← workBase + step; *addr ← tmp1;
  tmp2 ← workBase + len; addr ← tmp2 + step; *addr ← uA;
  tmp2 ← tmp2 + len; addr ← tmp2 + step; *addr ← uB;
  step ← step + one ]

private def mergePopTwo : Code .standard 23 :=
  .seq popOne (.seq (.op (.copy uA uB)) (.seq (.op (.copy wA wB)) popOne))

private def mergeBody : Code .standard 23 :=
  .seq mergePopTwo mergeTail

private def depthBody : Code .standard 23 := ram[
  tmp1 ← nSub1 - one;
  uA ← tmp1 - step;
  uB ← len + uA;
  tmp2 ← out + one;
  addr ← tmp2 + uB; tmp3 ← *addr;
  tmp3 ← tmp3 + one;
  tmp1 ← workBase + len;
  addr ← tmp1 + uA; wA ← *addr;
  tmp1 ← tmp1 + len;
  addr ← tmp1 + uA; wB ← *addr;
  addr ← tmp2 + wA; *addr ← tmp3;
  addr ← tmp2 + wB; *addr ← tmp3;
  step ← step + one ]

private def twoQueueCore : Code .standard 23 := ram[
  if zero < len then [
    nSub1 ← len - one;
    i1 ← #0;
    h2 ← #0;
    step ← #0;
    while step < nSub1 do [ ⟪mergeBody⟫ ];
    tmp1 ← len + len;
    tmp1 ← tmp1 + len;
    out ← workBase + tmp1;
    *out ← len;
    tmp2 ← out + one;
    tmp3 ← nSub1 + nSub1;
    addr ← tmp2 + tmp3;
    *addr ← zero;
    step ← #0;
    while step < nSub1 do [ ⟪depthBody⟫ ]
  ] else [
    out ← workBase;
    *out ← zero
  ] ]

private def Avail (n i₁ h₂ s u : ℕ) : Prop :=
  (i₁ ≤ u ∧ u < n) ∨ (n + h₂ ≤ u ∧ u < n + s)

private def mkQ1 {n : ℕ} (hn : 0 < n) (sws : List ℕ) (trees : List (CodeTree (Fin n))) (i₁ : ℕ) :
    List (WeightedTree (Fin n) ℕ) :=
  (List.range (n - i₁)).map fun d =>
    ⟨trees.getD (i₁ + d) (.leaf ⟨0, hn⟩), sws.getD (i₁ + d) 0⟩

private def mkQ2 {n : ℕ} (hn : 0 < n) (trees : List (CodeTree (Fin n))) (mem : ℕ → ℕ)
    (wb h₂ s : ℕ) : List (WeightedTree (Fin n) ℕ) :=
  (List.range (s - h₂)).map fun d =>
    ⟨trees.getD (n + (h₂ + d)) (.leaf ⟨0, hn⟩), mem (wb + (h₂ + d))⟩

private theorem mkQ1_eq_nil {n : ℕ} (hn : 0 < n) (sws : List ℕ)
    (trees : List (CodeTree (Fin n))) {i₁ : ℕ} (hi : n ≤ i₁) :
    mkQ1 hn sws trees i₁ = [] := by
  have h0 : n - i₁ = 0 := by omega
  simp [mkQ1, h0]

private theorem mkQ1_eq_cons {n : ℕ} (hn : 0 < n) (sws : List ℕ)
    (trees : List (CodeTree (Fin n))) {i₁ : ℕ} (hi : i₁ < n) :
    mkQ1 hn sws trees i₁ =
      ⟨trees.getD i₁ (.leaf ⟨0, hn⟩), sws.getD i₁ 0⟩ :: mkQ1 hn sws trees (i₁ + 1) :=
  map_range_sub_eq_cons (α := WeightedTree (Fin n) ℕ)
    (fun k => ⟨trees.getD k (.leaf ⟨0, hn⟩), sws.getD k 0⟩) hi

private theorem mkQ2_eq_nil {n : ℕ} (hn : 0 < n) (trees : List (CodeTree (Fin n)))
    (mem : ℕ → ℕ) (wb : ℕ) {h₂ s : ℕ} (hh : s ≤ h₂) :
    mkQ2 hn trees mem wb h₂ s = [] := by
  have h0 : s - h₂ = 0 := by omega
  simp [mkQ2, h0]

private theorem mkQ2_eq_cons {n : ℕ} (hn : 0 < n) (trees : List (CodeTree (Fin n)))
    (mem : ℕ → ℕ) (wb : ℕ) {h₂ s : ℕ} (hh : h₂ < s) :
    mkQ2 hn trees mem wb h₂ s =
      ⟨trees.getD (n + h₂) (.leaf ⟨0, hn⟩), mem (wb + h₂)⟩ ::
        mkQ2 hn trees mem wb (h₂ + 1) s :=
  map_range_sub_eq_cons (α := WeightedTree (Fin n) ℕ)
    (fun k => ⟨trees.getD (n + k) (.leaf ⟨0, hn⟩), mem (wb + k)⟩) hh

private theorem mkQ1_append_tree {n : ℕ} (hn : 0 < n) (sws : List ℕ)
    (trees : List (CodeTree (Fin n))) (T : CodeTree (Fin n)) (htrees : n ≤ trees.length) (i₁ : ℕ) :
    mkQ1 hn sws (trees ++ [T]) i₁ = mkQ1 hn sws trees i₁ := by
  unfold mkQ1
  refine List.map_congr_left fun d hd => ?_
  rw [List.mem_range] at hd
  rw [List.getD_append trees [T] _ _ (by omega)]

private theorem mkQ2_snoc {n : ℕ} (hn : 0 < n) (trees : List (CodeTree (Fin n)))
    (T : CodeTree (Fin n)) (mem mem' : ℕ → ℕ) (wb h₂ s wt : ℕ)
    (hlen_t : trees.length = n + s) (h₂_le : h₂ ≤ s)
    (hmem_old : ∀ k < s, mem' (wb + k) = mem (wb + k))
    (hmem_new : mem' (wb + s) = wt) :
    mkQ2 hn (trees ++ [T]) mem' wb h₂ (s + 1) =
      mkQ2 hn trees mem wb h₂ s ++ [⟨T, wt⟩] := by
  have hsub : s + 1 - h₂ = (s - h₂) + 1 := by omega
  rw [mkQ2, hsub, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · unfold mkQ2
    refine List.map_congr_left fun d hd => ?_
    rw [List.mem_range] at hd
    rw [List.getD_append trees [T] _ _ (by omega), hmem_old (h₂ + d) (by omega)]
  · have h_eq : h₂ + (s - h₂) = s := by omega
    have h_len : n + s = trees.length := hlen_t.symm
    rw [h_eq, h_len, List.getD_append_cons_length trees [] T, hmem_new]

private def PopOnePost {n : ℕ} (hn_pos : 0 < n) (sws : List ℕ)
    (trees : List (CodeTree (Fin n))) (wb s : ℕ) (x : Data 23)
    (q₂ : FifoQueue (WeightedTree (Fin n) ℕ)) (y : Data 23) : Prop :=
  ∃ q₂' : FifoQueue (WeightedTree (Fin n) ℕ),
    y.mem = x.mem ∧
    y.regs i1 ≤ n ∧ y.regs h2 ≤ s ∧
    (n - y.regs i1) + (s - y.regs h2) + 1 = (n - x.regs i1) + (s - x.regs h2) ∧
    y.regs uB < n + s ∧ Avail n (x.regs i1) (x.regs h2) s (y.regs uB) ∧
    (∀ v, Avail n (y.regs i1) (y.regs h2) s v ↔
      Avail n (x.regs i1) (x.regs h2) s v ∧ v ≠ y.regs uB) ∧
    q₂'.WF ∧
    q₂'.toList = mkQ2 hn_pos trees x.mem wb (y.regs h2) s ∧
    popMin (mkQ1 hn_pos sws trees (x.regs i1)) q₂ =
      some (⟨trees.getD (y.regs uB) (.leaf ⟨0, hn_pos⟩), y.regs wB⟩,
        mkQ1 hn_pos sws trees (y.regs i1), q₂')

private theorem popOne_spec {w n wb wtb s : ℕ} (hn_pos : 0 < n)
    {sws : List ℕ} (hlen : sws.length = n)
    {trees : List (CodeTree (Fin n))}
    (x : Data 23)
    (ho : x.regs one = 1) (hn : x.regs len = n) (hwtb : x.regs wtBase = wtb)
    (hwb : x.regs workBase = wb) (hs : x.regs step = s)
    (hi1_le : x.regs i1 ≤ n) (hh2_le : x.regs h2 ≤ s) (hs_le : s ≤ n)
    (hne : 1 ≤ (n - x.regs i1) + (s - x.regs h2))
    (hsws : Block.HoldsList wtb sws x.mem)
    (hfit_wtb : Fits w (wtb + n)) (hfit_wb : Fits w (wb + 2 * n))
    {q₂ : FifoQueue (WeightedTree (Fin n) ℕ)} (hwf : q₂.WF)
    (hq₂ : q₂.toList = mkQ2 hn_pos trees x.mem wb (x.regs h2) s) :
    ∃ y : Data 23, ExecWithin w popOne x y 11 ∧
      PopOnePost hn_pos sws trees wb s x q₂ y := by
  have hread1 (hi : x.regs i1 < n) : x.mem (wtb + x.regs i1) = sws.getD (x.regs i1) 0 := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hsws.get _ (by omega)
  have hpop1 (hi : x.regs i1 < n)
      (hle : x.regs h2 < s → sws.getD (x.regs i1) 0 ≤ x.mem (wb + x.regs h2)) :
      popMin (mkQ1 hn_pos sws trees (x.regs i1)) q₂ =
        some (⟨trees.getD (x.regs i1) (.leaf ⟨0, hn_pos⟩), sws.getD (x.regs i1) 0⟩,
          mkQ1 hn_pos sws trees (x.regs i1 + 1), q₂) := by
    have hpm := popMin_spec_toList (mkQ1 hn_pos sws trees (x.regs i1)) hwf
    have hq1 := mkQ1_eq_cons hn_pos sws trees hi
    rw [hq1, hq₂] at hpm
    by_cases hh : x.regs h2 < s
    · rw [mkQ2_eq_cons hn_pos trees x.mem wb hh] at hpm
      simpa only [hq1, hle hh, ↓reduceIte] using hpm
    · rw [mkQ2_eq_nil hn_pos trees x.mem wb (by omega : s ≤ x.regs h2)] at hpm
      rwa [hq1]
  have hpop2 (hh : x.regs h2 < s)
      (hlt : x.regs i1 < n → x.mem (wb + x.regs h2) < sws.getD (x.regs i1) 0) :
      ∃ q₂' : FifoQueue (WeightedTree (Fin n) ℕ),
        popMin (mkQ1 hn_pos sws trees (x.regs i1)) q₂ =
          some (⟨trees.getD (n + x.regs h2) (.leaf ⟨0, hn_pos⟩), x.mem (wb + x.regs h2)⟩,
            mkQ1 hn_pos sws trees (x.regs i1), q₂') ∧
        q₂'.WF ∧ q₂'.toList = mkQ2 hn_pos trees x.mem wb (x.regs h2 + 1) s := by
    have hpm := popMin_spec_toList (mkQ1 hn_pos sws trees (x.regs i1)) hwf
    rw [hq₂, mkQ2_eq_cons hn_pos trees x.mem wb hh] at hpm
    by_cases hi : x.regs i1 < n
    · have hq1 := mkQ1_eq_cons hn_pos sws trees hi
      rw [hq1] at hpm
      have hnle : ¬(sws.getD (x.regs i1) 0 ≤ x.mem (wb + x.regs h2)) := by
        have := hlt hi
        omega
      simpa only [hq1, hnle, ↓reduceIte] using hpm
    · have hq1 := mkQ1_eq_nil hn_pos sws trees (by omega : n ≤ x.regs i1)
      rw [hq1] at hpm
      simpa only [hq1] using hpm
  have finish {y : Data 23} {q₂' : FifoQueue (WeightedTree (Fin n) ℕ)}
      (hmem : y.mem = x.mem)
      (hstep : (y.regs i1 = x.regs i1 + 1 ∧ y.regs h2 = x.regs h2 ∧ y.regs uB = x.regs i1 ∧
          x.regs i1 < n) ∨
        (y.regs i1 = x.regs i1 ∧ y.regs h2 = x.regs h2 + 1 ∧ y.regs uB = n + x.regs h2 ∧
          x.regs h2 < s))
      (hwf' : q₂'.WF) (hto' : q₂'.toList = mkQ2 hn_pos trees x.mem wb (y.regs h2) s)
      (hpop : popMin (mkQ1 hn_pos sws trees (x.regs i1)) q₂ =
        some (⟨trees.getD (y.regs uB) (.leaf ⟨0, hn_pos⟩), y.regs wB⟩,
          mkQ1 hn_pos sws trees (y.regs i1), q₂')) :
      PopOnePost hn_pos sws trees wb s x q₂ y := by
    refine ⟨q₂', hmem, by omega, by omega, by omega, by omega, ?_, ?_, hwf', hto', hpop⟩
    · simp only [Avail]
      omega
    · intro v
      simp only [Avail]
      omega
  refine WP.exists_execWithin ?_
  wram_exec * [popOne]
  · rename_i hi hh
    obtain ⟨q₂', hpop, hwf', hto'⟩ := hpop2 hh (fun _ => by rwa [← hread1 hi])
    exact finish rfl (Or.inr ⟨by wram_simp, by wram_simp, by wram_simp, hh⟩) hwf'
      (by wram_simp [hto']) (by wram_simp [hpop])
  · rename_i hi hh
    exact finish rfl (Or.inl ⟨by wram_simp, by wram_simp, by wram_simp, hi⟩) hwf
      (by wram_simp [hq₂])
      (by wram_simp [hread1 hi, hpop1 hi (fun _ => by rw [← hread1 hi]; omega)])
  · rename_i hi
    exact finish rfl (Or.inl ⟨by wram_simp, by wram_simp, by wram_simp, hi⟩) hwf
      (by wram_simp [hq₂]) (by wram_simp [hread1 hi, hpop1 hi (by omega)])
  · obtain ⟨q₂', hpop, hwf', hto'⟩ := hpop2 (by omega) (by omega)
    exact finish rfl (Or.inr ⟨by wram_simp, by wram_simp, by wram_simp, by omega⟩) hwf'
      (by wram_simp [hto']) (by wram_simp [hpop])

private structure MergeInv (sws : List ℕ) (hn_pos : 0 < sws.length)
    (wb : ℕ) (x_mem : ℕ → ℕ) (s : ℕ) (y : Data 23) : Prop where
  i1_le : y.regs i1 ≤ sws.length
  h2_le : y.regs h2 ≤ s
  pool_sz : (sws.length - y.regs i1) + (s - y.regs h2) = sws.length - s
  mod : Modifies (Block.mk wb (3 * sws.length)).footprint x_mem y.mem
  state :
    ∃ (trees : List (CodeTree (Fin sws.length))) (i1_hist h2_hist : ℕ → ℕ)
      (q₂ : FifoQueue (WeightedTree (Fin sws.length) ℕ)),
      trees.length = sws.length + s ∧
      (∀ (i : ℕ) (hi : i < sws.length),
        trees.getD i (.leaf ⟨0, hn_pos⟩) = .leaf ⟨i, hi⟩) ∧
      i1_hist 0 = 0 ∧ h2_hist 0 = 0 ∧ i1_hist s = y.regs i1 ∧ h2_hist s = y.regs h2 ∧
      (∀ k < s,
        let u_l := y.mem (wb + sws.length + k)
        let u_r := y.mem (wb + 2 * sws.length + k)
        u_l < sws.length + k ∧ u_r < sws.length + k ∧ u_l ≠ u_r ∧
          trees.getD (sws.length + k) (.leaf ⟨0, hn_pos⟩) =
            .branch (trees.getD u_l (.leaf ⟨0, hn_pos⟩)) (trees.getD u_r (.leaf ⟨0, hn_pos⟩)) ∧
          Avail sws.length (i1_hist k) (h2_hist k) k u_l ∧
          Avail sws.length (i1_hist k) (h2_hist k) k u_r ∧
          (∀ v, Avail sws.length (i1_hist (k + 1)) (h2_hist (k + 1)) (k + 1) v ↔
            (Avail sws.length (i1_hist k) (h2_hist k) k v ∧ v ≠ u_l ∧ v ≠ u_r) ∨
              v = sws.length + k)) ∧
      q₂.WF ∧
      q₂.toList = mkQ2 hn_pos trees y.mem wb (y.regs h2) s ∧
      (∀ e ∈ mkQ1 hn_pos sws trees (y.regs i1) ++ q₂.toList,
        e.wt = e.tree.weight (symWeight sws)) ∧
      (((mkQ1 hn_pos sws trees (y.regs i1) ++ q₂.toList).map WeightedTree.wt).sum = sws.sum) ∧
      twoQueueLoop (mkQ1 hn_pos sws trees (y.regs i1)) q₂ =
        huffmanFromSorted (symWeight sws) (List.finRange sws.length)

private structure DepthInv (sws : List ℕ) (hn_pos : 0 < sws.length)
    (wb : ℕ) (x_mem yM_mem : ℕ → ℕ)
    (trees : List (CodeTree (Fin sws.length))) (i1_hist h2_hist : ℕ → ℕ)
    (T_root : CodeTree (Fin sws.length)) (j : ℕ) (y : Data 23) : Prop where
  mem_out : y.mem (wb + 3 * sws.length) = sws.length
  mem_child : ∀ a, wb + sws.length ≤ a → a < wb + 3 * sws.length → y.mem a = yM_mem a
  mod : Modifies (Block.mk wb (5 * sws.length + 1)).footprint x_mem y.mem
  depths :
    ∀ u, Avail sws.length (i1_hist (sws.length - 1 - j))
        (h2_hist (sws.length - 1 - j)) (sws.length - 1 - j) u →
      u < 2 * sws.length - 1 ∧
      y.mem (wb + 3 * sws.length + 1 + u) ≤ j ∧
      (T_root.leaves.Nodup →
        (trees.getD u (.leaf ⟨0, hn_pos⟩)).leaves.Nodup ∧
        ∀ (a : Fin sws.length) (c : List Bool),
          (trees.getD u (.leaf ⟨0, hn_pos⟩)).encodeSym a = some c →
          ∃ cr, T_root.encodeSym a = some cr ∧
            cr.length = y.mem (wb + 3 * sws.length + 1 + u) + c.length)

private theorem popMin_perm {α β : Type} [LinearOrder β]
    {l₁ l₁' : List (WeightedTree α β)}
    {qf qf' : FifoQueue (WeightedTree α β)} {e : WeightedTree α β}
    (hqwf : qf.WF) (hp : popMin l₁ qf = some (e, l₁', qf')) :
    (l₁ ++ qf.toList).Perm (e :: (l₁' ++ qf'.toList)) := by
  have hsp := popMin_spec_toList l₁ hqwf
  rcases l₁ with _ | ⟨x0, xs0⟩ <;> rcases hto : qf.toList with _ | ⟨y0, ys0⟩
  · rw [hto] at hsp; rw [hsp] at hp; cases hp
  · rw [hto] at hsp; rcases hsp with ⟨q', hp', _, hto'⟩
    rw [hp'] at hp; obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj hp
    simp [hto']
  · rw [hto] at hsp; rw [hsp] at hp; obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj hp
    simp [hto]
  · rw [hto] at hsp; dsimp only at hsp
    by_cases hc : x0.wt ≤ y0.wt
    · simp only [hc, ↓reduceIte] at hsp
      rw [hsp] at hp; obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj hp
      simp [hto]
    · simp only [hc, ↓reduceIte] at hsp
      rcases hsp with ⟨q', hp', _, hto'⟩
      rw [hp'] at hp; obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj hp
      rw [hto']
      exact List.perm_middle

private theorem popTwo_exec {w wtb wb s : ℕ}
    (sws : List ℕ) (hn_pos : 0 < sws.length)
    (trees : List (CodeTree (Fin sws.length)))
    (y : Data 23)
    (hyo : y.regs one = 1) (hyn : y.regs len = sws.length)
    (hywtb : y.regs wtBase = wtb) (hywb : y.regs workBase = wb)
    (hys : y.regs step = s)
    (hyi1 : y.regs i1 ≤ sws.length) (hyh2 : y.regs h2 ≤ s)
    (hlt : s < sws.length - 1)
    (hpool_sz : (sws.length - y.regs i1) + (s - y.regs h2) = sws.length - s)
    (hy_sws : Block.HoldsList wtb sws y.mem)
    (hfit_wtb : Fits w (wtb + sws.length)) (hfit_wb2 : Fits w (wb + 2 * sws.length))
    {q₂ : FifoQueue (WeightedTree (Fin sws.length) ℕ)} (hwf : q₂.WF)
    (hq₂ : q₂.toList = mkQ2 hn_pos trees y.mem wb (y.regs h2) s) :
    ∃ y₂ : Data 23, ExecWithin w mergePopTwo y y₂ 24 ∧
      ∃ (i1_mid : ℕ) (q₂' q₂'' : FifoQueue (WeightedTree (Fin sws.length) ℕ)),
        y₂.mem = y.mem ∧
        y₂.regs i1 ≤ sws.length ∧ y₂.regs h2 ≤ s ∧
        (sws.length - y₂.regs i1) + (s + 1 - y₂.regs h2) = sws.length - (s + 1) ∧
        y₂.regs uA < sws.length + s ∧ y₂.regs uB < sws.length + s ∧
        Avail sws.length (y.regs i1) (y.regs h2) s (y₂.regs uA) ∧
        Avail sws.length (y.regs i1) (y.regs h2) s (y₂.regs uB) ∧
        y₂.regs uB ≠ y₂.regs uA ∧
        (∀ v, Avail sws.length (y₂.regs i1) (y₂.regs h2) s v ↔
          Avail sws.length (y.regs i1) (y.regs h2) s v ∧
            v ≠ y₂.regs uA ∧ v ≠ y₂.regs uB) ∧
        q₂'.WF ∧ q₂''.WF ∧
        q₂''.toList = mkQ2 hn_pos trees y.mem wb (y₂.regs h2) s ∧
        popMin (mkQ1 hn_pos sws trees (y.regs i1)) q₂ =
          some (⟨trees.getD (y₂.regs uA) (.leaf ⟨0, hn_pos⟩), y₂.regs wA⟩,
            mkQ1 hn_pos sws trees i1_mid, q₂') ∧
        popMin (mkQ1 hn_pos sws trees i1_mid) q₂' =
          some (⟨trees.getD (y₂.regs uB) (.leaf ⟨0, hn_pos⟩), y₂.regs wB⟩,
            mkQ1 hn_pos sws trees (y₂.regs i1), q₂'') := by
  refine WP.exists_execWithin ?_
  unfold mergePopTwo
  refine WP.seq ?_
  wram_call (popOne_spec hn_pos rfl y hyo hyn hywtb hywb hys hyi1 hyh2 (by omega) (by omega)
      hy_sws hfit_wtb hfit_wb2 hwf hq₂) framed [PopOnePost] with v₁ m₁
    ⟨q₂', hm₁, hi1_1, hh2_1, hsz1, hua_lt, hua_av, hav1, hwf1, hq2_1, hpop1⟩
  wram_exec *
  wram_call (popOne_spec (s := s) (trees := trees) hn_pos rfl _ (by wram_simp [hyo])
      (by wram_simp [hyn]) (by wram_simp [hywtb]) (by wram_simp [hywb]) (by wram_simp [hys])
      (by wram_simp [hi1_1]) (by wram_simp [hh2_1]) (by omega) (by wram_simp; omega)
      (by wram_simp [hm₁, hy_sws]) hfit_wtb hfit_wb2 hwf1
      (by wram_simp [hm₁, hq2_1])) framed [PopOnePost] with v₂ m₂
    ⟨q₂'', hm₂, hi1_2, hh2_2, hsz2, hub_lt, hub_av1, hav2, hwf2, hq2_2, hpop2⟩
  wram_simp [hm₁] at hm₂ hq2_2
  obtain ⟨hub_av, hub_ne_a⟩ := (hav1 (v₂ uB)).mp hub_av1
  refine ⟨v₁ i1, q₂', q₂'', hm₂, hi1_2, hh2_2, by omega,
    hua_lt, hub_lt, hua_av, hub_av, hub_ne_a,
    fun v => by rw [hav2, hav1]; tauto, hwf1, hwf2, hq2_2, hpop1, hpop2⟩

private theorem mergeBody_exec {w wtb wb s : ℕ}
    (sws : List ℕ) (hn_pos : 0 < sws.length) (x_mem : ℕ → ℕ)
    (hsws : Block.HoldsList wtb sws x_mem)
    (hdisj : wtb + sws.length ≤ wb)
    (hfit_mem : Fits w (wb + 5 * sws.length + 1))
    (hfit_sum : Fits w sws.sum)
    (y : Data 23)
    (hyo : y.regs one = 1) (hyn : y.regs len = sws.length)
    (hywtb : y.regs wtBase = wtb) (hywb : y.regs workBase = wb)
    (hstep : y.regs step = s)
    (hy : MergeInv sws hn_pos wb x_mem s y)
    (hlt : s < sws.length - 1) :
    WP w mergeBody y fun z t =>
      t ≤ 35 ∧ z.regs step = s + 1 ∧ MergeInv sws hn_pos wb x_mem (s + 1) z := by
  obtain ⟨hyi1, hyh2, hpool_sz, hmod,
    trees, i1_hist, h2_hist, q₂, hlen_t, htrees_leaf, hi1_0, hh2_0, hi1_s, hh2_s,
    hhist, hwf, hq₂, hwt_eq, hsum_eq, hloop_eq⟩ := hy
  have hy_sws : Block.HoldsList wtb sws y.mem := by
    ram_keep hsws using hmod
  unfold mergeBody
  refine WP.seq ?_
  wram_call (popTwo_exec sws hn_pos trees y hyo hyn hywtb hywb hstep
      hyi1 hyh2 hlt hpool_sz hy_sws (hfit_mem.of_le (by omega)) (hfit_mem.of_le (by omega))
      hwf hq₂) framed with v₂ m₂
    ⟨i1_mid, q₂', q₂'', hm₂, hi1_2, hh2_2, hpool_next, hua_lt, hub_lt, hua_av, hub_av, hub_ne_a,
      hav_both, hwf1, hwf2, hq2_2, hpop1, hpop2⟩
  have hperm_ab := (popMin_perm hwf hpop1).trans ((popMin_perm hwf1 hpop2).cons _)
  have hsum_ab := (hperm_ab.map WeightedTree.wt).sum_eq
  simp only [List.map_cons, List.sum_cons] at hsum_ab
  have hfit_wt_sum : Fits w (v₂ wA + v₂ wB) := hfit_sum.of_le (by omega)
  wram_exec * [mergeTail, hfit_wt_sum]
  let T_new : CodeTree (Fin sws.length) :=
    .branch (trees.getD (v₂ uA) (.leaf ⟨0, hn_pos⟩)) (trees.getD (v₂ uB) (.leaf ⟨0, hn_pos⟩))
  have hget {j : ℕ} (hj : j < sws.length + s) :
      (trees ++ [T_new]).getD j (.leaf ⟨0, hn_pos⟩) = trees.getD j (.leaf ⟨0, hn_pos⟩) :=
    List.getD_append trees [T_new] _ _ (by omega)
  have hpool_perm_next :
      (mkQ1 hn_pos sws (trees ++ [T_new]) (v₂ i1) ++
          (q₂''.enqueue ⟨T_new, v₂ wA + v₂ wB⟩).toList).Perm
        (⟨T_new, v₂ wA + v₂ wB⟩ :: (mkQ1 hn_pos sws trees (v₂ i1) ++ q₂''.toList)) := by
    rw [mkQ1_append_tree hn_pos sws trees T_new (by omega),
      FifoQueue.toList_enqueue, ← List.append_assoc]
    exact List.perm_append_singleton (⟨T_new, v₂ wA + v₂ wB⟩ : WeightedTree (Fin sws.length) ℕ) _
  refine ⟨by wram_simp, by wram_simp [hi1_2], by wram_simp [Nat.le_succ_of_le hh2_2],
    by wram_simp [hpool_next], ?_,
    trees ++ [T_new],
    (fun k => if k = s + 1 then v₂ i1 else i1_hist k),
    (fun k => if k = s + 1 then v₂ h2 else h2_hist k),
    q₂''.enqueue ⟨T_new, v₂ wA + v₂ wB⟩,
    by simp only [List.length_append, List.length_singleton, hlen_t, Nat.add_assoc],
    fun i hi => (hget (by omega)).trans (htrees_leaf i hi),
    by simp [hi1_0], by simp [hh2_0], by wram_simp, by wram_simp,
    ?_, FifoQueue.wf_enqueue _ _, ?_, ?_, ?_, ?_⟩
  · wram_simp [Data.write_mem, hm₂]
    mem_frame
  · intro k hk
    wram_simp [Data.write_mem, hm₂]
    set zM := Function.update (Function.update (Function.update y.mem
      (wb + s) (v₂ wA + v₂ wB)) (wb + sws.length + s) (v₂ uA))
      (wb + sws.length + sws.length + s) (v₂ uB)
    by_cases hks : k < s
    · have hk_ne : k ≠ s + 1 := by omega
      have hlc : zM (wb + sws.length + k) = y.mem (wb + sws.length + k) := by mem_frame
      have hrc : zM (wb + 2 * sws.length + k) = y.mem (wb + 2 * sws.length + k) := by mem_frame
      rcases hhist k hks with ⟨hl, hr, hne_lr, hbr, hav_l, hav_r, hav_step⟩
      refine ⟨hlc.trans_lt hl, hrc.trans_lt hr, by rwa [hlc, hrc], ?_,
        by simpa [hk_ne, hlc] using hav_l, by simpa [hk_ne, hrc] using hav_r,
        fun v => by simpa [hk_ne, hks.ne, hlc, hrc] using hav_step v⟩
      simp only [hlc, hrc, hget (by omega : sws.length + k < sws.length + s),
        hget (by omega : y.mem (wb + sws.length + k) < sws.length + s),
        hget (by omega : y.mem (wb + 2 * sws.length + k) < sws.length + s), hbr]
    · obtain rfl : k = s := by omega
      have hlc : zM (wb + sws.length + k) = v₂ uA := by
        dsimp only [zM]
        rw [Function.update_of_ne (by omega), Function.update_self]
      have hrc : zM (wb + 2 * sws.length + k) = v₂ uB := by
        dsimp only [zM]
        rw [show wb + 2 * sws.length + k = wb + sws.length + sws.length + k by omega]
        exact Function.update_self _ _ _
      refine ⟨hlc.trans_lt hua_lt, hrc.trans_lt hub_lt, hlc ▸ hrc ▸ hub_ne_a.symm, ?_,
        by simp [hi1_s, hh2_s, hlc, hua_av], by simp [hi1_s, hh2_s, hrc, hub_av], fun v => ?_⟩
      · simp only [hlc, hrc, show sws.length + k = trees.length from hlen_t.symm,
          List.getD_append_cons_length trees [] T_new, hget hua_lt, hget hub_lt, T_new]
      · simp only [↓reduceIte, show ¬(k = k + 1) by omega, hi1_s, hh2_s, hlc, hrc]
        have hvb := hav_both v
        simp only [Avail] at hvb ⊢
        omega
  · wram_simp [Data.write_mem, hm₂]
    rw [FifoQueue.toList_enqueue, hq2_2]
    exact (mkQ2_snoc hn_pos trees T_new y.mem _ wb (v₂ h2) s (v₂ wA + v₂ wB) hlen_t hh2_2
      (fun k hk => by mem_frame)
      (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self])).symm
  · intro e he
    wram_simp at he
    rcases List.mem_cons.mp (hpool_perm_next.subset he) with rfl | hrest
    · have ha := hwt_eq ⟨trees.getD (v₂ uA) (.leaf ⟨0, hn_pos⟩), v₂ wA⟩
        (hperm_ab.symm.subset List.mem_cons_self)
      have hb := hwt_eq ⟨trees.getD (v₂ uB) (.leaf ⟨0, hn_pos⟩), v₂ wB⟩
        (hperm_ab.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      exact congrArg₂ (· + ·) ha hb
    · exact hwt_eq e (hperm_ab.symm.subset
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)))
  · wram_simp
    rw [(hpool_perm_next.map WeightedTree.wt).sum_eq]
    simp only [List.map_cons, List.sum_cons]
    omega
  · wram_simp
    rw [mkQ1_append_tree hn_pos sws trees T_new (by omega), ← hloop_eq]
    conv_rhs => rw [twoQueueLoop_step]
    simp [hpop1, hpop2, T_new]

private theorem depthBody_exec {w wb j : ℕ}
    (sws : List ℕ) (hn_pos : 0 < sws.length) (x_mem yM_mem : ℕ → ℕ)
    (trees : List (CodeTree (Fin sws.length))) (i1_hist h2_hist : ℕ → ℕ)
    (T_root : CodeTree (Fin sws.length))
    (hfit_mem : Fits w (wb + 5 * sws.length + 1))
    (hhist : ∀ k < sws.length - 1,
      let u_l := yM_mem (wb + sws.length + k)
      let u_r := yM_mem (wb + 2 * sws.length + k)
      u_l < sws.length + k ∧ u_r < sws.length + k ∧ u_l ≠ u_r ∧
        trees.getD (sws.length + k) (.leaf ⟨0, hn_pos⟩) =
          .branch (trees.getD u_l (.leaf ⟨0, hn_pos⟩)) (trees.getD u_r (.leaf ⟨0, hn_pos⟩)) ∧
        Avail sws.length (i1_hist k) (h2_hist k) k u_l ∧
        Avail sws.length (i1_hist k) (h2_hist k) k u_r ∧
        (∀ v, Avail sws.length (i1_hist (k + 1)) (h2_hist (k + 1)) (k + 1) v ↔
          (Avail sws.length (i1_hist k) (h2_hist k) k v ∧ v ≠ u_l ∧ v ≠ u_r) ∨
            v = sws.length + k))
    (y : Data 23)
    (hyo : y.regs one = 1) (hyn : y.regs len = sws.length)
    (hywb : y.regs workBase = wb) (hyns : y.regs nSub1 = sws.length - 1)
    (hyout : y.regs out = wb + 3 * sws.length) (hstep : y.regs step = j)
    (hy : DepthInv sws hn_pos wb x_mem yM_mem trees i1_hist h2_hist T_root j y)
    (hlt : j < sws.length - 1) :
    WP w depthBody y fun z t =>
      t ≤ 18 ∧ z.regs step = j + 1 ∧
        DepthInv sws hn_pos wb x_mem yM_mem trees i1_hist h2_hist T_root (j + 1) z := by
  let dfltTree : CodeTree (Fin sws.length) := .leaf ⟨0, hn_pos⟩
  obtain ⟨hym_out, hym_child, hmodD, hdepth_inv⟩ := hy
  let k := sws.length - 2 - j
  have hk_lt : k < sws.length - 1 := by omega
  have hm_eq : sws.length - 1 - j = k + 1 := by omega
  have hm_next : sws.length - 1 - (j + 1) = k := by omega
  rcases hhist k hk_lt with ⟨hl_lt, hr_lt, hne_lr, hbr_k, hav_l, hav_r, hav_step⟩
  let u_l := yM_mem (wb + sws.length + k)
  let u_r := yM_mem (wb + 2 * sws.length + k)
  have hparent_av : Avail sws.length (i1_hist (sws.length - 1 - j))
      (h2_hist (sws.length - 1 - j)) (sws.length - 1 - j) (sws.length + k) := by
    rw [hm_eq]
    exact (hav_step (sws.length + k)).mpr (Or.inr rfl)
  obtain ⟨_, hd_le, hparent_enc⟩ := hdepth_inv (sws.length + k) hparent_av
  let d_val := y.mem (wb + 3 * sws.length + 1 + (sws.length + k))
  have hy_dp : y.mem (wb + 3 * sws.length + 1 + (sws.length + (sws.length - 1 - 1 - j))) = d_val :=
    rfl
  have hy_lc' : y.mem (wb + sws.length + (sws.length - 1 - 1 - j)) = u_l := by
    rw [show wb + sws.length + (sws.length - 1 - 1 - j) = wb + sws.length + k by omega]
    exact hym_child _ (by omega) (by omega)
  have hy_rc' : y.mem (wb + sws.length + sws.length + (sws.length - 1 - 1 - j)) = u_r := by
    rw [show wb + sws.length + sws.length + (sws.length - 1 - 1 - j) = wb + 2 * sws.length + k by
      omega]
    exact hym_child _ (by omega) (by omega)
  wram_exec * [depthBody, hy_dp, hy_lc', hy_rc']
  refine ⟨by wram_simp, by wram_simp [Data.write_mem]; mem_frame,
    fun a ha1 ha2 => by wram_simp [Data.write_mem]; mem_frame,
    by wram_simp [Data.write_mem]; mem_frame, ?_⟩
  let z_mem : ℕ → ℕ :=
    Function.update (Function.update y.mem (wb + 3 * sws.length + 1 + u_l) (d_val + 1))
      (wb + 3 * sws.length + 1 + u_r) (d_val + 1)
  have hchild (b : Bool) (u_c : ℕ) (hcu : u_c = cond b u_r u_l)
      (hm : z_mem (wb + 3 * sws.length + 1 + u_c) = d_val + 1) :
      u_c < 2 * sws.length - 1 ∧ z_mem (wb + 3 * sws.length + 1 + u_c) ≤ j + 1 ∧
      (T_root.leaves.Nodup →
        (trees.getD u_c dfltTree).leaves.Nodup ∧
        ∀ (a : Fin sws.length) (c : List Bool),
          (trees.getD u_c dfltTree).encodeSym a = some c →
          ∃ cr, T_root.encodeSym a = some cr ∧
            cr.length = z_mem (wb + 3 * sws.length + 1 + u_c) + c.length) := by
    subst hcu
    refine ⟨by cases b <;> dsimp only [cond] <;> omega, by omega, fun hnd => ?_⟩
    obtain ⟨hnd_p, henc_p⟩ := hparent_enc hnd
    have hnd_lr := List.nodup_append.mp (by rwa [hbr_k, CodeTree.leaves_branch] at hnd_p)
    refine ⟨by cases b; exacts [hnd_lr.1, hnd_lr.2.1], fun a c hc => ?_⟩
    have hmem_cw : (a, b :: c) ∈ (trees.getD (sws.length + k) dfltTree).codewords := by
      rw [hbr_k, CodeTree.codewords]
      cases b
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨(a, c),
          CodeTree.mem_codewords_of_encodeSym hc, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨(a, c),
          CodeTree.mem_codewords_of_encodeSym hc, rfl⟩)
    obtain ⟨cr, hcr, hlen_cr⟩ :=
      henc_p a (b :: c) ((CodeTree.encodeSym_eq_some_iff_mem_codewords hnd_p).mpr hmem_cw)
    exact ⟨cr, hcr, by simp only [List.length_cons] at hlen_cr; omega⟩
  intro u hu
  rw [hm_next] at hu
  wram_simp [Data.write_mem]
  by_cases hul : u = u_l
  · subst u
    exact hchild false u_l rfl (by
      dsimp only [z_mem]
      rw [Function.update_of_ne (by omega), Function.update_self])
  · by_cases hur : u = u_r
    · subst u
      exact hchild true u_r rfl (Function.update_self _ _ _)
    · have hu_prev : Avail sws.length (i1_hist (sws.length - 1 - j))
          (h2_hist (sws.length - 1 - j)) (sws.length - 1 - j) u := by
        rw [hm_eq]
        exact (hav_step u).mpr (Or.inl ⟨hu, hul, hur⟩)
      obtain ⟨hu_lt, hud_le, hu_enc⟩ := hdepth_inv u hu_prev
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact ⟨hu_lt, by omega, hu_enc⟩

private theorem twoQueueLoop_singleton {α β : Type} [Add β] [LinearOrder β]
    {q₁ : List (WeightedTree α β)} {q₂ : FifoQueue (WeightedTree α β)}
    {t : CodeTree α} {wt : β} (hwf : q₂.WF)
    (h1 : (q₁ = [⟨t, wt⟩] ∧ q₂.toList = []) ∨ (q₁ = [] ∧ q₂.toList = [⟨t, wt⟩])) :
    twoQueueLoop q₁ q₂ = some t := by
  rw [twoQueueLoop_step]
  rcases h1 with ⟨rfl, hq2⟩ | ⟨rfl, hq2⟩
  · have hpm1 := popMin_spec_toList [⟨t, wt⟩] hwf
    have hpm2 := popMin_spec_toList ([] : List (WeightedTree α β)) hwf
    simp only [hq2] at hpm1 hpm2
    simp [hpm1, hpm2]
  · have hpm1 := popMin_spec_toList ([] : List (WeightedTree α β)) hwf
    rw [hq2] at hpm1
    rcases hpm1 with ⟨q₂_empty, hp1, hwf_empty, hto_empty⟩
    have hpm2 := popMin_spec_toList ([] : List (WeightedTree α β)) hwf_empty
    rw [hto_empty] at hpm2
    simp [hp1, hpm2]

private theorem twoQueueCore_exec {w wtb wb : ℕ} (sws : List ℕ) (x : Data 23)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hn : x.regs len = sws.length)
    (hwtb : x.regs wtBase = wtb) (hwb : x.regs workBase = wb)
    (hsws : Block.HoldsList wtb sws x.mem)
    (hdisj : wtb + sws.length ≤ wb)
    (hfit_mem : Fits w (wb + 5 * sws.length + 1))
    (hfit_sum : Fits w sws.sum) :
    ∃ y : Data 23, ExecWithin w twoQueueCore x y (57 * sws.length + 18) ∧
      ∃ lens : List ℕ,
        Modifies (Block.mk wb (5 * sws.length + 1)).footprint x.mem y.mem ∧
        y.regs out = (if sws = [] then wb else wb + 3 * sws.length) ∧
        outputList y.mem (y.regs out) = lens ∧
        lens.length = sws.length ∧
        (sws = [] → lens = []) ∧
        (sws ≠ [] → sws.Pairwise (· ≤ ·) →
          ∃ T : CodeTree (Fin sws.length),
            huffmanFromSorted (symWeight sws) (List.finRange sws.length) = some T ∧
            IsHuffmanBuild (symWeight sws) ((List.finRange sws.length).map .leaf) T ∧
            T.leaves.Perm (List.finRange sws.length) ∧
            ∀ i : Fin sws.length, ∃ c, T.encodeSym i = some c ∧ c.length = lens.getD i.val 0) := by
  by_cases h0 : sws.length = 0
  · have hnil : sws = [] := List.length_eq_zero_iff.mp h0
    refine WP.exists_execWithin ?_
    wram_exec * [twoQueueCore, h0]
    refine ⟨[], ?_, by wram_simp [hnil], ?_, by simp [hnil], fun _ => rfl,
      fun hne => absurd hnil hne⟩
    · wram_simp [Data.write_mem]
      exact Modifies.write_of_owns (base := wb) (n := 5 * sws.length + 1) ⟨le_rfl, by omega⟩ 0
    · wram_simp
      rw [outputList_eq_iff]
      exact ⟨by simp, Block.holdsList_nil _ _⟩
  · have hn_pos : 0 < sws.length := Nat.pos_of_ne_zero h0
    have hne_sws : sws ≠ [] := List.ne_nil_of_length_pos hn_pos
    let dfltTree : CodeTree (Fin sws.length) := .leaf ⟨0, hn_pos⟩
    refine WP.exists_execWithin ?_
    wram_exec * [twoQueueCore, hn_pos]
    refine WP.loop_count (N := sws.length - 1) (T := 35) (MergeInv sws hn_pos wb x.mem)
      (by decide) (by wram_simp) (by wram_simp; exact Nat.zero_le _) ?_ ?_ ?_
    · let trees₀ : List (CodeTree (Fin sws.length)) := (List.finRange sws.length).map .leaf
      have hq1_0 : mkQ1 hn_pos sws trees₀ 0 =
          (List.finRange sws.length).map fun i => ⟨.leaf i, symWeight sws i⟩ := by
        apply List.ext_getElem (by simp [mkQ1])
        intro i hi1 _
        have hi_n : i < sws.length := by simpa [mkQ1] using hi1
        simp [mkQ1, trees₀, symWeight, List.getElem?_eq_getElem hi_n,
          List.getElem?_eq_getElem (by simpa using hi_n : i < (List.finRange sws.length).length)]
      refine ⟨by wram_simp; exact Nat.zero_le _, by wram_simp, by wram_simp, Modifies.refl _ _,
        trees₀, (fun _ => 0), (fun _ => 0), FifoQueue.empty, by wram_simp; simp [trees₀],
        fun i hi => by
          simp [trees₀,
            List.getElem?_eq_getElem (by simpa using hi : i < (List.finRange sws.length).length)],
        rfl, rfl, by wram_simp, by wram_simp, fun k hk => by wram_simp at hk,
        FifoQueue.wf_empty, (mkQ2_eq_nil hn_pos trees₀ x.mem wb (by wram_simp)).symm, ?_, ?_, ?_⟩
      · intro e he
        wram_simp at he
        simp only [hq1_0, FifoQueue.toList_empty, List.append_nil, List.mem_map] at he
        rcases he with ⟨i, _, rfl⟩
        rfl
      · wram_simp
        simp only [hq1_0, FifoQueue.toList_empty, List.append_nil,
          List.map_map, Function.comp_def, symWeight]
        have hmap_sws : List.map (fun j : Fin sws.length => sws[j.val])
            (List.finRange sws.length) = sws := by
          apply List.ext_getElem (by simp)
          intro j _ _
          simp
        exact congrArg List.sum hmap_sws
      · wram_simp
        simp [hq1_0, huffmanFromSorted]
    · exact fun k hk v m hstep hinv =>
        mergeBody_exec sws hn_pos x.mem hsws hdisj hfit_mem hfit_sum _
          (by wram_simp [ho]) (by wram_simp [hn]) (by wram_simp [hwtb]) (by wram_simp [hwb])
          hstep hinv hk
    · intro vM mM _ hPM
      obtain ⟨hyMi1, hyMh2, hpoolM_sz, hmodM,
        trees, i1_hist, h2_hist, q₂M, hlen_tM, htrees_leaf, hi1_0, hh2_0, hi1_end, hh2_end,
        hhist, hwfM, hq2M, _, _, hloopM_eq⟩ := hPM
      wram_simp [Data.havoc_mem] at hyMi1 hyMh2 hpoolM_sz hmodM hi1_end hh2_end hhist hq2M hloopM_eq
      let rootIdx := 2 * sws.length - 2
      have hroot_av : Avail sws.length (vM i1) (vM h2) (sws.length - 1) rootIdx := by
        rcases Nat.eq_or_lt_of_le hn_pos with h1 | h2
        · simp only [Avail, rootIdx, ← h1]
          omega
        · have hlast := (hhist (sws.length - 2) (by omega)).2.2.2.2.2.2 rootIdx
          rw [show sws.length - 2 + 1 = sws.length - 1 by omega, hi1_end, hh2_end] at hlast
          exact hlast.mpr (Or.inr (by omega))
      have hsole_av : ∀ v, Avail sws.length (vM i1) (vM h2) (sws.length - 1) v ↔ v = rootIdx := by
        intro v
        refine ⟨fun hv => ?_, fun hv => hv ▸ hroot_av⟩
        simp only [Avail] at hv hroot_av
        omega
      let T_root : CodeTree (Fin sws.length) := trees.getD rootIdx dfltTree
      have hloop_root : twoQueueLoop (mkQ1 hn_pos sws trees (vM i1)) q₂M = some T_root := by
        by_cases hi_end : vM i1 < sws.length
        · have hi_eq : vM i1 = rootIdx := (hsole_av _).mp (Or.inl ⟨le_rfl, hi_end⟩)
          refine twoQueueLoop_singleton (wt := sws.getD (vM i1) 0) hwfM
            (Or.inl ⟨?_, hq2M.trans (mkQ2_eq_nil hn_pos trees mM wb (by omega))⟩)
          rw [mkQ1_eq_cons hn_pos sws trees hi_end, mkQ1_eq_nil hn_pos sws trees (by omega)]
          simp [T_root, hi_eq, dfltTree]
        · have hh_eq : sws.length + vM h2 = rootIdx :=
            (hsole_av _).mp (Or.inr ⟨by omega, by omega⟩)
          refine twoQueueLoop_singleton (wt := mM (wb + vM h2)) hwfM
            (Or.inr ⟨mkQ1_eq_nil hn_pos sws trees (by omega), ?_⟩)
          rw [hq2M, mkQ2_eq_cons hn_pos trees mM wb (by omega),
            mkQ2_eq_nil hn_pos trees mM wb (by omega)]
          simp [T_root, hh_eq, dfltTree]
      have hhuff_eq : huffmanFromSorted (symWeight sws) (List.finRange sws.length) = some T_root :=
        hloopM_eq.symm.trans hloop_root
      wram_exec *
      refine WP.loop_count (N := sws.length - 1) (T := 18)
        (DepthInv sws hn_pos wb x.mem mM trees i1_hist h2_hist T_root)
        (by decide) (by wram_simp *) (by wram_simp; exact Nat.zero_le _) ?_ ?_ ?_
      · refine ⟨?_, fun a ha1 ha2 => by wram_simp [Data.write_mem]; mem_frame,
          by wram_simp [Data.write_mem]; mem_frame, ?_⟩
        · wram_simp [Data.write_mem]
          rw [Function.update_of_ne (by omega),
            show wb + (sws.length + sws.length + sws.length) = wb + 3 * sws.length by omega,
            Function.update_self]
        · intro u hu
          wram_simp [Data.write_mem] at hu ⊢
          rw [hi1_end, hh2_end, hsole_av] at hu
          subst hu
          have heq : wb + 3 * sws.length + 1 + rootIdx =
              wb + (sws.length + sws.length + sws.length) + 1 +
                (sws.length - 1 + (sws.length - 1)) := by omega
          rw [heq, Function.update_self]
          exact ⟨by omega, le_rfl, fun hnd => ⟨hnd, fun a c hc => ⟨c, hc, by omega⟩⟩⟩
      · exact fun k hk v m hstep hinv =>
          depthBody_exec sws hn_pos x.mem mM trees i1_hist h2_hist T_root hfit_mem hhist _
            (by wram_simp *) (by wram_simp *) (by wram_simp *) (by wram_simp *)
            (by wram_simp *; omega) hstep hinv hk
      · intro vF mF _ hPF
        obtain ⟨hyFm_out, _, hmodF, hdepthF⟩ := hPF
        wram_simp [Data.havoc_mem] at hyFm_out hmodF hdepthF ⊢
        let outAddr := wb + 3 * sws.length
        let lens := outputList mF outAddr
        have hlens_len : lens.length = sws.length := by simp [lens, outAddr, hyFm_out]
        have hout_eq : wb + (sws.length + sws.length + sws.length) = outAddr := by omega
        refine ⟨by omega, lens, hmodF, by simp [hne_sws, hout_eq, outAddr],
          by simp [hout_eq, lens], hlens_len, fun hnil => absurd hnil hne_sws, fun _ hsorted => ?_⟩
        have hsorted_fin : (List.finRange sws.length).Pairwise
            (fun a b : Fin sws.length => symWeight sws a ≤ symWeight sws b) := by
          rw [List.pairwise_iff_getElem] at hsorted ⊢
          intro i j hi hj hij
          simpa [symWeight] using hsorted i j (by simpa using hi) (by simpa using hj) hij
        obtain ⟨T₀, hT₀_eq, hT₀_build, hT₀_perm⟩ :=
          huffmanFromSorted_spec (by simp [hn_pos.ne']) hsorted_fin (fun _ _ => Nat.zero_le _)
        obtain rfl : T_root = T₀ := Option.some.inj (hhuff_eq.symm.trans hT₀_eq)
        have hnodup_root : T_root.leaves.Nodup :=
          (List.nodup_finRange _).perm hT₀_perm.symm
        refine ⟨T_root, hhuff_eq, hT₀_build, hT₀_perm, fun i => ?_⟩
        obtain ⟨_, _, hi_enc⟩ := hdepthF i.val (by
          rw [hi1_0, hh2_0]
          exact Or.inl ⟨Nat.zero_le _, i.isLt⟩)
        obtain ⟨cr, hcr, hlen_cr⟩ := (hi_enc hnodup_root).2 i [] (by
          rw [htrees_leaf i.val i.isLt]
          simp [CodeTree.encodeSym])
        refine ⟨cr, hcr, ?_⟩
        rw [List.getD_eq_getElem _ _ (by omega)]
        simpa [lens, getElem_outputList, outAddr] using hlen_cr

/-! ## End-to-End `O(n)` Word-RAM Huffman on Pre-Sorted Weights -/

private def fromSortedSetup : Code .standard 23 := ram[
  zero ← #0;
  one ← #1;
  len ← *zero;
  wtBase ← #1;
  workBase ← len + one ]

/-- Structured `O(n)` Word-RAM Huffman builder from standard input `State.init ws`. -/
def fromSortedCode : Code .standard 23 := .seq fromSortedSetup twoQueueCore

/-- Compiled `O(n)` Word-RAM Huffman program returning the codeword-length list via
`ExecutesList`. -/
def fromSortedProgram : Program .standard 23 := fromSortedCode.program Reg.out

/-- Structured `ExecWithin` specification of `fromSortedCode`: halts within `57 * n + 23`
instructions, preserves the input weight slice `Block.HoldsList 1 ws y.mem`, and writes the
Huffman codeword-length list at `y.regs Reg.out`. For `ws ≠ []` this yields a tree `T` certified by
`IsHuffmanBuild` (on the degenerate `n = 1` input, `lens = [0]` and `T = CodeTree.leaf 0`, whose
codebook `{[]}` is `IsPrefixFree` in Mathlib but not `IsUniquelyDecodable`); for `2 ≤ ws.length`,
`T.codewordSet` is `InformationTheory.IsUniquelyDecodable` and optimal over all injective
`InformationTheory.IsUniquelyDecodable` binary codes. -/
theorem fromSortedCode_exec {w : ℕ} (ws : List ℕ)
    (hfit_mem : Fits w (6 * ws.length + 2))
    (hfit_sum : Fits w ws.sum) :
    ∃ (y : Data 23) (lens : List ℕ),
      ExecWithin w fromSortedCode (Data.init ws) y (57 * ws.length + 23) ∧
      Block.HoldsList 1 ws y.mem ∧
      y.regs Reg.out = (if ws = [] then 1 else 4 * ws.length + 1) ∧
      outputList y.mem (y.regs Reg.out) = lens ∧
      lens.length = ws.length ∧
      (ws = [] → lens = []) ∧
      (ws ≠ [] → ws.Pairwise (· ≤ ·) →
        ∃ T : CodeTree (Fin ws.length),
          huffmanFromSorted (symWeight ws) (List.finRange ws.length) = some T ∧
          IsHuffmanBuild (symWeight ws) ((List.finRange ws.length).map .leaf) T ∧
          T.leaves.Perm (List.finRange ws.length) ∧
          (∀ i : Fin ws.length, ∃ c, T.encodeSym i = some c ∧ c.length = lens.getD i.val 0) ∧
          (2 ≤ ws.length →
            InformationTheory.IsUniquelyDecodable T.codewordSet ∧
            ∀ code : Fin ws.length → List Bool,
              Set.InjOn code {a | a ∈ List.finRange ws.length} →
              InformationTheory.IsUniquelyDecodable
                (code '' {a | a ∈ List.finRange ws.length}) →
              T.weightedPathLength (symWeight ws) ≤
                ((List.finRange ws.length).map
                  fun a => (code a).length * symWeight ws a).sum)) := by
  simp_rw [exists_and_left]
  refine WP.exists_execWithin ?_
  wram_exec * [fromSortedCode, fromSortedSetup, Data.init_regs, Data.init_mem_zero]
  wram_call (twoQueueCore_exec (wtb := 1) (wb := ws.length + 1) ws _ (by wram_simp) (by wram_simp)
      (by wram_simp) (by wram_simp) (by wram_simp) (Block.holdsList_init (r := 23) ws) (by omega)
      (hfit_mem.of_le (by omega)) hfit_sum) framed with v m
    ⟨lens, hmod_tq, hout_addr, hout_eq, hlens_len, hnil, hpos⟩
  have hout_reg : v out = (if ws = [] then 1 else 4 * ws.length + 1) := by
    rw [hout_addr]
    split_ifs with h
    · simp [h]
    · omega
  refine ⟨by omega, by ram_keep Block.holdsList_init (r := 23) ws using hmod_tq, hout_reg,
    lens, hout_eq, hlens_len, hnil, fun hne hs => ?_⟩
  obtain ⟨T, hT_eq, hT_build, hT_perm, hT_enc⟩ := hpos hne hs
  exact ⟨T, hT_eq, hT_build, hT_perm, hT_enc, ud_opt_of_huffmanBuild hT_build hT_perm⟩

/-- **Linear-Time `O(n)` Word-RAM Huffman Construction from Pre-Sorted Weights**
([VanLeeuwen1976]): on any list `ws : List ℕ` of `n = ws.length` nondecreasing symbol weights in
`State.init ws` at word width `w` satisfying `Fits w (6 * n + 2)` and `Fits w ws.sum`,
`fromSortedProgram` halts within `57 * n + 24` instructions outputting a codeword-length list `lens`
(`lens.length = n`) via `ExecutesList` such that (when `ws ≠ []`) there is a tree `T` produced by
`huffmanFromSorted` certified by `IsHuffmanBuild` whose codeword for each symbol `i : Fin n` has
length `lens.getD i 0` (optimal over all full binary code trees and injective `IsPrefixFree` binary
codes; on the degenerate `n = 1` input, `lens = [0]` and `T = CodeTree.leaf 0`, whose codebook
`{[]}` is `IsPrefixFree` in Mathlib but not `IsUniquelyDecodable`). Whenever `2 ≤ n`,
`T.codewordSet` is `InformationTheory.IsUniquelyDecodable` and minimizes weighted codeword length
over all injective `InformationTheory.IsUniquelyDecodable` binary codes. -/
theorem fromSortedProgram_spec {w : ℕ} (ws : List ℕ)
    (hfit_mem : Fits w (6 * ws.length + 2))
    (hfit_sum : Fits w ws.sum) :
    ∃ (lens : List ℕ) (steps : ℕ),
      ExecutesList w fromSortedProgram (.init ws) lens steps ∧
      steps ≤ 57 * ws.length + 24 ∧
      lens.length = ws.length ∧
      (ws = [] → lens = []) ∧
      (ws ≠ [] → ws.Pairwise (· ≤ ·) →
        ∃ T : CodeTree (Fin ws.length),
          huffmanFromSorted (symWeight ws) (List.finRange ws.length) = some T ∧
          IsHuffmanBuild (symWeight ws) ((List.finRange ws.length).map .leaf) T ∧
          T.leaves.Perm (List.finRange ws.length) ∧
          (∀ i : Fin ws.length, ∃ c, T.encodeSym i = some c ∧ c.length = lens.getD i.val 0) ∧
          (2 ≤ ws.length →
            InformationTheory.IsUniquelyDecodable T.codewordSet ∧
            ∀ code : Fin ws.length → List Bool,
              Set.InjOn code {a | a ∈ List.finRange ws.length} →
              InformationTheory.IsUniquelyDecodable
                (code '' {a | a ∈ List.finRange ws.length}) →
              T.weightedPathLength (symWeight ws) ≤
                ((List.finRange ws.length).map
                  fun a => (code a).length * symWeight ws a).sum)) := by
  obtain ⟨y, lens, ⟨t_exact, ht_le, hex_code⟩, _, hout_addr, hout_eq, hlens_len, hnil, hpos⟩ :=
    fromSortedCode_exec ws hfit_mem hfit_sum
  have hfit_out : Fits w (y.regs Reg.out + (outputList y.mem (y.regs Reg.out)).length) := by
    rw [hout_eq, hlens_len, hout_addr]
    by_cases hws_nil : ws = []
    · subst hws_nil
      exact hfit_mem.of_le (by simp)
    · simp only [hws_nil, ↓reduceIte]
      exact hfit_mem.of_le (by omega)
  have hex_list : ExecutesList w fromSortedProgram (.init ws) lens (t_exact + 1) := by
    rw [fromSortedProgram, ← hout_eq]
    exact hex_code.executesList Reg.out hfit_out
  exact ⟨lens, t_exact + 1, hex_list, by omega, hlens_len, hnil, hpos⟩

/-! ## End-to-End `O(n log n)` Word-RAM Huffman on Unsorted Weights -/

private def huffmanSetup : Code .standard 23 := ram[
  zero ← #0;
  one ← #1;
  len ← *zero;
  keyBase ← #1;
  permBase ← len + one;
  bufBase ← permBase + len;
  wtBase ← bufBase + len;
  workBase ← wtBase + len;
  tmp1 ← len + len;
  tmp1 ← tmp1 + tmp1;
  tmp1 ← tmp1 + len;
  tmp1 ← tmp1 + one;
  finalOut ← workBase + tmp1 ]

private def gatherBody : Code .standard 23 := ram[
  addr ← permBase + step;
  tmp1 ← *addr;
  addr ← keyBase + tmp1;
  tmp2 ← *addr;
  addr ← wtBase + step;
  *addr ← tmp2;
  step ← step + one ]

private def scatterBody : Code .standard 23 := ram[
  addr ← permBase + step;
  tmp1 ← *addr;
  tmp2 ← out + one;
  addr ← tmp2 + step;
  tmp3 ← *addr;
  tmp2 ← finalOut + one;
  addr ← tmp2 + tmp1;
  *addr ← tmp3;
  step ← step + one ]

private def huffmanPostSort : Code .standard 23 :=
  .seq (ram[ step ← #0; while step < len do [ ⟪gatherBody⟫ ] ])
    (.seq twoQueueCore
      (ram[ *finalOut ← len; step ← #0; while step < len do [ ⟪scatterBody⟫ ]; out ← finalOut ]))

/-- Structured `O(n log n)` Word-RAM Huffman builder from arbitrary unsorted input
`State.init ws`. -/
def huffmanCode : Code .standard 23 :=
  .seq huffmanSetup (.seq (MergeSort.mergeSortPerm.rename sortMap) huffmanPostSort)

private theorem gather_exec {w kb pb wtb : ℕ} (ws perm sws : List ℕ) (yS : Data 23)
    (hySo : yS.regs one = 1) (hySn : yS.regs len = ws.length)
    (hySkb : yS.regs keyBase = kb) (hySpb : yS.regs permBase = pb)
    (hySwtb : yS.regs wtBase = wtb)
    (hsws_def : sws = perm.map (ws.getD · 0))
    (hperm_len : perm.length = ws.length)
    (hperm_bound : ∀ v ∈ perm, v < ws.length)
    (hperm_hold : Block.HoldsList pb perm yS.mem)
    (hyS_ws : Block.HoldsList kb ws yS.mem)
    (hdisj_kb : kb + ws.length ≤ wtb)
    (hdisj_pb : pb + ws.length ≤ wtb)
    (hfit : Fits w (wtb + ws.length)) :
    ∃ yG : Data 23,
      ExecWithin w (ram[ step ← #0; while step < len do [ ⟪gatherBody⟫ ] ]) yS yG
        (9 * ws.length + 3) ∧
      Modifies (Block.mk wtb ws.length).footprint yS.mem yG.mem ∧
      Block.HoldsList wtb sws yG.mem := by
  let Inv (s : ℕ) (v : Data 23) : Prop :=
    Modifies (Block.mk wtb ws.length).footprint yS.mem v.mem ∧
      ∀ j, j < s → (hj' : j < sws.length) → v.mem (wtb + j) = sws[j]
  refine WP.exists_execWithin ?_
  wram_exec *
  refine WP.loop_count (N := ws.length) (T := 7) Inv (by decide) (by wram_simp *)
    (by wram_simp; exact Nat.zero_le _) ⟨Modifies.refl _ _, fun _ hj => by wram_simp at hj⟩ ?_ ?_
  · intro k hk v m hstep ⟨hmodG, hpreG⟩
    wram_simp [Data.havoc_mem] at hstep hmodG hpreG
    have hread_p : m (pb + k) = perm[k]'(by omega) := by
      have h : Block.HoldsList pb perm m := by ram_keep hperm_hold using hmodG
      exact h.get k (by omega)
    have hp_lt_n : perm[k]'(by omega) < ws.length := hperm_bound _ (List.getElem_mem (by omega))
    have hread_w : m (kb + perm[k]'(by omega)) = ws.getD (perm[k]'(by omega)) 0 := by
      have h : Block.HoldsList kb ws m := by ram_keep hyS_ws using hmodG
      rw [List.getD_eq_getElem _ _ hp_lt_n]
      exact h.get _ hp_lt_n
    wram_exec * [gatherBody, hstep, hread_p, hread_w]
    refine ⟨by wram_simp, by wram_simp [Data.write_mem]; mem_frame, fun j hj hj' => ?_⟩
    wram_simp [Data.write_mem]
    by_cases hjeq : j = k
    · subst hjeq
      rw [Function.update_self]
      simp [hsws_def]
    · rw [Function.update_of_ne (by omega)]
      exact hpreG j (by omega) hj'
  · intro v m _ ⟨hmodG, hdone⟩
    wram_simp [Data.havoc_mem] at hmodG hdone ⊢
    exact ⟨by omega, hmodG,
      fun i => hdone i.val (by simpa [hsws_def, hperm_len] using i.isLt) i.isLt⟩

private theorem scatter_exec {w pb tqOut fo : ℕ} (ws perm sortedLens : List ℕ) (yQ : Data 23)
    (hyQo : yQ.regs one = 1) (hyQn : yQ.regs len = ws.length)
    (hyQpb : yQ.regs permBase = pb) (hyQout : yQ.regs out = tqOut)
    (hyQfo : yQ.regs finalOut = fo)
    (hperm_len : perm.length = ws.length)
    (hperm_bound : ∀ v ∈ perm, v < ws.length)
    (hperm_nodup : perm.Nodup)
    (hyQ_perm : Block.HoldsList pb perm yQ.mem)
    (hsorted_out : outputList yQ.mem tqOut = sortedLens)
    (hsorted_len : sortedLens.length = ws.length)
    (hpb_lt : pb + ws.length ≤ fo)
    (htqOut_lt : tqOut + ws.length < fo)
    (hfit : Fits w (fo + 1 + ws.length)) :
    ∃ yF : Data 23,
      ExecWithin w
        (ram[ *finalOut ← len; step ← #0;
              while step < len do [ ⟪scatterBody⟫ ]; out ← finalOut ])
        yQ yF (11 * ws.length + 5) ∧
      Modifies (Block.mk fo (ws.length + 1)).footprint yQ.mem yF.mem ∧
      yF.regs out = fo ∧ yF.mem fo = ws.length ∧
      (∀ j : ℕ, (hj : j < ws.length) → (hjp : j < perm.length) →
        yF.mem (fo + 1 + perm[j]) = sortedLens.getD j 0) := by
  let Inv (s : ℕ) (v : Data 23) : Prop :=
    v.mem fo = ws.length ∧
      Modifies (Block.mk fo (ws.length + 1)).footprint yQ.mem v.mem ∧
      ∀ j : ℕ, j < s → (hjp : j < perm.length) →
        v.mem (fo + 1 + perm[j]) = sortedLens.getD j 0
  refine WP.exists_execWithin ?_
  wram_exec *
  refine WP.loop_count (N := ws.length) (T := 9) Inv (by decide) (by wram_simp *)
    (by wram_simp; exact Nat.zero_le _) ?_ ?_ ?_
  · refine ⟨by wram_simp [Data.write_mem]; exact Function.update_self _ _ _, ?_,
      fun _ hj => by wram_simp at hj⟩
    wram_simp [Data.write_mem]
    exact Modifies.write_of_owns (base := fo) (n := ws.length + 1) ⟨le_rfl, by omega⟩ ws.length
  · intro k hk v m hstep ⟨hv_mfo, hmodSc, hpreSc⟩
    wram_simp [Data.havoc_mem] at hstep hv_mfo hmodSc hpreSc
    have hs_p : k < perm.length := by omega
    have hread_p : m (pb + k) = perm[k] := by
      have h : Block.HoldsList pb perm m := by ram_keep hyQ_perm using hmodSc
      exact h.get k hs_p
    have hp_lt_n : perm[k] < ws.length := hperm_bound _ (List.getElem_mem hs_p)
    have hread_d : m (tqOut + 1 + k) = sortedLens.getD k 0 := by
      have h1 : m (tqOut + 1 + k) = yQ.mem (tqOut + 1 + k) := by mem_frame
      rw [h1, ← hsorted_out, List.getD_eq_getElem _ _ (by rw [hsorted_out]; omega)]
      simp [getElem_outputList]
    wram_exec * [scatterBody, hstep, hread_p, hread_d]
    refine ⟨by wram_simp, by wram_simp [Data.write_mem]; mem_frame,
      by wram_simp [Data.write_mem]; mem_frame, fun j hj hjp => ?_⟩
    wram_simp [Data.write_mem]
    by_cases hjeq : j = k
    · subst hjeq
      exact Function.update_self _ _ _
    · have hne_idx : perm[j] ≠ perm[k] := fun heq =>
        hjeq ((hperm_nodup.getElem_inj_iff (i := j) (j := k)).mp heq)
      rw [Function.update_of_ne (by omega)]
      exact hpreSc j (by omega) hjp
  · intro v m _ ⟨hyF_mfo, hmodSc_end, hscat_done⟩
    wram_simp [Data.havoc_mem] at hyF_mfo hmodSc_end hscat_done ⊢
    wram_exec *
    wram_simp [Data.set_mem, Data.havoc_mem]
    exact ⟨hmodSc_end, hyF_mfo, hscat_done⟩

private theorem transport_unsorted_huffman (ws perm sws sortedLens finalLens : List ℕ)
    (hperm_range : perm.Perm (List.range ws.length))
    (hperm_len : perm.length = ws.length)
    (hperm_bound : ∀ v ∈ perm, v < ws.length)
    (hperm_nodup : perm.Nodup)
    (hsws_def : sws = perm.map (ws.getD · 0))
    (hsws_len : sws.length = ws.length)
    (hfl_len : finalLens.length = ws.length)
    (hfl_perm : ∀ j : ℕ, (hj : j < ws.length) → (hjp : j < perm.length) →
      finalLens.getD perm[j] 0 = sortedLens.getD j 0)
    (T_s : CodeTree (Fin sws.length))
    (hTs_build : IsHuffmanBuild (symWeight sws) ((List.finRange sws.length).map .leaf) T_s)
    (hTs_perm : T_s.leaves.Perm (List.finRange sws.length))
    (hTs_enc : ∀ j : Fin sws.length,
      ∃ c, T_s.encodeSym j = some c ∧ c.length = sortedLens.getD j.val 0) :
    ∃ T : CodeTree (Fin ws.length),
      IsHuffmanBuild (symWeight ws) ((List.finRange ws.length).map .leaf) T ∧
      T.leaves.Perm (List.finRange ws.length) ∧
      (∀ i : Fin ws.length, ∃ c, T.encodeSym i = some c ∧ c.length = finalLens.getD i.val 0) ∧
      (2 ≤ ws.length →
        InformationTheory.IsUniquelyDecodable T.codewordSet ∧
        ∀ code : Fin ws.length → List Bool,
          Set.InjOn code {a | a ∈ List.finRange ws.length} →
          InformationTheory.IsUniquelyDecodable (code '' {a | a ∈ List.finRange ws.length}) →
          T.weightedPathLength (symWeight ws) ≤
            ((List.finRange ws.length).map fun a => (code a).length * symWeight ws a).sum) := by
  let permFn : Fin sws.length → Fin ws.length := fun j =>
    ⟨perm[j.val]'(by omega), hperm_bound _ (List.getElem_mem (by omega))⟩
  have hpermFn_inj : Function.Injective permFn := by
    intro a b hab
    have hv : perm[a.val]'(by omega) = perm[b.val]'(by omega) := congrArg Fin.val hab
    exact Fin.ext ((hperm_nodup.getElem_inj_iff).mp hv)
  have hweight_permFn : ∀ j : Fin sws.length, symWeight ws (permFn j) = symWeight sws j := by
    intro j
    have hj_n : perm[j.val]'(by omega) < ws.length :=
      hperm_bound _ (List.getElem_mem (by omega))
    simp [symWeight, permFn, hsws_def, List.getElem?_eq_getElem hj_n]
  let T : CodeTree (Fin ws.length) := T_s.map permFn
  have hmap_fin_perm :
      ((List.finRange sws.length).map permFn).Perm (List.finRange ws.length) := by
    refine (List.perm_ext_iff_of_nodup
      ((List.nodup_finRange _).map hpermFn_inj) (List.nodup_finRange _)).mpr fun i => ?_
    simp only [List.mem_finRange, iff_true, List.mem_map]
    have hi_in : i.val ∈ perm := hperm_range.symm.subset (List.mem_range.mpr i.isLt)
    obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hi_in
    exact ⟨⟨j, by omega⟩, trivial, Fin.ext hpj⟩
  have hleaf_perm :
      (((List.finRange sws.length).map .leaf).map (CodeTree.map permFn)).Perm
        ((List.finRange ws.length).map .leaf) := by
    simpa [List.map_map, Function.comp_def, CodeTree.map] using
      hmap_fin_perm.map CodeTree.leaf
  have hT_build : IsHuffmanBuild (symWeight ws) ((List.finRange ws.length).map .leaf) T :=
    IsHuffmanBuild.of_perm hleaf_perm.symm (hTs_build.map hweight_permFn)
  have hT_leaves : T.leaves.Perm (List.finRange ws.length) := by
    rw [CodeTree.leaves_map]
    exact (hTs_perm.map permFn).trans hmap_fin_perm
  refine ⟨T, hT_build, hT_leaves, ?_, ud_opt_of_huffmanBuild hT_build hT_leaves⟩
  intro i
  have hi_mem : i ∈ (List.finRange sws.length).map permFn :=
    hmap_fin_perm.symm.subset (List.mem_finRange i)
  rcases List.mem_map.mp hi_mem with ⟨j, _, rfl⟩
  obtain ⟨c, hc_enc, hc_len⟩ := hTs_enc j
  have hT_enc_j : T.encodeSym (permFn j) = some c := by
    simpa [T] using (CodeTree.encodeSym_map_of_injective hpermFn_inj T_s j).trans hc_enc
  have hfl_j : finalLens.getD (permFn j).val 0 = sortedLens.getD j.val 0 :=
    hfl_perm j.val (by omega) (by omega)
  exact ⟨c, hT_enc_j, hc_len.trans hfl_j.symm⟩

/-- Structured `ExecWithin` specification of `huffmanCode`: halts within
`52 * n * Nat.clog 2 n + 82 * n + 46` instructions, preserves the input weight slice
`Block.HoldsList 1 ws yF.mem`, and writes the Huffman codeword-length list at `yF.regs Reg.out`.
For `ws ≠ []` this yields a tree `T` certified by `IsHuffmanBuild` (on the degenerate `n = 1`
input, `finalLens = [0]` and `T = CodeTree.leaf 0`, whose codebook `{[]}` is `IsPrefixFree` in
Mathlib but not `IsUniquelyDecodable`); for `2 ≤ ws.length`, `T.codewordSet` is
`InformationTheory.IsUniquelyDecodable` and optimal over all injective
`InformationTheory.IsUniquelyDecodable` binary codes. -/
theorem huffmanCode_exec {w : ℕ} (ws : List ℕ)
    (hfit_mem : Fits w (10 * ws.length + 3))
    (hfit_sum : Fits w ws.sum) :
    ∃ (yF : Data 23) (finalLens : List ℕ),
      ExecWithin w huffmanCode (Data.init ws) yF
        (52 * ws.length * Nat.clog 2 ws.length + 82 * ws.length + 46) ∧
      Block.HoldsList 1 ws yF.mem ∧
      yF.regs Reg.out = 9 * ws.length + 2 ∧
      outputList yF.mem (yF.regs Reg.out) = finalLens ∧
      finalLens.length = ws.length ∧
      (ws = [] → finalLens = []) ∧
      (ws ≠ [] →
        ∃ T : CodeTree (Fin ws.length),
          IsHuffmanBuild (symWeight ws) ((List.finRange ws.length).map .leaf) T ∧
          T.leaves.Perm (List.finRange ws.length) ∧
          (∀ i : Fin ws.length, ∃ c, T.encodeSym i = some c ∧ c.length = finalLens.getD i.val 0) ∧
          (2 ≤ ws.length →
            InformationTheory.IsUniquelyDecodable T.codewordSet ∧
            ∀ code : Fin ws.length → List Bool,
              Set.InjOn code {a | a ∈ List.finRange ws.length} →
              InformationTheory.IsUniquelyDecodable
                (code '' {a | a ∈ List.finRange ws.length}) →
              T.weightedPathLength (symWeight ws) ≤
                ((List.finRange ws.length).map
                  fun a => (code a).length * symWeight ws a).sum)) := by
  simp_rw [exists_and_left]
  refine WP.exists_execWithin ?_
  wram_exec * [huffmanCode, huffmanSetup, Data.init_regs, Data.init_mem_zero]
  wram_call (MergeSort.mergeSortPerm_exec (kb := 1) (pb := ws.length + 1)
      (bb := 2 * ws.length + 1) ws ..) renamed sortMap_injective
      [sortMap, Block.holdsList_init (r := 23) ws]
    with yS ⟨⟨perm, hmodS, hperm_hold, hperm_range, _, hperm_sorted,
      hySn_c, hySkb_c, hySpb_c, _⟩, hout_sort⟩
  have hperm_len : perm.length = ws.length := by simpa using hperm_range.length_eq
  have hperm_bound : ∀ v ∈ perm, v < ws.length := fun v hv =>
    List.mem_range.mp (hperm_range.subset hv)
  have hperm_nodup : perm.Nodup := hperm_range.nodup_iff.mpr List.nodup_range
  have hyS_ws : Block.HoldsList 1 ws yS.mem := by
    ram_keep Block.holdsList_init (r := 23) ws using hmodS
  let sws : List ℕ := perm.map (ws.getD · 0)
  have hsws_len : sws.length = ws.length := by simp [sws, hperm_len]
  have hsws_sum : sws.sum = ws.sum := by
    have hmap_range : (List.range ws.length).map (ws.getD · 0) = ws :=
      List.ext_getElem (by simp) fun j _ hj => by simp [List.getElem?_eq_getElem hj]
    exact ((hperm_range.map (ws.getD · 0)).trans (by rw [hmap_range])).sum_eq
  have hsws_sorted : sws.Pairwise (· ≤ ·) := List.Pairwise.map _ (fun _ _ h => h) hperm_sorted
  have hyS_wtb : yS.regs wtBase = 3 * ws.length + 1 := by
    have h : yS.regs wtBase = ws.length + 1 + ws.length + ws.length := by regs_frame
    omega
  have hyS_wb : yS.regs workBase = 4 * ws.length + 1 := by
    have h : yS.regs workBase = ws.length + 1 + ws.length + ws.length + ws.length := by regs_frame
    omega
  have hyS_fo : yS.regs finalOut = 9 * ws.length + 2 := by
    have h : yS.regs finalOut = ws.length + 1 + ws.length + ws.length + ws.length +
        (ws.length + ws.length + (ws.length + ws.length) + ws.length + 1) := by regs_frame
    omega
  unfold huffmanPostSort
  refine WP.seq ?_
  wram_call (gather_exec (kb := 1) (pb := ws.length + 1) (wtb := 3 * ws.length + 1) ws perm sws yS
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) hyS_wtb rfl hperm_len
      hperm_bound hperm_hold hyS_ws (by omega) (by omega) (hfit_mem.of_le (by omega))) framed
    with vG mG ⟨hmodG, hyG_sws⟩
  have hyG_ws : Block.HoldsList 1 ws mG := by ram_keep hyS_ws using hmodG
  have hyG_perm : Block.HoldsList (ws.length + 1) perm mG := by ram_keep hperm_hold using hmodG
  refine WP.seq ?_
  wram_call (twoQueueCore_exec (wtb := 3 * ws.length + 1) (wb := 4 * ws.length + 1) sws _
      (by regs_frame) (by regs_frame) (by wram_simp * [hsws_len]) (by regs_frame) (by regs_frame)
      (by simpa only [Data.havoc_mem] using hyG_sws) (by omega)
      (hfit_mem.of_le (by omega)) (by rwa [hsws_sum])) framed
    with vQ mQ ⟨sortedLens, hmodQ, hyQout, hsorted_out, hsorted_len, _, hQ_pos⟩
  have hyQ_ws : Block.HoldsList 1 ws mQ := by ram_keep hyG_ws using hmodQ
  have hyQ_perm : Block.HoldsList (ws.length + 1) perm mQ := by ram_keep hyG_perm using hmodQ
  have htqOut_lt : vQ out + ws.length < 9 * ws.length + 2 := by
    rw [hyQout]
    split_ifs <;> omega
  wram_call (scatter_exec (pb := ws.length + 1) (tqOut := vQ out) (fo := 9 * ws.length + 2)
      ws perm sortedLens _ (by regs_frame) (by regs_frame) (by regs_frame) (by wram_simp)
      (by regs_frame) hperm_len hperm_bound hperm_nodup
      (by simpa only [Data.havoc_mem] using hyQ_perm)
      (by simpa only [Data.havoc_mem] using hsorted_out) (hsorted_len.trans hsws_len)
      (by omega) htqOut_lt (hfit_mem.of_le (by omega))) framed
    with vF mF ⟨hmodSc, hyF_out, hyF_mfo, hscat_done⟩
  let finalLens := outputList mF (9 * ws.length + 2)
  have hfl_len : finalLens.length = ws.length := by simp [finalLens, hyF_mfo]
  refine ⟨by omega, by ram_keep hyQ_ws using hmodSc, hyF_out, finalLens, by rw [hyF_out],
    hfl_len, fun hnil => List.length_eq_zero_iff.mp (by simpa [hnil] using hfl_len),
    fun hne => ?_⟩
  have hsws_ne : sws ≠ [] :=
    List.ne_nil_of_length_pos (hsws_len ▸ List.length_pos_iff.mpr hne)
  obtain ⟨T_s, _, hTs_build, hTs_perm, hTs_enc⟩ := hQ_pos hsws_ne hsws_sorted
  refine transport_unsorted_huffman ws perm sws sortedLens finalLens
    hperm_range hperm_len hperm_bound hperm_nodup rfl hsws_len hfl_len
    (fun j hj hjp => ?_) T_s hTs_build hTs_perm hTs_enc
  rw [List.getD_eq_getElem _ _ (hfl_len ▸ hperm_bound _ (List.getElem_mem hjp))]
  simpa only [finalLens, getElem_outputList] using hscat_done j hj hjp

/-- Compiled `O(n log n)` Word-RAM Huffman program returning the codeword-length list via
`ExecutesList`. -/
def huffmanProgram : Program .standard 23 := huffmanCode.program Reg.out

/-- **`O(n log n)` Word-RAM Huffman Construction from Unsorted Weights**
([Huffman1952]; [VanLeeuwen1976]; [CLRS2009], Section 16.3): on any list `ws : List ℕ` of
`n = ws.length` nonnegative symbol weights in `State.init ws` at word width `w` satisfying
`Fits w (10 * n + 3)` and `Fits w ws.sum`, `huffmanProgram` halts within
`52 * n * Nat.clog 2 n + 82 * n + 47` instructions outputting a codeword-length list `lens`
(`lens.length = n`) via `ExecutesList` certified by `IsHuffmanBuild` (optimal over all full binary
code trees and injective `IsPrefixFree` binary codes; on the degenerate `n = 1` input, `lens = [0]`
and `T = CodeTree.leaf 0`, whose codebook `{[]}` is `IsPrefixFree` in Mathlib but not
`IsUniquelyDecodable`). Whenever `2 ≤ n`, `T.codewordSet` is
`InformationTheory.IsUniquelyDecodable` and minimizes weighted codeword length over all injective
`InformationTheory.IsUniquelyDecodable` binary codes. -/
theorem huffmanProgram_spec {w : ℕ} (ws : List ℕ)
    (hfit_mem : Fits w (10 * ws.length + 3))
    (hfit_sum : Fits w ws.sum) :
    ∃ (lens : List ℕ) (steps : ℕ),
      ExecutesList w huffmanProgram (.init ws) lens steps ∧
      steps ≤ 52 * ws.length * Nat.clog 2 ws.length + 82 * ws.length + 47 ∧
      lens.length = ws.length ∧
      (ws = [] → lens = []) ∧
      (ws ≠ [] →
        ∃ T : CodeTree (Fin ws.length),
          IsHuffmanBuild (symWeight ws) ((List.finRange ws.length).map .leaf) T ∧
          T.leaves.Perm (List.finRange ws.length) ∧
          (∀ i : Fin ws.length, ∃ c, T.encodeSym i = some c ∧ c.length = lens.getD i.val 0) ∧
          (2 ≤ ws.length →
            InformationTheory.IsUniquelyDecodable T.codewordSet ∧
            ∀ code : Fin ws.length → List Bool,
              Set.InjOn code {a | a ∈ List.finRange ws.length} →
              InformationTheory.IsUniquelyDecodable
                (code '' {a | a ∈ List.finRange ws.length}) →
              T.weightedPathLength (symWeight ws) ≤
                ((List.finRange ws.length).map
                  fun a => (code a).length * symWeight ws a).sum)) := by
  obtain ⟨yF, finalLens, ⟨t_exact, ht_le, hex_code⟩, _, hyF_out, hout_eq, hfl_len, hnil, hpos⟩ :=
    huffmanCode_exec ws hfit_mem hfit_sum
  have hfit_out : Fits w (yF.regs Reg.out + (outputList yF.mem (yF.regs Reg.out)).length) := by
    rw [hout_eq, hyF_out, hfl_len]
    exact hfit_mem.of_le (by omega)
  have hex_list : ExecutesList w huffmanProgram (.init ws) finalLens (t_exact + 1) := by
    rw [huffmanProgram, ← hout_eq]
    exact hex_code.executesList Reg.out hfit_out
  exact ⟨finalLens, t_exact + 1, hex_list, by omega, hfl_len, hnil, hpos⟩

end Cslib.Algorithms.WordRAM.Huffman
