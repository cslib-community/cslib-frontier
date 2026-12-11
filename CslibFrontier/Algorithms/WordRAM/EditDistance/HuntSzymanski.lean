/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.EditDistance.HuntSzymanski
public import CslibFrontier.Algorithms.WordRAM.EditDistance
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Mathlib.Data.Nat.Log
import CslibFrontier.Algorithms.WordRAM.BinarySearch
import CslibFrontier.Algorithms.WordRAM.MergeSort
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Linarith

/-!
# Hunt–Szymanski Sparse Longest Common Subsequence on the Word RAM

A width-blind, deterministic (`¬ReadsWidth`, `IsRandFree`) `Basis.standard` Word-RAM
implementation of the sparse longest-common-subsequence algorithm of
[Hunt and Szymanski][HuntSzymanski1977] (surveyed in [Apostolico, §2.2][Apostolico1997]) over
arbitrary word sequences `I : WordSeqPair`, reusing the canonical encoding `WordSeqPair.encode`,
the canonical optimum `Cslib.Algorithms.Lean.EditDistance.lcsLength`, the pure sparse traversal
`Cslib.Algorithms.Lean.EditDistance.huntSzymanskiLCS`, stable key-indexed merge sort
`Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm`, and bisection
`Cslib.Algorithms.WordRAM.BinarySearch.bisectCode`.

## Algorithm and complexity

Given `x = I.src` (length `m`), `y = I.tgt` (length `n`), and `r = matchPairs x y`:

1. **Preprocess `y`:** Run `MergeSort.mergeSortPerm` on `y` to obtain a permutation `perm` of
   `0 .. n - 1` sorted stably by `y[j]` (ascending key, strictly ascending index within equal
   keys) in `52 · n · ⌈log₂ n⌉ + 5 · n + 7` instructions.
2. **Sparse match traversal:** Reuse the merge scratch buffer as the threshold array `thresh`,
   alongside a `link` array of raw pool addresses and an append-only 2-word linked-node pool
   (`(letter, prevPtr)`). For each `i < m`:
   * Locate the contiguous equal-key slice `[matchLo, matchHi)` of `perm` matching `x[i]` via two
     calls to `BinarySearch.bisectCode` (`y[perm[mid]] < x[i]` and `y[perm[mid]] ≤ x[i]`, tested
     without overflow as `¬(x[i] < y[perm[mid]])`) in `O(log n)` instructions.
   * Scan `matchHi - 1` down to `matchLo`—visiting `matchList x[i] y` in strictly decreasing
     order—and for each match `j`, locate its threshold position `lo` in `thresh[0 .. threshLen)`
     via `BinarySearch.bisectCode`, append a `(x[i], prevPtr)` node to the pool, and update
     `thresh[lo] := j` and `link[lo] := nodePtr`.
3. **Traceback:** Starting from `link[threshLen - 1]`, follow the linked node chain backward to
   write `[threshLen] ++ huntSzymanskiLCS x y` at `out`.

Every memory read/write, comparison, bisection step, sort pass, node allocation, traceback copy,
and final `halt` is charged by the Word-RAM semantics. The end-to-end instruction count is at most
`huntSzymanskiTime I = 66 * (r + m + n + 1) * (Nat.log 2 n + 1)`—matching Hunt–Szymanski's
`O((r + n) log n)` bound when `m = n`—at any word width fitting `m + 5n + 2r + 6` (which holds
at logarithmic word width `w = O(log (m + n + 2))` since `r ≤ m · n`).

## Main definitions

* `Cslib.Algorithms.WordRAM.EditDistance.HuntSzymanskiReg.threshLen`,
  `Cslib.Algorithms.WordRAM.EditDistance.HuntSzymanskiReg.out`: output registers for the LCS
  length and length-prefixed LCS output array.
* `Cslib.Algorithms.WordRAM.EditDistance.huntSzymanskiFitsWidth`: word-width precondition.
* `Cslib.Algorithms.WordRAM.EditDistance.huntSzymanskiTime`: explicit
  `66 * (r + m + n + 1) * (Nat.log 2 n + 1)` instruction bound.
* `Cslib.Algorithms.WordRAM.EditDistance.huntSzymanskiCode`, `huntSzymanskiProgram`,
  `huntSzymanskiLengthProgram`: fixed `Program .standard 24` implementations computing
  `huntSzymanskiLCS I.src I.tgt` and `lcsLength I.src I.tgt`.

## Main results

* `Cslib.Algorithms.WordRAM.EditDistance.huntSzymanskiInputAdmissible`,
  `huntSzymanskiFitsWidth_of_logWidth`: width admissibility and `O(log (m + n))` width sufficiency.
* `Cslib.Algorithms.WordRAM.EditDistance.not_readsWidth_huntSzymanskiProgram`,
  `isRandFree_huntSzymanskiProgram`, `not_readsWidth_huntSzymanskiLengthProgram`,
  `isRandFree_huntSzymanskiLengthProgram`: width-blindness and determinism.
* `Cslib.Algorithms.WordRAM.EditDistance.huntSzymanskiCode_exec`: end-to-end Word-RAM execution
  certificate producing both `huntSzymanskiLCS I.src I.tgt` at `out` and `lcsLength I.src I.tgt`
  in `threshLen`.
* `Cslib.Algorithms.WordRAM.EditDistance.computesListInTime_huntSzymanskiLCS`:
  `O((r + m + n) log n)` Word-RAM LCS reconstruction certificate (`ComputesListInTime`).
* `Cslib.Algorithms.WordRAM.EditDistance.computesInTime_huntSzymanskiLength`,
  `uniformComputableInTime_huntSzymanskiLength`: `O((r + m + n) log n)` Word-RAM LCS length
  certificates (`ComputesInTime`, `UniformComputableInTime`).

## References

* [A. Apostolico, *String Editing and Longest Common Subsequences*, §2.2][Apostolico1997]
* [J. W. Hunt and T. G. Szymanski, *A Fast Algorithm for Computing Longest Common
  Subsequences*][HuntSzymanski1977]
-/

public section

namespace Cslib.Algorithms.WordRAM.EditDistance

open Cslib.Algorithms.Lean (lowerBound lowerBound_spec)
open Cslib.Algorithms.Lean.EditDistance
open Cslib.Algorithms.WordRAM.BinarySearch (bisectCode bisectCode_exec
  not_readsWidth_bisectCode isRandFree_bisectCode)
open Cslib.Algorithms.WordRAM.MergeSort (StableKeyOrder)
open Cslib.WordRAM

/-! ## Section 1: Pure permutation-slice, threshold, and chain invariants -/

private theorem eq_of_pairwise_lt_mem {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
    | cons b bs =>
      obtain ⟨ha, has⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | h1
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with h2 | h2
          · exact h2.symm
          · have := ha b h2; have := hb a h1; omega
      subst hab
      congr 1
      refine ih has hbs fun x => ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      exact ⟨fun h => (hx.mp (Or.inr h)).resolve_left (by have := ha x h; omega),
        fun h => (hx.mpr (Or.inr h)).resolve_left (by have := hb x h; omega)⟩

private def keyPred (y perm : List ℕ) (a : ℕ) (isLe : Bool) (k : ℕ) : Bool :=
  if isLe then decide (y.getD (perm.getD k 0) 0 ≤ a)
  else decide (y.getD (perm.getD k 0) 0 < a)

private theorem lowerBound_keyPred_spec (y perm : List ℕ) (a lo : ℕ) (isLe : Bool)
    (hperm : perm.Perm (List.range y.length))
    (hstable : perm.Pairwise (StableKeyOrder y)) (hlo : lo ≤ y.length) :
    let p := lowerBound (keyPred y perm a isLe) lo y.length
    lo ≤ p ∧ p ≤ y.length ∧
      (∀ k, lo ≤ k → k < p → keyPred y perm a isLe k = true) ∧
      (∀ k, p ≤ k → k < y.length → keyPred y perm a isLe k = false) := by
  have hplen : perm.length = y.length := by simpa using hperm.length_eq
  have hmono : ∀ m m', lo ≤ m → m ≤ m' → m' < y.length →
      keyPred y perm a isLe m' = true → keyPred y perm a isLe m = true := by
    intro m m' _ hmm' hm' ht
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact ht
    · have hst := (List.pairwise_iff_getElem.mp hstable m m' (by omega) (by omega) hlt).le
      have hpm : perm.getD m 0 = perm[m]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m < perm.length)]
      have hpm' : perm.getD m' 0 = perm[m']'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m' < perm.length)]
      cases isLe <;> simp only [keyPred, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
        hpm, hpm'] at ht ⊢
      · exact lt_of_le_of_lt hst ht
      · exact le_trans hst ht
  obtain ⟨h1, h2, h3, h4⟩ := lowerBound_spec (keyPred y perm a isLe) hmono
  exact ⟨h1, by simpa only [Nat.max_eq_right hlo] using h2, h3, h4⟩

private theorem perm_slice_eq_matchList (y perm : List ℕ) (a : ℕ)
    (hperm : perm.Perm (List.range y.length))
    (hstable : perm.Pairwise (StableKeyOrder y)) :
    let lo := lowerBound (keyPred y perm a false) 0 y.length
    let hi := lowerBound (keyPred y perm a true) lo y.length
    lo ≤ hi ∧ hi ≤ y.length ∧
      ((perm.drop lo).take (hi - lo)).reverse = matchList a y ∧
      hi - lo = (matchList a y).length := by
  dsimp only
  have hplen : perm.length = y.length := by simpa using hperm.length_eq
  obtain ⟨_, hlo_le, hlo_lt, hlo_ge⟩ :=
    lowerBound_keyPred_spec y perm a 0 false hperm hstable (Nat.zero_le _)
  set lo := lowerBound (keyPred y perm a false) 0 y.length
  obtain ⟨hhi_ge, hhi_le, hhi_lt, hhi_gt⟩ :=
    lowerBound_keyPred_spec y perm a lo true hperm hstable hlo_le
  set hi := lowerBound (keyPred y perm a true) lo y.length
  let slice := (perm.drop lo).take (hi - lo)
  have hsl_len : slice.length = hi - lo := by simp [slice, hplen]; omega
  have hsl_get (i : ℕ) (hi' : i < hi - lo) : slice[i]'(by omega) = perm[lo + i]'(by omega) := by
    simp [slice]
  have hsl_key (k : ℕ) (hk1 : lo ≤ k) (hk2 : k < hi) : y.getD (perm[k]'(by omega)) 0 = a := by
    have h1 := hlo_ge k hk1 (by omega)
    have h2 := hhi_lt k hk1 hk2
    have hpk : perm.getD k 0 = perm[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < perm.length)]
    simp only [keyPred, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt,
      decide_eq_true_eq, hpk] at h1 h2
    omega
  have hsl_pw : slice.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi' hj' hij
    rw [hsl_get i (by omega), hsl_get j (by omega)]
    have hst := List.pairwise_iff_getElem.mp hstable (lo + i) (lo + j)
      (by omega) (by omega) (by omega)
    have hki := hsl_key (lo + i) (by omega) (by omega)
    have hkj := hsl_key (lo + j) (by omega) (by omega)
    rcases hst with hlt | ⟨_, hidx⟩
    · omega
    · exact hidx
  have hmem : ∀ j, j ∈ slice ↔ j ∈ (matchList a y).reverse := by
    intro j
    rw [List.mem_reverse, mem_matchList_iff]
    constructor
    · intro hj
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hj
      rw [hsl_get i (by omega)]
      have hlt : perm[lo + i]'(by omega) < y.length :=
        List.mem_range.mp (hperm.subset (List.getElem_mem _))
      have hkey := hsl_key (lo + i) (by omega) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hkey
      exact ⟨hlt, hkey⟩
    · rintro ⟨hjlt, hyj⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hperm.symm.subset (List.mem_range.mpr hjlt))
      have hkey_k : y.getD (perm.getD k 0) 0 = a := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
          List.getElem?_eq_getElem hjlt, hyj]
      have hk_lo : lo ≤ k := by
        by_contra hlt
        have h := hlo_lt k (Nat.zero_le _) (by omega)
        simp only [keyPred, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, hkey_k] at h
        omega
      have hk_hi : k < hi := by
        by_contra hge
        have h := hhi_gt k (by omega) (by omega)
        simp only [keyPred, ↓reduceIte, decide_eq_false_iff_not, not_le, hkey_k] at h
        omega
      have heq : perm[k] = slice[k - lo]'(by omega) := by
        rw [hsl_get (k - lo) (by omega)]; congr 1; omega
      exact heq ▸ List.getElem_mem _
  have hslice_eq : slice = (matchList a y).reverse :=
    eq_of_pairwise_lt_mem hsl_pw
      (by rw [matchList, List.reverse_reverse]; exact List.pairwise_lt_range.filter _) hmem
  refine ⟨hhi_ge, hhi_le,
    by simpa only [List.reverse_reverse] using congrArg List.reverse hslice_eq, ?_⟩
  have := congrArg List.length hslice_eq
  simpa only [hsl_len, List.length_reverse] using this

private theorem le_getElem_of_pairwise_lt {T : List ℕ} (h : T.Pairwise (· < ·))
    {i : ℕ} (hi : i < T.length) : i ≤ T[i] := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hlt := List.pairwise_iff_getElem.mp h i (i + 1) (by omega) hi (Nat.lt_succ_self i)
    have := ih (by omega)
    omega

private theorem threshStepEntry_bounds {entries : List (ThreshEntry ℕ)} {a j n : ℕ}
    (hsort : (entries.map ThreshEntry.pos).Pairwise (· < ·))
    (hlt : ∀ e ∈ entries, e.pos < n) (hj : j < n) :
    let k := lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length
    k ≤ entries.length ∧ k < n ∧
      ((threshStepEntry entries a j).map ThreshEntry.pos).Pairwise (· < ·) ∧
      (∀ e ∈ threshStepEntry entries a j, e.pos < n) ∧
      (threshStepEntry entries a j).length ≤ n := by
  dsimp only
  set k := lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length
  obtain ⟨hk_le, hlt_lt, _⟩ := lowerBound_threshEntry_spec (j := j) hsort
  have hk_le_j : k ≤ j := by
    cases hkz : k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      have hk'lt : k' < entries.length := by omega
      have h1 := hlt_lt k' hk'lt (by omega)
      have h2 := le_getElem_of_pairwise_lt hsort (i := k') (by simpa using hk'lt)
      simp only [List.getElem_map] at h2
      omega
  have hout_pw := pairwise_map_pos_threshStepEntry (a := a) (j := j) hsort
  have hlen : (threshStepEntry entries a j).length = max entries.length (k + 1) :=
    length_threshStepEntry entries a j
  have hout_lt : ∀ e ∈ threshStepEntry entries a j, e.pos < n := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hpos : (threshStepEntry entries a j)[i].pos =
        if h : i = k then j else (entries[i]'(by omega)).pos :=
      pos_getElem_threshStepEntry entries a j i hi
    rw [hpos]
    split_ifs
    · exact hj
    · exact hlt _ (List.getElem_mem _)
  have hout_len_le : (threshStepEntry entries a j).length ≤ n := by
    cases h0 : (threshStepEntry entries a j).length with
    | zero => exact Nat.zero_le _
    | succ l =>
      have hl : l < (threshStepEntry entries a j).length := by omega
      have h1 := le_getElem_of_pairwise_lt hout_pw (i := l) (by simpa using hl)
      have h2 := hout_lt _ (List.getElem_mem hl)
      simp only [List.getElem_map] at h1
      omega
  exact ⟨hk_le, by omega, hout_pw, hout_lt, hout_len_le⟩

private theorem holdsList_set {base k v : ℕ} {xs : List ℕ} {mem : ℕ → ℕ}
    (h : Block.HoldsList base xs mem) (_hk : k < xs.length) :
    Block.HoldsList base (xs.set k v) (Function.update mem (base + k) v) := by
  intro i
  change Function.update mem (base + k) v (base + i.val) = (xs.set k v)[i.val]
  have hi : i.val < xs.length := by simpa using i.isLt
  by_cases hik : i.val = k
  · simp only [hik, Function.update_self, List.getElem_set_self]
  · rw [Function.update_of_ne (by omega), List.getElem_set_ne (Ne.symm hik)]
    exact h.get i.val hi

/-- Linked-node chain in `[poolBase, poolPtr)`: pointer `0` encodes `[]`, and a non-zero address
`ptr` stores `(ch, prev)` at `(ptr, ptr + 1)` representing `w ++ [ch]`. -/
private inductive ChainHolds (poolBase poolPtr : ℕ) (mem : ℕ → ℕ) : ℕ → List ℕ → Prop
  | nil : ChainHolds poolBase poolPtr mem 0 []
  | snoc {ptr prev ch : ℕ} {w : List ℕ} :
      poolBase ≤ ptr → ptr + 2 ≤ poolPtr →
      mem ptr = ch → mem (ptr + 1) = prev →
      ChainHolds poolBase poolPtr mem prev w →
      ChainHolds poolBase poolPtr mem ptr (w ++ [ch])

private theorem ChainHolds.mono {poolBase poolPtr poolPtr' : ℕ} {mem mem' : ℕ → ℕ}
    {ptr : ℕ} {w : List ℕ} (h : ChainHolds poolBase poolPtr mem ptr w)
    (hle : poolPtr ≤ poolPtr')
    (heq : ∀ a, poolBase ≤ a → a < poolPtr → mem' a = mem a) :
    ChainHolds poolBase poolPtr' mem' ptr w := by
  induction h with
  | nil => exact .nil
  | snoc h1 h2 h3 h4 _ ih =>
    exact .snoc h1 (by omega) ((heq _ h1 (by omega)).trans h3)
      ((heq _ (by omega) (by omega)).trans h4) ih

private theorem ChainHolds.snoc_inv {poolBase poolPtr : ℕ} {mem : ℕ → ℕ}
    {ptr ch : ℕ} {w : List ℕ} (h : ChainHolds poolBase poolPtr mem ptr (w ++ [ch])) :
    poolBase ≤ ptr ∧ ptr + 2 ≤ poolPtr ∧
      mem ptr = ch ∧ ChainHolds poolBase poolPtr mem (mem (ptr + 1)) w := by
  generalize hl : w ++ [ch] = l at h
  cases h with
  | nil => simp at hl
  | snoc h1 h2 h3 h4 hprev =>
    rename_i prev ch' w'
    have hlen := congrArg List.length hl
    simp only [List.length_append, List.length_singleton] at hlen
    obtain ⟨rfl, hch⟩ := List.append_inj hl (by omega)
    have : ch' = ch := by simpa using hch.symm
    subst this
    exact ⟨h1, h2, h3, h4 ▸ hprev⟩

/-! ## Section 2: Registers, width predicate, and structured program (`Fin 24`) -/

namespace HuntSzymanskiReg

private abbrev regZero : Fin 24 := 0
private abbrev regOne : Fin 24 := 1
private abbrev regM : Fin 24 := 2
private abbrev regN : Fin 24 := 3
private abbrev regXBase : Fin 24 := 4
private abbrev regYBase : Fin 24 := 5
private abbrev regPermBase : Fin 24 := 6
private abbrev regThreshBase : Fin 24 := 7
private abbrev regLinkBase : Fin 24 := 8
private abbrev regPoolBase : Fin 24 := 9
private abbrev regI : Fin 24 := 10
private abbrev regA : Fin 24 := 11
private abbrev regMatchLo : Fin 24 := 12
private abbrev regMatchHi : Fin 24 := 13
private abbrev regJ : Fin 24 := 14
/-- Register holding the final LCS length `lcsLength I.src I.tgt`. -/
abbrev threshLen : Fin 24 := 15
private abbrev regPoolPtr : Fin 24 := 16
private abbrev regLo : Fin 24 := 17
private abbrev regHi : Fin 24 := 18
private abbrev regMid : Fin 24 := 19
private abbrev regRes : Fin 24 := 20
private abbrev regT0 : Fin 24 := 21
private abbrev regT1 : Fin 24 := 22
/-- Register holding the length-prefixed output array address of `huntSzymanskiLCS I.src I.tgt`. -/
abbrev out : Fin 24 := 23

end HuntSzymanskiReg

open HuntSzymanskiReg

/-- Word-width condition for Word-RAM Hunt–Szymanski LCS: all working arrays, linked candidate
nodes (`2 * matchPairs I.src I.tgt` words), and the length-prefixed LCS output array fit in `w`
bits. -/
abbrev huntSzymanskiFitsWidth (I : WordSeqPair) (w : ℕ) : Prop :=
  Fits w (I.src.length + 5 * I.tgt.length + 2 * matchPairs I.src I.tgt + 6)

/-- Every `WordSeqPair` admits a fitting word width for Hunt–Szymanski LCS. -/
theorem huntSzymanskiInputAdmissible :
    InputAdmissible (fun _ => WordSeqPair.encode) huntSzymanskiFitsWidth := by
  intro I
  obtain ⟨w, hw, hfit⟩ := InputFits.exists_width I.encode
    (I.src.length + 5 * I.tgt.length + 2 * matchPairs I.src I.tgt + 6)
  exact ⟨w, (fits_self _).mono hw, hfit⟩

/-- Logarithmic word width `w ≥ 2 * (⌊log₂(|x| + |y| + 2)⌋ + 4)` suffices for
`huntSzymanskiFitsWidth`, since `matchPairs x y ≤ |x| · |y|`. -/
theorem huntSzymanskiFitsWidth_of_logWidth (I : WordSeqPair) {w : ℕ}
    (hw : 2 * (Nat.log 2 (I.src.length + I.tgt.length + 2) + 4) ≤ w) :
    huntSzymanskiFitsWidth I w := by
  set S := I.src.length + I.tgt.length + 2
  have hlt : S < 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self (by decide) S
  have hmul : matchPairs I.src I.tgt ≤ I.src.length * I.tgt.length := matchPairs_le_mul _ _
  have hbound :
      I.src.length + 5 * I.tgt.length + 2 * matchPairs I.src I.tgt + 6 < 64 * (S * S) := by
    dsimp only [S]; nlinarith
  have hpow : 64 * (S * S) ≤ 2 ^ (2 * (Nat.log 2 S + 4)) := by
    have hsq : S * S < 2 ^ (Nat.log 2 S + 1) * 2 ^ (Nat.log 2 S + 1) := Nat.mul_lt_mul'' hlt hlt
    have hexp : 2 ^ (2 * (Nat.log 2 S + 4)) =
        64 * (2 ^ (Nat.log 2 S + 1) * 2 ^ (Nat.log 2 S + 1)) := by
      rw [← Nat.pow_add, show (Nat.log 2 S + 1) + (Nat.log 2 S + 1) = 2 * Nat.log 2 S + 2 by omega,
        show (64 : ℕ) = 2 ^ 6 by norm_num, ← Nat.pow_add]
      congr 1; omega
    rw [hexp]
    exact Nat.mul_le_mul_left 64 hsq.le
  exact Nat.lt_of_lt_of_le (lt_of_lt_of_le hbound hpow) (Nat.pow_le_pow_right (by decide) hw)

/-- Explicit sparse Word-RAM instruction bound for Hunt–Szymanski LCS on `I : WordSeqPair`:
`66 * (matchPairs I.src I.tgt + |I.src| + |I.tgt| + 1) * (⌊log₂ |I.tgt|⌋ + 1)`. -/
@[expose] def huntSzymanskiTime (I : WordSeqPair) : ℕ :=
  66 * (matchPairs I.src I.tgt + I.src.length + I.tgt.length + 1) * (Nat.log 2 I.tgt.length + 1)

private def sortMap : Fin 18 → Fin 24
  | 0 => regN
  | 1 => regYBase
  | 2 => regPermBase
  | 3 => regThreshBase
  | ⟨k + 4, hk⟩ => ⟨k + 10, by omega⟩

private theorem sortMap_injective : Function.Injective sortMap := by decide

private def huntSetup : Code .standard 24 := ram[
  regZero ← #0;
  regOne ← #1;
  regM ← *regOne;
  regT0 ← #2;
  regN ← *regT0;
  regXBase ← #3;
  regYBase ← regXBase + regM;
  regPermBase ← regYBase + regN;
  regThreshBase ← regPermBase + regN;
  regLinkBase ← regThreshBase + regN;
  regPoolBase ← regLinkBase + regN ]

private def huntLoopInit : Code .standard 24 := ram[
  regI ← #0;
  threshLen ← #0;
  regPoolPtr ← regPoolBase ]

private def probeLtA : Code .standard 24 := ram[
  regT0 ← regPermBase + regMid;
  regT0 ← *regT0;
  regT0 ← regYBase + regT0;
  regT0 ← *regT0;
  if regT0 < regA then [ regRes ← regOne ] else [ regRes ← regZero ] ]

private def probeLeA : Code .standard 24 := ram[
  regT0 ← regPermBase + regMid;
  regT0 ← *regT0;
  regT0 ← regYBase + regT0;
  regT0 ← *regT0;
  if regA < regT0 then [ regRes ← regZero ] else [ regRes ← regOne ] ]

private def probeThreshLtJ : Code .standard 24 := ram[
  regT0 ← regThreshBase + regMid;
  regT0 ← *regT0;
  if regT0 < regJ then [ regRes ← regOne ] else [ regRes ← regZero ] ]

private def matchStepPrefix : Code .standard 24 := ram[
  regMatchHi ← regMatchHi - regOne;
  regT0 ← regPermBase + regMatchHi;
  regJ ← *regT0;
  regLo ← regZero;
  regHi ← threshLen ]

private def matchStepTail : Code .standard 24 := ram[
  if regZero < regLo then [
    regT0 ← regLo - regOne;
    regT0 ← regLinkBase + regT0;
    regT1 ← *regT0
  ] else [
    regT1 ← regZero
  ];
  *regPoolPtr ← regA;
  regT0 ← regPoolPtr + regOne;
  *regT0 ← regT1;
  regT0 ← regThreshBase + regLo;
  *regT0 ← regJ;
  regT0 ← regLinkBase + regLo;
  *regT0 ← regPoolPtr;
  regPoolPtr ← regPoolPtr + regOne;
  regPoolPtr ← regPoolPtr + regOne;
  if regLo = threshLen then [
    threshLen ← threshLen + regOne
  ] else [
    ⟪.skip⟫
  ] ]

private def matchStepBody : Code .standard 24 :=
  .seq matchStepPrefix
    (.seq (bisectCode regLo regHi regMid regRes regZero regOne probeThreshLtJ) matchStepTail)

private def rowPrefix : Code .standard 24 := ram[
  regT0 ← regXBase + regI;
  regA ← *regT0;
  regLo ← regZero;
  regHi ← regN ]

private def rowMidInit : Code .standard 24 := ram[
  regMatchLo ← regLo;
  regHi ← regN ]

private def findMatchRange : Code .standard 24 :=
  .seq rowPrefix
    (.seq (bisectCode regLo regHi regMid regRes regZero regOne probeLtA)
      (.seq rowMidInit
        (.seq (bisectCode regLo regHi regMid regRes regZero regOne probeLeA)
          (ram[ regMatchHi ← regLo ]))))

private def rowBody : Code .standard 24 :=
  .seq findMatchRange
    (.seq (.loop (.lt regMatchLo regMatchHi) matchStepBody)
      (ram[ regI ← regI + regOne ]))

private def tracebackHeader : Code .standard 24 := ram[
  out ← regPoolPtr;
  *out ← threshLen ]

private def tracebackPrep : Code .standard 24 := ram[
  regT0 ← threshLen - regOne;
  regT0 ← regLinkBase + regT0;
  regT1 ← *regT0;
  regMid ← threshLen ]

private def tracebackStep : Code .standard 24 := ram[
  regMid ← regMid - regOne;
  regA ← *regT1;
  regT0 ← regT1 + regOne;
  regT1 ← *regT0;
  regT0 ← out + regOne;
  regT0 ← regT0 + regMid;
  *regT0 ← regA ]

private def tracebackCode : Code .standard 24 :=
  .seq tracebackHeader
    (.branch (.lt regZero threshLen)
      (.seq tracebackPrep (.loop (.lt regZero regMid) tracebackStep)) .skip)

/-- Structured 24-register standard-basis Word-RAM Hunt–Szymanski LCS program. -/
def huntSzymanskiCode : Code .standard 24 :=
  .seq huntSetup
    (.seq (MergeSort.mergeSortPerm.rename sortMap)
      (.seq huntLoopInit
        (.seq (.loop (.lt regI regM) rowBody) tracebackCode)))

/-- Fixed standard-basis Word-RAM program outputting `huntSzymanskiLCS I.src I.tgt` as a
length-prefixed array at `HuntSzymanskiReg.out`. -/
def huntSzymanskiProgram : Program .standard 24 :=
  huntSzymanskiCode.program out

/-- Fixed standard-basis Word-RAM program outputting `lcsLength I.src I.tgt` in register
`HuntSzymanskiReg.threshLen`. -/
def huntSzymanskiLengthProgram : Program .standard 24 :=
  huntSzymanskiCode.program threshLen

private theorem not_readsWidth_huntSzymanskiCode : ¬huntSzymanskiCode.ReadsWidth := by
  have h1 : ¬(MergeSort.mergeSortPerm.rename sortMap).ReadsWidth := by
    rw [Code.readsWidth_rename]; exact MergeSort.not_readsWidth_mergeSortPerm
  have hlt : ¬(bisectCode regLo regHi regMid regRes regZero regOne probeLtA).ReadsWidth :=
    not_readsWidth_bisectCode (by decide)
  have hle : ¬(bisectCode regLo regHi regMid regRes regZero regOne probeLeA).ReadsWidth :=
    not_readsWidth_bisectCode (by decide)
  have hth : ¬(bisectCode regLo regHi regMid regRes regZero regOne probeThreshLtJ).ReadsWidth :=
    not_readsWidth_bisectCode (by decide)
  simp [huntSzymanskiCode, huntSetup, huntLoopInit, rowBody, findMatchRange, rowPrefix, rowMidInit,
    matchStepBody, matchStepPrefix, matchStepTail, tracebackCode, tracebackHeader, tracebackPrep,
    tracebackStep, Code.ReadsWidth, Op.ReadsWidth, Op.bin, h1, hlt, hle, hth]

private theorem isRandFree_huntSzymanskiCode : huntSzymanskiCode.IsRandFree := by
  have h1 : (MergeSort.mergeSortPerm.rename sortMap).IsRandFree :=
    Code.isRandFree_rename sortMap MergeSort.isRandFree_mergeSortPerm
  have hlt : (bisectCode regLo regHi regMid regRes regZero regOne probeLtA).IsRandFree :=
    isRandFree_bisectCode (by decide)
  have hle : (bisectCode regLo regHi regMid regRes regZero regOne probeLeA).IsRandFree :=
    isRandFree_bisectCode (by decide)
  have hth : (bisectCode regLo regHi regMid regRes regZero regOne probeThreshLtJ).IsRandFree :=
    isRandFree_bisectCode (by decide)
  simp [huntSzymanskiCode, huntSetup, huntLoopInit, rowBody, findMatchRange, rowPrefix, rowMidInit,
    matchStepBody, matchStepPrefix, matchStepTail, tracebackCode, tracebackHeader, tracebackPrep,
    tracebackStep, Code.IsRandFree, h1, hlt, hle, hth]

/-- `huntSzymanskiProgram` never reads the physical word width. -/
theorem not_readsWidth_huntSzymanskiProgram : ¬huntSzymanskiProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_huntSzymanskiCode out

/-- `huntSzymanskiProgram` is deterministic (randomness-free). -/
theorem isRandFree_huntSzymanskiProgram : huntSzymanskiProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_huntSzymanskiCode

/-- `huntSzymanskiLengthProgram` never reads the physical word width. -/
theorem not_readsWidth_huntSzymanskiLengthProgram : ¬huntSzymanskiLengthProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_huntSzymanskiCode threshLen

/-- `huntSzymanskiLengthProgram` is deterministic (randomness-free). -/
theorem isRandFree_huntSzymanskiLengthProgram : huntSzymanskiLengthProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_huntSzymanskiCode

/-! ## Section 3: Modular execution invariants and proofs -/

private theorem fin_ne_of_val_lt (a : Fin 24) {b : Fin 24} {k : ℕ}
    (ha : a.val < k) (hb : k ≤ b.val) : a ≠ b := fun h => by subst h; omega

/-- Fixed base registers and read-only arrays (`x`, `y`, `perm`) preserved throughout the sparse
traversal and traceback. -/
private structure BaseState (I : WordSeqPair) (perm : List ℕ) (s : Data 24) : Prop where
  rZero : s.regs regZero = 0
  rOne : s.regs regOne = 1
  rM : s.regs regM = I.src.length
  rN : s.regs regN = I.tgt.length
  rXBase : s.regs regXBase = 3
  rYBase : s.regs regYBase = 3 + I.src.length
  rPermBase : s.regs regPermBase = 3 + I.src.length + I.tgt.length
  rThreshBase : s.regs regThreshBase = 3 + I.src.length + 2 * I.tgt.length
  rLinkBase : s.regs regLinkBase = 3 + I.src.length + 3 * I.tgt.length
  rPoolBase : s.regs regPoolBase = 3 + I.src.length + 4 * I.tgt.length
  xHolds : Block.HoldsList 3 I.src s.mem
  yHolds : Block.HoldsList (3 + I.src.length) I.tgt s.mem
  permHolds : Block.HoldsList (3 + I.src.length + I.tgt.length) perm s.mem

private theorem BaseState.set_scratch {I : WordSeqPair} {perm : List ℕ} {s : Data 24}
    (h : BaseState I perm s) (d : Fin 24) (v : ℕ) (hd : 10 ≤ d.val) :
    BaseState I perm (s.set d v) :=
  { rZero := (Data.set_regs_of_ne (fin_ne_of_val_lt regZero (by decide) hd) v).trans h.rZero
    rOne := (Data.set_regs_of_ne (fin_ne_of_val_lt regOne (by decide) hd) v).trans h.rOne
    rM := (Data.set_regs_of_ne (fin_ne_of_val_lt regM (by decide) hd) v).trans h.rM
    rN := (Data.set_regs_of_ne (fin_ne_of_val_lt regN (by decide) hd) v).trans h.rN
    rXBase := (Data.set_regs_of_ne (fin_ne_of_val_lt regXBase (by decide) hd) v).trans h.rXBase
    rYBase := (Data.set_regs_of_ne (fin_ne_of_val_lt regYBase (by decide) hd) v).trans h.rYBase
    rPermBase :=
      (Data.set_regs_of_ne (fin_ne_of_val_lt regPermBase (by decide) hd) v).trans h.rPermBase
    rThreshBase :=
      (Data.set_regs_of_ne (fin_ne_of_val_lt regThreshBase (by decide) hd) v).trans h.rThreshBase
    rLinkBase :=
      (Data.set_regs_of_ne (fin_ne_of_val_lt regLinkBase (by decide) hd) v).trans h.rLinkBase
    rPoolBase :=
      (Data.set_regs_of_ne (fin_ne_of_val_lt regPoolBase (by decide) hd) v).trans h.rPoolBase
    xHolds := h.xHolds
    yHolds := h.yHolds
    permHolds := h.permHolds }

/-- Mutable Hunt–Szymanski state matching pure `entries : List (ThreshEntry ℕ)` with `numNodes`
allocated linked nodes in `[poolBase, poolBase + 2 * numNodes)`. -/
private structure TraceMem (I : WordSeqPair) (entries : List (ThreshEntry ℕ)) (numNodes : ℕ)
    (s : Data 24) : Prop where
  sorted : (entries.map ThreshEntry.pos).Pairwise (· < ·)
  lt_n : ∀ e ∈ entries, e.pos < I.tgt.length
  len_le : entries.length ≤ I.tgt.length
  rLen : s.regs threshLen = entries.length
  rPtr : s.regs regPoolPtr = 3 + I.src.length + 4 * I.tgt.length + 2 * numNodes
  threshHolds : Block.HoldsList (3 + I.src.length + 2 * I.tgt.length)
    (entries.map ThreshEntry.pos) s.mem
  links : ∃ linkList : List ℕ, ∃ hll : linkList.length = entries.length,
    Block.HoldsList (3 + I.src.length + 3 * I.tgt.length) linkList s.mem ∧
    ∀ k (hk : k < entries.length),
      ChainHolds (3 + I.src.length + 4 * I.tgt.length)
        (3 + I.src.length + 4 * I.tgt.length + 2 * numNodes) s.mem
        (linkList[k]'(hll ▸ hk)) entries[k].word

private theorem TraceMem.of_mem_eq {I : WordSeqPair} {entries : List (ThreshEntry ℕ)} {numNodes : ℕ}
    {s q : Data 24} (h : TraceMem I entries numNodes s)
    (hmem : q.mem = s.mem) (hlen : q.regs threshLen = entries.length)
    (hptr : q.regs regPoolPtr = 3 + I.src.length + 4 * I.tgt.length + 2 * numNodes) :
    TraceMem I entries numNodes q :=
  { sorted := h.sorted, lt_n := h.lt_n, len_le := h.len_le, rLen := hlen, rPtr := hptr,
    threshHolds := hmem ▸ h.threshHolds, links := hmem ▸ h.links }

private theorem probeKey_exec {I : WordSeqPair} {perm : List ℕ} {w a : ℕ}
    (hw : huntSzymanskiFitsWidth I w)
    (hperm : perm.Perm (List.range I.tgt.length)) (isLe : Bool)
    (s : Data 24) (hbase : BaseState I perm s) (hA : s.regs regA = a)
    (hm : s.regs regMid < I.tgt.length) :
    ∃ s', ExecWithin w (if isLe then probeLeA else probeLtA) s s' 7 ∧
      BaseState I perm s' ∧ s'.mem = s.mem ∧
      s'.regs regLo = s.regs regLo ∧ s'.regs regHi = s.regs regHi ∧
      s'.regs regMid = s.regs regMid ∧ s'.regs regA = a ∧
      (0 < s'.regs regRes ↔ keyPred I.tgt perm a isLe (s.regs regMid) = true) := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  have hplen : perm.length = I.tgt.length := by simpa using hperm.length_eq
  have hpm : s.mem (3 + I.src.length + I.tgt.length + s.regs regMid) =
      perm[s.regs regMid]'(by omega) := hbase.permHolds.get _ (by omega)
  have hjlt : perm[s.regs regMid]'(by omega) < I.tgt.length :=
    List.mem_range.mp (hperm.subset (List.getElem_mem _))
  have hym : s.mem (3 + I.src.length + perm[s.regs regMid]'(by omega)) =
      I.tgt[perm[s.regs regMid]'(by omega)] := hbase.yHolds.get _ hjlt
  have hgetD : I.tgt.getD (perm.getD (s.regs regMid) 0) 0 =
      I.tgt[perm[s.regs regMid]'(by omega)] := by
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : s.regs regMid < perm.length),
      List.getElem?_eq_getElem hjlt]
  cases isLe
  · simp only [Bool.false_eq_true, ↓reduceIte]
    wram_exec * [probeLtA, hbase.rPermBase, hbase.rYBase, hbase.rOne, hbase.rZero, hA, hpm, hym]
    all_goals
      refine ⟨hbase.set_scratch regT0 _ (by decide) |>.set_scratch regT0 _ (by decide)
          |>.set_scratch regT0 _ (by decide) |>.set_scratch regT0 _ (by decide)
          |>.set_scratch regRes _ (by decide),
        rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hA], ?_⟩
      wram_simp [hbase.rOne, hbase.rZero]
      rw [keyPred]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hgetD]; simp; omega
  · simp only [↓reduceIte]
    wram_exec * [probeLeA, hbase.rPermBase, hbase.rYBase, hbase.rOne, hbase.rZero, hA, hpm, hym]
    all_goals
      refine ⟨hbase.set_scratch regT0 _ (by decide) |>.set_scratch regT0 _ (by decide)
          |>.set_scratch regT0 _ (by decide) |>.set_scratch regT0 _ (by decide)
          |>.set_scratch regRes _ (by decide),
        rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hA], ?_⟩
      wram_simp [hbase.rOne, hbase.rZero]
      rw [keyPred]; simp only [↓reduceIte]; rw [hgetD]; simp; omega

private theorem probeThresh_exec {I : WordSeqPair} {perm : List ℕ}
    {entries : List (ThreshEntry ℕ)} {numNodes w j : ℕ}
    (hw : huntSzymanskiFitsWidth I w)
    (s : Data 24) (hbase : BaseState I perm s) (htm : TraceMem I entries numNodes s)
    (hJ : s.regs regJ = j) (hm : s.regs regMid < entries.length) :
    ∃ s', ExecWithin w probeThreshLtJ s s' 5 ∧
      BaseState I perm s' ∧ s'.mem = s.mem ∧
      s'.regs regLo = s.regs regLo ∧ s'.regs regHi = s.regs regHi ∧
      s'.regs regMid = s.regs regMid ∧ s'.regs regJ = j ∧
      (0 < s'.regs regRes ↔ decide ((entries.getD (s.regs regMid) ⟨0, []⟩).pos < j) = true) := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  have hlen_le := htm.len_le
  have hth : s.mem (3 + I.src.length + 2 * I.tgt.length + s.regs regMid) =
      entries[s.regs regMid].pos := by
    have h := htm.threshHolds.get (s.regs regMid) (by simpa using hm)
    simpa only [List.getElem_map] using h
  have hgetD : (entries.getD (s.regs regMid) ⟨0, []⟩).pos = entries[s.regs regMid].pos := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  wram_exec * [probeThreshLtJ, hbase.rThreshBase, hbase.rOne, hbase.rZero, hJ, hth]
  all_goals
    refine ⟨hbase.set_scratch regT0 _ (by decide) |>.set_scratch regT0 _ (by decide)
        |>.set_scratch regRes _ (by decide),
      rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hJ], ?_⟩
    wram_simp [hbase.rOne, hbase.rZero]; rw [hgetD]; simp; omega

private theorem TraceMem.update_step {I : WordSeqPair} {perm : List ℕ}
    {entries : List (ThreshEntry ℕ)} {numNodes a j k prevPtr : ℕ} {s s' : Data 24}
    (hj_lt : j < I.tgt.length) (hplen : perm.length = I.tgt.length)
    (hk : k = lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length)
    (hbase : BaseState I perm s) (htm : TraceMem I entries numNodes s)
    (linkList : List ℕ) (hll_len : linkList.length = entries.length)
    (hll_holds : Block.HoldsList (3 + I.src.length + 3 * I.tgt.length) linkList s.mem)
    (hll_chains : ∀ idx (hidx : idx < entries.length),
      ChainHolds (3 + I.src.length + 4 * I.tgt.length)
        (3 + I.src.length + 4 * I.tgt.length + 2 * numNodes) s.mem
        (linkList[idx]'(hll_len ▸ hidx)) entries[idx].word)
    (hprev0 : k = 0 → prevPtr = 0)
    (hprevS : ∀ _ : 0 < k, prevPtr = linkList[k - 1]'(by
      have := (lowerBound_threshEntry_spec (j := j) htm.sorted).1; omega))
    (hbase_r : ∀ r : Fin 24, r.val < 10 → s'.regs r = s.regs r)
    (hm' : s'.mem =
      Function.update
        (Function.update
          (Function.update
            (Function.update s.mem (3 + I.src.length + 4 * I.tgt.length + 2 * numNodes) a)
            (3 + I.src.length + 4 * I.tgt.length + 2 * numNodes + 1) prevPtr)
          (3 + I.src.length + 2 * I.tgt.length + k) j)
        (3 + I.src.length + 3 * I.tgt.length + k)
        (3 + I.src.length + 4 * I.tgt.length + 2 * numNodes))
    (htl' : s'.regs threshLen =
      if k = entries.length then entries.length + 1 else entries.length)
    (hpp' : s'.regs regPoolPtr =
      3 + I.src.length + 4 * I.tgt.length + 2 * numNodes + 2) :
    BaseState I perm s' ∧ TraceMem I (threshStepEntry entries a j) (numNodes + 1) s' := by
  let poolBase := 3 + I.src.length + 4 * I.tgt.length
  let ptr := poolBase + 2 * numNodes
  obtain ⟨hk_le, hk_lt_n, hout_pw, hout_lt, hout_len_le⟩ :=
    threshStepEntry_bounds (a := a) htm.sorted htm.lt_n hj_lt
  rw [← hk] at hk_le hk_lt_n
  have hlen_le := htm.len_le
  have hmem_pres : ∀ addr < 3 + I.src.length + 2 * I.tgt.length, s'.mem addr = s.mem addr := by
    intro addr haddr
    rw [hm']
    repeat rw [Function.update_of_ne (by omega)]
  have hmem_pool : ∀ addr, poolBase ≤ addr → addr < ptr → s'.mem addr = s.mem addr := by
    intro addr h1 h2
    rw [hm']
    repeat rw [Function.update_of_ne (by omega)]
  have hnew_chain : ChainHolds poolBase (ptr + 2) s'.mem ptr
      (if k = 0 then [a] else (entries.getD (k - 1) ⟨0, []⟩).word ++ [a]) := by
    have hm_ch : s'.mem ptr = a := by
      rw [hm', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    have hm_pr : s'.mem (ptr + 1) = prevPtr := by
      rw [hm', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    by_cases hkz : k = 0
    · rw [ite_eq_left hkz]
      simpa using ChainHolds.snoc (poolBase := poolBase) (poolPtr := ptr + 2)
        (mem := s'.mem) (ptr := ptr) (prev := 0) (ch := a) (w := []) (by omega) le_rfl hm_ch
        (hm_pr.trans (hprev0 hkz)) .nil
    · rw [ite_eq_right hkz]
      have hgetD : (entries.getD (k - 1) ⟨0, []⟩).word = entries[k - 1].word := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : k - 1 < entries.length)]
      rw [hgetD]
      exact ChainHolds.snoc (by omega) le_rfl hm_ch (hm_pr.trans (hprevS (by omega)))
        ((hll_chains (k - 1) (by omega)).mono (by omega) hmem_pool)
  have hth_holds : Block.HoldsList (3 + I.src.length + 2 * I.tgt.length)
      ((threshStepEntry entries a j).map ThreshEntry.pos) s'.mem := by
    have h1 := htm.threshHolds.frame
      (mem' := Function.update (Function.update s.mem ptr a) (ptr + 1) prevPtr)
      fun addr hlo hhi => by
        simp only [List.length_map] at hhi
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have h2 : Block.HoldsList (3 + I.src.length + 2 * I.tgt.length)
        ((threshStepEntry entries a j).map ThreshEntry.pos)
        (Function.update (Function.update (Function.update s.mem ptr a) (ptr + 1) prevPtr)
          (3 + I.src.length + 2 * I.tgt.length + k) j) := by
      unfold threshStepEntry
      dsimp only
      rw [← hk]
      by_cases heq : k = entries.length
      · rw [ite_eq_left heq, List.map_append, List.map_singleton]
        simpa [heq] using h1.append_one j
      · rw [ite_eq_right heq, List.map_set]
        exact holdsList_set h1 (by simp; omega)
    rw [hm']
    exact h2.frame fun addr hlo hhi => by
      simp only [List.length_map] at hhi
      exact Function.update_of_ne (by omega) _ _
  let linkList' := if k = entries.length then linkList ++ [ptr] else linkList.set k ptr
  have hll_holds' : Block.HoldsList (3 + I.src.length + 3 * I.tgt.length) linkList' s'.mem := by
    have h1 := hll_holds.frame
      (mem' := Function.update (Function.update (Function.update s.mem ptr a) (ptr + 1) prevPtr)
        (3 + I.src.length + 2 * I.tgt.length + k) j)
      fun addr hlo hhi => by repeat rw [Function.update_of_ne (by omega)]
    rw [hm']
    dsimp only [linkList']
    by_cases heq : k = entries.length
    · rw [ite_eq_left heq]
      simpa [heq, hll_len] using h1.append_one ptr
    · rw [ite_eq_right heq]
      exact holdsList_set h1 (by omega)
  have hlen_max : (threshStepEntry entries a j).length = max entries.length (k + 1) := by
    simpa only [← hk] using length_threshStepEntry entries a j
  have hlen_out : (threshStepEntry entries a j).length =
      if k = entries.length then entries.length + 1 else entries.length := by
    split_ifs <;> omega
  have hll_len' : linkList'.length = (threshStepEntry entries a j).length := by
    rw [hlen_out]
    dsimp only [linkList']
    split_ifs <;> simp [hll_len]
  refine ⟨
    { rZero := (hbase_r regZero (by decide)).trans hbase.rZero
      rOne := (hbase_r regOne (by decide)).trans hbase.rOne
      rM := (hbase_r regM (by decide)).trans hbase.rM
      rN := (hbase_r regN (by decide)).trans hbase.rN
      rXBase := (hbase_r regXBase (by decide)).trans hbase.rXBase
      rYBase := (hbase_r regYBase (by decide)).trans hbase.rYBase
      rPermBase := (hbase_r regPermBase (by decide)).trans hbase.rPermBase
      rThreshBase := (hbase_r regThreshBase (by decide)).trans hbase.rThreshBase
      rLinkBase := (hbase_r regLinkBase (by decide)).trans hbase.rLinkBase
      rPoolBase := (hbase_r regPoolBase (by decide)).trans hbase.rPoolBase
      xHolds := hbase.xHolds.frame fun addr _ hhi => hmem_pres addr (by omega)
      yHolds := hbase.yHolds.frame fun addr _ hhi => hmem_pres addr (by omega)
      permHolds := hbase.permHolds.frame fun addr _ hhi => hmem_pres addr (by omega) },
    { sorted := hout_pw, lt_n := hout_lt, len_le := hout_len_le,
      rLen := htl'.trans hlen_out.symm,
      rPtr := by
        rw [hpp']
        omega,
      threshHolds := hth_holds,
      links := ⟨linkList', hll_len', hll_holds', fun idx hidx => by
        let w : List ℕ := if k = 0 then [a] else (entries.getD (k - 1) ⟨0, []⟩).word ++ [a]
        have hget : (threshStepEntry entries a j)[idx] =
            if h : idx = k then ⟨j, w⟩ else entries[idx]'(by omega) := by
          simpa only [← hk] using getElem_threshStepEntry entries a j idx hidx
        rw [show 3 + I.src.length + 4 * I.tgt.length + 2 * (numNodes + 1) = ptr + 2 by omega, hget]
        by_cases hik : idx = k
        · rw [dite_eq_left hik]
          have hlk : linkList'[idx]'(hll_len' ▸ hidx) = ptr := by
            dsimp only [linkList']
            by_cases h1 : k = entries.length
            · simp only [h1, ↓reduceIte, hik,
                List.getElem_append_right (by omega : linkList.length ≤ entries.length)]
              simp [hll_len]
            · simp only [h1, ↓reduceIte, hik, List.getElem_set_self]
          rw [hlk]
          exact hnew_chain
        · rw [dite_eq_right hik]
          have hlk : linkList'[idx]'(hll_len' ▸ hidx) = linkList[idx]'(by omega) := by
            dsimp only [linkList']
            by_cases h1 : k = entries.length
            · simp only [h1, ↓reduceIte,
                List.getElem_append_left (by omega : idx < linkList.length)]
            · simp only [h1, ↓reduceIte, List.getElem_set_ne (Ne.symm hik)]
          rw [hlk]
          exact (hll_chains idx (by omega)).mono (by omega) hmem_pool⟩ }⟩

private theorem matchStepTail_exec {I : WordSeqPair} {perm : List ℕ}
    {entries : List (ThreshEntry ℕ)} {numNodes w a j : ℕ}
    (hw : huntSzymanskiFitsWidth I w) (hnodes : numNodes < matchPairs I.src I.tgt)
    (hplen : perm.length = I.tgt.length) (hj_lt : j < I.tgt.length)
    (s : Data 24) (hbase : BaseState I perm s) (htm : TraceMem I entries numNodes s)
    (hA : s.regs regA = a) (hJ : s.regs regJ = j)
    (hLo : s.regs regLo =
      lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length) :
    ∃ s', ExecWithin w matchStepTail s s' 17 ∧
      BaseState I perm s' ∧ TraceMem I (threshStepEntry entries a j) (numNodes + 1) s' ∧
      s'.regs regA = a ∧ s'.regs regMatchLo = s.regs regMatchLo ∧
      s'.regs regMatchHi = s.regs regMatchHi ∧ s'.regs regI = s.regs regI := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  set k := lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length
  obtain ⟨hk_le, hk_lt_n, _, _, _⟩ := threshStepEntry_bounds (a := a) htm.sorted htm.lt_n hj_lt
  obtain ⟨linkList, hll_len, hll_holds, hll_chains⟩ := htm.links
  have hlen_le := htm.len_le
  have hprev_read : ∀ _ : 0 < k,
      s.mem (3 + I.src.length + 3 * I.tgt.length + (k - 1)) = linkList[k - 1]'(by omega) :=
    fun _ => hll_holds.get (k - 1) (by omega)
  wram_exec * [matchStepTail, hbase.rZero, hbase.rOne, hbase.rLinkBase, hbase.rThreshBase,
    hLo, htm.rLen, htm.rPtr, hA, hJ]
  all_goals
    suffices hres : BaseState I perm _ ∧
        TraceMem I (threshStepEntry entries a j) (numNodes + 1) _ from
      ⟨hres.1, hres.2, by wram_simp [hA], by wram_simp, by wram_simp, by wram_simp⟩
    exact TraceMem.update_step (k := k)
      (prevPtr := if 0 < k then s.mem (3 + I.src.length + 3 * I.tgt.length + (k - 1)) else 0)
      hj_lt hplen rfl hbase htm linkList hll_len hll_holds hll_chains
      (fun h0 => by simp [h0])
      (fun hpos => by simp only [hpos, ↓reduceIte]; exact hprev_read hpos)
      (fun r hr => by
        simp only [Data.set_regs, Data.write_regs]
        repeat rw [Function.update_of_ne (fin_ne_of_val_lt r hr (by decide))])
      (by
        wram_simp [hLo, htm.rPtr, hA, hJ, hbase.rLinkBase, hbase.rThreshBase, hbase.rZero,
          hbase.rOne]
        split_ifs
        rfl)
      (by wram_simp [htm.rLen, hbase.rOne]; split_ifs; omega)
      (by wram_simp [htm.rPtr, hbase.rOne])

private theorem matchStepBody_exec {I : WordSeqPair} {perm : List ℕ}
    {entries : List (ThreshEntry ℕ)} {numNodes w a j hiIdx : ℕ}
    (hw : huntSzymanskiFitsWidth I w) (hnodes : numNodes < matchPairs I.src I.tgt)
    (hperm : perm.Perm (List.range I.tgt.length))
    (hhi_lt : hiIdx < I.tgt.length)
    (hperm_j : perm[hiIdx]'(by have := hperm.length_eq; simp at this; omega) = j)
    (s : Data 24) (hbase : BaseState I perm s) (htm : TraceMem I entries numNodes s)
    (hA : s.regs regA = a) (hMatchHi : s.regs regMatchHi = hiIdx + 1) :
    ∃ s', ExecWithin w matchStepBody s s' (13 * (Nat.log 2 I.tgt.length + 1) + 24) ∧
      BaseState I perm s' ∧ TraceMem I (threshStepEntry entries a j) (numNodes + 1) s' ∧
      s'.regs regA = a ∧ s'.regs regMatchLo = s.regs regMatchLo ∧
      s'.regs regMatchHi = hiIdx ∧ s'.regs regI = s.regs regI := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  have hplen : perm.length = I.tgt.length := by simpa using hperm.length_eq
  have hj_lt : j < I.tgt.length :=
    hperm_j ▸ List.mem_range.mp (hperm.subset (List.getElem_mem (by omega)))
  have hpm : s.mem (3 + I.src.length + I.tgt.length + hiIdx) = j := by
    rw [← hperm_j]
    exact hbase.permHolds.get hiIdx (by omega)
  have hlen_le := htm.len_le
  have hpre : ∃ s₁, ExecWithin w matchStepPrefix s s₁ 5 ∧
      BaseState I perm s₁ ∧ TraceMem I entries numNodes s₁ ∧
      s₁.regs regA = a ∧ s₁.regs regMatchLo = s.regs regMatchLo ∧ s₁.regs regMatchHi = hiIdx ∧
      s₁.regs regI = s.regs regI ∧ s₁.regs regJ = j ∧ s₁.regs regLo = 0 ∧
      s₁.regs regHi = entries.length := by
    wram_exec * [matchStepPrefix, hbase.rOne, hbase.rZero, hbase.rPermBase, hMatchHi, htm.rLen, hpm]
    refine ⟨hbase.set_scratch _ _ (by decide) |>.set_scratch _ _ (by decide)
      |>.set_scratch _ _ (by decide) |>.set_scratch _ _ (by decide)
      |>.set_scratch _ _ (by decide),
      htm.of_mem_eq rfl (by wram_simp [htm.rLen]) (by wram_simp [htm.rPtr]),
      by wram_simp [hA], by wram_simp, by wram_simp [hMatchHi, hbase.rOne], by wram_simp,
      by wram_simp [hpm], by wram_simp [hbase.rZero], by wram_simp [htm.rLen]⟩
  obtain ⟨s₁, epre, hb₁, htm₁, hA₁, hML₁, hMH₁, hI₁, hJ₁, hLo₁, hHi₁⟩ := hpre
  let BInv (q : Data 24) : Prop :=
    BaseState I perm q ∧ TraceMem I entries numNodes q ∧ q.regs regJ = j ∧ q.regs regA = a ∧
    q.regs regMatchLo = s.regs regMatchLo ∧ q.regs regMatchHi = hiIdx ∧ q.regs regI = s.regs regI
  have hsetB (d : Fin 24) (hd : 17 ≤ d.val) q v (hq : BInv q) : BInv (q.set d v) :=
    ⟨hq.1.set_scratch d v (by omega),
      hq.2.1.of_mem_eq rfl
        ((Data.set_regs_of_ne (fin_ne_of_val_lt threshLen (by decide) hd) v).trans hq.2.1.rLen)
        ((Data.set_regs_of_ne (fin_ne_of_val_lt regPoolPtr (by decide) hd) v).trans hq.2.1.rPtr),
      (Data.set_regs_of_ne (fin_ne_of_val_lt regJ (by decide) hd) v).trans hq.2.2.1,
      (Data.set_regs_of_ne (fin_ne_of_val_lt regA (by decide) hd) v).trans hq.2.2.2.1,
      (Data.set_regs_of_ne (fin_ne_of_val_lt regMatchLo (by decide) hd) v).trans hq.2.2.2.2.1,
      (Data.set_regs_of_ne (fin_ne_of_val_lt regMatchHi (by decide) hd) v).trans hq.2.2.2.2.2.1,
      (Data.set_regs_of_ne (fin_ne_of_val_lt regI (by decide) hd) v).trans hq.2.2.2.2.2.2⟩
  obtain ⟨s₂, ebis, hbInv₂, hLo₂, _⟩ :=
    bisectCode_exec (L := 0) (R := entries.length) (T_probe := 5)
    (by decide : [regLo, regHi, regMid, regRes, regZero, regOne].Nodup)
    (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j))
    (fun _ h => h.1.rZero) (fun _ h => h.1.rOne)
    (fun q v h => hsetB regLo (by decide) q v h) (fun q v h => hsetB regHi (by decide) q v h)
    (fun q v h => hsetB regMid (by decide) q v h)
    (fun q hq _ hm => by
      obtain ⟨q', eq', hbq', hmq', hloq', hhiq', hmidq', hJq', hresq'⟩ :=
        probeThresh_exec hw q hq.1 hq.2.1 hq.2.2.1 hm
      have hpr (r : Fin 24) (hr : probeThreshLtJ.Preserves r) := eq'.regs_eq hr
      exact ⟨q', eq', ⟨hbq', hq.2.1.of_mem_eq hmq' ((hpr threshLen (by decide)).trans hq.2.1.rLen)
          ((hpr regPoolPtr (by decide)).trans hq.2.1.rPtr),
        hJq', (hpr regA (by decide)).trans hq.2.2.2.1,
        (hpr regMatchLo (by decide)).trans hq.2.2.2.2.1,
        (hpr regMatchHi (by decide)).trans hq.2.2.2.2.2.1,
        (hpr regI (by decide)).trans hq.2.2.2.2.2.2⟩, hloq', hhiq', hmidq', hresq'⟩)
    s₁ ⟨hb₁, htm₁, hJ₁, hA₁, hML₁, hMH₁, hI₁⟩ (by omega) (by omega)
      (by
        rw [hHi₁]
        fits)
  rw [hLo₁, hHi₁, Nat.sub_zero] at ebis
  rw [hLo₁, hHi₁] at hLo₂
  obtain ⟨hb₂, htm₂, hJ₂, hA₂, hML₂, hMH₂, hI₂⟩ := hbInv₂
  obtain ⟨s₃, etail, hb₃, htm₃, hA₃, hML₃, hMH₃, hI₃⟩ :=
    matchStepTail_exec hw hnodes hplen hj_lt s₂ hb₂ htm₂ hA₂ hJ₂ hLo₂
  have hlog_le : Nat.log 2 entries.length ≤ Nat.log 2 I.tgt.length := Nat.log_mono_right hlen_le
  exact ⟨s₃, (epre.seq (ebis.seq etail)).mono (by omega), hb₃, htm₃, hA₃,
    hML₃.trans hML₂, hMH₃.trans hMH₂, hI₃.trans hI₂⟩

private theorem bisectKey_exec {I : WordSeqPair} {perm : List ℕ}
    {entries : List (ThreshEntry ℕ)} {numNodes w a loVal : ℕ} (isLe : Bool)
    (hw : huntSzymanskiFitsWidth I w) (hperm : perm.Perm (List.range I.tgt.length))
    (s : Data 24) (hbase : BaseState I perm s) (htm : TraceMem I entries numNodes s)
    (hA : s.regs regA = a) (hLo : s.regs regLo = loVal) (hHi : s.regs regHi = I.tgt.length) :
    ∃ s', ExecWithin w (bisectCode regLo regHi regMid regRes regZero regOne
        (if isLe then probeLeA else probeLtA)) s s' (15 * (Nat.log 2 I.tgt.length + 1) + 2) ∧
      BaseState I perm s' ∧ TraceMem I entries numNodes s' ∧
      s'.regs regA = a ∧ s'.regs regI = s.regs regI ∧
      s'.regs regMatchLo = s.regs regMatchLo ∧
      s'.regs regLo = lowerBound (keyPred I.tgt perm a isLe) loVal I.tgt.length := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  let KInv (q : Data 24) : Prop :=
    BaseState I perm q ∧ TraceMem I entries numNodes q ∧ q.regs regA = a ∧
    q.regs regI = s.regs regI ∧ q.regs regMatchLo = s.regs regMatchLo
  have hsetK (d : Fin 24) (hd : 17 ≤ d.val) q v (hq : KInv q) : KInv (q.set d v) :=
    ⟨hq.1.set_scratch d v (by omega),
      hq.2.1.of_mem_eq rfl
        ((Data.set_regs_of_ne (fin_ne_of_val_lt threshLen (by decide) hd) v).trans hq.2.1.rLen)
        ((Data.set_regs_of_ne (fin_ne_of_val_lt regPoolPtr (by decide) hd) v).trans hq.2.1.rPtr),
      (Data.set_regs_of_ne (fin_ne_of_val_lt regA (by decide) hd) v).trans hq.2.2.1,
      (Data.set_regs_of_ne (fin_ne_of_val_lt regI (by decide) hd) v).trans hq.2.2.2.1,
      (Data.set_regs_of_ne (fin_ne_of_val_lt regMatchLo (by decide) hd) v).trans hq.2.2.2.2⟩
  obtain ⟨s', eb, hK', hLo', _⟩ := bisectCode_exec (L := 0) (R := I.tgt.length) (T_probe := 7)
    (by decide : [regLo, regHi, regMid, regRes, regZero, regOne].Nodup)
    (keyPred I.tgt perm a isLe) (fun _ h => h.1.rZero) (fun _ h => h.1.rOne)
    (fun q v h => hsetK regLo (by decide) q v h) (fun q v h => hsetK regHi (by decide) q v h)
    (fun q v h => hsetK regMid (by decide) q v h)
    (fun q hq _ hm => by
      obtain ⟨q', eq', hbq', hmq', hloq', hhiq', hmidq', hAq', hresq'⟩ :=
        probeKey_exec hw hperm isLe q hq.1 hq.2.2.1 hm
      have hpr (r : Fin 24) (hr : (if isLe then probeLeA else probeLtA).Preserves r) :=
        eq'.regs_eq hr
      have hpr' (r : Fin 24) (h1 : probeLeA.Preserves r) (h2 : probeLtA.Preserves r) :
          q'.regs r = q.regs r := by
        cases isLe
        · exact hpr r h2
        · exact hpr r h1
      exact ⟨q', eq', ⟨hbq',
        hq.2.1.of_mem_eq hmq' ((hpr' threshLen (by decide) (by decide)).trans hq.2.1.rLen)
          ((hpr' regPoolPtr (by decide) (by decide)).trans hq.2.1.rPtr),
        hAq', (hpr' regI (by decide) (by decide)).trans hq.2.2.2.1,
        (hpr' regMatchLo (by decide) (by decide)).trans hq.2.2.2.2⟩,
        hloq', hhiq', hmidq', hresq'⟩)
    s ⟨hbase, htm, hA, rfl, rfl⟩ (by omega) (by omega) (by rw [hHi]; fits)
  rw [hLo, hHi] at eb hLo'
  have hlog : Nat.log 2 (I.tgt.length - loVal) ≤ Nat.log 2 I.tgt.length :=
    Nat.log_mono_right (Nat.sub_le _ _)
  exact ⟨s', eb.mono (by omega), hK'.1, hK'.2.1, hK'.2.2.1, hK'.2.2.2.1, hK'.2.2.2.2, hLo'⟩

private theorem findMatchRange_exec {I : WordSeqPair} {perm : List ℕ}
    {entries : List (ThreshEntry ℕ)} {numNodes w idx : ℕ}
    (hw : huntSzymanskiFitsWidth I w) (hperm : perm.Perm (List.range I.tgt.length))
    (hidx : idx < I.src.length)
    (s : Data 24) (hbase : BaseState I perm s) (htm : TraceMem I entries numNodes s)
    (hI : s.regs regI = idx) :
    let a := I.src[idx]
    let mLo := lowerBound (keyPred I.tgt perm a false) 0 I.tgt.length
    let mHi := lowerBound (keyPred I.tgt perm a true) mLo I.tgt.length
    ∃ s', ExecWithin w findMatchRange s s' (30 * (Nat.log 2 I.tgt.length + 1) + 11) ∧
      BaseState I perm s' ∧ TraceMem I entries numNodes s' ∧
      s'.regs regA = a ∧ s'.regs regI = idx ∧
      s'.regs regMatchLo = mLo ∧ s'.regs regMatchHi = mHi := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  dsimp only
  set a := I.src[idx]
  set mLo := lowerBound (keyPred I.tgt perm a false) 0 I.tgt.length
  have hx_read : s.mem (3 + idx) = a := hbase.xHolds.get idx hidx
  have h1 : ∃ s₁, ExecWithin w rowPrefix s s₁ 4 ∧ BaseState I perm s₁ ∧
      TraceMem I entries numNodes s₁ ∧ s₁.regs regA = a ∧ s₁.regs regI = idx ∧
      s₁.regs regLo = 0 ∧ s₁.regs regHi = I.tgt.length := by
    wram_exec * [rowPrefix, hbase.rXBase, hbase.rZero, hbase.rN, hI, hx_read]
    exact ⟨hbase.set_scratch _ _ (by decide) |>.set_scratch _ _ (by decide)
        |>.set_scratch _ _ (by decide) |>.set_scratch _ _ (by decide),
      htm.of_mem_eq rfl (by wram_simp [htm.rLen]) (by wram_simp [htm.rPtr]),
      by wram_simp [hx_read], by wram_simp [hI],
      by wram_simp [hbase.rZero], by wram_simp [hbase.rN]⟩
  obtain ⟨s₁, e1, hb₁, htm₁, hA₁, hI₁, hLo₁, hHi₁⟩ := h1
  obtain ⟨s₂, e2, hb₂, htm₂, hA₂, hI₂, _, hLo₂⟩ :=
    bisectKey_exec false hw hperm s₁ hb₁ htm₁ hA₁ hLo₁ hHi₁
  simp only [Bool.false_eq_true, ↓reduceIte] at e2
  have h3 : ∃ s₃, ExecWithin w rowMidInit s₂ s₃ 2 ∧ BaseState I perm s₃ ∧
      TraceMem I entries numNodes s₃ ∧ s₃.regs regA = a ∧ s₃.regs regI = idx ∧
      s₃.regs regMatchLo = mLo ∧ s₃.regs regLo = mLo ∧ s₃.regs regHi = I.tgt.length := by
    wram_exec * [rowMidInit, hLo₂, hb₂.rN]
    exact ⟨hb₂.set_scratch _ _ (by decide) |>.set_scratch _ _ (by decide),
      htm₂.of_mem_eq rfl (by wram_simp [htm₂.rLen]) (by wram_simp [htm₂.rPtr]),
      by wram_simp [hA₂], by wram_simp [hI₂, hI₁], by wram_simp [hLo₂]; rfl,
      by wram_simp [hLo₂]; rfl, by wram_simp [hb₂.rN]⟩
  obtain ⟨s₃, e3, hb₃, htm₃, hA₃, hI₃, hML₃, hLo₃, hHi₃⟩ := h3
  obtain ⟨s₄, e4, hb₄, htm₄, hA₄, hI₄, hML₄, hLo₄⟩ :=
    bisectKey_exec true hw hperm s₃ hb₃ htm₃ hA₃ hLo₃ hHi₃
  simp only [↓reduceIte] at e4
  have h5 : ∃ s₅, ExecWithin (B := .standard) w (ram[ regMatchHi ← regLo ]) s₄ s₅ 1 ∧
      BaseState I perm s₅ ∧ TraceMem I entries numNodes s₅ ∧ s₅.regs regA = a ∧
      s₅.regs regI = idx ∧ s₅.regs regMatchLo = mLo ∧
      s₅.regs regMatchHi = lowerBound (keyPred I.tgt perm a true) mLo I.tgt.length := by
    wram_exec * [hLo₄]
    exact ⟨hb₄.set_scratch regMatchHi _ (by decide),
      htm₄.of_mem_eq rfl (by wram_simp [htm₄.rLen]) (by wram_simp [htm₄.rPtr]),
      by wram_simp [hA₄], by wram_simp [hI₄, hI₃], by wram_simp [hML₄, hML₃], by wram_simp [hLo₄]⟩
  obtain ⟨s₅, e5, hb₅, htm₅, hA₅, hI₅, hML₅, hMH₅⟩ := h5
  exact ⟨s₅, (e1.seq (e2.seq (e3.seq (e4.seq e5)))).mono (by omega),
    hb₅, htm₅, hA₅, hI₅, hML₅, hMH₅⟩

private theorem rowInnerLoop_exec {I : WordSeqPair} {perm : List ℕ}
    {entries : List (ThreshEntry ℕ)} {numNodes w a idx mLo mHi : ℕ}
    (hw : huntSzymanskiFitsWidth I w) (hperm : perm.Perm (List.range I.tgt.length))
    (hnodes : numNodes + (matchList a I.tgt).length ≤ matchPairs I.src I.tgt)
    (hlo_le : mLo ≤ mHi) (hhi_le : mHi ≤ I.tgt.length)
    (hslice_rev : ((perm.drop mLo).take (mHi - mLo)).reverse = matchList a I.tgt)
    (hslice_len : mHi - mLo = (matchList a I.tgt).length)
    (s : Data 24) (hbase : BaseState I perm s) (htm : TraceMem I entries numNodes s)
    (hA : s.regs regA = a) (hI : s.regs regI = idx)
    (hML : s.regs regMatchLo = mLo) (hMH : s.regs regMatchHi = mHi) :
    ∃ s', ExecWithin w (.loop (.lt regMatchLo regMatchHi) matchStepBody) s s'
        ((matchList a I.tgt).length * (13 * (Nat.log 2 I.tgt.length + 1) + 26) + 2) ∧
      BaseState I perm s' ∧
      TraceMem I ((matchList a I.tgt).foldl (fun acc j => threshStepEntry acc a j) entries)
        (numNodes + (matchList a I.tgt).length) s' ∧
      s'.regs regI = idx := by
  have hplen : perm.length = I.tgt.length := by simpa using hperm.length_eq
  let LoopInv (rest : List ℕ) (q : Data 24) : Prop :=
    ∃ curE curN, numNodes ≤ curN ∧
      curN + rest.length = numNodes + (matchList a I.tgt).length ∧
      rest.foldl (fun acc j => threshStepEntry acc a j) curE =
        (matchList a I.tgt).foldl (fun acc j => threshStepEntry acc a j) entries ∧
      q.regs regMatchLo = mLo ∧ q.regs regMatchHi = mLo + rest.length ∧
      rest = ((perm.drop mLo).take rest.length).reverse ∧
      q.regs regA = a ∧ q.regs regI = idx ∧ BaseState I perm q ∧ TraceMem I curE curN q
  refine WP.exists_execWithin ?_
  wram_fold LoopInv over (matchList a I.tgt)
    cost (fun _ => 13 * (Nat.log 2 I.tgt.length + 1) + 24)
  case init =>
    exact ⟨entries, numNodes, le_rfl, rfl, rfl, hML, by omega, hslice_len ▸ hslice_rev.symm,
      hA, hI, hbase, htm⟩
  case exit =>
    rintro v m ⟨_, _, _, _, _, _, hmh, _, _, _, _, _⟩
    wram_simp [hML, List.length_nil] at hmh ⊢; omega
  case step =>
    rintro j rest v m ⟨curE, curN, hNle, hsumN, hfold, hml, hmh, hrest, hAq, hIq, hbq, htmq⟩
    have hcond : s.regs regMatchLo < v regMatchHi := by
      wram_simp [hML, List.length_cons] at hmh ⊢; omega
    generalize hq : Data.havoc matchStepBody s v m = q at *
    have hlen_gt : rest.length + 1 ≤ mHi - mLo := by
      simp only [List.length_cons] at hsumN; omega
    have htake_succ : (perm.drop mLo).take (rest.length + 1) =
        (perm.drop mLo).take rest.length ++ [perm[mLo + rest.length]'(by omega)] := by
      rw [List.take_succ_eq_append_getElem (by simp [hplen]; omega), List.getElem_drop]
    have hj_eq : perm[mLo + rest.length]'(by omega) = j ∧
        rest = ((perm.drop mLo).take rest.length).reverse := by
      simp only [List.length_cons, htake_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append] at hrest
      exact ⟨(List.cons.inj hrest).1.symm, (List.cons.inj hrest).2⟩
    refine ⟨by rw [hml, ← hML]; exact hcond, ?_⟩
    obtain ⟨q', eq', hbq', htmq', hAq', hml', hmh', hIq'⟩ :=
      matchStepBody_exec hw (by simp only [List.length_cons] at hsumN; omega) hperm (by omega)
        hj_eq.1 q hbq htmq hAq (by simp only [List.length_cons] at hmh; omega)
    exact WP.of_execWithin eq' ⟨le_rfl, threshStepEntry curE a j, curN + 1, by omega,
      by simp only [List.length_cons] at hsumN; omega,
      by simpa only [List.foldl_cons] using hfold,
      hml'.trans hml, hmh', hj_eq.2, hAq', hIq'.trans hIq, hbq', htmq'⟩
  case post =>
    rintro v m ⟨curE, curN, _, hsumN, hfold, _, _, _, _, hIq, hbq, htmq⟩
    simp only [List.foldl_nil] at hfold
    have hcost : ((matchList a I.tgt).map fun _ =>
          13 * (Nat.log 2 I.tgt.length + 1) + 24 + 2).sum + 2 =
        (matchList a I.tgt).length * (13 * (Nat.log 2 I.tgt.length + 1) + 26) + 2 := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul]
    exact ⟨by omega, hbq, hfold ▸ hsumN ▸ htmq, hIq⟩

private theorem rowBody_exec {I : WordSeqPair} {perm : List ℕ}
    {entries : List (ThreshEntry ℕ)} {numNodes w idx : ℕ}
    (hw : huntSzymanskiFitsWidth I w) (hperm : perm.Perm (List.range I.tgt.length))
    (hstable : perm.Pairwise (StableKeyOrder I.tgt)) (hidx : idx < I.src.length)
    (hnodes : numNodes + (matchList I.src[idx] I.tgt).length ≤ matchPairs I.src I.tgt)
    (s : Data 24) (hbase : BaseState I perm s) (htm : TraceMem I entries numNodes s)
    (hI : s.regs regI = idx) :
    ∃ s', ExecWithin w rowBody s s'
        (30 * (Nat.log 2 I.tgt.length + 1) +
          (matchList I.src[idx] I.tgt).length * (13 * (Nat.log 2 I.tgt.length + 1) + 26) + 14) ∧
      BaseState I perm s' ∧
      TraceMem I ((matchList I.src[idx] I.tgt).foldl (fun acc j => threshStepEntry acc I.src[idx] j)
        entries) (numNodes + (matchList I.src[idx] I.tgt).length) s' ∧
      s'.regs regI = idx + 1 := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  obtain ⟨hlo_le, hhi_le, hslice_rev, hslice_len⟩ :=
    perm_slice_eq_matchList I.tgt perm I.src[idx] hperm hstable
  obtain ⟨s₁, e1, hb₁, htm₁, hA₁, hI₁, hML₁, hMH₁⟩ :=
    findMatchRange_exec hw hperm hidx s hbase htm hI
  obtain ⟨s₂, e2, hb₂, htm₂, hI₂⟩ :=
    rowInnerLoop_exec hw hperm hnodes hlo_le hhi_le hslice_rev hslice_len
      s₁ hb₁ htm₁ hA₁ hI₁ hML₁ hMH₁
  have h3 : ∃ s₃, ExecWithin w (ram[ regI ← regI + regOne ]) s₂ s₃ 1 ∧ BaseState I perm s₃ ∧
      TraceMem I ((matchList I.src[idx] I.tgt).foldl (fun acc j => threshStepEntry acc I.src[idx] j)
        entries) (numNodes + (matchList I.src[idx] I.tgt).length) s₃ ∧ s₃.regs regI = idx + 1 := by
    wram_exec * [hI₂, hb₂.rOne]
    exact ⟨hb₂.set_scratch regI _ (by decide),
      htm₂.of_mem_eq rfl (by wram_simp [htm₂.rLen]) (by wram_simp [htm₂.rPtr]),
      by wram_simp [hI₂, hb₂.rOne]⟩
  obtain ⟨s₃, e3, hb₃, htm₃, hI₃⟩ := h3
  exact ⟨s₃, (e1.seq (e2.seq e3)).mono (by omega), hb₃, htm₃, hI₃⟩

private theorem tracebackLoop_exec {w poolBase outAddr : ℕ} {wLast : List ℕ}
    (hfit : Fits w (outAddr + wLast.length + 1))
    (s : Data 24) (hout : s.regs out = outAddr) (htl : s.regs threshLen = wLast.length)
    (h0 : s.regs regZero = 0) (h1 : s.regs regOne = 1) (hmid : s.regs regMid = wLast.length)
    (hhdr : s.mem outAddr = wLast.length)
    (hch : ChainHolds poolBase outAddr s.mem (s.regs regT1) wLast) :
    ∃ s', ExecWithin w (.loop (.lt regZero regMid) tracebackStep) s s' (9 * wLast.length + 2) ∧
      s'.regs out = outAddr ∧ s'.regs threshLen = wLast.length ∧
      s'.mem outAddr = wLast.length ∧ Block.HoldsList (outAddr + 1) wLast s'.mem := by
  let TBInv (rest : List ℕ) (q : Data 24) : Prop :=
    rest.length ≤ wLast.length ∧ wLast.take rest.length = rest.reverse ∧
    q.regs out = outAddr ∧ q.regs threshLen = wLast.length ∧
    q.regs regZero = 0 ∧ q.regs regOne = 1 ∧ q.regs regMid = rest.length ∧
    q.mem outAddr = wLast.length ∧
    ChainHolds poolBase outAddr q.mem (q.regs regT1) (wLast.take rest.length) ∧
    Block.HoldsList (outAddr + 1 + rest.length) (wLast.drop rest.length) q.mem
  refine WP.exists_execWithin ?_
  wram_fold TBInv over wLast.reverse cost (fun _ => 7)
  case init =>
    refine ⟨by simp, by simp, hout, htl, h0, h1, by simp [hmid], hhdr, ?_, ?_⟩
    · simpa only [List.length_reverse, List.take_of_length_le le_rfl] using hch
    · simp only [List.length_reverse, List.drop_of_length_le le_rfl]; exact Block.holdsList_nil _ _
  case exit =>
    rintro v m ⟨_, _, _, _, _, _, hmidq, _, _, _⟩
    wram_simp [h0, List.length_nil] at hmidq ⊢; omega
  case step =>
    rintro c rest v m ⟨hlen_le, hrev, houtq, htlq, h0q, h1q, hmidq, hhdrq, hchq, hholdq⟩
    have hcond : s.regs regZero < v regMid := by
      wram_simp [h0, List.length_cons] at hmidq ⊢; omega
    generalize hq : Data.havoc tracebackStep s v m = q at *
    have hlt_w : rest.length < wLast.length := by simp only [List.length_cons] at hlen_le; omega
    have htake_eq := List.take_succ_eq_append_getElem hlt_w
    have htake_rev : wLast.take (rest.length + 1) = rest.reverse ++ [c] := by
      simpa only [List.length_cons, List.reverse_cons] using hrev
    have hsplit := List.append_inj (htake_eq.symm.trans htake_rev)
      (by simp [List.length_take]; omega)
    have hch_snoc :
        ChainHolds poolBase outAddr q.mem (q.regs regT1) (wLast.take rest.length ++ [c]) := by
      rw [hsplit.1, ← htake_rev]; exact hchq
    obtain ⟨hp1, hp2, hm_ch, hch_prev⟩ := hch_snoc.snoc_inv
    refine ⟨hcond, ?_⟩
    wram_exec * [tracebackStep, hmidq, h1q, houtq, hm_ch]
    have haddr_ne : outAddr + 1 + rest.length ≠ outAddr := by omega
    have hpool_upd : ∀ a, poolBase ≤ a → a < outAddr →
        Function.update q.mem (outAddr + 1 + rest.length) c a = q.mem a := fun a _ ha =>
      Function.update_of_ne (by omega) _ _
    refine ⟨by omega, hsplit.1, by wram_simp [houtq], by wram_simp [htlq], by wram_simp [h0q],
      by wram_simp [h1q], by wram_simp [hmidq, h1q, List.length_cons],
      by wram_simp [houtq, hmidq, h1q, hhdrq, haddr_ne, List.length_cons], ?_, ?_⟩
    · wram_simp [houtq, hmidq, h1q, List.length_cons]; exact hch_prev.mono le_rfl hpool_upd
    · wram_simp [houtq, hmidq, h1q, List.length_cons]
      rw [List.drop_eq_getElem_cons hlt_w, show wLast[rest.length] = c by simpa using hsplit.2,
        Block.holdsList_cons_iff]
      refine ⟨Function.update_self _ _ _, ?_⟩
      rw [show outAddr + 1 + rest.length + 1 = outAddr + 1 + (c :: rest).length by
        simp only [List.length_cons]; omega]
      exact hholdq.frame fun a ha1 _ =>
        Function.update_of_ne (by simp only [List.length_cons] at ha1; omega) _ _
  case post =>
    rintro v m ⟨_, _, houtq, htlq, _, _, _, hhdrq, _, hholdq⟩
    wram_simp at houtq htlq hhdrq hholdq
    simp only [List.length_nil, Nat.add_zero, List.drop_zero] at hholdq
    have hcost : (wLast.reverse.map fun _ => 9).sum + 2 = 9 * wLast.length + 2 := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_reverse]; omega
    exact ⟨by omega, houtq, htlq, hhdrq, hholdq⟩

private theorem tracebackCode_exec {I : WordSeqPair} {perm : List ℕ}
    {entries : List (ThreshEntry ℕ)} {numNodes w : ℕ}
    (hw : huntSzymanskiFitsWidth I w) (hnodes : numNodes ≤ matchPairs I.src I.tgt)
    (hwords : ∀ k (hk : k < entries.length), entries[k].word.length = k + 1)
    (s : Data 24) (hbase : BaseState I perm s) (htm : TraceMem I entries numNodes s) :
    ∃ s', ExecWithin w tracebackCode s s' (9 * I.tgt.length + 10) ∧
      outputList s'.mem (s'.regs out) = ((entries.getLast?.map ThreshEntry.word).getD []) ∧
      s'.regs threshLen = entries.length ∧
      Fits w (s'.regs out + ((entries.getLast?.map ThreshEntry.word).getD []).length) := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  let poolBase := 3 + I.src.length + 4 * I.tgt.length
  let outAddr := poolBase + 2 * numNodes
  have hlen_le := htm.len_le
  have hhdr : ∃ s₁, ExecWithin w tracebackHeader s s₁ 2 ∧
      s₁.mem = Function.update s.mem outAddr entries.length ∧ s₁.regs out = outAddr ∧
      s₁.regs threshLen = entries.length ∧ s₁.regs regZero = 0 ∧ s₁.regs regOne = 1 ∧
      s₁.regs regLinkBase = 3 + I.src.length + 3 * I.tgt.length := by
    wram_exec * [tracebackHeader, htm.rPtr, htm.rLen]
    refine ⟨?_, ?_, by wram_simp [htm.rLen], by wram_simp [hbase.rZero],
      by wram_simp [hbase.rOne], by wram_simp [hbase.rLinkBase]⟩
    · wram_simp [htm.rPtr, htm.rLen]
      rfl
    · wram_simp [htm.rPtr]
      rfl
  obtain ⟨s₁, ehdr, hm₁, hout₁, htl₁, h0₁, h1₁, hlb₁⟩ := hhdr
  cases hent : entries with
  | nil =>
    have ebr : ExecWithin (B := .standard) w
        (.branch (.lt regZero threshLen)
          (.seq tracebackPrep (.loop (.lt regZero regMid) tracebackStep)) .skip) s₁ s₁ 2 :=
      ExecWithin.branch_neg (B := .standard) (by simp [Cond.holds_lt, h0₁, htl₁, hent])
        ⟨0, le_rfl, .skip⟩
    refine ⟨s₁, (ehdr.seq ebr).mono (by omega), ?_, by simpa [hent] using htl₁, ?_⟩
    · rw [outputList_eq_iff, hout₁, hm₁, Function.update_self]
      exact ⟨by simp [hent], Block.holdsList_nil _ _⟩
    · simp only [List.getLast?_nil, Option.map_none, Option.getD_none, List.length_nil,
        Nat.add_zero, hout₁]
      dsimp only [outAddr, poolBase]
      fits
  | cons e es =>
    rw [← hent]
    have hpos : 0 < entries.length := by simp [hent]
    let wLast := entries[entries.length - 1].word
    have hwLast_len : wLast.length = entries.length := by
      dsimp only [wLast]
      have := hwords (entries.length - 1) (by omega)
      omega
    have hgetLast : ((entries.getLast?.map ThreshEntry.word).getD []) = wLast := by
      rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : entries.length - 1 < entries.length)]
      rfl
    obtain ⟨linkList, hll_len, hll_holds, hll_chains⟩ := htm.links
    have hptr0 : s₁.mem (3 + I.src.length + 3 * I.tgt.length + (entries.length - 1)) =
        linkList[entries.length - 1]'(by omega) := by
      have hne : 3 + I.src.length + 3 * I.tgt.length + (entries.length - 1) ≠ outAddr := by
        dsimp only [outAddr, poolBase]
        omega
      rw [hm₁, Function.update_of_ne hne]
      exact hll_holds.get (entries.length - 1) (by omega)
    have hch0 :
        ChainHolds poolBase outAddr s₁.mem (linkList[entries.length - 1]'(by omega)) wLast :=
      (hll_chains (entries.length - 1) (by omega)).mono le_rfl fun a _ ha => by
        rw [hm₁, Function.update_of_ne (by omega)]
    have hprep : ∃ s₂, ExecWithin w tracebackPrep s₁ s₂ 4 ∧ s₂.mem = s₁.mem ∧
        s₂.regs out = outAddr ∧ s₂.regs threshLen = entries.length ∧ s₂.regs regZero = 0 ∧
        s₂.regs regOne = 1 ∧ s₂.regs regT1 = linkList[entries.length - 1]'(by omega) ∧
        s₂.regs regMid = entries.length := by
      wram_exec * [tracebackPrep, htl₁, h1₁, hlb₁, hptr0]
      exact ⟨rfl, by wram_simp [hout₁], by wram_simp [htl₁], by wram_simp [h0₁],
        by wram_simp [h1₁], by wram_simp [hptr0], by wram_simp [htl₁]⟩
    obtain ⟨s₂, eprep, hm₂, hout₂, htl₂, h0₂, h1₂, ht1₂, hmid₂⟩ := hprep
    have hfit_loop : Fits w (outAddr + wLast.length + 1) := by
      dsimp only [outAddr, poolBase]
      rw [hwLast_len]
      fits
    obtain ⟨s₃, eloop, hout₃, htl₃, hhdr₃, hhold₃⟩ :=
      tracebackLoop_exec (w := w) (poolBase := poolBase) (outAddr := outAddr) (wLast := wLast)
        hfit_loop s₂ hout₂ (htl₂.trans hwLast_len.symm) h0₂ h1₂ (hmid₂.trans hwLast_len.symm)
        (by rw [hm₂, hm₁, Function.update_self, hwLast_len]) (hm₂ ▸ ht1₂ ▸ hch0)
    have hcond_tb : (Cond.lt regZero threshLen).Holds s₁ := by
      rw [Cond.holds_lt, h0₁, htl₁]
      exact hpos
    have hbr := ExecWithin.branch_pos (B := .standard) (neg := .skip) hcond_tb (eprep.seq eloop)
    refine ⟨s₃, (ehdr.seq hbr).mono (by omega), ?_, htl₃.trans hwLast_len, ?_⟩
    · rw [hgetLast, outputList_eq_iff, hout₃]
      exact ⟨hhdr₃, hhold₃⟩
    · rw [hgetLast, hout₃, hwLast_len]
      dsimp only [outAddr, poolBase]
      fits

/-! ## Section 4: End-to-end execution certificate and uniform time bounds -/

private theorem huntSetup_exec {w : ℕ} (I : WordSeqPair) (hw : huntSzymanskiFitsWidth I w) :
    ∃ s₀, ExecWithin w huntSetup (.init I.encode) s₀ 11 ∧
      s₀.mem = (Data.init I.encode : Data 24).mem ∧
      s₀.regs regZero = 0 ∧ s₀.regs regOne = 1 ∧
      s₀.regs regM = I.src.length ∧ s₀.regs regN = I.tgt.length ∧
      s₀.regs regXBase = 3 ∧ s₀.regs regYBase = 3 + I.src.length ∧
      s₀.regs regPermBase = 3 + I.src.length + I.tgt.length ∧
      s₀.regs regThreshBase = 3 + I.src.length + 2 * I.tgt.length ∧
      s₀.regs regLinkBase = 3 + I.src.length + 3 * I.tgt.length ∧
      s₀.regs regPoolBase = 3 + I.src.length + 4 * I.tgt.length := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  have hm1 : (Data.init I.encode : Data 24).mem 1 = I.src.length := by simp [WordSeqPair.encode]
  have hm2 : (Data.init I.encode : Data 24).mem 2 = I.tgt.length := by simp [WordSeqPair.encode]
  wram_exec * [huntSetup]
  refine ⟨rfl, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *,
    by wram_simp *, by wram_simp *, ?_, ?_, ?_⟩ <;> (wram_simp *; omega)

private theorem init_holds_src_tgt (I : WordSeqPair) :
    Block.HoldsList 3 I.src (Data.init I.encode : Data 24).mem ∧
    Block.HoldsList (3 + I.src.length) I.tgt (Data.init I.encode : Data 24).mem := by
  have hall : Block.HoldsList 1 ([I.src.length, I.tgt.length] ++ (I.src ++ I.tgt))
      (Data.init I.encode : Data 24).mem := by
    simpa only [WordSeqPair.encode, List.append_assoc] using Block.holdsList_init (r := 24) I.encode
  have h2 : Block.HoldsList 3 (I.src ++ I.tgt) (Data.init I.encode : Data 24).mem := by
    simpa [List.length_cons, List.length_nil] using (Block.holdsList_append_iff.mp hall).2
  exact Block.holdsList_append_iff.mp h2

private theorem huntSort_exec {w : ℕ} (I : WordSeqPair) (hw : huntSzymanskiFitsWidth I w)
    (s₀ : Data 24) (hmem0 : s₀.mem = (Data.init I.encode : Data 24).mem)
    (h0 : s₀.regs regZero = 0) (h1 : s₀.regs regOne = 1) (hm : s₀.regs regM = I.src.length)
    (hn : s₀.regs regN = I.tgt.length) (hxb : s₀.regs regXBase = 3)
    (hyb : s₀.regs regYBase = 3 + I.src.length)
    (hpb : s₀.regs regPermBase = 3 + I.src.length + I.tgt.length)
    (htb : s₀.regs regThreshBase = 3 + I.src.length + 2 * I.tgt.length)
    (hlb : s₀.regs regLinkBase = 3 + I.src.length + 3 * I.tgt.length)
    (hpoolb : s₀.regs regPoolBase = 3 + I.src.length + 4 * I.tgt.length) :
    ∃ s₁, ExecWithin w (MergeSort.mergeSortPerm.rename sortMap) s₀ s₁
        (52 * I.tgt.length * Nat.clog 2 I.tgt.length + 5 * I.tgt.length + 7) ∧
      ∃ perm : List ℕ, perm.Perm (List.range I.tgt.length) ∧
        perm.Pairwise (StableKeyOrder I.tgt) ∧ BaseState I perm s₁ := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  obtain ⟨hx0, hy0⟩ := init_holds_src_tgt I
  obtain ⟨yM, eyM, perm, hmod, hph, hperm, hst, _, hn', hyb', hpb', htb'⟩ :=
    MergeSort.mergeSortPerm_exec (w := w) (kb := 3 + I.src.length)
      (pb := 3 + I.src.length + I.tgt.length) (bb := 3 + I.src.length + 2 * I.tgt.length)
      I.tgt (s₀.comap sortMap) (by simp [sortMap, hn]) (by simp [sortMap, hyb])
      (by simp [sortMap, hpb]) (by simp [sortMap, htb]) (by simpa [hmem0] using hy0)
      (by omega) (by omega) (by fits)
  refine ⟨yM.extend sortMap s₀, eyM.rename sortMap_injective, perm, hperm, hst, ?_⟩
  have hout (r : Fin 24) (hr : ¬∃ j : Fin 18, sortMap j = r) :
      (yM.extend sortMap s₀).regs r = s₀.regs r := Function.extend_apply' _ _ _ hr
  have hin (j : Fin 18) : (yM.extend sortMap s₀).regs (sortMap j) = yM.regs j :=
    sortMap_injective.extend_apply _ _ j
  exact
    { rZero := (hout regZero (by decide)).trans h0
      rOne := (hout regOne (by decide)).trans h1
      rM := (hout regM (by decide)).trans hm
      rN := (hin 0).trans hn'
      rXBase := (hout regXBase (by decide)).trans hxb
      rYBase := (hin 1).trans hyb'
      rPermBase := (hin 2).trans hpb'
      rThreshBase := (hin 3).trans htb'
      rLinkBase := (hout regLinkBase (by decide)).trans hlb
      rPoolBase := (hout regPoolBase (by decide)).trans hpoolb
      xHolds := hx0.frame fun a ha1 ha2 =>
        (hmod a (by
          simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, not_or]; omega)).trans
          (congrFun hmem0 a)
      yHolds := hy0.frame fun a ha1 ha2 =>
        (hmod a (by
          simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, not_or]; omega)).trans
          (congrFun hmem0 a)
      permHolds := hph }

private theorem huntOuterLoop_exec {I : WordSeqPair} {perm : List ℕ} {w : ℕ}
    (hw : huntSzymanskiFitsWidth I w) (hperm : perm.Perm (List.range I.tgt.length))
    (hstable : perm.Pairwise (StableKeyOrder I.tgt))
    (s₂ : Data 24) (hb₂ : BaseState I perm s₂) (htm₂ : TraceMem I [] 0 s₂)
    (hI₂ : s₂.regs regI = 0) :
    ∃ s₃, ExecWithin w (.loop (.lt regI regM) rowBody) s₂ s₃
        (I.src.length * (30 * (Nat.log 2 I.tgt.length + 1) + 16) +
          matchPairs I.src I.tgt * (13 * (Nat.log 2 I.tgt.length + 1) + 26) + 2) ∧
      BaseState I perm s₃ ∧
      TraceMem I (huntSzymanskiTrace I.src I.tgt) (matchPairs I.src I.tgt) s₃ := by
  let OutInv (rest : List ℕ) (q : Data 24) : Prop :=
    let done := I.src.take (I.src.length - rest.length)
    rest = I.src.drop (I.src.length - rest.length) ∧
    q.regs regI = I.src.length - rest.length ∧ BaseState I perm q ∧
    TraceMem I (huntSzymanskiTrace done I.tgt) (matchPairs done I.tgt) q
  refine WP.exists_execWithin ?_
  wram_fold OutInv over I.src
    cost (fun a => 30 * (Nat.log 2 I.tgt.length + 1) +
      (matchList a I.tgt).length * (13 * (Nat.log 2 I.tgt.length + 1) + 26) + 14)
  case init =>
    exact ⟨by simp, by simpa using hI₂, hb₂, by simpa [huntSzymanskiTrace, matchPairs] using htm₂⟩
  case exit =>
    rintro v m ⟨_, hIq, hbq, _⟩
    simp only [List.length_nil, Nat.sub_zero] at hIq
    have := hbq.rM
    omega
  case step =>
    rintro a rest v m ⟨hrest, hIq, hbq, htmq⟩
    generalize hq : Data.havoc rowBody s₂ v m = q at *
    have hlen_le : rest.length + 1 ≤ I.src.length := by
      have := congrArg List.length hrest
      simp only [List.length_cons, List.length_drop] at this
      omega
    let idx := I.src.length - (rest.length + 1)
    have hidx_lt : idx < I.src.length := by
      dsimp only [idx]
      omega
    have hdrop_cons : a :: rest = I.src[idx] :: I.src.drop (idx + 1) := by
      simpa only [List.length_cons, ← List.drop_eq_getElem_cons hidx_lt] using hrest
    obtain ⟨ha_eq, hdrop_next⟩ := List.cons.inj hdrop_cons
    have htake_succ : I.src.take (idx + 1) = I.src.take idx ++ [a] := by
      rw [List.take_succ_eq_append_getElem hidx_lt, ← ha_eq]
    have hnodes_le : matchPairs (I.src.take idx) I.tgt + (matchList I.src[idx] I.tgt).length ≤
        matchPairs I.src I.tgt := by
      conv_rhs => rw [← List.take_append_drop (idx + 1) I.src, matchPairs_append_left,
        htake_succ, matchPairs_append_left]
      simp only [matchPairs, List.map_singleton, List.sum_singleton, ha_eq]
      omega
    have hcond_out : q.regs regI < q.regs regM := by
      have := hbq.rM
      simp only [List.length_cons] at hIq
      omega
    refine ⟨hcond_out, ?_⟩
    obtain ⟨q', eq', hbq', htmq', hIq'⟩ := rowBody_exec hw hperm hstable hidx_lt hnodes_le q hbq
      (by simpa [List.length_cons, idx] using htmq) (by simpa [List.length_cons, idx] using hIq)
    have htr_succ : huntSzymanskiTrace (I.src.take (idx + 1)) I.tgt =
        (matchList I.src[idx] I.tgt).foldl (fun acc j => threshStepEntry acc I.src[idx] j)
          (huntSzymanskiTrace (I.src.take idx) I.tgt) := by
      rw [htake_succ, ha_eq, huntSzymanskiTrace, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    have hmp_succ : matchPairs (I.src.take (idx + 1)) I.tgt =
        matchPairs (I.src.take idx) I.tgt + (matchList I.src[idx] I.tgt).length := by
      rw [htake_succ, ha_eq, matchPairs_append_left]
      simp [matchPairs]
    have hidx_eq : I.src.length - rest.length = idx + 1 := by
      dsimp only [idx]
      omega
    refine WP.of_execWithin eq' ⟨by rw [ha_eq], hidx_eq ▸ hdrop_next, hidx_eq ▸ hIq', hbq', ?_⟩
    rw [hidx_eq, htr_succ, hmp_succ]
    exact htmq'
  case post =>
    rintro v m ⟨_, _, hbq, htmq⟩
    simp only [List.length_nil, Nat.sub_zero, List.take_length] at htmq
    have hsum : (I.src.map fun a =>
          30 * (Nat.log 2 I.tgt.length + 1) +
            (matchList a I.tgt).length * (13 * (Nat.log 2 I.tgt.length + 1) + 26) + 14 + 2).sum =
        I.src.length * (30 * (Nat.log 2 I.tgt.length + 1) + 16) +
          matchPairs I.src I.tgt * (13 * (Nat.log 2 I.tgt.length + 1) + 26) := by
      clear hbq htmq
      induction I.src with
      | nil => simp [matchPairs]
      | cons a xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, matchPairs] at ih ⊢
        nlinarith
    exact ⟨by omega, hbq, htmq⟩

/-- **End-to-end Word-RAM execution of Hunt–Szymanski LCS.** At any fitting word width `w`,
`huntSzymanskiCode` halts within `huntSzymanskiTime I - 1` instructions (so adding `halt` stays
within `huntSzymanskiTime I`), placing `huntSzymanskiLCS I.src I.tgt` as a length-prefixed array
at `HuntSzymanskiReg.out` and `lcsLength I.src I.tgt` in `HuntSzymanskiReg.threshLen`. -/
theorem huntSzymanskiCode_exec {w : ℕ} (I : WordSeqPair) (hw : huntSzymanskiFitsWidth I w) :
    ∃ y, ExecWithin w huntSzymanskiCode (.init I.encode) y (huntSzymanskiTime I - 1) ∧
      outputList y.mem (y.regs out) = huntSzymanskiLCS I.src I.tgt ∧
      y.regs threshLen = lcsLength I.src I.tgt ∧
      Fits w (y.regs out + (huntSzymanskiLCS I.src I.tgt).length) := by
  obtain ⟨s₀, esetup, hmem0, h0, h1, hm, hn, hxb, hyb, hpb, htb, hlb, hpoolb⟩ :=
    huntSetup_exec I hw
  obtain ⟨s₁, esort, perm, hperm, hstable, hb₁⟩ :=
    huntSort_exec I hw s₀ hmem0 h0 h1 hm hn hxb hyb hpb htb hlb hpoolb
  have hinit : ∃ s₂, ExecWithin w huntLoopInit s₁ s₂ 3 ∧
      BaseState I perm s₂ ∧ TraceMem I [] 0 s₂ ∧ s₂.regs regI = 0 := by
    dsimp only [huntSzymanskiFitsWidth] at hw
    wram_exec * [huntLoopInit, hb₁.rPoolBase]
    exact ⟨hb₁.set_scratch _ _ (by decide) |>.set_scratch _ _ (by decide)
        |>.set_scratch _ _ (by decide),
      { sorted := List.Pairwise.nil, lt_n := (fun _ h => nomatch h), len_le := Nat.zero_le _,
        rLen := by wram_simp; rfl, rPtr := by wram_simp [hb₁.rPoolBase],
        threshHolds := Block.holdsList_nil _ _,
        links := ⟨[], rfl, Block.holdsList_nil _ _, fun _ hk => nomatch hk⟩ }, by wram_simp⟩
  obtain ⟨s₂, einit, hb₂, htm₂, hI₂⟩ := hinit
  obtain ⟨s₃, eouter, hb₃, htm₃⟩ := huntOuterLoop_exec hw hperm hstable s₂ hb₂ htm₂ hI₂
  obtain ⟨s₄, etb, hout₄, htl₄, hfit₄⟩ :=
    tracebackCode_exec hw le_rfl (length_word_huntSzymanskiTrace I.src I.tgt) s₃ hb₃ htm₃
  have htr_len : (huntSzymanskiTrace I.src I.tgt).length = lcsLength I.src I.tgt := by
    have h1 := congrArg List.length (map_pos_huntSzymanskiTrace I.src I.tgt)
    rw [List.length_map, (huntSzymanskiThresh_spec I.src I.tgt).2.2.1] at h1
    exact h1
  have hclog : Nat.clog 2 I.tgt.length ≤ Nat.log 2 I.tgt.length + 1 := by
    rcases Nat.eq_zero_or_pos I.tgt.length with h0 | hpos
    · simp [h0]
    · exact (Nat.clog_le_iff_le_pow (by decide)).mpr
        (Nat.lt_pow_succ_log_self (by decide) I.tgt.length).le
  refine ⟨s₄, (esetup.seq (esort.seq (einit.seq (eouter.seq etb)))).mono ?_, hout₄,
    htl₄.trans htr_len, hfit₄⟩
  have hclog_mul := Nat.mul_le_mul_left (52 * I.tgt.length) hclog
  have hlog1 : 1 ≤ Nat.log 2 I.tgt.length + 1 := Nat.succ_pos _
  have htotal : 11 + (52 * I.tgt.length * Nat.clog 2 I.tgt.length + 5 * I.tgt.length + 7 +
      (3 + (I.src.length * (30 * (Nat.log 2 I.tgt.length + 1) + 16) +
        matchPairs I.src I.tgt * (13 * (Nat.log 2 I.tgt.length + 1) + 26) + 2 +
        (9 * I.tgt.length + 10)))) + 1 ≤ huntSzymanskiTime I := by
    unfold huntSzymanskiTime; nlinarith
  omega

private theorem huntSzymanskiTime_pos (I : WordSeqPair) : 1 ≤ huntSzymanskiTime I := by
  unfold huntSzymanskiTime
  have h1 : 1 ≤ matchPairs I.src I.tgt + I.src.length + I.tgt.length + 1 := Nat.succ_pos _
  have h2 : 1 ≤ Nat.log 2 I.tgt.length + 1 := Nat.succ_pos _
  nlinarith

/-- **Word-RAM running time of Hunt–Szymanski LCS reconstruction.** The fixed deterministic,
width-blind program `huntSzymanskiProgram` computes the verified longest common subsequence
`huntSzymanskiLCS I.src I.tgt` (satisfying `huntSzymanskiLCS_spec`) in at most
`66 * (matchPairs I.src I.tgt + |I.src| + |I.tgt| + 1) * (⌊log₂ |I.tgt|⌋ + 1)` instructions at
every fitting word width `w`. -/
theorem computesListInTime_huntSzymanskiLCS :
    huntSzymanskiProgram.ComputesListInTime (fun _ => WordSeqPair.encode)
      (fun I _ => huntSzymanskiTime I) huntSzymanskiFitsWidth
      (fun I => huntSzymanskiLCS I.src I.tgt) := by
  refine (huntSzymanskiCode.computesListInTime_program out
    (time := fun I _ => huntSzymanskiTime I - 1) ?_).mono ?_ (fun _ _ h => h)
  · intro I w hw _
    obtain ⟨y, he, hout, _, hfit⟩ := huntSzymanskiCode_exec I hw
    exact ⟨y, he, hout, hfit⟩
  · intro I _
    have := huntSzymanskiTime_pos I
    omega

/-- **Word-RAM running time of Hunt–Szymanski LCS length.** The fixed deterministic, width-blind
program `huntSzymanskiLengthProgram` computes `lcsLength I.src I.tgt` in at most
`66 * (matchPairs I.src I.tgt + |I.src| + |I.tgt| + 1) * (⌊log₂ |I.tgt|⌋ + 1)` instructions at
every fitting word width `w`. -/
theorem computesInTime_huntSzymanskiLength :
    huntSzymanskiLengthProgram.ComputesInTime (fun _ => WordSeqPair.encode)
      (fun I _ => huntSzymanskiTime I) huntSzymanskiFitsWidth
      (fun I => lcsLength I.src I.tgt) := by
  refine (huntSzymanskiCode.computesInTime_program threshLen
    (time := fun I _ => huntSzymanskiTime I - 1) ?_).mono ?_ (fun _ _ h => h)
  · intro I w hw _
    obtain ⟨y, he, _, hlen, _⟩ := huntSzymanskiCode_exec I hw
    exact ⟨y, he, hlen⟩
  · intro I _
    have := huntSzymanskiTime_pos I
    omega

/-- Uniform Word-RAM computability of `lcsLength I.src I.tgt` in sparse Hunt–Szymanski time
`66 * (matchPairs I.src I.tgt + |I.src| + |I.tgt| + 1) * (⌊log₂ |I.tgt|⌋ + 1)`, bundling width
admissibility (`huntSzymanskiInputAdmissible`). -/
theorem uniformComputableInTime_huntSzymanskiLength :
    UniformComputableInTime .standard (fun I : WordSeqPair => lcsLength I.src I.tgt)
      (fun _ => WordSeqPair.encode)
      (fun I _ => huntSzymanskiTime I)
      huntSzymanskiFitsWidth :=
  ⟨24, huntSzymanskiLengthProgram, computesInTime_huntSzymanskiLength,
    huntSzymanskiInputAdmissible⟩

end Cslib.Algorithms.WordRAM.EditDistance
