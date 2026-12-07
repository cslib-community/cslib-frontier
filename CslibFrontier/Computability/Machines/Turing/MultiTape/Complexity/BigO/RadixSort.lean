/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
public import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Subtraction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Tactic.EncLen

/-!
# Shared Streaming List Passes, LSB Radix Sort, Mask Enumeration, and Even/Odd Deinterleaving

This module packages reusable native `MultiTapeTM` (`ComputableInO`) list-processing primitives
shared by exponential-savings circuit evaluation and counting algorithms (including
`SymAnd.Evaluate` and `RealSpan.AndThrSharpSAT`):

* **Bit-vector keys & stable LSB radix sort** (`evalBits`, `radixPass`, `radixStep`,
  `radixSortLSB`, `radixSortLSB_eq`, `perm_radixSortLSB`, `computableInO_radixPass`,
  `computableInO_radixSortLSB`): stable least-significant-bit-first radix sort on `(List Bool × α)`
  over `b` bit positions in `O(b · N · poly(M))` time and `O(N · M + poly(M))` space.
* **Streaming fold / flatMap / map combinators** (`computableInO_streamFold`,
  `computableInO_streamFlatMapWith`, `computableInO_streamMap`, `computableInO_pair_const_id`):
  clean `ComputableInO` wrappers over `ComputableInTimeAndSpace.streamFold_pair_list`.
* **Mask enumeration** (`maskStep`, `allMasks`, `allMasks_eq`, `computableInO_allMasks`):
  enumerates all `2 ^ n` bit-vectors of length `n` (`Cslib.BitString.lowBits n k`) in
  `O(2 ^ n · poly(n))` time and space.
* **Tagged histogram counting & even/odd deinterleaving** (`countEmitted`, `evens`, `odds`,
  `list_two_step_ind`, `evens_streamEmit`): streaming multiplicity counting on sorted tagged keys
  and even/odd stride-2 splitting for Yates / cyclic-rotation butterflies.
* **Batched index/key gather** (`gatherByKey`, `gatherByKey_eq`, `computableInO_gatherByKey`,
  `gatherByIndex`, `gatherByIndex_eq`, `computableInO_gatherByIndex`): quasi-linear batched lookup
  via tag-sorted `radixSortLSB` (`2 * idx` for data, `2 * idx + 1` for queries) and streaming scan.

## Main definitions

* `Turing.MultiTapeTM.evalBits`: little-endian `b`-bit integer value of a `List Bool`.
* `Turing.MultiTapeTM.radixPass`, `.radixStep`, `.radixSortLSB`: stable LSB radix sort.
* `Turing.MultiTapeTM.maskStep`, `.allMasks`: doubling enumeration of `{0, 1} ^ n`.
* `Turing.MultiTapeTM.countEmitted`: streaming count emission on sorted `(key, sentinel)` streams.
* `Turing.MultiTapeTM.evens`, `.odds`: even- and odd-indexed subsequences of `List ℕ`.
* `Turing.MultiTapeTM.gatherByKey`, `.gatherByIndex`: batched lookup via tagged LSB radix sort.

## Main results

* `Turing.MultiTapeTM.radixSortLSB_eq`, `.perm_radixSortLSB`: bucket-order specification and
  permutation invariance of `radixSortLSB`.
* `Turing.MultiTapeTM.computableInO_streamFold`, `.computableInO_streamFlatMapWith`,
  `.computableInO_streamMap`: streaming list combinator certificates.
* `Turing.MultiTapeTM.computableInO_radixPass`, `.computableInO_radixSortLSB`: native
  `MultiTapeTM` LSB radix-sort complexity bounds.
* `Turing.MultiTapeTM.allMasks_eq`, `.computableInO_allMasks`: correctness and `O(2 ^ n · poly(n))`
  enumeration of all `n`-bit masks.
* `Turing.MultiTapeTM.gatherByKey_eq`, `.gatherByIndex_eq`, `.computableInO_gatherByKey`,
  `.computableInO_gatherByIndex`: correctness and quasi-linear native `MultiTapeTM` complexity of
  batched gather.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.BitString Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Small arithmetic and encoding helpers -/

/-- Filtering `List.range N` by a predicate true only at `k < N` returns `[k]`. -/
theorem list_range_filter_unique {N k : ℕ} (hk : k < N) (p : ℕ → Bool)
    (ht : p k = true) (hf : ∀ j < N, j ≠ k → p j = false) :
    (List.range N).filter p = [k] := by
  have hsplit : List.range N =
      List.range k ++ ([k] ++ (List.range (N - k - 1)).map (· + (k + 1))) := by
    conv_lhs => rw [show N = k + (1 + (N - k - 1)) by omega, List.range_add]
    congr 1
    rw [List.range_add, List.map_append, List.range_one, List.map_singleton, Nat.add_zero,
      List.singleton_append, List.map_map]
    congr 2
    funext a
    dsimp only [Function.comp_apply]
    omega
  have h1 : (List.range k).filter p = [] :=
    List.filter_eq_nil_iff.2 fun j hj => by
      have hj_lt := List.mem_range.1 hj
      simp [hf j (hj_lt.trans hk) (by omega)]
  have h2 : ((List.range (N - k - 1)).map (· + (k + 1))).filter p = [] :=
    List.filter_eq_nil_iff.2 fun j hj => by
      rw [List.mem_map] at hj
      obtain ⟨t, ht', rfl⟩ := hj
      have ht_lt := List.mem_range.1 ht'
      have hltN : t + (k + 1) < N := by omega
      simp [hf _ hltN (by omega)]
  rw [hsplit, List.filter_append, List.filter_append, h1, h2]
  simp [ht]

/-- Every Boolean encoding has length at most `2`. -/
theorem encBool_length_le_two (b : Bool) : (encBool b).length ≤ 2 := by
  cases b <;> enc_len

/-- Shifting a base by `k ≥ 1` before raising to power `d ≤ D` costs at most `k ^ d`. -/
theorem pow_shift_le {x k d D : ℕ} (hk : 1 ≤ k) (hd : d ≤ D) :
    (x + k) ^ d ≤ k ^ d * (x + 1) ^ D := by
  calc (x + k) ^ d ≤ (k * (x + 1)) ^ d := Nat.pow_le_pow_left (by nlinarith) d
    _ = k ^ d * (x + 1) ^ d := Nat.mul_pow _ _ _
    _ ≤ k ^ d * (x + 1) ^ D :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd)

/-- Monotonicity of `Nat.log2`. -/
theorem log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

/-! ### 2. Bit-vector key evaluation and stable LSB radix sort -/

/-- Integer value of the first `b` bits of `bs` (least-significant bit first, right-padded with
`false`). -/
@[expose] def evalBits : ℕ → List Bool → ℕ
  | 0, _ => 0
  | b + 1, bs => evalBits b bs + if bs.getD b false then 2 ^ b else 0

/-- `evalBits b bs` is strictly below `2 ^ b`. -/
theorem evalBits_lt (b : ℕ) (bs : List Bool) : evalBits b bs < 2 ^ b := by
  induction b with
  | zero => simp [evalBits]
  | succ b ih =>
    rw [evalBits, pow_succ]
    split_ifs <;> omega

/-- Bit `i` of `evalBits b bs` equals `bs.getD i false` when `i < b` and `false` otherwise. -/
theorem testBit_evalBits (b : ℕ) (bs : List Bool) (i : ℕ) :
    (evalBits b bs).testBit i = (decide (i < b) && bs.getD i false) := by
  induction b with
  | zero => simp [evalBits]
  | succ b ih =>
    rw [evalBits]
    cases hbit : bs.getD b false
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ih]
      by_cases hi : i < b
      · simp [hi, show i < b + 1 by omega]
      · rcases Nat.eq_or_lt_of_le (Nat.not_lt.1 hi) with rfl | hgt
        · simp only [decide_eq_true (Nat.lt_succ_self b), Bool.true_and]
          simpa [List.getD_eq_getElem?_getD] using hbit
        · simp [show ¬ i < b by omega, show ¬ i < b + 1 by omega]
    · simp only [↓reduceIte]
      rcases lt_trichotomy i b with hlt | rfl | hgt
      · have hmod : 2 ^ b = 2 ^ i * 2 ^ (b - i) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
        have heven : (2 ^ (b - i)) % 2 = 0 := by
          rw [← Nat.sub_add_cancel (by omega : 0 < b - i), pow_succ]; omega
        rw [Nat.testBit_eq_decide_div_mod_eq] at ih ⊢
        rw [hmod, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.add_mod, heven,
          Nat.add_zero, Nat.mod_mod]
        simp only [decide_eq_true (by omega : i < b + 1), Bool.true_and]
        simpa [hlt] using ih
      · have hdiv : (evalBits i bs + 2 ^ i) / 2 ^ i = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt (evalBits_lt i bs)]
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
        simpa [List.getD_eq_getElem?_getD] using hbit.symm
      · have hlt' : evalBits b bs + 2 ^ b < 2 ^ i := by
          have := evalBits_lt b bs
          calc evalBits b bs + 2 ^ b < 2 ^ (b + 1) := by rw [pow_succ]; omega
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hgt
        rw [Nat.testBit_lt_two_pow hlt']
        simp [show ¬ i < b + 1 by omega]

/-- `evalBits b (Nat.bits k) = k` whenever `k < 2 ^ b`. -/
theorem evalBits_bits (b k : ℕ) (hk : k < 2 ^ b) : evalBits b (Nat.bits k) = k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_evalBits, BinarySub.bits_getD]
  by_cases hi : i < b
  · simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Two bit-vectors of exact length `b` with equal `evalBits b` values are equal. -/
theorem evalBits_of_len_eq {b : ℕ} {bs₁ bs₂ : List Bool}
    (h1 : bs₁.length = b) (h2 : bs₂.length = b) (heq : evalBits b bs₁ = evalBits b bs₂) :
    bs₁ = bs₂ := by
  refine List.ext_getElem (h1.trans h2.symm) fun i hi1 hi2 => ?_
  have ht := congrArg (fun n => n.testBit i) heq
  simp only [testBit_evalBits, show i < b by omega, decide_true, Bool.true_and,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.getD_some] at ht
  exact ht

/-- `evalBits n (lowBits n k) = k` whenever `k < 2 ^ n`. -/
theorem evalBits_lowBits (n k : ℕ) (hk : k < 2 ^ n) : evalBits n (lowBits n k) = k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_evalBits]
  by_cases hi : i < n
  · simp [hi, lowBits, List.getD_eq_getElem?_getD]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Prepending bit `t` to `bs` shifts `evalBits b bs` up by one bit (`2 * evalBits b bs + t.toNat`).
-/
theorem evalBits_cons (b : ℕ) (t : Bool) (bs : List Bool) :
    evalBits (b + 1) (t :: bs) = 2 * evalBits b bs + t.toNat := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_evalBits]
  cases i with
  | zero =>
    simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, List.getD_cons_zero, Nat.testBit_zero]
    cases t <;> simp
  | succ i =>
    have hdiv : (2 * evalBits b bs + t.toNat).testBit (i + 1) = (evalBits b bs).testBit i := by
      rw [← Nat.testBit_div_two]
      congr 1
      cases t <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    rw [hdiv, testBit_evalBits]
    simp only [Nat.succ_lt_succ_iff, List.getD_cons_succ]

/-- Concatenating a length-`a` low bit-vector `u` with `v` evaluates to
`evalBits a u + 2 ^ a * evalBits b v`. -/
theorem evalBits_append {a : ℕ} (b : ℕ) {u : List Bool} (hu : u.length = a) (v : List Bool) :
    evalBits (a + b) (u ++ v) = evalBits a u + 2 ^ a * evalBits b v := by
  induction a generalizing u with
  | zero =>
    cases u with
    | nil => simp [evalBits]
    | cons _ _ => simp at hu
  | succ a ih =>
    cases u with
    | nil => simp at hu
    | cons t us =>
      have hus : us.length = a := by simpa using hu
      rw [List.cons_append, show a + 1 + b = (a + b) + 1 by omega, evalBits_cons,
        evalBits_cons, ih hus, pow_succ']
      ring

/-- Single stable counting pass of LSB radix sort on bit position `i`. -/
@[expose] def radixPass {α : Type*} (i : ℕ) (L : List (List Bool × α)) :
    List (List Bool × α) :=
  L.filter (fun p => !p.1.getD i false) ++ L.filter (fun p => p.1.getD i false)

/-- One iterated step of LSB radix sort: advance bit index `q.1` and partition `q.2` on bit
`q.1`. -/
@[expose] def radixStep {α : Type*} (q : ℕ × List (List Bool × α)) :
    ℕ × List (List Bool × α) :=
  (q.1 + 1, radixPass q.1 q.2)

/-- Stable LSB radix sort on the first `b` key bits of `L : List (List Bool × α)`. -/
@[expose] def radixSortLSB {α : Type*} (b : ℕ) (L : List (List Bool × α)) :
    List (List Bool × α) :=
  (radixStep^[b] (0, L)).2

/-- Iterating `radixStep` `k` times advances the bit index by `k`. -/
theorem fst_iterate_radixStep {α : Type*} (i k : ℕ) (L : List (List Bool × α)) :
    (radixStep^[k] (i, L)).1 = i + k := by
  induction k generalizing i L with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, radixStep, ih]; omega

/-- Inductive step of `radixSortLSB`. -/
theorem radixSortLSB_succ {α : Type*} (b : ℕ) (L : List (List Bool × α)) :
    radixSortLSB (b + 1) L = radixPass b (radixSortLSB b L) := by
  rw [radixSortLSB, Function.iterate_succ_apply']
  simp only [radixStep, fst_iterate_radixStep, Nat.zero_add, radixSortLSB]

/-- Bucket-order specification of stable LSB radix sort over `b` bit positions. -/
theorem radixSortLSB_eq {α : Type*} (b : ℕ) (L : List (List Bool × α)) :
    radixSortLSB b L =
      (List.range (2 ^ b)).flatMap fun k => L.filter (fun p => evalBits b p.1 == k) := by
  induction b with
  | zero => simp [radixSortLSB, evalBits]
  | succ b ih =>
    rw [radixSortLSB_succ, ih, radixPass, pow_succ, Nat.mul_two, List.range_add,
      List.flatMap_append, List.flatMap_map]
    simp only [List.filter_flatMap, List.filter_filter]
    congr 1 <;> refine List.flatMap_congr fun k hk => List.filter_congr fun p _ => ?_
    · have hk_lt : k < 2 ^ b := List.mem_range.1 hk
      rw [evalBits]
      cases hbit : p.1.getD b false
      · simp
      · have hne : evalBits b p.1 + 2 ^ b ≠ k := by omega
        simp [hne]
    · have hk_lt : k < 2 ^ b := List.mem_range.1 hk
      rw [evalBits]
      cases hbit : p.1.getD b false
      · have hne : evalBits b p.1 ≠ 2 ^ b + k := by have := evalBits_lt b p.1; omega
        simp [hne]
      · simp [Nat.add_comm (2 ^ b) k]

/-- A single `radixPass` is a permutation of its input list. -/
theorem perm_radixPass {α : Type*} (i : ℕ) (L : List (List Bool × α)) :
    (radixPass i L).Perm L := by
  induction L with
  | nil => simp [radixPass]
  | cons a t ih =>
    rw [radixPass]
    cases h : a.1.getD i false
    · simp only [List.filter_cons, h, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons a
    · simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact List.perm_middle.trans (ih.cons a)

/-- Iterating `radixStep` preserves the list up to permutation. -/
theorem perm_radixStep {α : Type*} (k i : ℕ) (L : List (List Bool × α)) :
    (radixStep^[k] (i, L)).2.Perm L := by
  induction k generalizing i L with
  | zero => exact List.Perm.refl L
  | succ k ih =>
    rw [Function.iterate_succ_apply, radixStep]
    exact (ih _ _).trans (perm_radixPass i L)

/-- `radixSortLSB b L` is a permutation of `L`. -/
theorem perm_radixSortLSB {α : Type*} (b : ℕ) (L : List (List Bool × α)) :
    (radixSortLSB b L).Perm L :=
  perm_radixStep b 0 L

/-- `radixPass` preserves list length. -/
theorem length_radixPass {α : Type*} (i : ℕ) (L : List (List Bool × α)) :
    (radixPass i L).length = L.length :=
  (perm_radixPass i L).length_eq

/-- Iterating `radixStep` preserves list length. -/
theorem length_radixStep {α : Type*} (k i : ℕ) (L : List (List Bool × α)) :
    (radixStep^[k] (i, L)).2.length = L.length :=
  (perm_radixStep k i L).length_eq

/-- `radixPass` preserves membership. -/
theorem mem_radixPass_iff {α : Type*} {i : ℕ} {L : List (List Bool × α)}
    {p : List Bool × α} : p ∈ radixPass i L ↔ p ∈ L :=
  (perm_radixPass i L).mem_iff

/-- Iterating `radixStep` preserves membership. -/
theorem mem_radixStep_iff {α : Type*} {k i : ℕ} {L : List (List Bool × α)}
    {p : List Bool × α} : p ∈ (radixStep^[k] (i, L)).2 ↔ p ∈ L :=
  (perm_radixStep k i L).mem_iff

/-! ### 3. Mask enumeration (`allMasks` via `Cslib.BitString.lowBits`) -/

/-- One doubling step of mask enumeration: append `false` to every prefix, then `true`. -/
@[expose] def maskStep (M : List (List Bool)) : List (List Bool) :=
  M.map (· ++ [false]) ++ M.map (· ++ [true])

/-- All `2 ^ n` bit-vectors of length `n` in LSB-first order
`lowBits n 0, …, lowBits n (2 ^ n - 1)`. -/
@[expose] def allMasks (n : ℕ) : List (List Bool) :=
  maskStep^[n] [[]]

/-- Appending `false` to `lowBits n k` (for `k < 2 ^ n`) gives `lowBits (n + 1) k`. -/
theorem lowBits_add_two_pow_false {n k : ℕ} (hk : k < 2 ^ n) :
    lowBits (n + 1) k = lowBits n k ++ [false] := by
  simp only [lowBits, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  exact congrArg List.singleton (Nat.testBit_lt_two_pow hk)

/-- Appending `true` to `lowBits n k` (for `k < 2 ^ n`) gives `lowBits (n + 1) (k + 2 ^ n)`. -/
theorem lowBits_add_two_pow_true {n k : ℕ} (hk : k < 2 ^ n) :
    lowBits (n + 1) (k + 2 ^ n) = lowBits n k ++ [true] := by
  simp only [lowBits, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have hin : i < n := List.mem_range.1 hi
    have hpow : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le hin.le]
    have hpos : 0 < n - i := by omega
    have heven : (2 ^ (n - i)) % 2 = 0 := by rw [← Nat.sub_add_cancel hpos, pow_succ]; omega
    simp [Nat.testBit_eq_decide_div_mod_eq, hpow,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.add_mod, heven]
  · have hdiv : (k + 2 ^ n) / 2 ^ n = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hk]
    simp [Nat.testBit_eq_decide_div_mod_eq, hdiv]

/-- `allMasks n` equals `(List.range (2 ^ n)).map (lowBits n)`. -/
theorem allMasks_eq (n : ℕ) :
    allMasks n = (List.range (2 ^ n)).map (lowBits n) := by
  induction n with
  | zero => simp [allMasks, lowBits]
  | succ n ih =>
    rw [allMasks, Function.iterate_succ_apply', ← allMasks, ih, maskStep, pow_succ, Nat.mul_two,
      List.range_add, List.map_append, List.map_map, List.map_map, List.map_map]
    congr 1
    · refine List.map_congr_left fun k hk => ?_
      exact (lowBits_add_two_pow_false (List.mem_range.1 hk)).symm
    · refine List.map_congr_left fun k hk => ?_
      dsimp only [Function.comp_apply]
      rw [Nat.add_comm (2 ^ n) k]
      exact (lowBits_add_two_pow_true (List.mem_range.1 hk)).symm

/-- `allMasks n` has length `2 ^ n`. -/
theorem length_allMasks (n : ℕ) : (allMasks n).length = 2 ^ n := by
  rw [allMasks_eq, List.length_map, List.length_range]

/-! ### 4. Tagged histogram emission (`countEmitted`) and even/odd deinterleaving -/

/-- Streaming counter over a sorted tagged `(key, isSentinel)` list: increments `cnt` on `false`
data items and emits `cnt` (resetting to `0`) at each `true` bucket sentinel. -/
@[expose] def countEmitted : ℕ → List (List Bool × Bool) → List ℕ
  | _, [] => []
  | cnt, p :: rest => if p.2 then cnt :: countEmitted 0 rest else countEmitted (cnt + 1) rest

/-- Prepending `false`-tagged items adds their count to the running counter of `countEmitted`. -/
theorem countEmitted_append (c : ℕ) (l₁ l₂ : List (List Bool × Bool))
    (hl₁ : ∀ p ∈ l₁, p.2 = false) :
    countEmitted c (l₁ ++ l₂) = countEmitted (c + l₁.length) l₂ := by
  induction l₁ generalizing c with
  | nil => simp
  | cons a t ih =>
    have ha : a.2 = false := hl₁ a (List.mem_cons_self ..)
    have ht := ih (c + 1) fun p hp => hl₁ p (List.mem_cons_of_mem _ hp)
    simp only [List.cons_append, countEmitted, ha, Bool.false_eq_true, ↓reduceIte,
      List.length_cons]
    rw [ht]
    ring_nf

/-- Running `countEmitted 0` on concatenated buckets each terminated by a single `true` sentinel
emits the number of `false` items in each bucket. -/
theorem countEmitted_flatMap_eq (buckets : List (List (List Bool × Bool)))
    (hb : ∀ l ∈ buckets, ∃ l₀ : List (List Bool × Bool), ∃ m : List Bool,
      (∀ p ∈ l₀, p.2 = false) ∧ l = l₀ ++ [(m, true)]) :
    countEmitted 0 (buckets.flatMap id) =
      buckets.map (fun l => (l.filter (fun p => !p.2)).length) := by
  induction buckets with
  | nil => rfl
  | cons l rest ih =>
    obtain ⟨l₀, m, hl₀, rfl⟩ := hb l (List.mem_cons_self ..)
    have hrest := ih fun l' hl' => hb l' (List.mem_cons_of_mem _ hl')
    rw [List.flatMap_cons, id_eq, List.append_assoc, countEmitted_append 0 l₀ _ hl₀,
      Nat.zero_add, List.singleton_append, countEmitted, ite_eq_left rfl, hrest]
    congr 1
    have hf : (l₀ ++ [(m, true)]).filter (fun p => !p.2) = l₀ := by
      rw [List.filter_append]
      have h1 : l₀.filter (fun p => !p.2) = l₀ :=
        List.filter_eq_self.2 fun p hp => by simp [hl₀ p hp]
      simp [h1]
    change l₀.length = ((l₀ ++ [(m, true)]).filter (fun p => !p.2)).length
    rw [hf]

/-- `countEmitted` as a `streamEmit` pass. -/
theorem countEmitted_streamEmit (c : ℕ) (L : List (List Bool × Bool)) :
    encList encNat (countEmitted c L) =
      streamEmit (fun (cnt, (_, isSent)) => if isSent then 0 else cnt + 1)
        (fun (cnt, (_, isSent)) => encList encNat (if isSent then [cnt] else [])) c L := by
  induction L generalizing c with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨bs, isSent⟩
    rw [countEmitted, streamEmit]
    cases isSent <;> simp only [Bool.false_eq_true, ↓reduceIte, encList_cons, encList_nil,
      List.nil_append, List.append_nil, ih]

/-- Intermediate counter state of `countEmitted` never exceeds `c + L.length`. -/
theorem streamState_count_le (c : ℕ) (L : List (List Bool × Bool)) (j : ℕ) :
    streamState c (fun (cnt, (_, isSent)) => if isSent then 0 else cnt + 1) L j ≤
      c + L.length := by
  have htake : ∀ xs : List (List Bool × Bool), ∀ s : ℕ,
      xs.foldl (fun st p => if p.2 then 0 else st + 1) s ≤ s + xs.length := by
    intro xs s
    induction xs generalizing s with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldl_cons, List.length_cons]
      cases a.2
      · simp only [Bool.false_eq_true, ↓reduceIte]; have := ih (s + 1); omega
      · simp only [↓reduceIte]; have := ih 0; omega
  exact (htake (L.take j) c).trans (by rw [List.length_take]; omega)

/-- Even-indexed entries `[L[0], L[2], …]` of a list of naturals. -/
@[expose] def evens : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: _ :: rest => x :: evens rest

/-- Odd-indexed entries `[L[1], L[3], …]` of a list of naturals. -/
@[expose] def odds : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | _ :: y :: rest => y :: odds rest

/-- Two-step structural induction on `List ℕ`. -/
theorem list_two_step_ind {P : List ℕ → Prop} (h0 : P []) (h1 : ∀ x, P [x])
    (h2 : ∀ x y rest, P rest → P (x :: y :: rest)) (L : List ℕ) : P L := by
  match L with
  | [] => exact h0
  | [x] => exact h1 x
  | x :: y :: rest => exact h2 x y rest (list_two_step_ind h0 h1 h2 rest)

/-- `odds L` equals `evens` applied to the tail of `L`. -/
theorem odds_eq_tail_evens (L : List ℕ) :
    odds L = match L with | [] => [] | _ :: rest => evens rest := by
  induction L using list_two_step_ind with
  | h0 => rfl
  | h1 _ => rfl
  | h2 x y rest ih =>
    cases rest with
    | nil => rfl
    | cons z zs => simpa only [odds, evens] using congrArg (y :: ·) ih

/-- `evens L` has length `m` when `L.length = 2 * m`. -/
theorem length_evens_two_mul {L : List ℕ} {m : ℕ} (h : L.length = 2 * m) :
    (evens L).length = m := by
  induction L using list_two_step_ind generalizing m with
  | h0 => simp at h; simp [evens, h]
  | h1 x => simp at h; omega
  | h2 x y rest ih =>
    rcases m with _ | m
    · simp at h
    · simp only [List.length_cons] at h
      simp only [evens, List.length_cons]
      have := ih (m := m) (by omega)
      omega

/-- `odds L` has length `m` when `L.length = 2 * m`. -/
theorem length_odds_two_mul {L : List ℕ} {m : ℕ} (h : L.length = 2 * m) :
    (odds L).length = m := by
  induction L using list_two_step_ind generalizing m with
  | h0 => simp at h; simp [odds, h]
  | h1 x => simp at h; omega
  | h2 x y rest ih =>
    rcases m with _ | m
    · simp at h
    · simp only [List.length_cons] at h
      simp only [odds, List.length_cons]
      have := ih (m := m) (by omega)
      omega

/-- Indexing into `evens L` reads index `2 * k` of `L`. -/
theorem getElem_evens {L : List ℕ} (k : ℕ) (hk : k < (evens L).length) :
    ∃ h : 2 * k < L.length, (evens L)[k] = L[2 * k]'h := by
  induction L using list_two_step_ind generalizing k with
  | h0 => simp [evens] at hk
  | h1 x =>
    simp only [evens, List.length_singleton] at hk
    have : k = 0 := by omega
    subst this
    simp [evens]
  | h2 x y rest ih =>
    rcases k with _ | k
    · simp [evens]
    · simp only [evens, List.length_cons, Nat.add_lt_add_iff_right] at hk
      obtain ⟨hl, he⟩ := ih k hk
      exact ⟨by simp; omega, by simpa [evens, Nat.mul_add] using he⟩

/-- Indexing into `odds L` reads index `2 * k + 1` of `L`. -/
theorem getElem_odds {L : List ℕ} (k : ℕ) (hk : k < (odds L).length) :
    ∃ h : 2 * k + 1 < L.length, (odds L)[k] = L[2 * k + 1]'h := by
  induction L using list_two_step_ind generalizing k with
  | h0 => simp [odds] at hk
  | h1 x => simp [odds] at hk
  | h2 x y rest ih =>
    rcases k with _ | k
    · simp [odds]
    · simp only [odds, List.length_cons, Nat.add_lt_add_iff_right] at hk
      obtain ⟨hl, he⟩ := ih k hk
      exact ⟨by simp; omega, by simpa [odds, Nat.mul_add, Nat.add_assoc] using he⟩

/-- `evens` (for `b = true`) and `odds` (for `b = false`) as a single alternating `streamEmit`. -/
theorem evens_streamEmit (b : Bool) (L : List ℕ) :
    encList encNat (if b then evens L else odds L) =
      streamEmit (fun q : Bool × ℕ => !q.1)
        (fun q => encList encNat (if q.1 then [q.2] else [])) b L := by
  induction L using list_two_step_ind generalizing b with
  | h0 => cases b <;> rfl
  | h1 x => cases b <;> simp [evens, odds, streamEmit]
  | h2 x y rest ih =>
    cases b
    · have h1 := ih false
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, streamEmit,
        encList_nil, List.nil_append, encList_cons, List.append_nil, odds] at h1 ⊢
      rw [h1]
    · have h1 := ih true
      simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, streamEmit,
        encList_nil, List.nil_append, encList_cons, List.append_nil, evens] at h1 ⊢
      rw [h1]

/-! ### 5. Streaming `ComputableInO` combinators and LSB radix-sort complexity -/

/-- Framed state-and-stream encoding `encProd encS (encList encA)` for streaming list passes. -/
abbrev encStateStream {σ α : Type} (encS : σ ↪ List Bool) (encA : α ↪ List Bool) :
    (σ × List α) ↪ List Bool :=
  encProd encS (encList encA)

/-- Pairing a constant state with a list runs in linear `ComputableInO` time and space. -/
theorem computableInO_pair_const_id {α σ : Type} {encA : α ↪ List Bool}
    {encS : σ ↪ List Bool} (s : σ) :
    ComputableInO (fun L : List α => (s, L)) (encList encA) (encStateStream encS encA)
      (fun L => (encList encA L).length) (fun L => (encList encA L).length) :=
  ((ComputableInO.constZero s).prod (ComputableInO.id')).weaken (by bigO) (by bigO)

/-- A constant transition `fun p => p.1` leaves `streamState` unchanged. -/
theorem streamState_const {α σ : Type*} (s : σ) (xs : List α) (j : ℕ) :
    streamState s (fun p : σ × α => p.1) xs j = s := by
  have htake : ∀ (l : List α) (st : σ), l.foldl (fun p _ => p) st = st := by
    intro l st; induction l with | nil => rfl | cons _ _ ih => exact ih
  exact htake (xs.take j) s

/-- `ComputableInO` wrapper around `ComputableInTimeAndSpace.streamFold_pair_list`. -/
theorem computableInO_streamFold {α σ β γ : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encB : β ↪ List Bool}
    {encIn : γ ↪ List Bool}
    (init : γ → σ) (elems : γ → List α)
    (hL : ∀ x, encIn x = encStateStream encS encA (init x, elems x))
    {next : σ × α → σ} {emit : σ × α → List β} {g : γ → List β}
    (hnext : ComputableInPolyTime next (encProd encS encA) encS)
    (hemit : ComputableInPolyTime emit (encProd encS encA) (encList encB))
    (hg : ∀ x, encList encB (g x) =
      streamEmit next (fun p => encList encB (emit p)) (init x) (elems x))
    {lMax B : γ → ℕ}
    (hS : ∀ x j, j ≤ (elems x).length →
      (encS (streamState (init x) next (elems x) j)).length ≤ lMax x)
    (hA : ∀ x j (hj : j < (elems x).length), (encA (elems x)[j]).length ≤ lMax x)
    (hl : ∃ c', ∀ x, (encList encB (g x)).length ≤ c' * (B x + 1)) :
    ∃ d, ComputableInO g encIn (encList encB)
      (fun x => (encIn x).length + ((elems x).length + 1) * (lMax x + 1) ^ d)
      (fun x => (lMax x + 1) ^ d + B x) := by
  obtain ⟨c, d, hf⟩ := ComputableInTimeAndSpace.streamFold_pair_list init elems hL hnext hemit hg
    hS hA
  obtain ⟨c', hc'⟩ := hl
  exact ⟨d, ComputableInO.of_bounds hf (max c c')
    (fun x => (Nat.mul_le_mul_right _ (le_max_left c c')).trans (Nat.mul_le_mul_left _ (by omega)))
    (fun x => (Nat.mul_le_mul_right _ (le_max_left c c')).trans (Nat.mul_le_mul_left _ (by omega)))
    (fun x => (hc' x).trans (Nat.mul_le_mul (le_max_right c c') (by omega)))⟩

private theorem streamFlatMapWith_streamEmit {π α β : Type} (encB : β ↪ List Bool)
    (f : π × α → List β) (p : π) (L : List α) :
    encList encB (L.flatMap fun a => f (p, a)) =
      streamEmit (fun q : π × α => q.1) (fun q => encList encB (f q)) p L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, encList_append, streamEmit, ih]

/-- Streaming parameterized `flatMap` over a list in time and space linear in `L.length` times a
polynomial in the parameter and max element length. -/
theorem computableInO_streamFlatMapWith {π α β : Type}
    {encP : π ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (f : π × α → List β) (hf : ComputableInPolyTime f (encProd encP encA) (encList encB)) :
    ∃ d, ComputableInO (fun q : π × List α => q.2.flatMap fun a => f (q.1, a))
      (encStateStream encP encA) (encList encB)
      (fun q => (encStateStream encP encA q).length +
        (q.2.length + 1) *
          ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (encStateStream encP encA q).length +
        (q.2.length + 1) *
          ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun q : π × α => q.1) (encProd encP encA) encP := by
    fun_prop
  obtain ⟨d_out, _, hdeg⟩ := hf.exists_degree
  obtain ⟨c_out, hc_out⟩ := hdeg.inO.length_le
  have hlen_aux : ∀ (p : π) (M : ℕ) (l : List α), (∀ a ∈ l, (encA a).length ≤ M) →
      (encList encB (l.flatMap fun a => f (p, a))).length ≤
        l.length * (2 * c_out * 3 ^ d_out * ((encP p).length + M + 1) ^ d_out) := by
    intro p M l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha : (encA a).length ≤ M := hl a (List.mem_cons_self ..)
      have ht := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      have hpair : (encProd encP encA (p, a)).length + 1 ≤ 3 * ((encP p).length + M + 1) := by
        rw [length_encProd]; dsimp only; omega
      have hpow : ((encProd encP encA (p, a)).length + 1) ^ d_out ≤
          3 ^ d_out * ((encP p).length + M + 1) ^ d_out := by
        calc _ ≤ (3 * ((encP p).length + M + 1)) ^ d_out := Nat.pow_le_pow_left hpair d_out
          _ = _ := Nat.mul_pow _ _ _
      have hf_le : (encList encB (f (p, a))).length ≤
          2 * c_out * 3 ^ d_out * ((encP p).length + M + 1) ^ d_out := by
        have h1 : 1 ≤ 3 ^ d_out * ((encP p).length + M + 1) ^ d_out :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.one_le_pow _ _ (Nat.succ_pos _))
        have h2 := hc_out (p, a)
        nlinarith
      rw [List.flatMap_cons, encList_append, List.length_append, List.length_cons]
      nlinarith
  obtain ⟨d, hsf⟩ := computableInO_streamFold (encA := encA) (encS := encP) (encB := encB)
    Prod.fst Prod.snd (fun _ => rfl) hnext hf
    (g := fun q : π × List α => q.2.flatMap fun a => f (q.1, a))
    (fun q => streamFlatMapWith_streamEmit encB f q.1 q.2)
    (lMax := fun q => (encP q.1).length + listMax (fun a => (encA a).length) q.2)
    (B := fun q => (q.2.length + 1) *
      ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d_out)
    (fun q j _ => by
      change (encP (streamState q.1 (fun r : π × α => r.1) q.2 j)).length ≤ _
      rw [streamState_const]; exact Nat.le_add_right _ _)
    (fun q j hj => (le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)).trans
      (Nat.le_add_left _ _))
    ⟨2 * c_out * 3 ^ d_out + 1, fun q => by
      have h1 := hlen_aux q.1 (listMax (fun a => (encA a).length) q.2) q.2
        (fun a ha => le_listMax (f := fun a => (encA a).length) ha)
      set P := (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d_out
      have hmul : q.2.length * (2 * c_out * 3 ^ d_out *
            ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d_out) ≤
          (2 * c_out * 3 ^ d_out) * P := by
        have hle := Nat.mul_le_mul_right
          (2 * c_out * 3 ^ d_out *
            ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d_out)
          (by omega : q.2.length ≤ q.2.length + 1)
        have heq : (q.2.length + 1) * (2 * c_out * 3 ^ d_out *
            ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d_out) =
            (2 * c_out * 3 ^ d_out) * P := by dsimp only [P]; ring
        exact hle.trans_eq heq
      calc (encList encB (q.2.flatMap fun a => f (q.1, a))).length
          ≤ (2 * c_out * 3 ^ d_out) * P := h1.trans hmul
        _ ≤ (2 * c_out * 3 ^ d_out + 1) * (P + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)⟩
  let D := max d d_out
  refine ⟨D, hsf.weaken ⟨2, fun q => ?_⟩ ⟨2, fun q => ?_⟩⟩
  · dsimp only [D]
    have hp : ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d ≤
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ max d d_out :=
      Nat.pow_le_pow_right (by omega) (le_max_left d d_out)
    have hm := Nat.mul_le_mul_left (q.2.length + 1) hp
    omega
  · dsimp only [D]
    have hp1 : ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d ≤
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ max d d_out :=
      Nat.pow_le_pow_right (by omega) (le_max_left d d_out)
    have hp2 : ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d_out ≤
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ max d d_out :=
      Nat.pow_le_pow_right (by omega) (le_max_right d d_out)
    have hm1 : ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d ≤
        (q.2.length + 1) *
          ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ max d d_out :=
      hp1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hm2 := Nat.mul_le_mul_left (q.2.length + 1) hp2
    omega

/-- Streaming `List.map` in time and space linear in `L.length` times a polynomial in the max
element length. -/
theorem computableInO_streamMap {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (f : α → β) (hf : ComputableInPolyTime f encA encB) :
    ∃ d, ComputableInO (List.map f) (encList encA) (encList encB)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ d)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ d) := by
  have hf' : ComputableInPolyTime (fun q : Unit × α => [f q.2])
      (encProd encUnit encA) (encList encB) :=
    (hf.comp (snd encUnit encA)).cons' (const [])
  obtain ⟨d, hfm⟩ := computableInO_streamFlatMapWith (fun q : Unit × α => [f q.2]) hf'
  have heq : ∀ L : List α, L.flatMap (fun a => [f a]) = L.map f := fun L => by
    induction L with | nil => rfl | cons _ _ ih => simp [ih]
  refine ⟨d, ((hfm.comp (computableInO_pair_const_id ())).of_enc_eq fun L => by
    simp only [Function.comp_apply, heq]).weaken ⟨4, fun L => ?_⟩ ⟨4, fun L => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply]
    rw [length_encProd, encUnit_apply, List.length_nil]
    dsimp only
    simp only [Nat.zero_add]
    omega

/-- Native `MultiTapeTM` complexity of a single LSB `radixPass`. -/
theorem computableInO_radixPass {α : Type} (encα : α ↪ List Bool) :
    ∃ d, ComputableInO (fun q : ℕ × List (List Bool × α) => radixPass q.1 q.2)
      (encProd encNat (encList (encProd encBits encα))) (encList (encProd encBits encα))
      (fun q => (encList (encProd encBits encα) q.2).length +
        (q.2.length + 1) * ((encNat q.1).length +
          listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d)
      (fun q => (encList (encProd encBits encα) q.2).length +
        ((encNat q.1).length +
          listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d) := by
  let encElem := encProd encBits encα
  have hbranch (bTarget : Bool) : ∃ d, ComputableInO
      (fun q : ℕ × List (List Bool × α) => q.2.filter fun p => p.1.getD q.1 false == bTarget)
      (encProd encNat (encList encElem)) (encList encElem)
      (fun q => (encList encElem q.2).length + (q.2.length + 1) * ((encNat q.1).length +
        listMax (fun p => (encElem p).length) q.2 + 1) ^ d)
      (fun q => (encList encElem q.2).length + ((encNat q.1).length +
        listMax (fun p => (encElem p).length) q.2 + 1) ^ d) := by
    let next : ℕ × (List Bool × α) → ℕ := fun p => p.1
    let emit : ℕ × (List Bool × α) → List (List Bool × α) := fun p =>
      if p.2.1.getD p.1 false == bTarget then [p.2] else []
    have hnext : ComputableInPolyTime next (encProd encNat encElem) encNat := by fun_prop
    have hemit : ComputableInPolyTime emit (encProd encNat encElem) (encList encElem) := by
      have htest : ComputableInPolyTime
          (fun p : ℕ × (List Bool × α) => p.2.1.getD (min p.2.1.length p.1) false == bTarget)
          (encProd encNat encElem) encBool := by
        have hkey : ComputableInPolyTime (fun p : ℕ × (List Bool × α) => p.2.1)
            (encProd encNat encElem) encBits := by fun_prop
        have hidx : ComputableInPolyTime
            (fun p : ℕ × (List Bool × α) => min p.2.1.length p.1)
            (encProd encNat encElem) encUnary :=
          binary_min_unary' ((length encBool).comp hkey) (by fun_prop)
        exact (bitsGetDWithInput hkey hidx false).beq (const bTarget)
      have htest_eq : (fun p : ℕ × (List Bool × α) => p.2.1.getD p.1 false == bTarget) =
          (fun p : ℕ × (List Bool × α) => p.2.1.getD (min p.2.1.length p.1) false == bTarget) := by
        funext ⟨i, bs, _⟩
        by_cases hi : i < bs.length
        · rw [Nat.min_eq_right hi.le]
        · have h1 : bs.getD i false = false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          have h2 : bs.getD (min bs.length i) false = false := by
            rw [Nat.min_eq_left (by omega), List.getD_eq_getElem?_getD,
              List.getElem?_eq_none le_rfl]; rfl
          rw [h1, h2]
      rw [← htest_eq] at htest
      have hcons : ComputableInPolyTime (fun p : ℕ × (List Bool × α) => [p.2])
          (encProd encNat encElem) (encList encElem) :=
        (ComputableInPolyTime.snd encNat encElem).cons' (const ([] : List (List Bool × α)))
      exact htest.ite hcons (const ([] : List (List Bool × α)))
    have hg : ∀ q : ℕ × List (List Bool × α),
        encList encElem (q.2.filter fun p => p.1.getD q.1 false == bTarget) =
          streamEmit next (fun p => encList encElem (emit p)) q.1 q.2 := by
      have hrec : ∀ i (L : List (List Bool × α)),
          encList encElem (L.filter fun p => p.1.getD i false == bTarget) =
            streamEmit next (fun p => encList encElem (emit p)) i L := by
        intro i L
        induction L with
        | nil => simp [streamEmit, encList_nil]
        | cons a t ih =>
          rw [List.filter_cons, streamEmit]
          dsimp only [next, emit]
          cases hm : (a.1.getD i false == bTarget)
          · simp only [Bool.false_eq_true, ↓reduceIte, encList_nil, List.nil_append]
            exact ih
          · simp only [↓reduceIte, encList_cons, encList_nil, List.append_nil]
            exact congrArg (_ ++ ·) ih
      exact fun ⟨i, L⟩ => hrec i L
    have hstate_eq : ∀ i (L : List (List Bool × α)) j, streamState i next L j = i :=
      fun i L j => streamState_const i L j
    let lMax : ℕ × List (List Bool × α) → ℕ :=
      fun q => (encNat q.1).length + listMax (fun p => (encElem p).length) q.2
    obtain ⟨d, hd⟩ := computableInO_streamFold Prod.fst Prod.snd (fun _ => rfl) hnext hemit hg
      (lMax := lMax) (B := fun q => (encList encElem q.2).length)
      (fun q j _ => by rw [hstate_eq]; exact Nat.le_add_right _ _)
      (fun q j hj => (le_listMax (f := fun p => (encElem p).length)
        (List.getElem_mem hj)).trans (Nat.le_add_left _ _))
      ⟨1, fun q => (ComputableInDegree.length_encList_filter_le encElem _ q.2).trans (by omega)⟩
    let D := max d 1
    refine ⟨D, hd.weaken ⟨3, fun q => ?_⟩ (BigOLe.of_le fun q => ?_)⟩
    · dsimp only [lMax, encElem, D]
      rw [length_encProd]
      have h0 : (encNat q.1).length ≤
          ((encNat q.1).length + listMax (fun p => (encProd encBits encα p).length) q.2 + 1) := by
        omega
      have h1 : (encNat q.1).length ≤
          (q.2.length + 1) *
            ((encNat q.1).length + listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^
              max d 1 :=
        (h0.trans (Nat.le_self_pow
          (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right d 1))) _)).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have h2 : ((encNat q.1).length +
            listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d ≤
          ((encNat q.1).length +
            listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ max d 1 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d 1)
      have h3 : (q.2.length + 1) * ((encNat q.1).length +
            listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d ≤
          (q.2.length + 1) * ((encNat q.1).length +
            listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ max d 1 :=
        Nat.mul_le_mul_left _ h2
      omega
    · dsimp only [lMax, encElem, D]
      have h2 : ((encNat q.1).length +
            listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d ≤
          ((encNat q.1).length +
            listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ max d 1 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d 1)
      omega
  obtain ⟨d0, h0⟩ := hbranch false
  obtain ⟨d1, h1⟩ := hbranch true
  refine ⟨max d0 d1, (h0.append h1 fun q => by
    rw [radixPass, encList_append]
    exact congrArg (fun l => encList encElem l ++ _)
      (List.filter_congr fun p _ => by cases p.1.getD q.1 false <;> rfl)).weaken
    ⟨2, fun q => ?_⟩ ⟨2, fun q => ?_⟩⟩
  · dsimp only
    have hle0 : ((encNat q.1).length + listMax (fun p => (encElem p).length) q.2 + 1) ^ d0 ≤
        ((encNat q.1).length + listMax (fun p => (encElem p).length) q.2 + 1) ^ max d0 d1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d0 d1)
    have hle1 : ((encNat q.1).length + listMax (fun p => (encElem p).length) q.2 + 1) ^ d1 ≤
        ((encNat q.1).length + listMax (fun p => (encElem p).length) q.2 + 1) ^ max d0 d1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d0 d1)
    dsimp only [encElem] at hle0 hle1 ⊢
    nlinarith
  · dsimp only
    have hle0 : ((encNat q.1).length + listMax (fun p => (encElem p).length) q.2 + 1) ^ d0 ≤
        ((encNat q.1).length + listMax (fun p => (encElem p).length) q.2 + 1) ^ max d0 d1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d0 d1)
    have hle1 : ((encNat q.1).length + listMax (fun p => (encElem p).length) q.2 + 1) ^ d1 ≤
        ((encNat q.1).length + listMax (fun p => (encElem p).length) q.2 + 1) ^ max d0 d1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d0 d1)
    dsimp only [encElem] at hle0 hle1 ⊢
    omega

/-- Native `MultiTapeTM` complexity of `b`-pass stable LSB radix sort `radixSortLSB`. -/
theorem computableInO_radixSortLSB {α γ : Type} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool}
    {b : γ → ℕ} {L : γ → List (List Bool × α)} {Tb Sb TL SL : γ → ℕ}
    (hb : ComputableInO b encIn encNat Tb Sb)
    (hL : ComputableInO L encIn (encList (encProd encBits encα)) TL SL)
    {M : γ → ℕ}
    (hM : ∀ x, ∀ p ∈ L x, (encProd encBits encα p).length ≤ M x) :
    ∃ d, ComputableInO (fun x => radixSortLSB (b x) (L x))
      encIn (encList (encProd encBits encα))
      (fun x => (encIn x).length + Tb x + TL x + (b x + 1) *
        (((L x).length + 1) * ((encNat (b x)).length + M x + 1) ^ d + 1))
      (fun x => Sb x + SL x + ((L x).length + 1) * (M x + 1) +
        ((encNat (b x)).length + M x + 1) ^ d) := by
  let encElem := encProd encBits encα
  let encState := encProd encNat (encList encElem)
  obtain ⟨dp, hp⟩ := computableInO_radixPass encα
  let d := max dp 2
  have hstep : ComputableInO (radixStep (α := α)) encState encState
      (fun q => (encList encElem q.2).length +
        (q.2.length + 1) *
          ((encNat q.1).length + listMax (fun p => (encElem p).length) q.2 + 1) ^ d)
      (fun q => (encList encElem q.2).length +
        ((encNat q.1).length + listMax (fun p => (encElem p).length) q.2 + 1) ^ d) := by
    have hcomp := (ComputableInO.natSucc.comp (ComputableInO.fst encNat (encList encElem))).prod hp
    refine hcomp.weaken ⟨4, fun q => ?_⟩ ⟨4, fun q => ?_⟩
    · dsimp only [encElem, encState]
      rw [length_encProd]
      have hdp : ((encNat q.1).length +
            listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ dp ≤
          ((encNat q.1).length +
            listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dp 2)
      have h1 : (encNat q.1).length ≤
          ((encNat q.1).length +
            listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d :=
        (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)).trans
          (Nat.le_self_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide) (le_max_right dp 2))) _)
      have h2 : ((encNat q.1).length + 1) ^ 2 ≤
          ((encNat q.1).length +
            listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d :=
        (Nat.pow_le_pow_left (by omega) 2).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dp 2))
      have hm := Nat.mul_le_mul_left (q.2.length + 1) hdp
      have hmul : ((encNat q.1).length +
            listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d ≤
          (q.2.length + 1) * ((encNat q.1).length +
            listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    · dsimp only [encElem, encState]
      rw [length_encProd]
      have hdp : ((encNat q.1).length +
            listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ dp ≤
          ((encNat q.1).length +
            listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dp 2)
      have h1 : (encNat q.1).length ≤
          ((encNat q.1).length +
            listMax (fun p => (encProd encBits encα p).length) q.2 + 1) ^ d :=
        (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)).trans
          (Nat.le_self_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide) (le_max_right dp 2))) _)
      omega
  have hinit : ComputableInO (fun x => ((0 : ℕ), L x)) encIn encState
      (fun x => (encIn x).length + TL x) (fun x => SL x) :=
    ((ComputableInO.constZero (encIn := encIn) (encMid := encNat) (0 : ℕ)).prod hL).weaken
      ⟨2, fun _ => by dsimp only; omega⟩ ⟨1, fun _ => by dsimp only; omega⟩
  have henc_step : ∀ x k,
      (encList encElem (radixStep^[k] (0, L x)).2).length ≤
        (L x).length * (2 * M x + 1) := fun x k => by
    have hm : ∀ p ∈ (radixStep^[k] (0, L x)).2, (encElem p).length ≤ M x :=
      fun p hp => hM x p ((mem_radixStep_iff).1 hp)
    have hl : (radixStep^[k] (0, L x)).2.length = (L x).length := length_radixStep k 0 (L x)
    exact (length_encList_le encElem _ (b := M x) hm).trans (by rw [hl])
  have hit := ComputableInO.iterate hb hinit hstep
    (R := fun x => (L x).length * (2 * M x + 1) +
      ((L x).length + 1) * ((encNat (b x)).length + M x + 1) ^ d)
    (Q := fun x => (L x).length * (2 * M x + 1) + ((encNat (b x)).length + M x + 1) ^ d)
    (B := fun x => 2 * (encNat (b x)).length + (L x).length * (2 * M x + 1) + 1)
    (fun x k hk => by
      have hk1 : (encNat (radixStep^[k] (0, L x)).1).length ≤ (encNat (b x)).length := by
        rw [fst_iterate_radixStep, Nat.zero_add]; exact length_encNat_mono hk
      have hlen2 := henc_step x k
      have hl2 : (radixStep^[k] (0, L x)).2.length = (L x).length := length_radixStep k 0 (L x)
      have hm2 : listMax (fun p => (encElem p).length) (radixStep^[k] (0, L x)).2 ≤ M x :=
        listMax_le fun p hp => hM x p ((mem_radixStep_iff).1 hp)
      have hpow : ((encNat (radixStep^[k] (0, L x)).1).length +
            listMax (fun p => (encElem p).length) (radixStep^[k] (0, L x)).2 + 1) ^ d ≤
          ((encNat (b x)).length + M x + 1) ^ d :=
        Nat.pow_le_pow_left (by omega) d
      have hmul := Nat.mul_le_mul_left ((L x).length + 1) hpow
      rw [hl2]
      omega)
    (fun x k hk => by
      have hk1 : (encNat (radixStep^[k] (0, L x)).1).length ≤ (encNat (b x)).length := by
        rw [fst_iterate_radixStep, Nat.zero_add]; exact length_encNat_mono hk
      have hlen2 := henc_step x k
      have hm2 : listMax (fun p => (encElem p).length) (radixStep^[k] (0, L x)).2 ≤ M x :=
        listMax_le fun p hp => hM x p ((mem_radixStep_iff).1 hp)
      have hpow : ((encNat (radixStep^[k] (0, L x)).1).length +
            listMax (fun p => (encElem p).length) (radixStep^[k] (0, L x)).2 + 1) ^ d ≤
          ((encNat (b x)).length + M x + 1) ^ d :=
        Nat.pow_le_pow_left (by omega) d
      omega)
    (fun x k hk => by
      have hk1 : (encNat (radixStep^[k] (0, L x)).1).length ≤ (encNat (b x)).length := by
        rw [fst_iterate_radixStep, Nat.zero_add]; exact length_encNat_mono hk
      have hlen2 := henc_step x k
      rw [length_encProd]
      omega)
  refine ⟨d, (ComputableInO.snd' hit).weaken ⟨8, fun x => ?_⟩ ⟨4, fun x => ?_⟩⟩
  · have h2 : ((encNat (b x)).length + 1) ^ 2 ≤ ((encNat (b x)).length + M x + 1) ^ d :=
      (Nat.pow_le_pow_left (by omega) 2).trans
        (Nat.pow_le_pow_right (by omega) (le_max_right dp 2))
    have hmul : ((encNat (b x)).length + M x + 1) ^ d ≤
        ((L x).length + 1) * ((encNat (b x)).length + M x + 1) ^ d :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h1 : (encNat (b x)).length ≤ ((encNat (b x)).length + 1) ^ 2 := by nlinarith
    have hM2 : (L x).length * (2 * M x + 1) ≤
        2 * ((L x).length + 1) * ((encNat (b x)).length + M x + 1) ^ d := by
      have hm_pow : 2 * M x + 1 ≤ 2 * ((encNat (b x)).length + M x + 1) ^ d := by
        have hle : M x + 1 ≤ ((encNat (b x)).length + M x + 1) ^ 1 := by simp
        have hle2 : ((encNat (b x)).length + M x + 1) ^ 1 ≤
            ((encNat (b x)).length + M x + 1) ^ d :=
          Nat.pow_le_pow_right (by omega) (by have : 2 ≤ d := le_max_right dp 2; omega)
        omega
      calc (L x).length * (2 * M x + 1)
          ≤ ((L x).length + 1) * (2 * ((encNat (b x)).length + M x + 1) ^ d) :=
            Nat.mul_le_mul (Nat.le_succ _) hm_pow
        _ = 2 * ((L x).length + 1) * ((encNat (b x)).length + M x + 1) ^ d := by ring
    nlinarith
  · have h1 : (encNat (b x)).length ≤ ((encNat (b x)).length + M x + 1) ^ d :=
      (by omega : (encNat (b x)).length ≤ _ + 1).trans
        (Nat.le_self_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide) (le_max_right dp 2))) _)
    have h2 : (L x).length * (2 * M x + 1) ≤ 2 * (((L x).length + 1) * (M x + 1)) := by
      calc (L x).length * (2 * M x + 1) ≤ ((L x).length + 1) * (2 * (M x + 1)) :=
            Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 2 * (((L x).length + 1) * (M x + 1)) := by ring
    nlinarith

/-- Enumerating `allMasks n` from binary `n : ℕ` runs in `O(2 ^ n * (n + 1) ^ d)` time and
space on native `MultiTapeTM`. -/
theorem computableInO_allMasks :
    ∃ d, ComputableInO allMasks encNat (encList encBits)
      (fun n => 2 ^ n * (n + 1) ^ d) (fun n => 2 ^ n * (n + 1) ^ d) := by
  have hmap (b : Bool) : ∃ d, ComputableInO (fun M : List (List Bool) => M.map (· ++ [b]))
      (encList encBits) (encList encBits)
      (fun M => (encList encBits M).length + (M.length + 1) * (listMax List.length M + 1) ^ d)
      (fun M => (encList encBits M).length + (M.length + 1) * (listMax List.length M + 1) ^ d) := by
    have hf : ComputableInPolyTime (fun bs : List Bool => bs ++ [b]) encBits encBits :=
      bitsAppend id' (const [b])
    obtain ⟨d, hm⟩ := computableInO_streamMap (fun bs : List Bool => bs ++ [b]) hf
    exact ⟨d, hm.of_enc_eq fun _ => rfl⟩
  obtain ⟨d0, hm0⟩ := hmap false
  obtain ⟨d1, hm1⟩ := hmap true
  let d := max d0 d1
  have hstep : ComputableInO maskStep (encList encBits) (encList encBits)
      (fun M => (encList encBits M).length + (M.length + 1) * (listMax List.length M + 1) ^ d)
      (fun M => (encList encBits M).length + (M.length + 1) * (listMax List.length M + 1) ^ d) := by
    have happ := (ComputableInO.of_linear (ComputableInDegree.listAppend encBits)).comp_linear
      (hm0.prod hm1)
    refine happ.weaken ⟨4, fun M => ?_⟩ ⟨4, fun M => ?_⟩
    all_goals
      dsimp only [d]
      have h0 : (M.length + 1) * (listMax List.length M + 1) ^ d0 ≤
          (M.length + 1) * (listMax List.length M + 1) ^ max d0 d1 :=
        Nat.mul_le_mul_left (M.length + 1) (Nat.pow_le_pow_right (by omega) (le_max_left d0 d1))
      have h1 : (M.length + 1) * (listMax List.length M + 1) ^ d1 ≤
          (M.length + 1) * (listMax List.length M + 1) ^ max d0 d1 :=
        Nat.mul_le_mul_left (M.length + 1) (Nat.pow_le_pow_right (by omega) (le_max_right d0 d1))
      omega
  have hlen_k : ∀ k : ℕ, ∀ bs ∈ allMasks k, bs.length = k := fun k bs hbs => by
    rw [allMasks_eq, List.mem_map] at hbs
    obtain ⟨j, _, rfl⟩ := hbs
    exact length_lowBits k j
  have henc_k : ∀ k : ℕ, (encList encBits (allMasks k)).length ≤ 2 ^ k * (2 * k + 1) := fun k => by
    calc (encList encBits (allMasks k)).length
        ≤ (allMasks k).length * (2 * k + 1) :=
          length_encList_le encBits _ (b := k) fun bs hbs => by
            simpa [encBits_apply] using (hlen_k k bs hbs).le
      _ = 2 ^ k * (2 * k + 1) := by rw [length_allMasks]
  have hiter_b : ∀ n k, k ≤ n →
      (encList encBits (allMasks k)).length +
        ((allMasks k).length + 1) * (listMax List.length (allMasks k) + 1) ^ d ≤
      2 ^ n * (2 * n + 1) + (2 ^ n + 1) * (n + 1) ^ d := fun n k hk => by
    have hlen := henc_k k
    have hm : listMax List.length (allMasks k) ≤ n :=
      listMax_le fun bs hbs => (hlen_k k bs hbs).le.trans hk
    have h2k : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk
    have hpow : (listMax List.length (allMasks k) + 1) ^ d ≤ (n + 1) ^ d :=
      Nat.pow_le_pow_left (by omega) d
    have h1 : 2 ^ k * (2 * k + 1) ≤ 2 ^ n * (2 * n + 1) := Nat.mul_le_mul h2k (by omega)
    have h2 := Nat.mul_le_mul (by omega : 2 ^ k + 1 ≤ 2 ^ n + 1) hpow
    rw [length_allMasks]
    omega
  have hit := ComputableInO.iterate (ComputableInO.id' : ComputableInO id encNat encNat _ _)
    (ComputableInO.const ([[]] : List (List Bool))) hstep
    (R := fun n => 2 ^ n * (2 * n + 1) + (2 ^ n + 1) * (n + 1) ^ d)
    (Q := fun n => 2 ^ n * (2 * n + 1) + (2 ^ n + 1) * (n + 1) ^ d)
    (B := fun n => 2 ^ n * (2 * n + 1))
    hiter_b hiter_b
    (fun n k hk => by
      change (encList encBits (allMasks k)).length ≤ 2 ^ n * (2 * n + 1)
      exact (henc_k k).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk) (by omega)))
  refine ⟨d + 4, hit.weaken ⟨16, fun n => ?_⟩ ⟨16, fun n => ?_⟩⟩
  · dsimp only
    have hlen_n := (length_encNat_le_self n).trans (Nat.le_succ n)
    have h6 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    have hpow2 : ((encNat n).length + 1) ^ 2 ≤ 4 * (n + 1) ^ 2 := by nlinarith
    have hmul : (2 ^ n + 1) * (n + 1) ^ d ≤ 2 * 2 ^ n * (n + 1) ^ d := by
      have h := Nat.mul_le_mul_right ((n + 1) ^ d) (by omega : 2 ^ n + 1 ≤ 2 * 2 ^ n)
      simpa [Nat.mul_assoc] using h
    have hp1 : (n + 1) ^ 1 ≤ (n + 1) ^ (d + 3) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ (d + 3) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hp3 : (n + 1) ^ d ≤ (n + 1) ^ (d + 3) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hinner : 2 ^ n * (2 * n + 1) + (2 ^ n + 1) * (n + 1) ^ d +
          2 ^ n * (2 * n + 1) + ((encNat n).length + 1) ^ 2 ≤
        10 * (2 ^ n * (n + 1) ^ (d + 3)) := by
      have h2x : 2 * n + 1 ≤ 2 * (n + 1) := by omega
      nlinarith
    have hstep1 : (n + 1) * (2 ^ n * (2 * n + 1) + (2 ^ n + 1) * (n + 1) ^ d +
          2 ^ n * (2 * n + 1) + ((encNat n).length + 1) ^ 2) ≤
        10 * (2 ^ n * (n + 1) ^ (d + 4)) := by
      calc _ ≤ (n + 1) * (10 * (2 ^ n * (n + 1) ^ (d + 3))) := Nat.mul_le_mul_left _ hinner
        _ = 10 * (2 ^ n * (n + 1) ^ (d + 4)) := by ring
    have hn_le : (encNat n).length ≤ 2 ^ n * (n + 1) ^ (d + 4) := by
      have : n + 1 ≤ (n + 1) ^ (d + 4) := Nat.le_self_pow (by omega) _
      nlinarith
    omega
  · dsimp only
    have hlen_n := (length_encNat_le_self n).trans (Nat.le_succ n)
    have h6 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    have hpd : (n + 1) ^ d ≤ (n + 1) ^ (d + 4) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hp1 : n + 1 ≤ (n + 1) ^ (d + 4) := Nat.le_self_pow (by omega) _
    have hmul1 : 2 ^ n * (2 * n + 1) ≤ 2 * (2 ^ n * (n + 1) ^ (d + 4)) := by nlinarith
    have hmul2 : (2 ^ n + 1) * (n + 1) ^ d ≤ 2 * (2 ^ n * (n + 1) ^ (d + 4)) := by nlinarith
    have hn_le : (encNat n).length ≤ 2 ^ n * (n + 1) ^ (d + 4) := by nlinarith
    omega

/-! ### 6. Batched index and key gather via tagged LSB radix sort -/

section Gather

/-- Payload carried by each tagged item during `gatherByKey`: distinguishes data entries
(`isQuery = false`, tag `2 * idx`) from query entries (`isQuery = true`, tag `2 * idx + 1`). -/
private structure GatherPayload (α : Type*) where
  isQuery : Bool
  idx : ℕ
  val : α
  pos : ℕ
  deriving DecidableEq

private def encGatherPayload {α : Type} (encα : α ↪ List Bool) :
    GatherPayload α ↪ List Bool where
  toFun p :=
    encProd encBool (encProd encNat (encProd encα encNat)) (p.isQuery, (p.idx, (p.val, p.pos)))
  inj' := by
    rintro ⟨q1, i1, v1, p1⟩ ⟨q2, i2, v2, p2⟩ h
    have h' := (encProd encBool (encProd encNat (encProd encα encNat))).injective h
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl, rfl⟩
    rfl

private theorem encGatherPayload_apply {α : Type} (encα : α ↪ List Bool) (p : GatherPayload α) :
    encGatherPayload encα p =
      encProd encBool (encProd encNat (encProd encα encNat)) (p.isQuery, (p.idx, (p.val, p.pos))) :=
  rfl

private theorem length_encGatherPayload_le {α : Type} (encα : α ↪ List Bool)
    (p : GatherPayload α) :
    (encGatherPayload encα p).length ≤
      2 * (encNat p.idx).length + 2 * (encα p.val).length + (encNat p.pos).length + 7 := by
  rw [encGatherPayload_apply, length_encProd, length_encProd, length_encProd]
  have hb := encBool_length_le_two p.isQuery
  dsimp only
  omega

/-- Streaming scan state for resolving query items against preceding data items in `gatherByKey`.
-/
private structure GatherScanState (α : Type*) where
  hasVal : Bool
  curIdx : ℕ
  curVal : α
  deriving DecidableEq

private def encGatherScanState {α : Type} (encα : α ↪ List Bool) :
    GatherScanState α ↪ List Bool where
  toFun s := encProd encBool (encProd encNat encα) (s.hasVal, (s.curIdx, s.curVal))
  inj' := by
    rintro ⟨h1, i1, v1⟩ ⟨h2, i2, v2⟩ h
    have h' := (encProd encBool (encProd encNat encα)).injective h
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl⟩
    rfl

private theorem encGatherScanState_apply {α : Type} (encα : α ↪ List Bool)
    (s : GatherScanState α) :
    encGatherScanState encα s =
      encProd encBool (encProd encNat encα) (s.hasVal, (s.curIdx, s.curVal)) :=
  rfl

private theorem length_encGatherScanState_le {α : Type} (encα : α ↪ List Bool)
    (s : GatherScanState α) :
    (encGatherScanState encα s).length ≤
      2 * (encNat s.curIdx).length + (encα s.curVal).length + 6 := by
  rw [encGatherScanState_apply, length_encProd, length_encProd]
  have hb := encBool_length_le_two s.hasVal
  dsimp only
  omega

/-- Tag query indices with odd keys `true :: Nat.bits idx` (`2 * idx + 1`) and their sequential
positions starting at `pos`. -/
private def tagQueriesFrom {α : Type*} (default : α) :
    ℕ → List ℕ → List (List Bool × GatherPayload α)
  | _, [] => []
  | pos, idx :: rest =>
    (true :: Nat.bits idx, ⟨true, idx, default, pos⟩) :: tagQueriesFrom default (pos + 1) rest

/-- Pair each entry of a list with its sequential index starting at `pos`. -/
private def indexEntriesFrom {α : Type*} : ℕ → List α → List (ℕ × α)
  | _, [] => []
  | pos, v :: rest => (pos, v) :: indexEntriesFrom (pos + 1) rest

private def gatherScanNext {α : Type*} (st : GatherScanState α)
    (item : List Bool × GatherPayload α) : GatherScanState α :=
  let p := item.2
  if p.isQuery then st else ⟨true, p.idx, p.val⟩

private def gatherScanEmit {α : Type*} (default : α) (st : GatherScanState α)
    (item : List Bool × GatherPayload α) : List (List Bool × α) :=
  let p := item.2
  if p.isQuery then
    [(Nat.bits p.pos, if st.hasVal && (st.curIdx == p.idx) then st.curVal else default)]
  else
    []

private def gatherScan {α : Type*} (default : α) :
    GatherScanState α → List (List Bool × GatherPayload α) → List (List Bool × α)
  | _, [] => []
  | st, item :: rest =>
    gatherScanEmit default st item ++ gatherScan default (gatherScanNext st item) rest

private def gatherAnswered {α : Type*} (b : ℕ) (default : α) (data : List (ℕ × α))
    (queries : List ℕ) : List (List Bool × α) :=
  let dataItems : List (List Bool × GatherPayload α) :=
    data.map fun p => (false :: Nat.bits p.1, ⟨false, p.1, p.2, 0⟩)
  let queryItems := tagQueriesFrom default 0 queries
  gatherScan default ⟨false, 0, default⟩ (radixSortLSB (b + 1) (dataItems ++ queryItems))

/-- Keyed batched lookup via LSB radix sort (tags `2 * idx` for data, `2 * idx + 1` for queries)
followed by a single streaming scan and position re-sort. When `data` has unique keys `< 2 ^ b`
and every query index is `< 2 ^ b`, returns the looked-up value for each query in query order
(falling back to `default` for missing keys). -/
def gatherByKey {α : Type*} (b : ℕ) (default : α) (data : List (ℕ × α))
    (queries : List ℕ) : List α :=
  (radixSortLSB queries.length.size (gatherAnswered b default data queries)).map Prod.snd

/-- Indexed array gather via `gatherByKey`: looks up `table.getD idx default` for every
`idx ∈ queries` in quasi-linear native `MultiTapeTM` time when `table.length ≤ 2 ^ b` and every
`idx ∈ queries` satisfies `idx < 2 ^ b`. -/
def gatherByIndex {α : Type*} (b : ℕ) (default : α) (table : List α)
    (queries : List ℕ) : List α :=
  gatherByKey b default (indexEntriesFrom 0 table) queries

/-! #### Functional correctness (`gatherByKey_eq`, `gatherByIndex_eq`) -/

private theorem fst_mem_of_mem_zipIdx {α : Type*} {l : List α} {k : ℕ} {p : α × ℕ}
    (hp : p ∈ l.zipIdx k) : p.1 ∈ l := by
  induction l generalizing k with
  | nil => simp at hp
  | cons a t ih =>
    simp only [List.zipIdx_cons, List.mem_cons] at hp ⊢
    rcases hp with rfl | hp'
    · exact Or.inl rfl
    · exact Or.inr (ih hp')

private theorem length_tagQueriesFrom {α : Type*} (default : α) (pos : ℕ) (queries : List ℕ) :
    (tagQueriesFrom default pos queries).length = queries.length := by
  induction queries generalizing pos with
  | nil => rfl
  | cons _ _ ih => simp only [tagQueriesFrom, List.length_cons, ih]

private theorem tagQueriesFrom_eq_map_zipIdx {α : Type*} (default : α) (pos : ℕ)
    (queries : List ℕ) :
    tagQueriesFrom default pos queries =
      (queries.zipIdx pos).map fun q => (true :: Nat.bits q.1, ⟨true, q.1, default, q.2⟩) := by
  induction queries generalizing pos with
  | nil => rfl
  | cons idx rest ih =>
    simp only [tagQueriesFrom, List.zipIdx_cons, List.map_cons, ih]

private theorem length_indexEntriesFrom {α : Type*} (pos : ℕ) (table : List α) :
    (indexEntriesFrom pos table).length = table.length := by
  induction table generalizing pos with
  | nil => rfl
  | cons _ _ ih => simp only [indexEntriesFrom, List.length_cons, ih]

private theorem indexEntriesFrom_eq_zipIdx {α : Type*} (pos : ℕ) (table : List α) :
    indexEntriesFrom pos table = (table.zipIdx pos).map Prod.swap := by
  induction table generalizing pos with
  | nil => rfl
  | cons v rest ih =>
    simp only [indexEntriesFrom, List.zipIdx_cons, List.map_cons, Prod.swap_prod_mk, ih]

private theorem gatherScan_append {α : Type*} (default : α) (st : GatherScanState α)
    (l₁ l₂ : List (List Bool × GatherPayload α)) :
    gatherScan default st (l₁ ++ l₂) =
      gatherScan default st l₁ ++ gatherScan default (l₁.foldl gatherScanNext st) l₂ := by
  induction l₁ generalizing st with
  | nil => simp [gatherScan]
  | cons a t ih =>
    simp only [List.cons_append, gatherScan, List.foldl_cons, ih, List.append_assoc]

private theorem gatherScan_queries {α : Type*} (default : α) (st : GatherScanState α)
    (i : ℕ) (qs : List (List Bool × GatherPayload α))
    (hqs : ∀ item ∈ qs, item.2.isQuery = true ∧ item.2.idx = i) :
    qs.foldl gatherScanNext st = st ∧
      gatherScan default st qs =
        qs.map fun item =>
          (Nat.bits item.2.pos, if st.hasVal && (st.curIdx == i) then st.curVal else default) := by
  induction qs with
  | nil => simp [gatherScan]
  | cons a t ih =>
    obtain ⟨hq, hi⟩ := hqs a (List.mem_cons_self ..)
    have ht := ih fun item hmem => hqs item (List.mem_cons_of_mem _ hmem)
    have hnext : gatherScanNext st a = st := by simp [gatherScanNext, hq]
    have hemit : gatherScanEmit default st a =
        [(Nat.bits a.2.pos, if st.hasVal && (st.curIdx == i) then st.curVal else default)] := by
      simp [gatherScanEmit, hq, hi]
    refine ⟨?_, ?_⟩
    · simp only [List.foldl_cons, hnext, ht.1]
    · simp only [gatherScan, hemit, hnext, List.singleton_append, List.map_cons, ht.2]

private theorem filter_unique_of_nodup_fst {α : Type*} (data : List (ℕ × α))
    (hnodup : (data.map Prod.fst).Nodup) (i : ℕ) :
    (data.find? fun p => p.1 == i) = none ∧ data.filter (fun p => p.1 == i) = [] ∨
      ∃ v, (data.find? fun p => p.1 == i) = some (i, v) ∧
        data.filter (fun p => p.1 == i) = [(i, v)] := by
  induction data with
  | nil => left; simp
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup_tl⟩ := hnodup
    rcases hd with ⟨k, v⟩
    by_cases hki : k = i
    · subst hki
      right
      refine ⟨v, ?_, ?_⟩
      · simp
      · have htl_nil : tl.filter (fun p => p.1 == k) = [] :=
          List.filter_eq_nil_iff.2 fun p hp => by
            simp only [beq_iff_eq]
            intro hpk
            exact hnotmem (List.mem_map.2 ⟨p, hp, hpk⟩)
        simp [htl_nil]
    · have hbeq : (k == i) = false := beq_false_of_ne hki
      simp only [List.find?_cons, hbeq, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact ih hnodup_tl

private theorem range_two_mul_eq_flatMap (N : ℕ) :
    List.range (2 * N) = (List.range N).flatMap fun i => [2 * i, 2 * i + 1] := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, List.range_succ, List.range_succ, ih,
      List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    rfl

/-- Correctness of `gatherByKey`: when `data` has unique keys `< 2 ^ b` and every query index is
`< 2 ^ b`, `gatherByKey` returns the lookup value for each query in query order (with `default`
for missing keys). -/
theorem gatherByKey_eq {α : Type*} (b : ℕ) (default : α) (data : List (ℕ × α))
    (queries : List ℕ) (hnodup : (data.map Prod.fst).Nodup)
    (hd : ∀ p ∈ data, p.1 < 2 ^ b) (hq : ∀ idx ∈ queries, idx < 2 ^ b) :
    gatherByKey b default data queries =
      queries.map fun idx => (data.find? fun p => p.1 == idx).elim default Prod.snd := by
  let lookup (idx : ℕ) : α := (data.find? fun p => p.1 == idx).elim default Prod.snd
  let dataItems : List (List Bool × GatherPayload α) :=
    data.map fun p => (false :: Nat.bits p.1, ⟨false, p.1, p.2, 0⟩)
  let queryItems := tagQueriesFrom default 0 queries
  let bucketD (i : ℕ) : List (List Bool × GatherPayload α) :=
    (data.filter fun p => p.1 == i).map fun p => (false :: Nat.bits p.1, ⟨false, p.1, p.2, 0⟩)
  let bucketQ (i : ℕ) := queryItems.filter fun item => item.2.idx == i
  have hdata_bucket : ∀ k < 2 ^ (b + 1),
      dataItems.filter (fun item => evalBits (b + 1) item.1 == k) =
        if k % 2 = 0 then bucketD (k / 2) else [] := by
    intro k _
    dsimp only [dataItems, bucketD]
    rw [List.filter_map]
    by_cases heven : k % 2 = 0
    · simp only [heven, ↓reduceIte]
      congr 1
      refine List.filter_congr fun p hp => ?_
      dsimp only [Function.comp_apply]
      rw [evalBits_cons, evalBits_bits b p.1 (hd p hp), Bool.eq_iff_iff]
      simp only [Bool.toNat_false, add_zero, beq_iff_eq]
      constructor <;> intro h <;> omega
    · simp only [heven, ↓reduceIte]
      rw [List.map_eq_nil_iff]
      refine List.filter_eq_nil_iff.2 fun p hp => ?_
      dsimp only [Function.comp_apply]
      rw [evalBits_cons, evalBits_bits b p.1 (hd p hp)]
      simp only [Bool.toNat_false, add_zero, beq_iff_eq]
      omega
  have hquery_mem_lt : ∀ item ∈ queryItems, item.2.idx < 2 ^ b ∧
      item.1 = true :: Nat.bits item.2.idx ∧ item.2.isQuery = true := by
    intro item hmem
    rw [show queryItems = (queries.zipIdx 0).map fun q =>
      (true :: Nat.bits q.1, ⟨true, q.1, default, q.2⟩) from
      tagQueriesFrom_eq_map_zipIdx default 0 queries, List.mem_map] at hmem
    obtain ⟨⟨idx, pos⟩, hzip, rfl⟩ := hmem
    exact ⟨hq idx (fst_mem_of_mem_zipIdx hzip), rfl, rfl⟩
  have hquery_bucket : ∀ k < 2 ^ (b + 1),
      queryItems.filter (fun item => evalBits (b + 1) item.1 == k) =
        if k % 2 = 1 then bucketQ (k / 2) else [] := by
    intro k _
    dsimp only [bucketQ]
    by_cases hodd : k % 2 = 1
    · simp only [hodd, ↓reduceIte]
      refine List.filter_congr fun item hmem => ?_
      obtain ⟨hlt, hkey, _⟩ := hquery_mem_lt item hmem
      rw [hkey, evalBits_cons, evalBits_bits b item.2.idx hlt, Bool.eq_iff_iff]
      simp only [Bool.toNat_true, beq_iff_eq]
      constructor <;> intro h <;> omega
    · simp only [hodd, ↓reduceIte]
      refine List.filter_eq_nil_iff.2 fun item hmem => ?_
      obtain ⟨hlt, hkey, _⟩ := hquery_mem_lt item hmem
      rw [hkey, evalBits_cons, evalBits_bits b item.2.idx hlt]
      simp only [Bool.toNat_true, beq_iff_eq]
      omega
  have hsorted : radixSortLSB (b + 1) (dataItems ++ queryItems) =
      (List.range (2 ^ b)).flatMap fun i => bucketD i ++ bucketQ i := by
    rw [radixSortLSB_eq, pow_succ', range_two_mul_eq_flatMap, List.flatMap_assoc]
    refine List.flatMap_congr fun i hi => ?_
    have hi_lt : i < 2 ^ b := List.mem_range.1 hi
    have h2i : 2 * i < 2 ^ (b + 1) := by rw [pow_succ']; omega
    have h2i1 : 2 * i + 1 < 2 ^ (b + 1) := by rw [pow_succ']; omega
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
      hdata_bucket (2 * i) h2i, hquery_bucket (2 * i) h2i,
      hdata_bucket (2 * i + 1) h2i1, hquery_bucket (2 * i + 1) h2i1]
    have h1 : (2 * i) % 2 = 0 := by omega
    have h4 : (2 * i + 1) % 2 = 1 := by omega
    have h5 : (2 * i) / 2 = i := by omega
    have h6 : (2 * i + 1) / 2 = i := by omega
    simp only [h1, h4, h5, h6, ↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero,
      List.append_nil, List.nil_append]
  have hscan_prefix : ∀ K,
      let stK := ((List.range K).flatMap fun i => bucketD i ++ bucketQ i).foldl
        gatherScanNext ⟨false, 0, default⟩
      (stK.hasVal = true → stK.curIdx < K) ∧
      gatherScan default ⟨false, 0, default⟩
        ((List.range K).flatMap fun i => bucketD i ++ bucketQ i) =
      (List.range K).flatMap fun i =>
        (bucketQ i).map fun item => (Nat.bits item.2.pos, lookup i) := by
    intro K
    induction K with
    | zero => simp [gatherScan]
    | succ K ih =>
      obtain ⟨hstK, hscanK⟩ := ih
      set stK := ((List.range K).flatMap fun i => bucketD i ++ bucketQ i).foldl
        gatherScanNext ⟨false, 0, default⟩
      have hqsK := gatherScan_queries default ((bucketD K).foldl gatherScanNext stK) K (bucketQ K)
        fun item hmem => by
          have hmem' := List.mem_filter.1 hmem
          exact ⟨(hquery_mem_lt item hmem'.1).2.2, eq_of_beq hmem'.2⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
        List.flatMap_singleton, List.foldl_append, List.foldl_append, gatherScan_append, hscanK,
        gatherScan_append]
      dsimp only at hstK ⊢
      change ((((bucketQ K).foldl gatherScanNext ((bucketD K).foldl gatherScanNext stK)).hasVal =
        true → ((bucketQ K).foldl gatherScanNext ((bucketD K).foldl gatherScanNext stK)).curIdx <
          K + 1) ∧ _)
      rw [hqsK.1, hqsK.2]
      rcases filter_unique_of_nodup_fst data hnodup K with ⟨hfind, hnil⟩ | ⟨v, hfind, hsingle⟩
      · have hd_nil : bucketD K = [] := by simp [bucketD, hnil]
        have hlu : lookup K = default := by simp [lookup, hfind]
        have hfalse : (stK.hasVal && (stK.curIdx == K)) = false := by
          cases hh : stK.hasVal
          · rfl
          · have hlt : stK.curIdx < K := hstK hh
            have hne : stK.curIdx ≠ K := Nat.ne_of_lt hlt
            simp [hne]
        refine ⟨fun hh => by
          rw [hd_nil, List.foldl_nil] at hh ⊢
          exact (hstK hh).trans (Nat.lt_succ_self K), ?_⟩
        rw [hd_nil, List.foldl_nil, gatherScan, List.nil_append, hfalse, hlu]
        simp
      · have hd_s : bucketD K = [(false :: Nat.bits K, ⟨false, K, v, 0⟩)] := by
          simp [bucketD, hsingle]
        have hlu : lookup K = v := by simp [lookup, hfind]
        have hst' : (bucketD K).foldl gatherScanNext stK = ⟨true, K, v⟩ := by
          rw [hd_s]; simp [gatherScanNext]
        have hscan_d : gatherScan default stK (bucketD K) = [] := by
          rw [hd_s]; simp [gatherScan, gatherScanEmit]
        refine ⟨fun _ => by rw [hst']; exact Nat.lt_succ_self K, ?_⟩
        rw [hscan_d, List.nil_append, hst', hlu]
        simp
  have hanswered : gatherScan default ⟨false, 0, default⟩
      (radixSortLSB (b + 1) (dataItems ++ queryItems)) =
      (List.range (2 ^ b)).flatMap fun i =>
        (bucketQ i).map fun item => (Nat.bits item.2.pos, lookup i) := by
    rw [hsorted]
    exact (hscan_prefix (2 ^ b)).2
  set answered := gatherScan default ⟨false, 0, default⟩
      (radixSortLSB (b + 1) (dataItems ++ queryItems))
  have hfilter_ans : ∀ pos < 2 ^ queries.length.size,
      answered.filter (fun p => evalBits queries.length.size p.1 == pos) =
        if hpos : pos < queries.length then
          [(Nat.bits pos, lookup (queries[pos]'hpos))]
        else [] := by
    intro pos _
    rw [hanswered, List.filter_flatMap]
    have hbucket_pos : ∀ i < 2 ^ b,
        ((bucketQ i).map fun item => (Nat.bits item.2.pos, lookup i)).filter
          (fun p => evalBits queries.length.size p.1 == pos) =
        if hpos : pos < queries.length ∧ queries[pos]? = some i then
          [(Nat.bits pos, lookup i)]
        else [] := by
      intro i _
      dsimp only [bucketQ]
      rw [show queryItems = (queries.zipIdx 0).map fun q =>
        (true :: Nat.bits q.1, ⟨true, q.1, default, q.2⟩) from
        tagQueriesFrom_eq_map_zipIdx default 0 queries]
      rw [List.filter_map, List.filter_map, List.filter_map, List.map_map]
      have hzip_filter : ((queries.zipIdx 0).filter (fun q => q.1 == i)).filter
          (fun q => q.2 == pos) =
          if hpos : pos < queries.length ∧ queries[pos]? = some i then [(i, pos)] else [] := by
        have hsub : (queries.zipIdx 0).filter (fun q => q.2 == pos) =
            if hpos : pos < queries.length then [(queries[pos]'hpos, pos)] else [] := by
          have hzi : queries.zipIdx 0 =
              (List.range queries.length).map fun j => (queries.getD j 0, j) := by
            refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
            simp only [List.getElem_zipIdx, Nat.zero_add, List.getElem_map, List.getElem_range]
            have hjq : j < queries.length := by simpa using hj1
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjq, Option.getD_some]
          rw [hzi, List.filter_map]
          by_cases hpos : pos < queries.length
          · simp only [hpos, ↓reduceDIte]
            have hr := list_range_filter_unique hpos (fun j => j == pos) (by simp)
              (fun j _ hne => beq_false_of_ne hne)
            have hfc : (List.range queries.length).filter
                ((fun q : ℕ × ℕ => q.2 == pos) ∘ fun j => (queries.getD j 0, j)) = [pos] := by
              simpa only [Function.comp_def] using hr
            rw [hfc, List.map_singleton, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hpos, Option.getD_some]
          · simp only [hpos, ↓reduceDIte, List.map_eq_nil_iff]
            refine List.filter_eq_nil_iff.2 fun j hj => ?_
            have hjl := List.mem_range.1 hj
            simp only [Function.comp_apply, beq_iff_eq]
            omega
        rw [List.filter_filter, show (fun q : ℕ × ℕ => (q.2 == pos) && (q.1 == i)) =
          fun q => (q.1 == i) && (q.2 == pos) from funext fun _ => Bool.and_comm _ _,
          ← List.filter_filter, hsub]
        by_cases hpos : pos < queries.length
        · simp only [hpos, ↓reduceDIte, List.filter_cons, List.filter_nil,
            List.getElem?_eq_getElem hpos]
          by_cases heq : queries[pos] = i
          · simp [heq]
          · have hne : (queries[pos] == i) = false := beq_false_of_ne heq
            simp [hne, heq]
        · simp [hpos]
      have hcomm : (((queries.zipIdx 0).filter
          ((fun item : List Bool × GatherPayload α => item.2.idx == i) ∘
            fun q => (true :: Nat.bits q.1, ⟨true, q.1, default, q.2⟩))).filter
          (((fun p => evalBits queries.length.size p.1 == pos) ∘
            fun item : List Bool × GatherPayload α => (Nat.bits item.2.pos, lookup i)) ∘
            fun q => (true :: Nat.bits q.1, ⟨true, q.1, default, q.2⟩))) =
          ((queries.zipIdx 0).filter (fun q => q.1 == i)).filter (fun q => q.2 == pos) := by
        rw [List.filter_filter, List.filter_filter]
        refine List.filter_congr fun q hqmem => ?_
        have hqpos : q.2 < queries.length := by
          have := List.snd_lt_of_mem_zipIdx hqmem; omega
        simp only [Function.comp_apply,
          evalBits_bits queries.length.size q.2 (hqpos.trans (Nat.lt_size_self _))]
      rw [hcomm, hzip_filter]
      split_ifs <;> simp
    by_cases hpos : pos < queries.length
    · simp only [hpos, ↓reduceDIte]
      have hq_lt : queries[pos] < 2 ^ b := hq _ (List.getElem_mem hpos)
      have hsplit : List.range (2 ^ b) =
          List.range (queries[pos]) ++
            ([queries[pos]] ++ (List.range (2 ^ b - queries[pos] - 1)).map
              (· + (queries[pos] + 1))) := by
        conv_lhs => rw [show 2 ^ b = queries[pos] + (1 + (2 ^ b - queries[pos] - 1)) by omega,
          List.range_add]
        congr 1
        rw [List.range_add, List.map_append, List.range_one, List.map_singleton, Nat.add_zero,
          List.singleton_append, List.map_map]
        congr 2; funext a; dsimp only [Function.comp_apply]; omega
      rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
      have hleft : (List.range (queries[pos])).flatMap (fun i =>
          ((bucketQ i).map fun item => (Nat.bits item.2.pos, lookup i)).filter
            (fun p => evalBits queries.length.size p.1 == pos)) = [] :=
        List.flatMap_eq_nil_iff.2 fun i hi => by
          have hilt := List.mem_range.1 hi
          rw [hbucket_pos i (hilt.trans hq_lt)]
          simp [List.getElem?_eq_getElem hpos, Nat.ne_of_gt hilt]
      have hright : ((List.range (2 ^ b - queries[pos] - 1)).map (· + (queries[pos] + 1))).flatMap
          (fun i => ((bucketQ i).map fun item => (Nat.bits item.2.pos, lookup i)).filter
            (fun p => evalBits queries.length.size p.1 == pos)) = [] :=
        List.flatMap_eq_nil_iff.2 fun i hi => by
          rw [List.mem_map] at hi
          obtain ⟨t, ht, rfl⟩ := hi
          have htlt := List.mem_range.1 ht
          rw [hbucket_pos _ (by omega)]
          simp [List.getElem?_eq_getElem hpos, show queries[pos] ≠ t + (queries[pos] + 1) by omega]
      rw [hleft, hright, hbucket_pos _ hq_lt, List.nil_append, List.append_nil,
        dite_eq_left ⟨hpos, List.getElem?_eq_getElem hpos⟩]
    · simp only [hpos, ↓reduceDIte]
      refine List.flatMap_eq_nil_iff.2 fun i hi => ?_
      rw [hbucket_pos i (List.mem_range.1 hi)]
      simp [hpos]
  change ((radixSortLSB queries.length.size answered).map Prod.snd) = queries.map lookup
  rw [radixSortLSB_eq]
  have hrange_split : List.range (2 ^ queries.length.size) =
      List.range queries.length ++
        (List.range (2 ^ queries.length.size - queries.length)).map (· + queries.length) := by
    have hlt := Nat.lt_size_self queries.length
    conv_lhs => rw [show 2 ^ queries.length.size =
      queries.length + (2 ^ queries.length.size - queries.length) by omega, List.range_add]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    omega
  rw [hrange_split, List.flatMap_append]
  have htail : ((List.range (2 ^ queries.length.size - queries.length)).map
      (· + queries.length)).flatMap
      (fun pos => answered.filter (fun p => evalBits queries.length.size p.1 == pos)) = [] :=
    List.flatMap_eq_nil_iff.2 fun pos hpos => by
      rw [List.mem_map] at hpos
      obtain ⟨t, ht, rfl⟩ := hpos
      have htlt := List.mem_range.1 ht
      rw [hfilter_ans _ (by omega)]
      simp [show ¬ t + queries.length < queries.length by omega]
  rw [htail, List.append_nil]
  have hmain' : ((List.range queries.length).flatMap
      (fun pos => answered.filter
        (fun p => evalBits queries.length.size p.1 == pos))).map Prod.snd =
      queries.map lookup := by
    have hfg : (List.range queries.length).flatMap
        (fun pos => answered.filter (fun p => evalBits queries.length.size p.1 == pos)) =
        (List.range queries.length).flatMap
          fun pos => [(Nat.bits pos, lookup (queries.getD pos 0))] :=
      List.flatMap_congr fun pos hpos => by
        have hpl := List.mem_range.1 hpos
        rw [hfilter_ans pos (hpl.trans (Nat.lt_size_self _)), dite_eq_left hpl,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpl, Option.getD_some]
    have hflat_map : ∀ (l : List ℕ) (f : ℕ → List Bool × α),
        (l.flatMap fun x => [f x]) = l.map f := fun l f => by
      induction l with | nil => rfl | cons _ _ ih => simp [ih]
    rw [hfg, hflat_map, List.map_map]
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    have hjq : j < queries.length := by simpa using hj2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjq, Option.getD_some]
  exact hmain'

/-- Correctness of `gatherByIndex`: when `table.length ≤ 2 ^ b` and every query index is `< 2 ^ b`,
`gatherByIndex b default table queries = queries.map (fun idx => table.getD idx default)`. -/
theorem gatherByIndex_eq {α : Type*} (b : ℕ) (default : α) (table : List α) (queries : List ℕ)
    (ht : table.length ≤ 2 ^ b) (hq : ∀ idx ∈ queries, idx < 2 ^ b) :
    gatherByIndex b default table queries = queries.map fun idx => table.getD idx default := by
  unfold gatherByIndex
  have hfst : ((indexEntriesFrom 0 table).map Prod.fst) = List.range table.length := by
    rw [indexEntriesFrom_eq_zipIdx, List.map_map]
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp
  have hnodup : ((indexEntriesFrom 0 table).map Prod.fst).Nodup := by
    rw [hfst]; exact List.nodup_range
  have hd : ∀ p ∈ indexEntriesFrom 0 table, p.1 < 2 ^ b := fun p hp => by
    have hmem : p.1 ∈ List.range table.length := by
      rw [← hfst]; exact List.mem_map.2 ⟨p, hp, rfl⟩
    exact (List.mem_range.1 hmem).trans_le ht
  rw [gatherByKey_eq b default _ queries hnodup hd hq]
  refine List.map_congr_left fun idx _ => ?_
  have hfind_gen : ∀ (k : ℕ) (l : List α) (t : ℕ),
      ((indexEntriesFrom k l).find? fun p => p.1 == t) =
        if h : k ≤ t ∧ t - k < l.length then some (t, l[t - k]'h.2) else none := by
    intro k l
    induction l generalizing k with
    | nil => intro t; simp [indexEntriesFrom]
    | cons v vs ih =>
      intro t
      simp only [indexEntriesFrom, List.find?_cons]
      by_cases hkt : k = t
      · subst hkt
        simp
      · have hne : (k == t) = false := beq_false_of_ne hkt
        simp only [hne, ih (k + 1) t]
        by_cases hcond : k + 1 ≤ t ∧ t - (k + 1) < vs.length
        · have hcond' : k ≤ t ∧ t - k < (v :: vs).length := by simp; omega
          rw [dite_eq_left hcond, dite_eq_left hcond']
          congr 2
          have hsub : t - k = (t - (k + 1)) + 1 := by omega
          simp [hsub]
        · have hcond' : ¬ (k ≤ t ∧ t - k < (v :: vs).length) := by simp; omega
          rw [dite_eq_right hcond, dite_eq_right hcond']
  rw [hfind_gen 0 table idx]
  by_cases hlt : idx < table.length
  · have hcond : 0 ≤ idx ∧ idx - 0 < table.length := ⟨Nat.zero_le _, by simpa using hlt⟩
    rw [dite_eq_left hcond]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  · have hcond : ¬ (0 ≤ idx ∧ idx - 0 < table.length) := by omega
    rw [dite_eq_right hcond]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]

/-! #### Native `MultiTapeTM` complexity (`computableInO_gatherByKey` & `..._gatherByIndex`) -/

private theorem gatherPayload_unpack_poly {α : Type} (encα : α ↪ List Bool) :
    ComputableInPolyTime (fun p : GatherPayload α => (p.isQuery, (p.idx, (p.val, p.pos))))
      (encGatherPayload encα) (encProd encBool (encProd encNat (encProd encα encNat))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem gatherPayload_isQuery_poly {α : Type} (encα : α ↪ List Bool) :
    ComputableInPolyTime (fun p : GatherPayload α => p.isQuery) (encGatherPayload encα) encBool :=
  (fst encBool (encProd encNat (encProd encα encNat))).comp (gatherPayload_unpack_poly encα)

private theorem gatherPayload_idx_poly {α : Type} (encα : α ↪ List Bool) :
    ComputableInPolyTime (fun p : GatherPayload α => p.idx) (encGatherPayload encα) encNat :=
  ((fst encNat (encProd encα encNat)).comp
    (snd encBool (encProd encNat (encProd encα encNat)))).comp (gatherPayload_unpack_poly encα)

private theorem gatherPayload_val_poly {α : Type} (encα : α ↪ List Bool) :
    ComputableInPolyTime (fun p : GatherPayload α => p.val) (encGatherPayload encα) encα :=
  ((fst encα encNat).comp ((snd encNat (encProd encα encNat)).comp
    (snd encBool (encProd encNat (encProd encα encNat))))).comp (gatherPayload_unpack_poly encα)

private theorem gatherPayload_pos_poly {α : Type} (encα : α ↪ List Bool) :
    ComputableInPolyTime (fun p : GatherPayload α => p.pos) (encGatherPayload encα) encNat :=
  ((snd encα encNat).comp ((snd encNat (encProd encα encNat)).comp
    (snd encBool (encProd encNat (encProd encα encNat))))).comp (gatherPayload_unpack_poly encα)

private theorem gatherPayload_mk_poly {α β : Type} {encIn : β ↪ List Bool} {encα : α ↪ List Bool}
    {fq : β → Bool} {fi : β → ℕ} {fv : β → α} {fp : β → ℕ}
    (hq : ComputableInPolyTime fq encIn encBool)
    (hi : ComputableInPolyTime fi encIn encNat)
    (hv : ComputableInPolyTime fv encIn encα)
    (hp : ComputableInPolyTime fp encIn encNat) :
    ComputableInPolyTime (fun x => (⟨fq x, fi x, fv x, fp x⟩ : GatherPayload α))
      encIn (encGatherPayload encα) :=
  (hq.prod (hi.prod (hv.prod hp))).of_enc_eq fun _ => rfl

private theorem gatherScanState_unpack_poly {α : Type} (encα : α ↪ List Bool) :
    ComputableInPolyTime (fun s : GatherScanState α => (s.hasVal, (s.curIdx, s.curVal)))
      (encGatherScanState encα) (encProd encBool (encProd encNat encα)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem gatherScanState_hasVal_poly {α : Type} (encα : α ↪ List Bool) :
    ComputableInPolyTime (fun s : GatherScanState α => s.hasVal)
      (encGatherScanState encα) encBool :=
  (fst encBool (encProd encNat encα)).comp (gatherScanState_unpack_poly encα)

private theorem gatherScanState_curIdx_poly {α : Type} (encα : α ↪ List Bool) :
    ComputableInPolyTime (fun s : GatherScanState α => s.curIdx)
      (encGatherScanState encα) encNat :=
  ((fst encNat encα).comp (snd encBool (encProd encNat encα))).comp
    (gatherScanState_unpack_poly encα)

private theorem gatherScanState_curVal_poly {α : Type} (encα : α ↪ List Bool) :
    ComputableInPolyTime (fun s : GatherScanState α => s.curVal)
      (encGatherScanState encα) encα :=
  ((snd encNat encα).comp (snd encBool (encProd encNat encα))).comp
    (gatherScanState_unpack_poly encα)

private theorem gatherScanState_mk_poly {α β : Type} {encIn : β ↪ List Bool}
    {encα : α ↪ List Bool} {fh : β → Bool} {fi : β → ℕ} {fv : β → α}
    (hh : ComputableInPolyTime fh encIn encBool)
    (hi : ComputableInPolyTime fi encIn encNat)
    (hv : ComputableInPolyTime fv encIn encα) :
    ComputableInPolyTime (fun x => (⟨fh x, fi x, fv x⟩ : GatherScanState α))
      encIn (encGatherScanState encα) :=
  (hh.prod (hi.prod hv)).of_enc_eq fun _ => rfl

private def listLengthRun {α : Type*} : ℕ → List (Option α) → List ℕ
  | _, [] => []
  | cnt, none :: rest => cnt :: listLengthRun cnt rest
  | cnt, some _ :: rest => listLengthRun (cnt + 1) rest

private theorem listLengthRun_append {α : Type*} (c : ℕ) (l₁ l₂ : List (Option α)) :
    listLengthRun c (l₁ ++ l₂) =
      listLengthRun c l₁ ++
        listLengthRun (l₁.foldl (fun st o => if o.isSome then st + 1 else st) c) l₂ := by
  induction l₁ generalizing c with
  | nil => simp [listLengthRun]
  | cons a t ih =>
    cases a with
    | none => simp [listLengthRun, ih]
    | some v => simp [listLengthRun, ih]

private theorem listLengthRun_map_some {α : Type*} (c : ℕ) (l : List α) :
    listLengthRun c (l.map some) = [] ∧
      (l.map some).foldl (fun st o => if o.isSome then st + 1 else st) c = c + l.length := by
  induction l generalizing c with
  | nil => simp [listLengthRun]
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := ih (c + 1)
    refine ⟨by simp [listLengthRun, h1], ?_⟩
    simp only [List.map_cons, List.foldl_cons, Option.isSome_some, ↓reduceIte, h2, List.length_cons]
    omega

private theorem listLengthRun_streamEmit {α : Type} (c : ℕ) (L : List (Option α)) :
    encList encNat (listLengthRun c L) =
      streamEmit (fun q : ℕ × Option α => if q.2.isSome then q.1 + 1 else q.1)
        (fun q : ℕ × Option α => encList encNat (if q.2.isSome then [] else [q.1])) c L := by
  induction L generalizing c with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | none => simp [listLengthRun, streamEmit, ih]
    | some v => simp [listLengthRun, streamEmit, ih]

private theorem computableInO_listLengthBin {α : Type} (encα : α ↪ List Bool) :
    ∃ d, ComputableInO (fun L : List α => L.length) (encList encα) encNat
      (fun L => (encList encα L).length +
        (L.length + 1) * (L.length.size + listMax (fun a => (encα a).length) L + 1) ^ d)
      (fun L => (encList encα L).length +
        (L.length + 1) * (L.length.size + listMax (fun a => (encα a).length) L + 1) ^ d) := by
  obtain ⟨dm, hmap⟩ := computableInO_streamMap (encA := encα) (encB := encOption encα)
    some (optionSome encα)
  have hstream : ComputableInO (fun L : List α => L.map some ++ [none])
      (encList encα) (encList (encOption encα)) _ _ :=
    (ComputableInO.of_linear (ComputableInDegree.listAppend (encOption encα))).comp_linear
      (hmap.prod (ComputableInO.const [none]))
  have hnext : ComputableInPolyTime (fun q : ℕ × Option α => if q.2.isSome then q.1 + 1 else q.1)
      (encProd encNat (encOption encα)) encNat :=
    (optionIsSome (snd encNat (encOption encα))).ite
      (binary_add' (fst encNat (encOption encα)) (const 1)) (fst encNat (encOption encα))
  have hemit : ComputableInPolyTime
      (fun q : ℕ × Option α => if q.2.isSome then ([] : List ℕ) else [q.1])
      (encProd encNat (encOption encα)) (encList encNat) :=
    (optionIsSome (snd encNat (encOption encα))).ite (const [])
      ((fst encNat (encOption encα)).cons' (const []))
  have hfold_le : ∀ (L : List (Option α)) (c : ℕ),
      L.foldl (fun st o => if o.isSome then st + 1 else st) c ≤ c + L.length := by
    intro L
    induction L with
    | nil => intro c; simp
    | cons a t ih =>
      intro c
      simp only [List.foldl_cons, List.length_cons]
      split_ifs
      · exact (ih (c + 1)).trans (by omega)
      · exact (ih c).trans (by omega)
  have hout_le : ∀ (L : List (Option α)) (c : ℕ),
      (listLengthRun c L).length ≤ L.length ∧
      ∀ v ∈ listLengthRun c L, v ≤ c + L.length := by
    intro L
    induction L with
    | nil => intro c; simp [listLengthRun]
    | cons a t ih =>
      intro c
      cases a with
      | none =>
        obtain ⟨hl, hm⟩ := ih c
        refine ⟨by simp [listLengthRun]; omega, fun v hv => ?_⟩
        simp only [listLengthRun, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · omega
        · exact (hm v hv').trans (by simp)
      | some v =>
        obtain ⟨hl, hm⟩ := ih (c + 1)
        refine ⟨by simp [listLengthRun]; omega, fun w hw => ?_⟩
        exact (hm w hw).trans (by simp only [List.length_cons]; omega)
  obtain ⟨df, hsf⟩ := computableInO_streamFold (encA := encOption encα) (encS := encNat)
    (encB := encNat) Prod.fst Prod.snd (fun _ => rfl)
    hnext hemit (g := fun q : ℕ × List (Option α) => listLengthRun q.1 q.2)
    (fun q => listLengthRun_streamEmit q.1 q.2)
    (lMax := fun q => (q.1 + q.2.length).size + listMax (fun o => (encOption encα o).length) q.2)
    (B := fun q => q.2.length * (2 * (q.1 + q.2.length).size + 1))
    (fun q j _ => by
      change (encNat ((q.2.take j).foldl
        (fun st o => if o.isSome then st + 1 else st) q.1)).length ≤ _
      have h1 : (q.2.take j).foldl (fun st o => if o.isSome then st + 1 else st) q.1 ≤
          q.1 + q.2.length :=
        (hfold_le (q.2.take j) q.1).trans (by rw [List.length_take]; omega)
      rw [length_encNat_eq_size]
      exact (Nat.size_le_size h1).trans (Nat.le_add_right _ _))
    (fun q j hj => (le_listMax (f := fun o => (encOption encα o).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _))
    ⟨1, fun q => by
      obtain ⟨hl, hm⟩ := hout_le q.2 q.1
      have hlen := length_encList_le encNat (listLengthRun q.1 q.2) (b := (q.1 + q.2.length).size)
        fun v hv => by
          rw [length_encNat_eq_size]
          exact Nat.size_le_size (hm v hv)
      exact (hlen.trans (Nat.mul_le_mul_right _ hl)).trans (by omega)⟩
  have hrun := (hsf.comp (computableInO_pair_const_id (0 : ℕ))).comp hstream
  have hhead : ComputableInO (fun L : List α => (listLengthRun 0 (L.map some ++ [none])).headD 0)
      (encList encα) encNat _ _ :=
    (ComputableInDegree.listHeadD encNat 0).inO_one.comp hrun
  have heq : ∀ L : List α,
      (listLengthRun 0 (L.map some ++ [none])).headD 0 = L.length := fun L => by
    rw [listLengthRun_append, (listLengthRun_map_some 0 L).1, (listLengthRun_map_some 0 L).2,
      Nat.zero_add, List.nil_append]
    simp [listLengthRun]
  let D := max dm df + 2
  refine ⟨D, (hhead.of_enc_eq fun L => congrArg encNat (heq L).symm).mono (32 * 4 ^ df + 32)
    (fun L => ?_) (fun L => ?_)⟩
  all_goals
    set M := listMax (fun a => (encα a).length) L
    set K := L.length.size + M + 1
    have hK1 : 1 ≤ K := by dsimp only [K]; omega
    have hK_pow : K ^ 1 ≤ K ^ D := Nat.pow_le_pow_right hK1 (by dsimp only [D]; omega)
    have hK_le : K ≤ K ^ D := by simpa using hK_pow
    have hlen_map : (L.map some ++ [none]).length = L.length + 1 := by simp
    have hmax_opt : listMax (fun o => (encOption encα o).length) (L.map some ++ [none]) ≤
        M + 2 := by
      refine listMax_le fun o ho => ?_
      rw [List.mem_append, List.mem_map, List.mem_singleton] at ho
      rcases ho with ⟨a, ha, rfl⟩ | rfl
      · rw [encOption_some, List.length_cons]
        have := le_listMax (f := fun a => (encα a).length) ha
        omega
      · simp [encOption_none]
    have hsz_succ : (L.length + 1).size ≤ L.length.size + 1 := by
      rw [Nat.size_le]
      have := Nat.lt_size_self L.length
      rw [pow_succ]; omega
    have hK_opt : (L.map some ++ [none]).length.size +
        listMax (fun o => (encOption encα o).length) (L.map some ++ [none]) + 1 ≤ 4 * K := by
      rw [hlen_map]; dsimp only [K]; omega
    have hopt_len : (encList (encOption encα) (L.map some ++ [none])).length ≤
        (L.length + 1) * (2 * (M + 2) + 1) := by
      have h := length_encList_le (encOption encα) (L.map some ++ [none]) (b := M + 2) fun o ho =>
        (le_listMax (f := fun o => (encOption encα o).length) ho).trans hmax_opt
      rwa [hlen_map] at h
    have hrun_eq : listLengthRun 0 (L.map some ++ [none]) = [L.length] := by
      rw [listLengthRun_append, (listLengthRun_map_some 0 L).1, (listLengthRun_map_some 0 L).2,
        Nat.zero_add, List.nil_append]; simp [listLengthRun]
    have hrun_len : (encList encNat (listLengthRun 0 (L.map some ++ [none]))).length ≤ 2 * K := by
      rw [hrun_eq, encList_cons, encList_nil, List.append_nil, length_delimit,
        length_encNat_eq_size]
      dsimp only [K]; omega
    have hpow_dm : (M + 1) ^ dm ≤ K ^ D :=
      (Nat.pow_le_pow_left (by dsimp only [K]; omega) dm).trans
        (Nat.pow_le_pow_right hK1 (by dsimp only [D]; omega))
    have hpow_df : ((L.map some ++ [none]).length.size +
        listMax (fun o => (encOption encα o).length) (L.map some ++ [none]) + 1) ^ df ≤
        4 ^ df * K ^ D :=
      ((Nat.pow_le_pow_left hK_opt df).trans_eq (Nat.mul_pow 4 K df)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK1 (by dsimp only [D]; omega)))
    have hmap_len : (encList (encOption encα) (L.map some)).length ≤
        (L.length + 1) * (2 * (M + 2) + 1) := by
      have h := length_encList_le (encOption encα) (L.map some) (b := M + 2) fun o ho => by
        rw [List.mem_map] at ho
        obtain ⟨a, ha, rfl⟩ := ho
        rw [encOption_some, List.length_cons]
        have := le_listMax (f := fun a => (encα a).length) ha
        omega
      rw [List.length_map] at h
      exact h.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hpair_opt : (encProd (encList (encOption encα)) (encList (encOption encα))
        (L.map some, [none])).length ≤ 2 * ((L.length + 1) * (2 * (M + 2) + 1)) + 8 := by
      rw [length_encProd]
      have hnone : (encList (encOption encα) [none]).length ≤ 5 := by
        simp [encList_cons, encList_nil, encOption_none]
      dsimp only; omega
    have hpair_st : (encStateStream encNat (encOption encα) (0, L.map some ++ [none])).length ≤
        (L.length + 1) * (2 * (M + 2) + 1) + 4 := by
      dsimp only [encStateStream]
      rw [length_encProd]
      have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
      dsimp only; omega
    have h2M5 : 2 * (M + 2) + 1 ≤ 5 * K := by dsimp only [K]; omega
    have hmul_opt : (L.length + 1) * (2 * (M + 2) + 1) ≤ 5 * ((L.length + 1) * K ^ D) := by
      calc _ ≤ (L.length + 1) * (5 * K) := Nat.mul_le_mul_left _ h2M5
        _ = 5 * ((L.length + 1) * K) := by ring
        _ ≤ 5 * ((L.length + 1) * K ^ D) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ hK_le)
    have hmul_dm : (L.length + 1) * (M + 1) ^ dm ≤ (L.length + 1) * K ^ D :=
      Nat.mul_le_mul_left _ hpow_dm
    have hmul_df : ((L.map some ++ [none]).length + 1) *
        ((L.map some ++ [none]).length.size +
          listMax (fun o => (encOption encα o).length) (L.map some ++ [none]) + 1) ^ df ≤
        2 * 4 ^ df * ((L.length + 1) * K ^ D) := by
      calc ((L.map some ++ [none]).length + 1) * _
          ≤ (2 * (L.length + 1)) * (4 ^ df * K ^ D) :=
            Nat.mul_le_mul (by rw [hlen_map]; omega) hpow_df
        _ = 2 * 4 ^ df * ((L.length + 1) * K ^ D) := by ring
    have hB_le : (L.map some ++ [none]).length * (2 * (L.map some ++ [none]).length.size + 1) ≤
        3 * ((L.length + 1) * K ^ D) := by
      rw [hlen_map]
      have h1 : 2 * (L.length + 1).size + 1 ≤ 3 * K := by dsimp only [K]; omega
      calc _ ≤ (L.length + 1) * (3 * K) := Nat.mul_le_mul_left _ h1
        _ = 3 * ((L.length + 1) * K) := by ring
        _ ≤ 3 * ((L.length + 1) * K ^ D) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hK_le)
    have h1_le : 1 ≤ (L.length + 1) * K ^ D := Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ hK1)
    have hK_mul : K ^ D ≤ (L.length + 1) * K ^ D := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h4df_pos : 1 ≤ 4 ^ df := Nat.one_le_pow df 4 (by decide)
    dsimp only [Function.comp_apply]
    simp only [Nat.zero_add]
    nlinarith

private theorem tagQueriesFrom_streamEmit {α : Type} (encα : α ↪ List Bool) (default : α)
    (pos : ℕ) (queries : List ℕ) :
    encList (encProd encBits (encGatherPayload encα)) (tagQueriesFrom default pos queries) =
      streamEmit (fun q : ℕ × ℕ => q.1 + 1)
        (fun q : ℕ × ℕ => encList (encProd encBits (encGatherPayload encα))
          [(true :: Nat.bits q.2, ⟨true, q.2, default, q.1⟩)]) pos queries := by
  induction queries generalizing pos with
  | nil => rfl
  | cons idx rest ih =>
    simp only [tagQueriesFrom, streamEmit, encList_cons, encList_nil, List.append_nil, ih]

private theorem foldl_succ_eq_add_length {α : Type*} (l : List α) (p : ℕ) :
    l.foldl (fun st _ => st + 1) p = p + l.length := by
  induction l generalizing p with
  | nil => simp
  | cons _ _ ih => simp only [List.foldl_cons, ih, List.length_cons]; omega

private theorem computableInO_streamIdx_fromZero {α β : Type} (encα : α ↪ List Bool)
    (encβ : β ↪ List Bool) (g : ℕ × List α → List β)
    (hemit : ComputableInPolyTime (fun q : ℕ × α => g (q.1, [q.2]))
      (encProd encNat encα) (encList encβ))
    (hstream : ∀ q : ℕ × List α, encList encβ (g q) =
      streamEmit (fun r : ℕ × α => r.1 + 1) (fun r => encList encβ (g (r.1, [r.2]))) q.1 q.2)
    (hout : ∃ c, ∀ q : ℕ × List α, (encList encβ (g q)).length ≤ c *
      ((q.2.length + 1) *
        ((q.1 + q.2.length).size + listMax (fun v => (encα v).length) q.2 + 1) + 1)) :
    ∃ d, ComputableInO (fun L : List α => g (0, L)) (encList encα) (encList encβ)
      (fun L => (encList encα L).length +
        (L.length + 1) * (L.length.size + listMax (fun v => (encα v).length) L + 1) ^ d)
      (fun L => (L.length + 1) * (L.length.size + listMax (fun v => (encα v).length) L + 1) +
        (L.length.size + listMax (fun v => (encα v).length) L + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun q : ℕ × α => q.1 + 1) (encProd encNat encα) encNat :=
    binary_add' (fst encNat encα) (const 1)
  obtain ⟨d, hsf⟩ := computableInO_streamFold (encA := encα) (encS := encNat) (encB := encβ)
    Prod.fst Prod.snd (fun _ => rfl) hnext hemit (g := g) hstream
    (lMax := fun q => (q.1 + q.2.length).size + listMax (fun v => (encα v).length) q.2)
    (B := fun q => (q.2.length + 1) *
      ((q.1 + q.2.length).size + listMax (fun v => (encα v).length) q.2 + 1))
    (fun q j _ => by
      change (encNat ((q.2.take j).foldl (fun st _ => st + 1) q.1)).length ≤ _
      rw [foldl_succ_eq_add_length, length_encNat_eq_size]
      have h1 : q.1 + (q.2.take j).length ≤ q.1 + q.2.length := by rw [List.length_take]; omega
      exact (Nat.size_le_size h1).trans (Nat.le_add_right _ _))
    (fun q j hj => (le_listMax (f := fun v => (encα v).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _)) hout
  refine ⟨d, (hsf.comp (computableInO_pair_const_id (0 : ℕ))).mono 4 (fun L => ?_) (fun L => ?_)⟩
  all_goals
    dsimp only [Function.comp_apply, encStateStream]
    try rw [length_encProd]
    have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
    have h1 : 1 ≤ (L.length + 1) *
        (L.length.size + listMax (fun v => (encα v).length) L + 1) ^ d :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ (Nat.succ_pos _))
    have h2 : 1 ≤ (L.length + 1) * (L.length.size + listMax (fun v => (encα v).length) L + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hlen_le : (encList encα L).length ≤
        2 * ((L.length + 1) * (L.length.size + listMax (fun v => (encα v).length) L + 1)) := by
      have h := length_encList_le encα L (b := listMax (fun v => (encα v).length) L)
        fun v hv => le_listMax (f := fun v => (encα v).length) hv
      have h3 : 2 * listMax (fun v => (encα v).length) L + 1 ≤
          2 * (L.length.size + listMax (fun v => (encα v).length) L + 1) := by omega
      calc _ ≤ L.length * (2 * (L.length.size + listMax (fun v => (encα v).length) L + 1)) :=
            h.trans (Nat.mul_le_mul_left _ h3)
        _ ≤ (L.length + 1) * _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ = _ := by ring
    simp only [Nat.zero_add]
    omega

private theorem computableInO_tagQueriesFrom {α : Type} (encα : α ↪ List Bool) (default : α) :
    ∃ d, ComputableInO (fun queries : List ℕ => tagQueriesFrom default 0 queries)
      (encList encNat) (encList (encProd encBits (encGatherPayload encα)))
      (fun Q => (encList encNat Q).length +
        (Q.length + 1) * (Q.length.size + listMax (fun q => (encNat q).length) Q + 1) ^ d)
      (fun Q => (Q.length + 1) * (Q.length.size + listMax (fun q => (encNat q).length) Q + 1) +
        (Q.length.size + listMax (fun q => (encNat q).length) Q + 1) ^ d) := by
  have hbits : ComputableInPolyTime (fun q : ℕ × ℕ => true :: Nat.bits q.2)
      (encProd encNat encNat) encBits :=
    bitsAppend (const [true]) ((snd encNat encNat).of_enc_eq fun _ => rfl)
  have hpay : ComputableInPolyTime
      (fun q : ℕ × ℕ => (⟨true, q.2, default, q.1⟩ : GatherPayload α))
      (encProd encNat encNat) (encGatherPayload encα) :=
    gatherPayload_mk_poly (const true) (snd encNat encNat) (const default) (fst encNat encNat)
  let cDef := (encα default).length
  exact computableInO_streamIdx_fromZero encNat (encProd encBits (encGatherPayload encα))
    (fun q => tagQueriesFrom default q.1 q.2)
    (((hbits.prod hpay).cons' (const [])).of_enc_eq fun _ => rfl)
    (fun q => tagQueriesFrom_streamEmit encα default q.1 q.2)
    ⟨4 * cDef + 24, fun q => by
      set M := listMax (fun idx => (encNat idx).length) q.2
      have hmem : ∀ item ∈ tagQueriesFrom default q.1 q.2,
          (encProd encBits (encGatherPayload encα) item).length ≤
            4 * M + (q.1 + q.2.length).size + 2 * cDef + 10 := by
        intro item hmem
        rw [tagQueriesFrom_eq_map_zipIdx, List.mem_map] at hmem
        obtain ⟨⟨idx, pos⟩, hzip, rfl⟩ := hmem
        have hidx : (encNat idx).length ≤ M :=
          le_listMax (f := fun idx => (encNat idx).length) (fst_mem_of_mem_zipIdx hzip)
        have hpos : (encNat pos).length ≤ (q.1 + q.2.length).size := by
          rw [length_encNat_eq_size]
          have := List.snd_lt_of_mem_zipIdx hzip
          exact Nat.size_le_size (by omega)
        rw [length_encProd]
        have hpay_le := length_encGatherPayload_le encα ⟨true, idx, default, pos⟩
        have hbits_le : (encBits (true :: Nat.bits idx)).length = (encNat idx).length + 1 := by
          simp [encBits_apply, encNat_apply]
        dsimp only at hpay_le ⊢
        omega
      have hlen := length_encList_le (encProd encBits (encGatherPayload encα))
        (tagQueriesFrom default q.1 q.2) hmem
      rw [length_tagQueriesFrom] at hlen
      have hmul : 2 * (4 * M + (q.1 + q.2.length).size + 2 * cDef + 10) + 1 ≤
          (4 * cDef + 24) * ((q.1 + q.2.length).size + M + 1) := by
        have : 0 ≤ cDef * ((q.1 + q.2.length).size + M) := Nat.zero_le _
        nlinarith
      calc _ ≤ q.2.length * ((4 * cDef + 24) * ((q.1 + q.2.length).size + M + 1)) :=
            hlen.trans (Nat.mul_le_mul_left _ hmul)
        _ ≤ (q.2.length + 1) * ((4 * cDef + 24) * ((q.1 + q.2.length).size + M + 1)) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ = (4 * cDef + 24) * ((q.2.length + 1) * ((q.1 + q.2.length).size + M + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)⟩

private theorem indexEntriesFrom_streamEmit {α : Type} (encα : α ↪ List Bool)
    (pos : ℕ) (table : List α) :
    encList (encProd encNat encα) (indexEntriesFrom pos table) =
      streamEmit (fun q : ℕ × α => q.1 + 1)
        (fun q : ℕ × α => encList (encProd encNat encα) [(q.1, q.2)]) pos table := by
  induction table generalizing pos with
  | nil => rfl
  | cons v rest ih =>
    simp only [indexEntriesFrom, streamEmit, encList_cons, encList_nil, List.append_nil, ih]

private theorem computableInO_indexEntriesFrom {α : Type} (encα : α ↪ List Bool) :
    ∃ d, ComputableInO (fun table : List α => indexEntriesFrom 0 table)
      (encList encα) (encList (encProd encNat encα))
      (fun T => (encList encα T).length +
        (T.length + 1) * (T.length.size + listMax (fun v => (encα v).length) T + 1) ^ d)
      (fun T => (T.length + 1) * (T.length.size + listMax (fun v => (encα v).length) T + 1) +
        (T.length.size + listMax (fun v => (encα v).length) T + 1) ^ d) :=
  computableInO_streamIdx_fromZero encα (encProd encNat encα)
    (fun q => indexEntriesFrom q.1 q.2)
    ((id'.cons' (const [])).of_enc_eq fun _ => rfl)
    (fun q => indexEntriesFrom_streamEmit encα q.1 q.2)
    ⟨6, fun q => by
      set M := listMax (fun v => (encα v).length) q.2
      have hmem : ∀ p ∈ indexEntriesFrom q.1 q.2,
          (encProd encNat encα p).length ≤ 2 * (q.1 + q.2.length).size + M + 1 := by
        intro p hp
        rw [indexEntriesFrom_eq_zipIdx, List.mem_map] at hp
        obtain ⟨⟨v, pos⟩, hzip, rfl⟩ := hp
        rw [Prod.swap_prod_mk, length_encProd]
        have hv : (encα v).length ≤ M :=
          le_listMax (f := fun v => (encα v).length) (fst_mem_of_mem_zipIdx hzip)
        have hpos : (encNat pos).length ≤ (q.1 + q.2.length).size := by
          rw [length_encNat_eq_size]
          have := List.snd_lt_of_mem_zipIdx hzip
          exact Nat.size_le_size (by omega)
        dsimp only; omega
      have hlen := length_encList_le (encProd encNat encα) (indexEntriesFrom q.1 q.2) hmem
      rw [length_indexEntriesFrom] at hlen
      have hmul : 2 * (2 * (q.1 + q.2.length).size + M + 1) + 1 ≤
          6 * ((q.1 + q.2.length).size + M + 1) := by omega
      calc _ ≤ q.2.length * (6 * ((q.1 + q.2.length).size + M + 1)) :=
            hlen.trans (Nat.mul_le_mul_left _ hmul)
        _ ≤ (q.2.length + 1) * (6 * ((q.1 + q.2.length).size + M + 1)) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ = 6 * ((q.2.length + 1) * ((q.1 + q.2.length).size + M + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 6 (Nat.le_succ _)⟩

private theorem gatherScan_streamEmit {α : Type} (encα : α ↪ List Bool) (default : α)
    (st : GatherScanState α) (L : List (List Bool × GatherPayload α)) :
    encList (encProd encBits encα) (gatherScan default st L) =
      streamEmit (fun q : GatherScanState α × (List Bool × GatherPayload α) =>
          gatherScanNext q.1 q.2)
        (fun q => encList (encProd encBits encα) (gatherScanEmit default q.1 q.2)) st L := by
  induction L generalizing st with
  | nil => rfl
  | cons a t ih =>
    simp only [gatherScan, encList_append, streamEmit, ih]

private theorem computableInO_gatherScan {α : Type} (encα : α ↪ List Bool) (default : α) :
    ∃ d, ComputableInO
      (fun L : List (List Bool × GatherPayload α) => gatherScan default ⟨false, 0, default⟩ L)
      (encList (encProd encBits (encGatherPayload encα))) (encList (encProd encBits encα))
      (fun L => (encList (encProd encBits (encGatherPayload encα)) L).length +
        (L.length + 1) *
          (listMax (fun p => (encProd encBits (encGatherPayload encα) p).length) L + 1) ^ d)
      (fun L => (L.length + 1) *
          (listMax (fun p => (encProd encBits (encGatherPayload encα) p).length) L + 1) +
        (listMax (fun p => (encProd encBits (encGatherPayload encα) p).length) L + 1) ^ d) := by
  let encItem := encProd encBits (encGatherPayload encα)
  let encS := encGatherScanState encα
  have hst := fst encS encItem
  have hit := snd encS encItem
  have hpay := (snd encBits (encGatherPayload encα)).comp hit
  have hisQ := (gatherPayload_isQuery_poly encα).comp hpay
  have hpIdx := (gatherPayload_idx_poly encα).comp hpay
  have hpVal := (gatherPayload_val_poly encα).comp hpay
  have hpPos := (gatherPayload_pos_poly encα).comp hpay
  have hsHas := (gatherScanState_hasVal_poly encα).comp hst
  have hsIdx := (gatherScanState_curIdx_poly encα).comp hst
  have hsVal := (gatherScanState_curVal_poly encα).comp hst
  have hnext : ComputableInPolyTime
      (fun q : GatherScanState α × (List Bool × GatherPayload α) => gatherScanNext q.1 q.2)
      (encProd encS encItem) encS :=
    hisQ.ite hst (gatherScanState_mk_poly (const true) hpIdx hpVal)
  have heqIdx : ComputableInPolyTime
      (fun q : GatherScanState α × (List Bool × GatherPayload α) =>
        q.1.hasVal && (q.1.curIdx == q.2.2.idx))
      (encProd encS encItem) encBool := by
    have hcmp : ComputableInPolyTime
        (fun q : GatherScanState α × (List Bool × GatherPayload α) => q.1.curIdx == q.2.2.idx)
        (encProd encS encItem) encBool :=
      (decide_eq' hsIdx hpIdx).of_enc_eq fun q => congrArg encBool (by
        cases h : (q.1.curIdx == q.2.2.idx) <;> simp_all)
    exact bool_and' hsHas hcmp
  have hvalOut : ComputableInPolyTime
      (fun q : GatherScanState α × (List Bool × GatherPayload α) =>
        if q.1.hasVal && (q.1.curIdx == q.2.2.idx) then q.1.curVal else default)
      (encProd encS encItem) encα :=
    heqIdx.ite hsVal (const default)
  have hposBits : ComputableInPolyTime
      (fun q : GatherScanState α × (List Bool × GatherPayload α) => Nat.bits q.2.2.pos)
      (encProd encS encItem) encBits :=
    hpPos.of_enc_eq fun _ => rfl
  have hemit : ComputableInPolyTime
      (fun q : GatherScanState α × (List Bool × GatherPayload α) => gatherScanEmit default q.1 q.2)
      (encProd encS encItem) (encList (encProd encBits encα)) :=
    hisQ.ite ((hposBits.prod hvalOut).cons' (const [])) (const [])
  let cDef := (encα default).length
  have hfold_clean : ∀ (st₀ : GatherScanState α) (l : List (List Bool × GatherPayload α)) (K : ℕ),
      (encS st₀).length ≤ 3 * K + 6 →
      (∀ item ∈ l, (encItem item).length ≤ K) →
      (encS (l.foldl gatherScanNext st₀)).length ≤ 3 * K + 6 := by
    intro st₀ l K hst0 hl
    induction l generalizing st₀ with
    | nil => exact hst0
    | cons a t ih =>
      apply ih
      · unfold gatherScanNext
        cases hq : a.2.isQuery
        · simp only [hq, Bool.false_eq_true, ↓reduceIte]
          have ha := hl a (List.mem_cons_self ..)
          have hle := length_encGatherScanState_le encα ⟨true, a.2.idx, a.2.val⟩
          have hidx_le : (encNat a.2.idx).length ≤ (encItem a).length := by
            dsimp only [encItem]
            rw [length_encProd, encGatherPayload_apply, length_encProd, length_encProd]
            dsimp only; omega
          have hval_le : (encα a.2.val).length ≤ (encItem a).length := by
            dsimp only [encItem]
            rw [length_encProd, encGatherPayload_apply, length_encProd, length_encProd,
              length_encProd]
            dsimp only; omega
          dsimp only [encS] at hle ⊢
          omega
        · simp only [hq, ↓reduceIte]; exact hst0
      · exact fun x hx => hl x (List.mem_cons_of_mem _ hx)
  have hout_clean : ∀ (st₀ : GatherScanState α) (l : List (List Bool × GatherPayload α)) (K : ℕ),
      (encS st₀).length ≤ 3 * K + 6 →
      (∀ item ∈ l, (encItem item).length ≤ K) →
      (gatherScan default st₀ l).length ≤ l.length ∧
      ∀ r ∈ gatherScan default st₀ l, (encProd encBits encα r).length ≤ 5 * K + cDef + 8 := by
    intro st₀ l K hst0 hl
    induction l generalizing st₀ with
    | nil => simp [gatherScan]
    | cons a t ih =>
      have ha := hl a (List.mem_cons_self ..)
      have hst1 : (encS (gatherScanNext st₀ a)).length ≤ 3 * K + 6 :=
        hfold_clean st₀ [a] K hst0 fun x hx => by
          rw [List.mem_singleton.1 hx]; exact ha
      obtain ⟨hl_t, hm_t⟩ := ih (gatherScanNext st₀ a) hst1 fun x hx =>
        hl x (List.mem_cons_of_mem _ hx)
      unfold gatherScan
      cases hq : a.2.isQuery
      · simp only [gatherScanEmit, hq, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        exact ⟨hl_t.trans (Nat.le_succ _), hm_t⟩
      · simp only [gatherScanEmit, hq, ↓reduceIte, List.singleton_append, List.length_cons,
          List.mem_cons]
        refine ⟨Nat.succ_le_succ hl_t, fun r hr => ?_⟩
        rcases hr with rfl | hr'
        · rw [length_encProd]
          have hpos_le : (encBits (Nat.bits a.2.pos)).length ≤ (encItem a).length := by
            have h1 : (encBits (Nat.bits a.2.pos)).length = (encNat a.2.pos).length := rfl
            rw [h1]
            dsimp only [encItem]
            rw [length_encProd, encGatherPayload_apply, length_encProd, length_encProd,
              length_encProd]
            dsimp only; omega
          have hval_st : (encα st₀.curVal).length ≤ (encS st₀).length := by
            dsimp only [encS]
            rw [encGatherScanState_apply, length_encProd, length_encProd]; dsimp only; omega
          dsimp only
          split_ifs <;> omega
        · exact hm_t r hr'
  have hst0_len : (encS ⟨false, 0, default⟩).length ≤ cDef + 6 := by
    have h := length_encGatherScanState_le encα ⟨false, 0, default⟩
    have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
    dsimp only [encS] at h ⊢
    exact h.trans (by omega)
  obtain ⟨d, hsf⟩ := computableInO_streamFold (encA := encItem) (encS := encS)
    (encB := encProd encBits encα)
    Prod.fst Prod.snd (fun _ => rfl) hnext hemit
    (g := fun q : GatherScanState α × List (List Bool × GatherPayload α) =>
      gatherScan default q.1 q.2)
    (fun q => gatherScan_streamEmit encα default q.1 q.2)
    (lMax := fun q => 3 * (listMax (fun p => (encItem p).length) q.2 + (encS q.1).length) + 6)
    (B := fun q =>
      (q.2.length + 1) * (listMax (fun p => (encItem p).length) q.2 + (encS q.1).length + 1))
    (fun q j _ => by
      change (encS ((q.2.take j).foldl gatherScanNext q.1)).length ≤ _
      exact hfold_clean _ (q.2.take j)
        (listMax (fun p => (encItem p).length) q.2 + (encS q.1).length)
        (by omega) fun x hx =>
          (le_listMax (f := fun p => (encItem p).length) (List.mem_of_mem_take hx)).trans
            (Nat.le_add_right _ _))
    (fun q j hj =>
      (le_listMax (f := fun p => (encItem p).length) (List.getElem_mem hj)).trans (by omega))
    ⟨12 * cDef + 24, fun q => by
      set M := listMax (fun p => (encItem p).length) q.2 + (encS q.1).length
      obtain ⟨hl, hm⟩ := hout_clean q.1 q.2 M (by omega) fun x hx =>
        (le_listMax (f := fun p => (encItem p).length) hx).trans (Nat.le_add_right _ _)
      have hlen := length_encList_le (encProd encBits encα) (gatherScan default q.1 q.2) hm
      have h1 : 2 * (5 * M + cDef + 8) + 1 ≤ (12 * cDef + 24) * (M + 1) := by
        have : 0 ≤ cDef * M := Nat.zero_le _
        nlinarith
      calc _ ≤ q.2.length * ((12 * cDef + 24) * (M + 1)) :=
            hlen.trans (Nat.mul_le_mul hl h1)
        _ ≤ (q.2.length + 1) * ((12 * cDef + 24) * (M + 1)) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ = (12 * cDef + 24) * ((q.2.length + 1) * (M + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)⟩
  let C_shift := 3 * cDef + 30
  have hC1 : 1 ≤ C_shift := by dsimp only [C_shift]; omega
  refine ⟨d, (hsf.comp (computableInO_pair_const_id (⟨false, 0, default⟩ : GatherScanState α))).mono
    (4 * C_shift ^ d + 4 * cDef + 40) (fun L => ?_) (fun L => ?_)⟩
  all_goals
    set M := listMax (fun p => (encItem p).length) L
    have hpow : (3 * (M + (encS ⟨false, 0, default⟩).length) + 6 + 1) ^ d ≤
        C_shift ^ d * (M + 1) ^ d := by
      have hbase : 3 * (M + (encS ⟨false, 0, default⟩).length) + 6 + 1 ≤ C_shift * (M + 1) := by
        dsimp only [C_shift]; nlinarith
      exact (Nat.pow_le_pow_left hbase d).trans_eq (Nat.mul_pow _ _ _)
    have hmul_pow : (L.length + 1) * (3 * (M + (encS ⟨false, 0, default⟩).length) + 6 + 1) ^ d ≤
        C_shift ^ d * ((L.length + 1) * (M + 1) ^ d) := by
      calc _ ≤ (L.length + 1) * (C_shift ^ d * (M + 1) ^ d) := Nat.mul_le_mul_left _ hpow
        _ = _ := by ring
    have hB_le : (L.length + 1) * (M + (encS ⟨false, 0, default⟩).length + 1) ≤
        (cDef + 8) * ((L.length + 1) * (M + 1)) := by
      have hbase : M + (encS ⟨false, 0, default⟩).length + 1 ≤ (cDef + 8) * (M + 1) := by nlinarith
      calc _ ≤ (L.length + 1) * ((cDef + 8) * (M + 1)) := Nat.mul_le_mul_left _ hbase
        _ = _ := by ring
    have hpair_in : (encStateStream encS encItem (⟨false, 0, default⟩, L)).length ≤
        2 * (cDef + 6) + 1 + (encList encItem L).length := by
      dsimp only [encStateStream]
      rw [length_encProd]; dsimp only; omega
    have hlist_in : (encList encItem L).length ≤ 2 * ((L.length + 1) * (M + 1)) := by
      have h := length_encList_le encItem L (b := M) fun p hp =>
        le_listMax (f := fun p => (encItem p).length) hp
      calc _ ≤ L.length * (2 * (M + 1)) := h.trans (Nat.mul_le_mul_left _ (by omega))
        _ ≤ (L.length + 1) * (2 * (M + 1)) := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ = _ := by ring
    have h1_pow : 1 ≤ (M + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h1_mul : 1 ≤ (L.length + 1) * (M + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have h1_C : 1 ≤ C_shift ^ d := Nat.one_le_pow _ _ hC1
    have h0_1 : 0 ≤ C_shift ^ d * ((L.length + 1) * (M + 1)) := Nat.zero_le _
    have h0_2 : 0 ≤ C_shift ^ d * (encList encItem L).length := Nat.zero_le _
    have h0_3 : 0 ≤ cDef * (encList encItem L).length := Nat.zero_le _
    have h0_4 : 0 ≤ cDef * ((L.length + 1) * (M + 1) ^ d) := Nat.zero_le _
    have h0_5 : 0 ≤ cDef * (M + 1) ^ d := Nat.zero_le _
    dsimp only [Function.comp_apply]
    nlinarith

private theorem mul_add_le_mul_succ {k A B : ℕ} :
    k * (A * B) + k * B + k ≤ (k * A + k) * (B + 1) := by
  have : (k * A + k) * (B + 1) = k * (A * B) + k * B + k * A + k := by ring
  omega

/-- Helper bounding stages 1–3 of `gatherByKey`: tagging, radix-sorting on `b + 1` bits, and
streaming scan into `(Nat.bits pos, val)` pairs. -/
private theorem computableInO_gatherByKey_answered {α γ : Type} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool} (default : α)
    {b : γ → ℕ} {data : γ → List (ℕ × α)} {queries : γ → List ℕ}
    {Tb Sb TD SD TQ SQ : γ → ℕ}
    (hb : ComputableInO b encIn encNat Tb Sb)
    (hdata : ComputableInO data encIn (encList (encProd encNat encα)) TD SD)
    (hqueries : ComputableInO queries encIn (encList encNat) TQ SQ)
    {M : γ → ℕ}
    (hMD : ∀ x, ∀ p ∈ data x, (encNat p.1).length ≤ M x ∧ (encα p.2).length ≤ M x)
    (hMQ : ∀ x, ∀ q ∈ queries x, (encNat q).length ≤ M x) :
    ∃ d, ComputableInO (fun x => gatherAnswered (b x) default (data x) (queries x))
      encIn (encList (encProd encBits encα))
      (fun x => (encIn x).length + Tb x + TD x + TQ x +
        (b x + 1) *
          (((data x).length + (queries x).length + 1) *
            ((encNat (b x)).length + (queries x).length.size + M x + 1) ^ d + 1))
      (fun x => (encIn x).length + Sb x + SD x + SQ x +
        ((data x).length + (queries x).length + 1) *
          ((encNat (b x)).length + (queries x).length.size + M x + 1) ^ d) := by
  let encItem := encProd encBits (encGatherPayload encα)
  let cDef := (encα default).length
  have hmkData : ComputableInPolyTime
      (fun p : ℕ × α => (false :: Nat.bits p.1, (⟨false, p.1, p.2, 0⟩ : GatherPayload α)))
      (encProd encNat encα) encItem := by
    have hbits : ComputableInPolyTime (fun p : ℕ × α => false :: Nat.bits p.1)
        (encProd encNat encα) encBits :=
      bitsAppend (const [false]) ((fst encNat encα).of_enc_eq fun _ => rfl)
    have hpay : ComputableInPolyTime (fun p : ℕ × α => (⟨false, p.1, p.2, 0⟩ : GatherPayload α))
        (encProd encNat encα) (encGatherPayload encα) :=
      gatherPayload_mk_poly (const false) (fst encNat encα) (snd encNat encα) (const 0)
    exact hbits.prod hpay
  obtain ⟨d_dm, hdm⟩ := computableInO_streamMap _ hmkData
  obtain ⟨d_tq, htq⟩ := computableInO_tagQueriesFrom encα default
  let dataItemsFn (x : γ) : List (List Bool × GatherPayload α) :=
    (data x).map fun p => (false :: Nat.bits p.1, ⟨false, p.1, p.2, 0⟩)
  let queryItemsFn (x : γ) : List (List Bool × GatherPayload α) :=
    tagQueriesFrom default 0 (queries x)
  let M1 (x : γ) : ℕ := 6 * M x + (queries x).length.size + 2 * cDef + 10
  have hM1 : ∀ x, ∀ item ∈ dataItemsFn x ++ queryItemsFn x, (encItem item).length ≤ M1 x := by
    intro x item hmem
    rw [List.mem_append] at hmem
    rcases hmem with hd | hq
    · rw [List.mem_map] at hd
      obtain ⟨⟨idx, v⟩, hdv, rfl⟩ := hd
      obtain ⟨hi, hv⟩ := hMD x (idx, v) hdv
      dsimp only at hi hv
      have hpay := length_encGatherPayload_le encα ⟨false, idx, v, 0⟩
      dsimp only at hpay
      have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
      have hbits : (encBits (false :: Nat.bits idx)).length = (encNat idx).length + 1 := by
        simp [encBits_apply, encNat_apply]
      dsimp only [encItem]
      rw [length_encProd]; dsimp only [M1]; omega
    · dsimp only [queryItemsFn] at hq
      rw [tagQueriesFrom_eq_map_zipIdx, List.mem_map] at hq
      obtain ⟨⟨idx, pos⟩, hzip, rfl⟩ := hq
      have hi : (encNat idx).length ≤ M x := hMQ x idx (fst_mem_of_mem_zipIdx hzip)
      have hpos : (encNat pos).length ≤ (queries x).length.size := by
        rw [length_encNat_eq_size]
        have := List.snd_lt_of_mem_zipIdx hzip
        exact Nat.size_le_size (by omega)
      have hpay := length_encGatherPayload_le encα ⟨true, idx, default, pos⟩
      dsimp only at hpay
      have hbits : (encBits (true :: Nat.bits idx)).length = (encNat idx).length + 1 := by
        simp [encBits_apply, encNat_apply]
      dsimp only [encItem]
      rw [length_encProd]; dsimp only [M1]; omega
  -- Stage 1 collapsed to a clean 4-term bound
  let d1 := max d_dm d_tq + 2
  let C1 := 2 * cDef + 20
  have hC1_pos : 1 ≤ C1 := by dsimp only [C1]; omega
  have hcomb_raw := (ComputableInO.of_linear (ComputableInDegree.listAppend encItem)).comp_linear
    ((hdm.comp hdata).prod (htq.comp hqueries))
  have hcomb : ComputableInO (fun x => dataItemsFn x ++ queryItemsFn x) encIn (encList encItem)
      (fun x => (encIn x).length + TD x + TQ x +
        ((data x).length + (queries x).length + 1) * ((queries x).length.size + M x + 1) ^ d1)
      (fun x => (encIn x).length + SD x + SQ x +
        ((data x).length + (queries x).length + 1) * ((queries x).length.size + M x + 1) ^ d1) := by
    have haux (x : γ) :
        let N := (data x).length + (queries x).length
        let V := (queries x).length.size + M x + 1
        (encList (encProd encNat encα) (data x)).length ≤ 7 * ((N + 1) * V ^ d1) ∧
        (encList encNat (queries x)).length ≤ 2 * ((N + 1) * V ^ d1) ∧
        ((data x).length + 1) *
          (listMax (fun p => (encProd encNat encα p).length) (data x) + 1) ^ d_dm ≤
          C1 ^ d1 * ((N + 1) * V ^ d1) ∧
        ((queries x).length + 1) *
          ((queries x).length.size + listMax (fun q => (encNat q).length) (queries x) + 1) ^ d_tq ≤
          C1 ^ d1 * ((N + 1) * V ^ d1) ∧
        ((queries x).length + 1) *
          ((queries x).length.size + listMax (fun q => (encNat q).length) (queries x) + 1) ≤
          (N + 1) * V ^ d1 ∧
        ((queries x).length.size + listMax (fun q => (encNat q).length) (queries x) + 1) ^ d_tq ≤
          C1 ^ d1 * ((N + 1) * V ^ d1) ∧
        (encProd (encList encItem) (encList encItem) (dataItemsFn x, queryItemsFn x)).length ≤
          9 * C1 ^ d1 * ((N + 1) * V ^ d1) + 1 := by
      intro N V
      have hV1 : 1 ≤ V := Nat.succ_pos _
      have hV_le : V ≤ V ^ d1 := Nat.le_self_pow (by dsimp only [d1]; omega) V
      have hC1_le : C1 ≤ C1 ^ d1 := Nat.le_self_pow (by dsimp only [d1]; omega) C1
      have hmaxD : listMax (fun p => (encProd encNat encα p).length) (data x) ≤ 3 * M x + 1 :=
        listMax_le fun p hp => by obtain ⟨h1, h2⟩ := hMD x p hp; rw [length_encProd]; omega
      have hmaxQ : listMax (fun q => (encNat q).length) (queries x) ≤ M x :=
        listMax_le fun q hq => hMQ x q hq
      have hD : (encList (encProd encNat encα) (data x)).length ≤ 7 * ((N + 1) * V ^ d1) := by
        have h := length_encList_le (encProd encNat encα) (data x) (b := 3 * M x + 1) fun p hp =>
          (le_listMax (f := fun p => (encProd encNat encα p).length) hp).trans hmaxD
        calc _ ≤ (data x).length * (7 * V) :=
              h.trans (Nat.mul_le_mul_left _ (by dsimp only [V]; omega))
          _ ≤ (N + 1) * (7 * V) := Nat.mul_le_mul_right _ (by dsimp only [N]; omega)
          _ = 7 * ((N + 1) * V) := by ring
          _ ≤ 7 * ((N + 1) * V ^ d1) := Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left _ hV_le)
      have hQ : (encList encNat (queries x)).length ≤ 2 * ((N + 1) * V ^ d1) := by
        have h := length_encList_le encNat (queries x) (b := M x) fun q hq => hMQ x q hq
        calc _ ≤ (queries x).length * (2 * V) :=
              h.trans (Nat.mul_le_mul_left _ (by dsimp only [V]; omega))
          _ ≤ (N + 1) * (2 * V) := Nat.mul_le_mul_right _ (by dsimp only [N]; omega)
          _ = 2 * ((N + 1) * V) := by ring
          _ ≤ 2 * ((N + 1) * V ^ d1) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hV_le)
      have hPdm : (listMax (fun p => (encProd encNat encα p).length) (data x) + 1) ^ d_dm ≤
          C1 ^ d1 * V ^ d1 := by
        have hbase : listMax (fun p => (encProd encNat encα p).length) (data x) + 1 ≤ C1 * V := by
          have : 3 * M x + 2 ≤ 20 * V := by dsimp only [V]; omega
          have : 20 * V ≤ C1 * V := Nat.mul_le_mul_right V (by dsimp only [C1]; omega)
          omega
        exact ((Nat.pow_le_pow_left hbase d_dm).trans_eq (Nat.mul_pow _ _ _)).trans
          (Nat.mul_le_mul (Nat.pow_le_pow_right hC1_pos (by dsimp only [d1]; omega))
            (Nat.pow_le_pow_right hV1 (by dsimp only [d1]; omega)))
      have hPtq : ((queries x).length.size +
          listMax (fun q => (encNat q).length) (queries x) + 1) ^ d_tq ≤ C1 ^ d1 * V ^ d1 := by
        have hbase : (queries x).length.size +
            listMax (fun q => (encNat q).length) (queries x) + 1 ≤ V := by dsimp only [V]; omega
        exact ((Nat.pow_le_pow_left hbase d_tq).trans
          (Nat.pow_le_pow_right hV1 (by dsimp only [d1]; omega))).trans
          (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hC1_pos))
      have hM1_le : 2 * M1 x + 1 ≤ 3 * C1 * V := by
        have h1 : 2 * M1 x + 1 ≤ 12 * M x + 2 * (queries x).length.size + 4 * cDef + 21 := by
          dsimp only [M1]; omega
        have h2 : 12 * M x + 2 * (queries x).length.size + 4 * cDef + 21 ≤
            (4 * cDef + 21) * V := by
          have : 4 * cDef + 21 ≤ (4 * cDef + 21) * 1 := by omega
          have hVge : 1 ≤ V := hV1
          calc _ ≤ 21 * ((queries x).length.size + M x + 1) + 4 * cDef * 1 := by omega
            _ ≤ 21 * V + 4 * cDef * V := Nat.add_le_add_left (Nat.mul_le_mul_left _ hVge) _
            _ = (4 * cDef + 21) * V := by ring
        have h3 : 4 * cDef + 21 ≤ 3 * C1 := by dsimp only [C1]; omega
        exact (h1.trans h2).trans (Nat.mul_le_mul_right V h3)
      have hpair : (encProd (encList encItem) (encList encItem)
          (dataItemsFn x, queryItemsFn x)).length ≤ 9 * C1 ^ d1 * ((N + 1) * V ^ d1) + 1 := by
        have h1 : (encList encItem (dataItemsFn x)).length ≤ (N + 1) * (2 * M1 x + 1) := by
          have h := length_encList_le encItem (dataItemsFn x) fun item hmem =>
            hM1 x item (List.mem_append_left _ hmem)
          simp only [dataItemsFn, List.length_map] at h
          exact h.trans (Nat.mul_le_mul_right _ (by dsimp only [N]; omega))
        have h2 : (encList encItem (queryItemsFn x)).length ≤ (N + 1) * (2 * M1 x + 1) := by
          have h := length_encList_le encItem (queryItemsFn x) fun item hmem =>
            hM1 x item (List.mem_append_right _ hmem)
          simp only [queryItemsFn, length_tagQueriesFrom] at h
          exact h.trans (Nat.mul_le_mul_right _ (by dsimp only [N]; omega))
        have hNM : (N + 1) * (2 * M1 x + 1) ≤ 3 * C1 ^ d1 * ((N + 1) * V ^ d1) := by
          calc _ ≤ (N + 1) * (3 * C1 * V) := Nat.mul_le_mul_left _ hM1_le
            _ = 3 * C1 * ((N + 1) * V) := by ring
            _ ≤ 3 * C1 ^ d1 * ((N + 1) * V ^ d1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 3 hC1_le) (Nat.mul_le_mul_left _ hV_le)
        have h39 : 3 * (3 * C1 ^ d1 * ((N + 1) * V ^ d1)) =
            9 * C1 ^ d1 * ((N + 1) * V ^ d1) := by ring
        rw [length_encProd]; dsimp only; omega
      refine ⟨hD, hQ, ?_, ?_, ?_, ?_, hpair⟩
      · calc _ ≤ (N + 1) * (C1 ^ d1 * V ^ d1) := Nat.mul_le_mul (by dsimp only [N]; omega) hPdm
          _ = _ := by ring
      · calc _ ≤ (N + 1) * (C1 ^ d1 * V ^ d1) := Nat.mul_le_mul (by dsimp only [N]; omega) hPtq
          _ = _ := by ring
      · exact Nat.mul_le_mul (by dsimp only [N]; omega)
          ((by dsimp only [V]; omega : (queries x).length.size +
            listMax (fun q => (encNat q).length) (queries x) + 1 ≤ V).trans hV_le)
      · exact hPtq.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    refine hcomb_raw.mono (24 * C1 ^ d1 + 24) (fun x => ?_) (fun x => ?_)
    all_goals
      obtain ⟨hD, hQ, hdm', htq', htq1, htq2, hpair⟩ := haux x
      set U := ((data x).length + (queries x).length + 1) * ((queries x).length.size + M x + 1) ^ d1
      have h9 : 9 * C1 ^ d1 * U = 9 * (C1 ^ d1 * U) := by ring
      first
      | (set B := (encIn x).length + TD x + TQ x + U
         have hC1U : C1 ^ d1 * U ≤ C1 ^ d1 * B := Nat.mul_le_mul_left _ (by dsimp only [B]; omega)
         have hmul := mul_add_le_mul_succ (k := 24) (A := C1 ^ d1) (B := B)
         dsimp only [B] at *; omega)
      | (set B := (encIn x).length + SD x + SQ x + U
         have hC1U : C1 ^ d1 * U ≤ C1 ^ d1 * B := Nat.mul_le_mul_left _ (by dsimp only [B]; omega)
         have hmul := mul_add_le_mul_succ (k := 24) (A := C1 ^ d1) (B := B)
         dsimp only [B] at *; omega)
  -- Stage 2 & 3: radixSortLSB + gatherScan on the clean 4-term `hcomb`
  have hb1 : ComputableInO (fun x => b x + 1) encIn encNat
      (fun x => (encIn x).length + Tb x + ((encNat (b x)).length + 1) ^ 2)
      (fun x => Sb x + ((encNat (b x)).length + 1) ^ 2) :=
    (ComputableInO.natSucc.comp hb).mono 4 (fun x => by
      have : (encNat (b x)).length ≤ ((encNat (b x)).length + 1) ^ 2 := by nlinarith
      omega) (fun x => by
      have : (encNat (b x)).length ≤ ((encNat (b x)).length + 1) ^ 2 := by nlinarith
      omega)
  obtain ⟨d_rs1, hrs1⟩ := computableInO_radixSortLSB hb1 hcomb hM1
  obtain ⟨d_sc, hsc⟩ := computableInO_gatherScan encα default
  have hans := hsc.comp hrs1
  let D := max d1 (max d_rs1 d_sc) + 2
  have hC1D_pos : 1 ≤ C1 ^ D := Nat.one_le_pow _ _ hC1_pos
  have haux2 (x : γ) :
      let N := (data x).length + (queries x).length
      let W := (encNat (b x)).length + (queries x).length.size + M x + 1
      let S := radixSortLSB (b x + 1) (dataItemsFn x ++ queryItemsFn x)
      ((encNat (b x)).length + 1) ^ 2 ≤ (N + 1) * W ^ D ∧
      (N + 1) * ((queries x).length.size + M x + 1) ^ d1 ≤ (N + 1) * W ^ D ∧
      (b x + 1 + 1) * (((dataItemsFn x ++ queryItemsFn x).length + 1) *
        ((encNat (b x + 1)).length + M1 x + 1) ^ d_rs1 + 1) ≤
        2 * C1 ^ D * ((b x + 1) * ((N + 1) * W ^ D + 1)) ∧
      ((dataItemsFn x ++ queryItemsFn x).length + 1) * (M1 x + 1) ≤
        2 * C1 ^ D * ((N + 1) * W ^ D) ∧
      ((encNat (b x + 1)).length + M1 x + 1) ^ d_rs1 ≤ C1 ^ D * ((N + 1) * W ^ D) ∧
      (encList encItem S).length ≤ 3 * C1 ^ D * ((N + 1) * W ^ D) ∧
      (S.length + 1) * (listMax (fun p => (encItem p).length) S + 1) ^ d_sc ≤
        C1 ^ D * ((N + 1) * W ^ D) ∧
      (S.length + 1) * (listMax (fun p => (encItem p).length) S + 1) ≤
        2 * C1 ^ D * ((N + 1) * W ^ D) ∧
      (listMax (fun p => (encItem p).length) S + 1) ^ d_sc ≤ C1 ^ D * ((N + 1) * W ^ D) := by
    intro N W S
    have hW1 : 1 ≤ W := Nat.succ_pos _
    have hW_le : W ≤ W ^ D := Nat.le_self_pow (by dsimp only [D]; omega) W
    have hC1_le : C1 ≤ C1 ^ D := Nat.le_self_pow (by dsimp only [D]; omega) C1
    have hb1_len : (encNat (b x + 1)).length ≤ (encNat (b x)).length + 1 := by
      rw [length_encNat_eq_size, length_encNat_eq_size, Nat.size_le]
      have := Nat.lt_size_self (b x); rw [pow_succ]; omega
    have hlen_comb : (dataItemsFn x ++ queryItemsFn x).length = N := by
      simp [dataItemsFn, queryItemsFn, length_tagQueriesFrom, N]
    have hlen_S : S.length = N := by rw [(perm_radixSortLSB _ _).length_eq, hlen_comb]
    have hmaxS : listMax (fun p => (encItem p).length) S ≤ M1 x :=
      listMax_le fun p hp => hM1 x p ((perm_radixSortLSB _ _).mem_iff.1 hp)
    have hM1_CW : (encNat (b x + 1)).length + M1 x + 1 ≤ C1 * W := by
      have h1 : (encNat (b x + 1)).length + M1 x + 1 ≤
          (encNat (b x)).length + 6 * M x + (queries x).length.size + 2 * cDef + 12 := by
        dsimp only [M1]; omega
      have h2 : (encNat (b x)).length + 6 * M x + (queries x).length.size + 2 * cDef + 12 ≤
          C1 * W := by
        calc _ ≤ 20 * W + 2 * cDef * 1 := by dsimp only [W]; omega
          _ ≤ 20 * W + 2 * cDef * W := Nat.add_le_add_left (Nat.mul_le_mul_left _ hW1) _
          _ = C1 * W := by dsimp only [C1]; ring
      exact h1.trans h2
    have hPrs1 : ((encNat (b x + 1)).length + M1 x + 1) ^ d_rs1 ≤ C1 ^ D * W ^ D :=
      ((Nat.pow_le_pow_left hM1_CW d_rs1).trans_eq (Nat.mul_pow _ _ _)).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_right hC1_pos (by dsimp only [D]; omega))
          (Nat.pow_le_pow_right hW1 (by dsimp only [D]; omega)))
    have hPsc : (listMax (fun p => (encItem p).length) S + 1) ^ d_sc ≤ C1 ^ D * W ^ D :=
      ((Nat.pow_le_pow_left (by omega : listMax (fun p => (encItem p).length) S + 1 ≤ C1 * W)
        d_sc).trans_eq (Nat.mul_pow _ _ _)).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_right hC1_pos (by dsimp only [D]; omega))
          (Nat.pow_le_pow_right hW1 (by dsimp only [D]; omega)))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((Nat.pow_le_pow_left (by dsimp only [W]; omega) 2).trans
        (Nat.pow_le_pow_right hW1 (by dsimp only [D]; omega))).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp only [W]; omega) d1).trans
        (Nat.pow_le_pow_right hW1 (by dsimp only [D]; omega)))
    · rw [hlen_comb]
      have hin : (N + 1) * ((encNat (b x + 1)).length + M1 x + 1) ^ d_rs1 + 1 ≤
          C1 ^ D * ((N + 1) * W ^ D + 1) := by
        have hmul : (N + 1) * ((encNat (b x + 1)).length + M1 x + 1) ^ d_rs1 ≤
            C1 ^ D * ((N + 1) * W ^ D) := by
          calc _ ≤ (N + 1) * (C1 ^ D * W ^ D) := Nat.mul_le_mul_left _ hPrs1
            _ = _ := by ring
        have hstep : C1 ^ D * ((N + 1) * W ^ D) + 1 ≤ C1 ^ D * ((N + 1) * W ^ D + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        omega
      calc _ ≤ (2 * (b x + 1)) * (C1 ^ D * ((N + 1) * W ^ D + 1)) := Nat.mul_le_mul (by omega) hin
        _ = _ := by ring
    · rw [hlen_comb]
      calc _ ≤ (N + 1) * (C1 * W) := Nat.mul_le_mul_left _ (by omega)
        _ = C1 * ((N + 1) * W) := by ring
        _ ≤ C1 ^ D * ((N + 1) * W ^ D) := Nat.mul_le_mul hC1_le (Nat.mul_le_mul_left _ hW_le)
        _ ≤ 2 * C1 ^ D * ((N + 1) * W ^ D) := Nat.mul_le_mul_right _ (by omega)
    · exact hPrs1.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    · have h := length_encList_le encItem S (b := M1 x) fun p hp =>
        hM1 x p ((perm_radixSortLSB _ _).mem_iff.1 hp)
      rw [hlen_S] at h
      calc _ ≤ (N + 1) * (2 * M1 x + 1) := h.trans (Nat.mul_le_mul_right _ (Nat.le_succ N))
        _ ≤ (N + 1) * (2 * (C1 * W)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * C1 * ((N + 1) * W) := by ring
        _ ≤ 3 * C1 ^ D * ((N + 1) * W ^ D) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hW_le)
    · rw [hlen_S]
      calc _ ≤ (N + 1) * (C1 ^ D * W ^ D) := Nat.mul_le_mul_left _ hPsc
        _ = _ := by ring
    · rw [hlen_S]
      calc _ ≤ (N + 1) * (C1 * W) := Nat.mul_le_mul_left _ (by omega)
        _ = C1 * ((N + 1) * W) := by ring
        _ ≤ 2 * C1 ^ D * ((N + 1) * W ^ D) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hW_le)
    · exact hPsc.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  refine ⟨D, (hans.of_enc_eq
    (g := fun x => gatherAnswered (b x) default (data x) (queries x)) fun _ => rfl).mono
    (16 * C1 ^ D + 16) (fun x => ?_) (fun x => ?_)⟩
  all_goals
    obtain ⟨hb2, hd1, hrs1', hM1s, hPrs, hS, hsc1, hsc2, hsc3⟩ := haux2 x
    dsimp only [encItem] at hS hsc1 hsc2 hsc3
    set N := (data x).length + (queries x).length
    set W := (encNat (b x)).length + (queries x).length.size + M x + 1
    have ha2 : 2 * C1 ^ D * ((N + 1) * W ^ D) = 2 * (C1 ^ D * ((N + 1) * W ^ D)) := by ring
    first
    | (set B := (encIn x).length + Tb x + TD x + TQ x + (b x + 1) * ((N + 1) * W ^ D + 1)
       have hNW_b : (N + 1) * W ^ D ≤ B := by
         have : (N + 1) * W ^ D ≤ (b x + 1) * ((N + 1) * W ^ D + 1) :=
           (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
         dsimp only [B]; omega
       have hC1B : C1 ^ D * ((b x + 1) * ((N + 1) * W ^ D + 1)) ≤ C1 ^ D * B :=
         Nat.mul_le_mul_left _ (by dsimp only [B]; omega)
       have hC1NW : C1 ^ D * ((N + 1) * W ^ D) ≤ C1 ^ D * B := Nat.mul_le_mul_left _ hNW_b
       have hmul := mul_add_le_mul_succ (k := 16) (A := C1 ^ D) (B := B)
       have ha2' : 2 * C1 ^ D * ((b x + 1) * ((N + 1) * W ^ D + 1)) =
           2 * (C1 ^ D * ((b x + 1) * ((N + 1) * W ^ D + 1))) := by ring
       have ha3 : 3 * C1 ^ D * ((N + 1) * W ^ D) = 3 * (C1 ^ D * ((N + 1) * W ^ D)) := by ring
       dsimp only [B] at *; omega)
    | (set B := (encIn x).length + Sb x + SD x + SQ x + (N + 1) * W ^ D
       have hC1NW : C1 ^ D * ((N + 1) * W ^ D) ≤ C1 ^ D * B :=
         Nat.mul_le_mul_left _ (by dsimp only [B]; omega)
       have hmul := mul_add_le_mul_succ (k := 16) (A := C1 ^ D) (B := B)
       dsimp only [B] at *; omega)

/-- Native `MultiTapeTM` complexity of `gatherByKey`: quasi-linear in `|data| + |queries|` times
the key bit-widths and a polynomial in `|enc b|`, `|queries|.size`, and max entry encoding
length `M`. -/
theorem computableInO_gatherByKey {α γ : Type} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool} (default : α)
    {b : γ → ℕ} {data : γ → List (ℕ × α)} {queries : γ → List ℕ}
    {Tb Sb TD SD TQ SQ : γ → ℕ}
    (hb : ComputableInO b encIn encNat Tb Sb)
    (hdata : ComputableInO data encIn (encList (encProd encNat encα)) TD SD)
    (hqueries : ComputableInO queries encIn (encList encNat) TQ SQ)
    {M : γ → ℕ}
    (hMD : ∀ x, ∀ p ∈ data x, (encNat p.1).length ≤ M x ∧ (encα p.2).length ≤ M x)
    (hMQ : ∀ x, ∀ q ∈ queries x, (encNat q).length ≤ M x) :
    ∃ d, ComputableInO (fun x => gatherByKey (b x) default (data x) (queries x))
      encIn (encList encα)
      (fun x => (encIn x).length + Tb x + TD x + TQ x +
        (b x + (queries x).length.size + 1) *
          (((data x).length + (queries x).length + 1) *
            ((encNat (b x)).length + (queries x).length.size + M x + 1) ^ d + 1))
      (fun x => (encIn x).length + Sb x + SD x + SQ x +
        ((data x).length + (queries x).length + 1) *
          ((encNat (b x)).length + (queries x).length.size + M x + 1) ^ d) := by
  let cDef := (encα default).length
  obtain ⟨d_ans, hans⟩ := computableInO_gatherByKey_answered default hb hdata hqueries hMD hMQ
  obtain ⟨d_len, hlenQ⟩ := computableInO_listLengthBin encNat
  have hqSizePoly : ComputableInPolyTime (fun n : ℕ => n.size) encNat encNat :=
    unary_to_binary.comp binary_size
  obtain ⟨d_sz, _, hszDeg⟩ := hqSizePoly.exists_degree
  -- Collapse `hqSize` to a clean 3-term bound before passing to `computableInO_radixSortLSB`
  let dq := max d_len d_sz + 1
  have hqSize : ComputableInO (fun x => (queries x).length.size) encIn encNat
      (fun x => TQ x + ((queries x).length + 1) * ((queries x).length.size + M x + 1) ^ dq)
      (fun x => SQ x + ((queries x).length + 1) * ((queries x).length.size + M x + 1) ^ dq) := by
    have haux (x : γ) :
        let V := (queries x).length.size + M x + 1
        (encList encNat (queries x)).length ≤ 2 * (((queries x).length + 1) * V ^ dq) ∧
        ((queries x).length + 1) *
          ((queries x).length.size + listMax (fun q => (encNat q).length) (queries x) + 1) ^ d_len ≤
          ((queries x).length + 1) * V ^ dq ∧
        ((encNat (queries x).length).length + 1) ^ d_sz ≤ ((queries x).length + 1) * V ^ dq := by
      intro V
      have hV1 : 1 ≤ V := Nat.succ_pos _
      have hV_le : V ≤ V ^ dq := Nat.le_self_pow (by dsimp only [dq]; omega) V
      have hmaxQ : listMax (fun q => (encNat q).length) (queries x) ≤ M x :=
        listMax_le fun q hq => hMQ x q hq
      refine ⟨?_, ?_, ?_⟩
      · have h := length_encList_le encNat (queries x) (b := M x) fun q hq => hMQ x q hq
        calc _ ≤ (queries x).length * (2 * V) :=
              h.trans (Nat.mul_le_mul_left _ (by dsimp only [V]; omega))
          _ ≤ ((queries x).length + 1) * (2 * V) := Nat.mul_le_mul_right _ (Nat.le_succ _)
          _ = 2 * (((queries x).length + 1) * V) := by ring
          _ ≤ 2 * (((queries x).length + 1) * V ^ dq) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hV_le)
      · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp only [V]; omega) d_len).trans
          (Nat.pow_le_pow_right hV1 (by dsimp only [dq]; omega)))
      · have h1 : (encNat (queries x).length).length + 1 ≤ V := by
          rw [length_encNat_eq_size]; dsimp only [V]; omega
        exact ((Nat.pow_le_pow_left h1 d_sz).trans
          (Nat.pow_le_pow_right hV1 (by dsimp only [dq]; omega))).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    refine (hszDeg.inO.comp (hlenQ.comp hqueries)).mono 8 (fun x => ?_) (fun x => ?_)
    all_goals
      obtain ⟨hQ, hlen, hsz⟩ := haux x
      dsimp only [Function.comp_apply]
      omega
  let M2 (x : γ) : ℕ := 2 * (queries x).length.size + M x + cDef + 4
  have hM2 : ∀ x, ∀ r ∈ gatherAnswered (b x) default (data x) (queries x),
      (encProd encBits encα r).length ≤ M2 x := by
    intro x r hr
    unfold gatherAnswered at hr
    let dI : List (List Bool × GatherPayload α) :=
      (data x).map fun p => (false :: Nat.bits p.1, ⟨false, p.1, p.2, 0⟩)
    let qI := tagQueriesFrom default 0 (queries x)
    have hperm := perm_radixSortLSB (b x + 1) (dI ++ qI)
    have hall : ∀ item ∈ radixSortLSB (b x + 1) (dI ++ qI),
        (encNat item.2.pos).length ≤ (queries x).length.size ∧
          (encα item.2.val).length ≤ M x + cDef := by
      intro item hmem
      have hmem' := hperm.mem_iff.1 hmem
      rw [List.mem_append] at hmem'
      rcases hmem' with hd | hq
      · dsimp only [dI] at hd
        rw [List.mem_map] at hd
        obtain ⟨⟨idx, v⟩, hdv, rfl⟩ := hd
        have hv := (hMD x (idx, v) hdv).2
        dsimp only at hv
        have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
        dsimp only; omega
      · dsimp only [qI] at hq
        rw [tagQueriesFrom_eq_map_zipIdx, List.mem_map] at hq
        obtain ⟨⟨idx, pos⟩, hzip, rfl⟩ := hq
        have hpos : (encNat pos).length ≤ (queries x).length.size := by
          rw [length_encNat_eq_size]
          have := List.snd_lt_of_mem_zipIdx hzip
          exact Nat.size_le_size (by omega)
        dsimp only; omega
    have hscan_mem : ∀ (st₀ : GatherScanState α) (l : List (List Bool × GatherPayload α)),
        (encα st₀.curVal).length ≤ M x + cDef →
        (∀ item ∈ l, (encNat item.2.pos).length ≤ (queries x).length.size ∧
          (encα item.2.val).length ≤ M x + cDef) →
        ∀ p ∈ gatherScan default st₀ l, (encProd encBits encα p).length ≤ M2 x := by
      intro st₀ l
      induction l generalizing st₀ with
      | nil => intro _ _ p hp; simp [gatherScan] at hp
      | cons a t ih =>
        intro hst0 hl p hp
        obtain ⟨hpos_a, hval_a⟩ := hl a (List.mem_cons_self ..)
        have hst1 : (encα (gatherScanNext st₀ a).curVal).length ≤ M x + cDef := by
          unfold gatherScanNext
          cases hq : a.2.isQuery
          · simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact hval_a
          · simp only [hq, ↓reduceIte]; exact hst0
        unfold gatherScan at hp
        rw [List.mem_append] at hp
        rcases hp with he | ht
        · unfold gatherScanEmit at he
          cases hq : a.2.isQuery
          · simp [hq] at he
          · simp only [hq, ↓reduceIte, List.mem_singleton] at he
            subst he
            rw [length_encProd]
            have hbits : (encBits (Nat.bits a.2.pos)).length = (encNat a.2.pos).length := rfl
            dsimp only [M2]
            split_ifs <;> omega
        · exact ih (gatherScanNext st₀ a) hst1
            (fun item hm => hl item (List.mem_cons_of_mem _ hm)) p ht
    exact hscan_mem ⟨false, 0, default⟩ _ (by dsimp only; omega) hall r hr
  obtain ⟨d_rs2, hrs2⟩ := computableInO_radixSortLSB hqSize hans hM2
  obtain ⟨d_snd, hsnd⟩ := computableInO_streamMap (encA := encProd encBits encα) (encB := encα)
    Prod.snd (snd encBits encα)
  have hfull := hsnd.comp hrs2
  let D := max (max d_ans dq) (max d_rs2 d_snd) + 2
  let C0 := cDef + 10
  have hC0_pos : 1 ≤ C0 := by dsimp only [C0]; omega
  have hC0D_pos : 1 ≤ C0 ^ D := Nat.one_le_pow _ _ hC0_pos
  have haux3 (x : γ) :
      let N := (data x).length + (queries x).length
      let qS := (queries x).length.size
      let W := (encNat (b x)).length + qS + M x + 1
      let ans := gatherAnswered (b x) default (data x) (queries x)
      ((queries x).length + 1) * (qS + M x + 1) ^ dq ≤ (N + 1) * W ^ D ∧
      (b x + 1) * ((N + 1) * W ^ d_ans + 1) ≤ (b x + qS + 1) * ((N + 1) * W ^ D + 1) ∧
      (N + 1) * W ^ d_ans ≤ (N + 1) * W ^ D ∧
      (qS + 1) * ((ans.length + 1) * ((encNat qS).length + M2 x + 1) ^ d_rs2 + 1) ≤
        C0 ^ D * ((b x + qS + 1) * ((N + 1) * W ^ D + 1)) ∧
      (ans.length + 1) * (M2 x + 1) ≤ 2 * C0 ^ D * ((N + 1) * W ^ D) ∧
      ((encNat qS).length + M2 x + 1) ^ d_rs2 ≤ C0 ^ D * ((N + 1) * W ^ D) ∧
      (encList (encProd encBits encα) (radixSortLSB qS ans)).length ≤
        3 * C0 ^ D * ((N + 1) * W ^ D) ∧
      ((radixSortLSB qS ans).length + 1) *
        (listMax (fun p => (encProd encBits encα p).length) (radixSortLSB qS ans) + 1) ^ d_snd ≤
        C0 ^ D * ((N + 1) * W ^ D) := by
    intro N qS W ans
    have hW1 : 1 ≤ W := Nat.succ_pos _
    have hW_le : W ≤ W ^ D := Nat.le_self_pow (by dsimp only [D]; omega) W
    have hC0_le : C0 ≤ C0 ^ D := Nat.le_self_pow (by dsimp only [D]; omega) C0
    have hqS_len : (encNat qS).length ≤ qS := length_encNat_le_self qS
    have hlen_ans : ans.length ≤ N := by
      dsimp only [ans, gatherAnswered]
      have hgen : ∀ (st₀ : GatherScanState α) (l : List (List Bool × GatherPayload α)),
          (gatherScan default st₀ l).length ≤ l.length := by
        intro st₀ l
        induction l generalizing st₀ with
        | nil => simp [gatherScan]
        | cons a t ih =>
          unfold gatherScan gatherScanEmit
          cases hq : a.2.isQuery
          · simp only [hq, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons]
            exact (ih _).trans (Nat.le_succ _)
          · simp only [hq, ↓reduceIte, List.singleton_append, List.length_cons]
            exact Nat.succ_le_succ (ih _)
      have hlen_s : (radixSortLSB (b x + 1)
          (((data x).map fun p => (false :: Nat.bits p.1, ⟨false, p.1, p.2, 0⟩)) ++
            tagQueriesFrom default 0 (queries x))).length = N := by
        rw [(perm_radixSortLSB _ _).length_eq]; simp [length_tagQueriesFrom, N]
      exact (hgen _ _).trans_eq hlen_s
    have hlen_rs2 : (radixSortLSB qS ans).length ≤ N := by
      rw [(perm_radixSortLSB _ _).length_eq]; exact hlen_ans
    have hmaxR : listMax (fun p => (encProd encBits encα p).length)
        (radixSortLSB qS ans) ≤ M2 x :=
      listMax_le fun p hp => hM2 x p ((perm_radixSortLSB _ _).mem_iff.1 hp)
    have hM2_CW : (encNat qS).length + M2 x + 1 ≤ C0 * W := by
      have h1 : (encNat qS).length + M2 x + 1 ≤ 3 * qS + M x + cDef + 5 := by
        dsimp only [M2]; omega
      have h2 : 3 * qS + M x + cDef + 5 ≤ C0 * W := by
        calc _ ≤ 10 * W + cDef * 1 := by dsimp only [W]; omega
          _ ≤ 10 * W + cDef * W := Nat.add_le_add_left (Nat.mul_le_mul_left _ hW1) _
          _ = C0 * W := by dsimp only [C0]; ring
      exact h1.trans h2
    have hPrs2 : ((encNat qS).length + M2 x + 1) ^ d_rs2 ≤ C0 ^ D * W ^ D :=
      ((Nat.pow_le_pow_left hM2_CW d_rs2).trans_eq (Nat.mul_pow _ _ _)).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_right hC0_pos (by dsimp only [D]; omega))
          (Nat.pow_le_pow_right hW1 (by dsimp only [D]; omega)))
    have hPsnd : (listMax (fun p => (encProd encBits encα p).length)
        (radixSortLSB qS ans) + 1) ^ d_snd ≤ C0 ^ D * W ^ D :=
      ((Nat.pow_le_pow_left (by omega : listMax (fun p => (encProd encBits encα p).length)
        (radixSortLSB qS ans) + 1 ≤ C0 * W) d_snd).trans_eq (Nat.mul_pow _ _ _)).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_right hC0_pos (by dsimp only [D]; omega))
          (Nat.pow_le_pow_right hW1 (by dsimp only [D]; omega)))
    have hW_ans : W ^ d_ans ≤ W ^ D := Nat.pow_le_pow_right hW1 (by dsimp only [D]; omega)
    refine ⟨?_, ?_, Nat.mul_le_mul_left _ hW_ans, ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.mul_le_mul (by dsimp only [N]; omega)
        ((Nat.pow_le_pow_left (by dsimp only [W]; omega) dq).trans
          (Nat.pow_le_pow_right hW1 (by dsimp only [D]; omega)))
    · exact Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hW_ans) 1)
    · have hin : (ans.length + 1) * ((encNat qS).length + M2 x + 1) ^ d_rs2 + 1 ≤
          C0 ^ D * ((N + 1) * W ^ D + 1) := by
        have hmul : (ans.length + 1) * ((encNat qS).length + M2 x + 1) ^ d_rs2 ≤
            C0 ^ D * ((N + 1) * W ^ D) := by
          calc _ ≤ (N + 1) * (C0 ^ D * W ^ D) :=
                Nat.mul_le_mul (Nat.add_le_add_right hlen_ans 1) hPrs2
            _ = _ := by ring
        have hstep : C0 ^ D * ((N + 1) * W ^ D) + 1 ≤ C0 ^ D * ((N + 1) * W ^ D + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        omega
      calc _ ≤ (b x + qS + 1) * (C0 ^ D * ((N + 1) * W ^ D + 1)) := Nat.mul_le_mul (by omega) hin
        _ = _ := by ring
    · calc _ ≤ (N + 1) * (C0 * W) := Nat.mul_le_mul (Nat.add_le_add_right hlen_ans 1) (by omega)
        _ = C0 * ((N + 1) * W) := by ring
        _ ≤ 2 * C0 ^ D * ((N + 1) * W ^ D) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hW_le)
    · exact hPrs2.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    · have h := length_encList_le (encProd encBits encα) (radixSortLSB qS ans) (b := M2 x)
        fun p hp => hM2 x p ((perm_radixSortLSB _ _).mem_iff.1 hp)
      calc _ ≤ (N + 1) * (2 * M2 x + 1) :=
            h.trans (Nat.mul_le_mul_right _ (hlen_rs2.trans (Nat.le_succ N)))
        _ ≤ (N + 1) * (2 * (C0 * W)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * C0 * ((N + 1) * W) := by ring
        _ ≤ 3 * C0 ^ D * ((N + 1) * W ^ D) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hW_le)
    · calc _ ≤ (N + 1) * (C0 ^ D * W ^ D) :=
          Nat.mul_le_mul (Nat.add_le_add_right hlen_rs2 1) hPsnd
        _ = _ := by ring
  refine ⟨D, (hfull.of_enc_eq
    (g := fun x => gatherByKey (b x) default (data x) (queries x)) fun _ => rfl).mono
    (16 * C0 ^ D + 16) (fun x => ?_) (fun x => ?_)⟩
  all_goals
    obtain ⟨hdq, hans1, hans2, hrs2', hM2s, hPrs, hR, hsnd'⟩ := haux3 x
    set N := (data x).length + (queries x).length
    set qS := (queries x).length.size
    set W := (encNat (b x)).length + qS + M x + 1
    have ha3 : 3 * C0 ^ D * ((N + 1) * W ^ D) = 3 * (C0 ^ D * ((N + 1) * W ^ D)) := by ring
    first
    | (set B := (encIn x).length + Tb x + TD x + TQ x + (b x + qS + 1) * ((N + 1) * W ^ D + 1)
       have hNW_b : (N + 1) * W ^ D ≤ B := by
         have : (N + 1) * W ^ D ≤ (b x + qS + 1) * ((N + 1) * W ^ D + 1) :=
           (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
         dsimp only [B]; omega
       have hC0B : C0 ^ D * ((b x + qS + 1) * ((N + 1) * W ^ D + 1)) ≤ C0 ^ D * B :=
         Nat.mul_le_mul_left _ (by dsimp only [B]; omega)
       have hC0NW : C0 ^ D * ((N + 1) * W ^ D) ≤ C0 ^ D * B := Nat.mul_le_mul_left _ hNW_b
       have hmul := mul_add_le_mul_succ (k := 16) (A := C0 ^ D) (B := B)
       dsimp only [B] at *; omega)
    | (set B := (encIn x).length + Sb x + SD x + SQ x + (N + 1) * W ^ D
       have hC0NW : C0 ^ D * ((N + 1) * W ^ D) ≤ C0 ^ D * B :=
         Nat.mul_le_mul_left _ (by dsimp only [B]; omega)
       have hmul := mul_add_le_mul_succ (k := 16) (A := C0 ^ D) (B := B)
       have ha2 : 2 * C0 ^ D * ((N + 1) * W ^ D) = 2 * (C0 ^ D * ((N + 1) * W ^ D)) := by ring
       dsimp only [B] at *; omega)

/-- Native `MultiTapeTM` complexity of `gatherByIndex`: quasi-linear in `|table| + |queries|`
times the index bit-widths and a polynomial in `|enc b|`, `(|table| + |queries|).size`, and max
entry encoding length `M`. -/
theorem computableInO_gatherByIndex {α γ : Type} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool} (default : α)
    {b : γ → ℕ} {table : γ → List α} {queries : γ → List ℕ}
    {Tb Sb TT ST TQ SQ : γ → ℕ}
    (hb : ComputableInO b encIn encNat Tb Sb)
    (htable : ComputableInO table encIn (encList encα) TT ST)
    (hqueries : ComputableInO queries encIn (encList encNat) TQ SQ)
    {M : γ → ℕ}
    (hMT : ∀ x, ∀ v ∈ table x, (encα v).length ≤ M x)
    (hMQ : ∀ x, ∀ q ∈ queries x, (encNat q).length ≤ M x) :
    ∃ d, ComputableInO (fun x => gatherByIndex (b x) default (table x) (queries x))
      encIn (encList encα)
      (fun x => (encIn x).length + Tb x + TT x + TQ x +
        (b x + ((table x).length + (queries x).length).size + 1) *
          (((table x).length + (queries x).length + 1) *
            ((encNat (b x)).length + ((table x).length + (queries x).length).size + M x + 1) ^ d +
            1))
      (fun x => (encIn x).length + Sb x + ST x + SQ x +
        ((table x).length + (queries x).length + 1) *
          ((encNat (b x)).length + ((table x).length + (queries x).length).size +
            M x + 1) ^ d) := by
  obtain ⟨di, hidx⟩ := computableInO_indexEntriesFrom encα
  have hdata := hidx.comp htable
  let M' (x : γ) : ℕ := M x + ((table x).length + (queries x).length).size
  have hMD : ∀ x, ∀ p ∈ indexEntriesFrom 0 (table x),
      (encNat p.1).length ≤ M' x ∧ (encα p.2).length ≤ M' x := by
    intro x p hp
    rw [indexEntriesFrom_eq_zipIdx, List.mem_map] at hp
    obtain ⟨⟨v, pos⟩, hzip, rfl⟩ := hp
    refine ⟨?_, (hMT x v (fst_mem_of_mem_zipIdx hzip)).trans (Nat.le_add_right _ _)⟩
    rw [Prod.swap_prod_mk, length_encNat_eq_size]
    have hpos := List.snd_lt_of_mem_zipIdx hzip
    exact (Nat.size_le_size (by omega : pos ≤ (table x).length + (queries x).length)).trans
      (Nat.le_add_left _ _)
  obtain ⟨dk, hk⟩ := computableInO_gatherByKey default hb hdata hqueries (M := M') hMD
    (fun x q hq => (hMQ x q hq).trans (Nat.le_add_right _ _))
  let D := max di dk + 2
  refine ⟨D, (hk.of_enc_eq
    (g := fun x => gatherByIndex (b x) default (table x) (queries x)) fun _ => rfl).mono
    (32 * 2 ^ dk + 32) (fun x => ?_) (fun x => ?_)⟩
  all_goals
    set N := (table x).length + (queries x).length
    set W := (encNat (b x)).length + N.size + M x + 1
    have hW1 : 1 ≤ W := by dsimp only [W]; omega
    have hWD1 : 1 ≤ W ^ D := Nat.one_le_pow _ _ hW1
    have hW_le : W ≤ W ^ D := Nat.le_self_pow (by dsimp only [D]; omega) W
    have hlen_idx : (indexEntriesFrom 0 (table x)).length = (table x).length :=
      length_indexEntriesFrom 0 (table x)
    have hts_le : (table x).length.size ≤ N.size := Nat.size_le_size (Nat.le_add_right _ _)
    have hqs_le : (queries x).length.size ≤ N.size := Nat.size_le_size (Nat.le_add_left _ _)
    have hmaxT : listMax (fun v => (encα v).length) (table x) ≤ M x :=
      listMax_le fun v hv => hMT x v hv
    have hlen_T : (encList encα (table x)).length ≤ 2 * ((N + 1) * W) := by
      have h := length_encList_le encα (table x) (b := M x) fun v hv => hMT x v hv
      have h1 : 2 * M x + 1 ≤ 2 * W := by dsimp only [W]; omega
      calc _ ≤ (table x).length * (2 * W) := h.trans (Nat.mul_le_mul_left _ h1)
        _ ≤ (N + 1) * (2 * W) := Nat.mul_le_mul_right _ (by dsimp only [N]; omega)
        _ = _ := by ring
    have hP_di : ((table x).length.size + listMax (fun v => (encα v).length) (table x) + 1) ^ di ≤
        W ^ D :=
      (Nat.pow_le_pow_left (by dsimp only [W]; omega) di).trans
        (Nat.pow_le_pow_right hW1 (by dsimp only [D]; omega))
    have hP_di_mul :
        ((table x).length.size + listMax (fun v => (encα v).length) (table x) + 1) ^ di ≤
          (N + 1) * W ^ D :=
      hP_di.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hP_dk : ((encNat (b x)).length + (queries x).length.size + M' x + 1) ^ dk ≤
        2 ^ dk * W ^ D := by
      have hb1 : (encNat (b x)).length + (queries x).length.size + M' x + 1 ≤ 2 * W := by
        dsimp only [M', W, N] at hqs_le ⊢; omega
      exact ((Nat.pow_le_pow_left hb1 dk).trans_eq (Nat.mul_pow 2 W dk)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by dsimp only [D]; omega)))
    have hmul_di : ((table x).length + 1) *
        ((table x).length.size + listMax (fun v => (encα v).length) (table x) + 1) ^ di ≤
        (N + 1) * W ^ D := Nat.mul_le_mul (by dsimp only [N]; omega) hP_di
    have hmul_di1 : ((table x).length + 1) *
        ((table x).length.size + listMax (fun v => (encα v).length) (table x) + 1) ≤
        (N + 1) * W ^ D :=
      Nat.mul_le_mul (by dsimp only [N]; omega)
        ((by dsimp only [W]; omega : (table x).length.size +
          listMax (fun v => (encα v).length) (table x) + 1 ≤ W).trans hW_le)
    have hmul_dk : (N + 1) * ((encNat (b x)).length + (queries x).length.size + M' x + 1) ^ dk ≤
        2 ^ dk * ((N + 1) * W ^ D) := by
      calc _ ≤ (N + 1) * (2 ^ dk * W ^ D) := Nat.mul_le_mul_left _ hP_dk
        _ = _ := by ring
    have hNW_b : (N + 1) * W ^ D ≤ (b x + N.size + 1) * ((N + 1) * W ^ D + 1) :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hNW_le : (N + 1) * W ≤ (N + 1) * W ^ D := Nat.mul_le_mul_left _ hW_le
    have h1_2dk : 1 ≤ 2 ^ dk := Nat.one_le_pow dk 2 (by decide)
    have h1_NW : 1 ≤ (N + 1) * W ^ D := Nat.mul_pos (Nat.succ_pos _) hWD1
    have hdk_full : (b x + (queries x).length.size + 1) *
        (((indexEntriesFrom 0 (table x)).length + (queries x).length + 1) *
          ((encNat (b x)).length + (queries x).length.size + M' x + 1) ^ dk + 1) ≤
        2 ^ dk * ((b x + N.size + 1) * ((N + 1) * W ^ D + 1)) := by
      rw [hlen_idx]
      have hinner : (N + 1) *
          ((encNat (b x)).length + (queries x).length.size + M' x + 1) ^ dk + 1 ≤
          2 ^ dk * ((N + 1) * W ^ D + 1) := by nlinarith
      calc _ ≤ (b x + N.size + 1) * (2 ^ dk * ((N + 1) * W ^ D + 1)) :=
            Nat.mul_le_mul (by omega) hinner
        _ = _ := by ring
    dsimp only [Function.comp_apply] at hdk_full ⊢
    rw [hlen_idx] at hdk_full ⊢
    have hmul_dk' : ((table x).length + (queries x).length + 1) *
        ((encNat (b x)).length + (queries x).length.size + M' x + 1) ^ dk ≤
        2 ^ dk * ((N + 1) * W ^ D) := hmul_dk
    first
    | (set B_rhs := (encIn x).length + Tb x + TT x + TQ x +
         (b x + N.size + 1) * ((N + 1) * W ^ D + 1)
       have hU1 : (b x + N.size + 1) * ((N + 1) * W ^ D + 1) ≤ B_rhs := by
         dsimp only [B_rhs]; omega
       have hU2 : 2 ^ dk * ((b x + N.size + 1) * ((N + 1) * W ^ D + 1)) ≤ 2 ^ dk * B_rhs :=
         Nat.mul_le_mul_left _ hU1
       have hU3 : (N + 1) * W ^ D ≤ B_rhs := hNW_b.trans hU1
       have hU8 := mul_add_le_mul_succ (k := 32) (A := 2 ^ dk) (B := B_rhs)
       dsimp only [B_rhs] at *; omega)
    | (set B_rhs := (encIn x).length + Sb x + ST x + SQ x + (N + 1) * W ^ D
       have hU1 : (N + 1) * W ^ D ≤ B_rhs := by dsimp only [B_rhs]; omega
       have hU2 : 2 ^ dk * ((N + 1) * W ^ D) ≤ 2 ^ dk * B_rhs := Nat.mul_le_mul_left _ hU1
       have hU8 := mul_add_le_mul_succ (k := 32) (A := 2 ^ dk) (B := B_rhs)
       dsimp only [B_rhs] at *; omega)

end Gather

end Turing.MultiTapeTM
