/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.Table
public import CslibFrontier.Probability.HashFamily.MultiplyShift
import Mathlib.Data.Nat.Log

/-!
# Concrete `w`-bit Word-RAM layout for FKS two-level perfect hashing

This file defines the concrete `w`-bit Word-RAM representation of a Fredman–Komlós–Szemerédi
two-level static dictionary [FredmanKomlosSzemeredi1984] ([CLRS2009], Section 11.5) instantiated
with Dietzfelbinger's multiply-shift universal hash family
[DietzfelbingerHagerupKatajainenPenttonen1997] (`Cslib.Probability.multiplyShift`), where every
top-level and secondary seed is a single `w`-bit word `< 2 ^ (w₀ - 1)`.

## Memory layout

Given a universe bit-width `w₀ > 0` (keys `x < 2 ^ w₀`, machine word width `w ≥ 2 * w₀`), a table
`T : Table w₀` with `2 ^ T.topBits` top-level buckets occupies a contiguous relocation-invariant
block `[base, base + T.wordSize keys)` of `3 + 3 * 2 ^ T.topBits + ∑ j, T.width keys j` words:

* **Global header (`3` words at `base + 0 .. base + 2`):** `[w₀, T.topBits, T.topSeed]`.
* **Bucket header table (`3 * 2 ^ T.topBits` words at `base + 3 + 3 * j`):** for each bucket
  `j < 2 ^ T.topBits`, `[0, 0, 0]` if bucket `j` is empty, otherwise
  `[T.relOffset keys j, T.secBits j, T.secSeed j]`. Since every nonempty block starts after the
  header region (`T.relOffset keys j ≥ 3 + 3 * 2 ^ T.topBits ≥ 6 > 0`), `0` unambiguously marks an
  empty bucket without an extra word.
* **Secondary slot blocks (`∑ j, T.width keys j` words):** contiguous blocks of `2 ^ T.secBits j`
  words for each nonempty bucket `j`. Each slot holds `x + 1` if key `x` maps there and `0` if
  empty, storing key `0` as `1` with no sentinel collision and `1 ≤ x + 1 ≤ 2 ^ w₀ < 2 ^ w`.

Because `multiplyShift w₀ M` hashes into power-of-two ranges `2 ^ M` and is `(2 / 2 ^ M)`-universal
rather than `1 / m`-universal, the canonical bit-widths are
`topBits w₀ n = min w₀ ⌈log₂(2 n)⌉` and `secBits w₀ b = min w₀ ⌈log₂(2 b (b - 1))⌉`. Every valid
table (`Table.Valid`) has `2 ^ T.topBits ≤ 4 n + 1`, `∑ b_j² ≤ 4 n`, and `2 ^ T.secBits j ≤ 4 b_j²`
on nonempty buckets, yielding the linear word-space bound `T.wordSize keys ≤ 28 * keys.length + 6`.

## Main definitions

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.headerSize`, `topBits`, `secBits`,
  `spaceBound`: power-of-two dimension formulas and linear word-space envelope `28 * n + 6`.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.Table`: concrete two-level FKS descriptor
  with 1-word multiply-shift seeds.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.Table.bucket`, `width`, `relOffset`,
  `wordSize`, `relSlot`, `SecondaryInjective`, `Valid`: bucket layout and validity predicate.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.Table.wordAt`, `StoredAt`, `emptyTable`:
  relocation-invariant word array, Word-RAM memory representation, and empty table.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.Table.multiplyShiftFamily`,
  `Table.toDescription`: connection to the abstract `PerfectHashing.Description` interface.

## Main results

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.two_pow_topBits_le`,
  `two_pow_secBits_le`: power-of-two rounding bounds for canonical bucket and block widths.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.Table.relSlot_injOn`,
  `Table.wordAt_relSlot`, `Table.mem_of_wordAt_eq_succ`: distinctness and exact slot decoding under
  `SecondaryInjective`.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.Table.wordSize_le_of_valid`: linear
  word-space bound `T.wordSize keys ≤ 28 * keys.length + 6`.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.Table.wordAt_fits`: every stored word
  fits in `w` bits when `0 < w₀`, `2 * w₀ ≤ w`, and `Fits w (T.wordSize keys)`.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.Table.runLookup_toDescription`:
  correspondence with abstract `PerfectHashing.runLookup`.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed.,
  Section 11.5][CLRS2009]
* [M. Dietzfelbinger, T. Hagerup, J. Katajainen and M. Penttonen, *A Reliable Randomized Algorithm
  for the Closest-Pair Problem*, Lemma 2.4][DietzfelbingerHagerupKatajainenPenttonen1997]
* [M. L. Fredman, J. Komlós and E. Szemerédi, *Storing a Sparse Table with O(1) Worst Case Access
  Time*][FredmanKomlosSzemeredi1984]
-/

@[expose] public section

namespace Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM

open Finset Cslib.Probability Cslib.WordRAM

/-! ### Dimension formulas and linear space envelope -/

/-- Number of header words (3-word global header plus `2 ^ M` 3-word bucket headers). -/
def headerSize (M : ℕ) : ℕ :=
  3 + 3 * 2 ^ M

/-- Canonical top-level output bit-width `min w₀ ⌈log₂(2 n)⌉` for `n` keys in `Fin (2 ^ w₀)`. -/
def topBits (w₀ n : ℕ) : ℕ :=
  min w₀ (Nat.clog 2 (2 * n))

/-- Canonical secondary output bit-width `min w₀ ⌈log₂(2 b (b - 1))⌉` for a bucket of `b` keys. -/
def secBits (w₀ b : ℕ) : ℕ :=
  min w₀ (Nat.clog 2 (2 * b * (b - 1)))

/-- Linear word-space upper bound `28 * n + 6` for a valid Word-RAM FKS table of `n` keys. -/
def spaceBound (n : ℕ) : ℕ :=
  28 * n + 6

theorem topBits_le (w₀ n : ℕ) : topBits w₀ n ≤ w₀ :=
  min_le_left _ _

theorem secBits_le (w₀ b : ℕ) : secBits w₀ b ≤ w₀ :=
  min_le_left _ _

theorem secBits_of_le_one {w₀ b : ℕ} (hb : b ≤ 1) : secBits w₀ b = 0 := by
  have h0 : 2 * b * (b - 1) = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> rfl
  simp [secBits, h0]

/-- Helper: `2 ^ (Nat.clog 2 m) ≤ 2 * m` whenever `1 ≤ m`. -/
private theorem two_pow_clog_le_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · simp
  · have hpos : 0 < Nat.clog 2 m := (Nat.clog_pos (by decide) hgt)
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (Nat.sub_lt hpos Nat.one_pos)
    calc 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ ≤ 2 * m := by omega

/-- The canonical top-level bucket count satisfies `2 ^ topBits w₀ n ≤ 4 * n + 1`. -/
theorem two_pow_topBits_le (w₀ n : ℕ) : 2 ^ topBits w₀ n ≤ 4 * n + 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [topBits]
  · calc 2 ^ topBits w₀ n ≤ 2 ^ Nat.clog 2 (2 * n) :=
          Nat.pow_le_pow_right two_pos (min_le_right _ _)
      _ ≤ 2 * (2 * n) := two_pow_clog_le_two_mul (by omega)
      _ ≤ 4 * n + 1 := by omega

/-- For every nonempty bucket of `b` keys, `2 ^ secBits w₀ b ≤ 4 * b ^ 2`. -/
theorem two_pow_secBits_le {w₀ b : ℕ} (hb : b ≠ 0) : 2 ^ secBits w₀ b ≤ 4 * b ^ 2 := by
  rcases le_or_gt b 1 with h1 | h2
  · rw [secBits_of_le_one h1, pow_zero]
    have : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb)
    omega
  · have hb1 : 1 ≤ b - 1 := by omega
    have hmul1 : 1 ≤ 2 * b * (b - 1) := by nlinarith
    have hmul2 : 2 * (2 * b * (b - 1)) ≤ 4 * b ^ 2 := by
      have hle : b - 1 ≤ b := Nat.sub_le b 1
      nlinarith
    calc 2 ^ secBits w₀ b ≤ 2 ^ Nat.clog 2 (2 * b * (b - 1)) :=
          Nat.pow_le_pow_right two_pos (min_le_right _ _)
      _ ≤ 2 * (2 * b * (b - 1)) := two_pow_clog_le_two_mul hmul1
      _ ≤ 4 * b ^ 2 := hmul2

/-! ### Concrete Word-RAM FKS table descriptor -/

/-- A concrete two-level FKS hash table descriptor over `w₀`-bit keys (`Fin (2 ^ w₀)`), with single
`w`-bit multiply-shift seeds at both levels. -/
structure Table (w₀ : ℕ) where
  /-- Top-level output bit-width `M₀ ≤ w₀`, giving `2 ^ M₀` buckets. -/
  topBits : ℕ
  /-- `topBits` does not exceed the universe bit-width `w₀`. -/
  topBits_le : topBits ≤ w₀
  /-- Top-level multiply-shift seed `< 2 ^ (w₀ - 1)`. -/
  topSeed : Fin (2 ^ (w₀ - 1))
  /-- Secondary output bit-width `M_j ≤ w₀` for each bucket `j < 2 ^ topBits`. -/
  secBits : Fin (2 ^ topBits) → ℕ
  /-- Each secondary output bit-width does not exceed `w₀`. -/
  secBits_le : ∀ j, secBits j ≤ w₀
  /-- Secondary multiply-shift seed `< 2 ^ (w₀ - 1)` for each bucket `j`. -/
  secSeed : Fin (2 ^ topBits) → Fin (2 ^ (w₀ - 1))

namespace Table

variable {w₀ : ℕ}

/-- Top-level multiply-shift bucket index in `Fin (2 ^ T.topBits)`. -/
def topHash (T : Table w₀) (x : Fin (2 ^ w₀)) : Fin (2 ^ T.topBits) :=
  ⟨multiplyShift w₀ T.topBits T.topSeed x,
    Nat.div_lt_of_lt_mul <| by
      rw [← pow_add, Nat.sub_add_cancel T.topBits_le]
      exact Nat.mod_lt _ (by positivity)⟩

/-- Secondary multiply-shift slot index for bucket `j` in `Fin (2 ^ T.secBits j)`. -/
def secHash (T : Table w₀) (j : Fin (2 ^ T.topBits)) (x : Fin (2 ^ w₀)) : Fin (2 ^ T.secBits j) :=
  ⟨multiplyShift w₀ (T.secBits j) (T.secSeed j) x,
    Nat.div_lt_of_lt_mul <| by
      rw [← pow_add, Nat.sub_add_cancel (T.secBits_le j)]
      exact Nat.mod_lt _ (by positivity)⟩

/-- Keys of `keys` routed to bucket `j` by `T.topHash`. -/
def bucket (T : Table w₀) (keys : List (Fin (2 ^ w₀))) (j : Fin (2 ^ T.topBits)) :
    Finset (Fin (2 ^ w₀)) :=
  keys.toFinset.filter fun x => T.topHash x = j

/-- Number of secondary slot words allocated for bucket `j` (`0` when empty). -/
def width (T : Table w₀) (keys : List (Fin (2 ^ w₀))) (j : Fin (2 ^ T.topBits)) : ℕ :=
  if (T.bucket keys j).card = 0 then 0 else 2 ^ T.secBits j

/-- Relative word offset (from `base`) of the secondary slot block for bucket `j`. -/
def relOffset (T : Table w₀) (keys : List (Fin (2 ^ w₀))) (j : Fin (2 ^ T.topBits)) : ℕ :=
  headerSize T.topBits + ∑ i ∈ Iio j, T.width keys i

/-- Total number of `w`-bit words occupied by the table. -/
def wordSize (T : Table w₀) (keys : List (Fin (2 ^ w₀))) : ℕ :=
  headerSize T.topBits + ∑ j, T.width keys j

/-- Relative word offset (from `base`) of the slot assigned to key `x`. -/
def relSlot (T : Table w₀) (keys : List (Fin (2 ^ w₀))) (x : Fin (2 ^ w₀)) : ℕ :=
  T.relOffset keys (T.topHash x) + (T.secHash (T.topHash x) x).val

/-- Each bucket's secondary multiply-shift hash is injective on the keys landing in that bucket. -/
def SecondaryInjective (T : Table w₀) (keys : List (Fin (2 ^ w₀))) : Prop :=
  ∀ j, Set.InjOn (T.secHash j) (T.bucket keys j)

/-- Full FKS space-and-injectivity validity for a Word-RAM multiply-shift table: at most `4 n + 1`
buckets, squared bucket sizes summing to at most `4 n`, secondary blocks of at most `4 b_j²` words,
and collision-free secondary hashes on every bucket. -/
structure Valid (T : Table w₀) (keys : List (Fin (2 ^ w₀))) : Prop where
  /-- Linear bucket-table width (`2 ^ T.topBits ≤ 4 * n + 1`). -/
  topBuckets_le : 2 ^ T.topBits ≤ 4 * keys.length + 1
  /-- FKS first-level bound: squared bucket sizes sum to at most `4 * n`. -/
  sum_sq_le : ∑ j, (T.bucket keys j).card ^ 2 ≤ 4 * keys.length
  /-- Power-of-two secondary block width bound (`2 ^ T.secBits j ≤ 4 * b_j²`). -/
  secWidth_le : ∀ j, (T.bucket keys j).card ≠ 0 →
    2 ^ T.secBits j ≤ 4 * (T.bucket keys j).card ^ 2
  /-- Every bucket's secondary hash is injective on its keys. -/
  secondaryInjective : T.SecondaryInjective keys

/-! ### Layout arithmetic and slot injectivity -/

theorem mem_bucket {T : Table w₀} {keys : List (Fin (2 ^ w₀))} {j : Fin (2 ^ T.topBits)}
    {x : Fin (2 ^ w₀)} :
    x ∈ T.bucket keys j ↔ x ∈ keys ∧ T.topHash x = j := by
  simp [bucket]

theorem headerSize_le_wordSize (T : Table w₀) (keys : List (Fin (2 ^ w₀))) :
    headerSize T.topBits ≤ T.wordSize keys :=
  Nat.le_add_right _ _

private theorem six_le_headerSize (M : ℕ) : 6 ≤ headerSize M := by
  have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  unfold headerSize; omega

theorem six_le_wordSize (T : Table w₀) (keys : List (Fin (2 ^ w₀))) :
    6 ≤ T.wordSize keys :=
  (six_le_headerSize T.topBits).trans (T.headerSize_le_wordSize keys)

theorem headerSize_le_relOffset (T : Table w₀) (keys : List (Fin (2 ^ w₀)))
    (j : Fin (2 ^ T.topBits)) :
    headerSize T.topBits ≤ T.relOffset keys j :=
  Nat.le_add_right _ _

theorem relOffset_pos (T : Table w₀) (keys : List (Fin (2 ^ w₀))) (j : Fin (2 ^ T.topBits)) :
    0 < T.relOffset keys j :=
  lt_of_lt_of_le (by omega) ((six_le_headerSize T.topBits).trans (T.headerSize_le_relOffset keys j))

/-- Blocks of distinct buckets are disjoint: bucket `i`'s block ends at or before bucket `j`'s
block starts whenever `i < j`. -/
theorem relOffset_add_width_le {T : Table w₀} {keys : List (Fin (2 ^ w₀))}
    {i j : Fin (2 ^ T.topBits)} (hij : i < j) :
    T.relOffset keys i + T.width keys i ≤ T.relOffset keys j := by
  simp only [relOffset, add_assoc]
  gcongr
  rw [add_comm (∑ k ∈ Iio i, T.width keys k), ← sum_insert (s := Iio i) (a := i) (by simp)]
  exact sum_le_sum_of_subset fun k hk => by
    simp only [mem_insert, mem_Iio] at hk ⊢
    rcases hk with rfl | hk
    · exact hij
    · exact hk.trans hij

theorem relOffset_add_width_le_wordSize (T : Table w₀) (keys : List (Fin (2 ^ w₀)))
    (j : Fin (2 ^ T.topBits)) :
    T.relOffset keys j + T.width keys j ≤ T.wordSize keys := by
  simp only [relOffset, wordSize, add_assoc]
  gcongr
  rw [add_comm (∑ k ∈ Iio j, T.width keys k), ← sum_insert (s := Iio j) (a := j) (by simp)]
  exact sum_le_sum_of_subset fun _ _ => mem_univ _

theorem relSlot_lt_relOffset_add_width {T : Table w₀} {keys : List (Fin (2 ^ w₀))}
    {x : Fin (2 ^ w₀)} (hx : x ∈ keys) :
    T.relSlot keys x < T.relOffset keys (T.topHash x) + T.width keys (T.topHash x) := by
  have hne : (T.bucket keys (T.topHash x)).card ≠ 0 :=
    card_ne_zero.mpr ⟨x, mem_bucket.mpr ⟨hx, rfl⟩⟩
  rw [relSlot, width, ite_eq_right hne]
  have := (T.secHash (T.topHash x) x).isLt
  omega

theorem relSlot_lt_wordSize {T : Table w₀} {keys : List (Fin (2 ^ w₀))}
    {x : Fin (2 ^ w₀)} (hx : x ∈ keys) :
    T.relSlot keys x < T.wordSize keys :=
  (T.relSlot_lt_relOffset_add_width hx).trans_le (T.relOffset_add_width_le_wordSize keys _)

theorem headerSize_le_relSlot (T : Table w₀) (keys : List (Fin (2 ^ w₀))) (x : Fin (2 ^ w₀)) :
    headerSize T.topBits ≤ T.relSlot keys x :=
  (T.headerSize_le_relOffset keys _).trans (Nat.le_add_right _ _)

/-- Distinct stored keys receive distinct relative slot offsets whenever
`T.SecondaryInjective keys`. -/
theorem relSlot_injOn {T : Table w₀} {keys : List (Fin (2 ^ w₀))}
    (hT : T.SecondaryInjective keys) :
    Set.InjOn (T.relSlot keys) {x | x ∈ keys} := by
  have hlt_slot : ∀ {u v}, u ∈ keys → T.topHash u < T.topHash v →
      T.relSlot keys u < T.relSlot keys v := fun hu hlt =>
    (T.relSlot_lt_relOffset_add_width hu).trans_le
      ((T.relOffset_add_width_le (keys := keys) hlt).trans (Nat.le_add_right _ _))
  intro x hx y hy hxy
  rcases lt_trichotomy (T.topHash x) (T.topHash y) with hlt | heq | hgt
  · exact absurd hxy (hlt_slot hx hlt).ne
  · refine hT (T.topHash x) (mem_bucket.mpr ⟨hx, rfl⟩) (mem_bucket.mpr ⟨hy, heq.symm⟩)
      (Fin.ext ?_)
    simp only [relSlot] at hxy
    rw [← heq] at hxy
    omega
  · exact absurd hxy.symm (hlt_slot hy hgt).ne

/-- **Linear word-space bound**: every valid Word-RAM FKS table for `n` keys occupies at most
`28 * n + 6` machine words. -/
theorem wordSize_le_of_valid {T : Table w₀} {keys : List (Fin (2 ^ w₀))} (hT : T.Valid keys) :
    T.wordSize keys ≤ spaceBound keys.length := by
  have hsum : ∑ j, T.width keys j ≤ 4 * ∑ j, (T.bucket keys j).card ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [width]
    split_ifs with hj
    · exact Nat.zero_le _
    · exact hT.secWidth_le j hj
  have htop := hT.topBuckets_le
  have hsq := hT.sum_sq_le
  unfold wordSize headerSize spaceBound
  omega

/-! ### Relocation-invariant word image and Word-RAM memory predicate -/

/-- The `w`-bit word at relative offset `off` from `base` in the concrete Word-RAM FKS table. -/
def wordAt (T : Table w₀) (keys : List (Fin (2 ^ w₀))) (off : ℕ) : ℕ :=
  if h0 : off = 0 then w₀
  else if h1 : off = 1 then T.topBits
  else if h2 : off = 2 then T.topSeed.val
  else if h : off < headerSize T.topBits then
    let j : Fin (2 ^ T.topBits) := ⟨(off - 3) / 3, by unfold headerSize at h; omega⟩
    if (T.bucket keys j).card = 0 then 0
    else if (off - 3) % 3 = 0 then T.relOffset keys j
    else if (off - 3) % 3 = 1 then T.secBits j
    else (T.secSeed j).val
  else
    match keys.find? fun x => T.relSlot keys x = off with
    | some x => x.val + 1
    | none => 0

/-- Memory `mem` represents table `T` for `keys` contiguously in `[base, base + T.wordSize keys)`.
-/
def StoredAt (T : Table w₀) (keys : List (Fin (2 ^ w₀))) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ off < T.wordSize keys, mem (base + off) = T.wordAt keys off

@[simp]
theorem wordAt_zero (T : Table w₀) (keys : List (Fin (2 ^ w₀))) :
    T.wordAt keys 0 = w₀ := rfl

@[simp]
theorem wordAt_one (T : Table w₀) (keys : List (Fin (2 ^ w₀))) :
    T.wordAt keys 1 = T.topBits := rfl

@[simp]
theorem wordAt_two (T : Table w₀) (keys : List (Fin (2 ^ w₀))) :
    T.wordAt keys 2 = T.topSeed.val := rfl

private theorem wordAt_bucket_field (T : Table w₀) (keys : List (Fin (2 ^ w₀)))
    (j : Fin (2 ^ T.topBits)) {r : ℕ} (hr : r < 3) :
    T.wordAt keys (3 + 3 * j.val + r) =
      if (T.bucket keys j).card = 0 then 0
      else if r = 0 then T.relOffset keys j
      else if r = 1 then T.secBits j
      else (T.secSeed j).val := by
  have hj := j.isLt
  have hlt : 3 + 3 * j.val + r < headerSize T.topBits := by unfold headerSize; omega
  rw [wordAt, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left hlt]
  have hidx :
      (⟨(3 + 3 * j.val + r - 3) / 3, by unfold headerSize at hlt; omega⟩ : Fin (2 ^ T.topBits)) =
      j := Fin.ext (by dsimp only; omega)
  have hmod : (3 + 3 * j.val + r - 3) % 3 = r := by omega
  dsimp only
  rw [hidx, hmod]

theorem wordAt_bucket_relOffset (T : Table w₀) (keys : List (Fin (2 ^ w₀)))
    (j : Fin (2 ^ T.topBits)) :
    T.wordAt keys (3 + 3 * j.val) =
      if (T.bucket keys j).card = 0 then 0 else T.relOffset keys j := by
  simpa only [add_zero, ↓reduceIte] using T.wordAt_bucket_field keys j (r := 0) (by decide)

theorem wordAt_bucket_secBits (T : Table w₀) (keys : List (Fin (2 ^ w₀)))
    (j : Fin (2 ^ T.topBits)) :
    T.wordAt keys (3 + 3 * j.val + 1) =
      if (T.bucket keys j).card = 0 then 0 else T.secBits j := by
  simpa only [one_ne_zero, ↓reduceIte] using T.wordAt_bucket_field keys j (r := 1) (by decide)

theorem wordAt_bucket_secSeed (T : Table w₀) (keys : List (Fin (2 ^ w₀)))
    (j : Fin (2 ^ T.topBits)) :
    T.wordAt keys (3 + 3 * j.val + 2) =
      if (T.bucket keys j).card = 0 then 0 else (T.secSeed j).val := by
  simpa only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] using
    T.wordAt_bucket_field keys j (r := 2) (by decide)

theorem wordAt_of_headerSize_le {T : Table w₀} {keys : List (Fin (2 ^ w₀))} {off : ℕ}
    (hoff : headerSize T.topBits ≤ off) :
    T.wordAt keys off =
      match keys.find? fun x => T.relSlot keys x = off with
      | some x => x.val + 1
      | none => 0 := by
  have h6 := six_le_headerSize T.topBits
  rw [wordAt, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega)]

/-- The slot word of a stored key `x` holds `x.val + 1` whenever secondary hashes are injective. -/
theorem wordAt_relSlot {T : Table w₀} {keys : List (Fin (2 ^ w₀))}
    (hT : T.SecondaryInjective keys) {x : Fin (2 ^ w₀)} (hx : x ∈ keys) :
    T.wordAt keys (T.relSlot keys x) = x.val + 1 := by
  rw [wordAt_of_headerSize_le (T.headerSize_le_relSlot keys x)]
  obtain ⟨y, hy⟩ : ∃ y, keys.find? (fun z => T.relSlot keys z = T.relSlot keys x) = some y :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨x, hx, by simp⟩)
  rw [hy, T.relSlot_injOn hT (List.mem_of_find?_eq_some hy) hx (by simpa using List.find?_some hy)]

/-- Any slot word in the secondary block region equal to `v + 1` belongs to a stored key with value
`v`. -/
theorem mem_of_wordAt_eq_succ {T : Table w₀} {keys : List (Fin (2 ^ w₀))} {off v : ℕ}
    (hoff : headerSize T.topBits ≤ off) (h : T.wordAt keys off = v + 1) :
    ∃ x ∈ keys, x.val = v := by
  rw [wordAt_of_headerSize_le hoff] at h
  split at h
  · rename_i x hf
    exact ⟨x, List.mem_of_find?_eq_some hf, Nat.succ.inj h⟩
  · omega

/-- Every word offset at or beyond `T.wordSize keys` holds `0`. -/
theorem wordAt_of_wordSize_le {T : Table w₀} {keys : List (Fin (2 ^ w₀))} {off : ℕ}
    (hoff : T.wordSize keys ≤ off) :
    T.wordAt keys off = 0 := by
  rw [wordAt_of_headerSize_le ((T.headerSize_le_wordSize keys).trans hoff), List.find?_eq_none.mpr]
  intro x hx
  have := T.relSlot_lt_wordSize (keys := keys) hx
  simp only [decide_eq_true_eq]
  omega

/-- Every word stored by `T.wordAt keys` fits in `w` bits whenever `0 < w₀`, `2 * w₀ ≤ w`, and
`Fits w (T.wordSize keys)`. -/
theorem wordAt_fits {T : Table w₀} {keys : List (Fin (2 ^ w₀))} {w : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) (hsize : Fits w (T.wordSize keys)) (off : ℕ) :
    Fits w (T.wordAt keys off) := by
  have hw₀_lt_w : w₀ < w := by omega
  have hpow : 2 ^ w₀ < 2 ^ w := Nat.pow_lt_pow_right (by decide) hw₀_lt_w
  have hw₀_lt : w₀ < 2 ^ w := lt_trans Nat.lt_two_pow_self hpow
  have hseed : 2 ^ (w₀ - 1) < 2 ^ w :=
    lt_of_le_of_lt (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)) hpow
  by_cases h0 : off = 0
  · subst h0; rw [wordAt_zero]; exact hw₀_lt
  by_cases h1 : off = 1
  · subst h1; exact lt_of_le_of_lt T.topBits_le hw₀_lt
  by_cases h2 : off = 2
  · subst h2; exact lt_trans T.topSeed.isLt hseed
  by_cases hhdr : off < headerSize T.topBits
  · rw [wordAt, dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_left hhdr]
    dsimp only
    split_ifs with hempty hm0 hm1
    · exact fits_zero w
    · have hle := T.relOffset_add_width_le_wordSize keys
        ⟨(off - 3) / 3, by unfold headerSize at hhdr; omega⟩
      exact hsize.of_le (by omega)
    · exact lt_of_le_of_lt (T.secBits_le _) hw₀_lt
    · exact lt_trans (T.secSeed _).isLt hseed
  · rw [wordAt_of_headerSize_le (Nat.le_of_not_lt hhdr)]
    rcases keys.find? (fun x => T.relSlot keys x = off) with _ | x
    · exact fits_zero w
    · exact lt_of_le_of_lt x.isLt hpow

/-- Canonical empty Word-RAM FKS table (`topBits = 0`, `1` empty bucket, `wordSize = 6`). -/
def emptyTable (w₀ : ℕ) : Table w₀ where
  topBits := 0
  topBits_le := Nat.zero_le _
  topSeed := ⟨0, Nat.two_pow_pos _⟩
  secBits := fun _ => 0
  secBits_le := fun _ => Nat.zero_le _
  secSeed := fun _ => ⟨0, Nat.two_pow_pos _⟩

private theorem emptyTable_bucket (w₀ : ℕ) (j : Fin (2 ^ (emptyTable w₀).topBits)) :
    (emptyTable w₀).bucket [] j = ∅ := by
  ext x; simp [bucket]

theorem emptyTable_valid (w₀ : ℕ) : (emptyTable w₀).Valid [] where
  topBuckets_le := by simp [emptyTable]
  sum_sq_le := by simp [emptyTable_bucket]
  secWidth_le j hj := by simp [emptyTable_bucket] at hj
  secondaryInjective j := by simp [emptyTable_bucket]

theorem emptyTable_wordSize (w₀ : ℕ) : (emptyTable w₀).wordSize [] = 6 := by
  simp only [wordSize, headerSize, width, emptyTable_bucket, card_empty, ↓reduceIte,
    sum_const_zero, add_zero]
  rfl

/-- Writing only `w₀` at `base` into zeroed memory `[base, base + 6)` stores `emptyTable w₀`. -/
theorem emptyTable_storedAt_of_zero {w₀ base : ℕ} {mem : ℕ → ℕ}
    (h0 : mem base = w₀) (hzero : ∀ off, 0 < off → off < 6 → mem (base + off) = 0) :
    (emptyTable w₀).StoredAt [] base mem := by
  intro off hoff
  rw [emptyTable_wordSize] at hoff
  rcases eq_or_ne off 0 with rfl | hne
  · simpa [wordAt] using h0
  · rw [hzero off (Nat.pos_of_ne_zero hne) hoff]
    have hcases : off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · have h := wordAt_bucket_relOffset (emptyTable w₀) [] ⟨0, Nat.two_pow_pos _⟩
      simpa only [emptyTable_bucket, card_empty, ↓reduceIte] using h.symm
    · have h := wordAt_bucket_secBits (emptyTable w₀) [] ⟨0, Nat.two_pow_pos _⟩
      simpa only [emptyTable_bucket, card_empty, ↓reduceIte] using h.symm
    · have h := wordAt_bucket_secSeed (emptyTable w₀) [] ⟨0, Nat.two_pow_pos _⟩
      simpa only [emptyTable_bucket, card_empty, ↓reduceIte] using h.symm

/-! ### Connection to abstract `PerfectHashing.Table` -/

/-- Range-indexed `PerfectHashing.Family` backed by 1-word multiply-shift seeds on `Fin (2 ^ w₀)`.
For range `r`, hashes into `2 ^ min w₀ (Nat.log 2 (r + 1)) ≤ r + 1` values; in particular, at a
power-of-two range `r = 2 ^ M - 1` with `M ≤ w₀`, this agrees exactly with `multiplyShift w₀ M`. -/
noncomputable def multiplyShiftFamily (w₀ : ℕ) : PerfectHashing.Family (Fin (2 ^ w₀)) where
  Seed _ := Fin (2 ^ (w₀ - 1))
  seed _ := PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1)))
  hash r b x :=
    ⟨multiplyShift w₀ (min w₀ (Nat.log 2 (r + 1))) b x, by
      have hdiv : multiplyShift w₀ (min w₀ (Nat.log 2 (r + 1))) b x <
          2 ^ min w₀ (Nat.log 2 (r + 1)) :=
        Nat.div_lt_of_lt_mul <| by
          rw [← pow_add, Nat.sub_add_cancel (min_le_left _ _)]
          exact Nat.mod_lt _ (by positivity)
      have hpow : 2 ^ min w₀ (Nat.log 2 (r + 1)) ≤ r + 1 :=
        (Nat.pow_le_pow_right two_pos (min_le_right _ _)).trans
          (Nat.pow_log_le_self 2 (Nat.succ_ne_zero r))
      exact lt_of_lt_of_le hdiv hpow⟩

/-- Convert a Word-RAM `Table w₀` into an abstract `PerfectHashing.Description` over
`multiplyShiftFamily w₀`. -/
noncomputable def toDescription (T : Table w₀) :
    PerfectHashing.Description (multiplyShiftFamily w₀) where
  top := ⟨2 ^ T.topBits - 1, T.topSeed⟩
  secondary j :=
    let j' : Fin (2 ^ T.topBits) := finCongr (Nat.sub_add_cancel Nat.one_le_two_pow) j
    ⟨2 ^ T.secBits j' - 1, T.secSeed j'⟩

private theorem min_log_two_pow {M : ℕ} (hM : M ≤ w₀) :
    min w₀ (Nat.log 2 (2 ^ M - 1 + 1)) = M := by
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.log_pow (by decide : 1 < 2), min_eq_right hM]

theorem toDescription_top_apply (T : Table w₀) (x : Fin (2 ^ w₀)) :
    (T.toDescription.top.apply x).val = (T.topHash x).val := by
  simp [toDescription, PerfectHashing.Member.apply, multiplyShiftFamily, topHash,
    min_log_two_pow T.topBits_le]

theorem toDescription_secondary_apply (T : Table w₀)
    (j : Fin (T.toDescription.top.range + 1)) (x : Fin (2 ^ w₀)) :
    ((T.toDescription.secondary j).apply x).val =
      (T.secHash (finCongr (Nat.sub_add_cancel Nat.one_le_two_pow) j) x).val := by
  simp [toDescription, PerfectHashing.Member.apply, multiplyShiftFamily, secHash,
    min_log_two_pow (T.secBits_le _)]

/-- Secondary injectivity of `T` coincides with `PerfectHashing.SecondaryInjective` of its abstract
description `T.toDescription`. -/
theorem secondaryInjective_iff_description (T : Table w₀) (keys : List (Fin (2 ^ w₀))) :
    T.SecondaryInjective keys ↔ PerfectHashing.SecondaryInjective T.toDescription keys := by
  let e : Fin (T.toDescription.top.range + 1) ≃ Fin (2 ^ T.topBits) :=
    finCongr (Nat.sub_add_cancel Nat.one_le_two_pow)
  have hbuck : ∀ j, PerfectHashing.bucket T.toDescription keys j = T.bucket keys (e j) := by
    intro j
    ext x
    simp only [PerfectHashing.mem_bucket, mem_bucket, and_congr_right_iff]
    intro _
    constructor
    · intro h; exact Fin.ext (by rw [← toDescription_top_apply, h]; rfl)
    · intro h; exact Fin.ext (by rw [toDescription_top_apply, h]; rfl)
  constructor
  · intro hT j x hx y hy hxy
    rw [Finset.mem_coe, hbuck] at hx hy
    refine hT (e j) hx hy (Fin.ext ?_)
    exact (toDescription_secondary_apply T j x).symm.trans
      ((congrArg Fin.val hxy).trans (toDescription_secondary_apply T j y))
  · intro hD j x hx y hy hxy
    have hx' : x ∈ PerfectHashing.bucket T.toDescription keys (e.symm j) := by
      simpa [hbuck] using hx
    have hy' : y ∈ PerfectHashing.bucket T.toDescription keys (e.symm j) := by
      simpa [hbuck] using hy
    refine hD (e.symm j) hx' hy' (Fin.ext ?_)
    have he : finCongr (Nat.sub_add_cancel Nat.one_le_two_pow) (e.symm j) = j :=
      e.apply_symm_apply j
    rw [toDescription_secondary_apply, toDescription_secondary_apply, he]
    exact congrArg Fin.val hxy

/-- Abstract FKS lookup on `T.toDescription` answers exact membership whenever
`T.SecondaryInjective keys`. -/
theorem runLookup_toDescription {T : Table w₀} {keys : List (Fin (2 ^ w₀))}
    (hT : T.SecondaryInjective keys) (x : Fin (2 ^ w₀)) :
    PerfectHashing.runLookup (multiplyShiftFamily w₀)
      (PerfectHashing.memory T.toDescription keys) x = decide (x ∈ keys) :=
  PerfectHashing.runLookup_memory ((T.secondaryInjective_iff_description keys).mp hT) x

end Table

end Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM
