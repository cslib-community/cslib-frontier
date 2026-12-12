/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.ChanHe.Collisions
public import CslibFrontier.Algorithms.WordRAM.Histogram
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.UpdateSimp

/-!
# Native heavy extraction, light placement, and histogram bucket bridges

This module identifies position counts with the existing set-based Chan–He buckets and
implements the single-pass heavy extraction and light placement scan (`Place.program`).
Given the input array, unsigned residue array, and histogram produced by `Count.program`,
the scan copies heavy integers in input order to a compact output, tags each light integer,
and places it directly in the packed node array (negating the value and residue and writing
both copies required by `arrZ` on the third pass).

The mathematical comparator is Anthropic's
[Buckets.lean](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec3/Theorem21a/ChanHe/Buckets.lean)
and `NodeArray.lean` at `formal-math@16a5ce41304fcdaea4e0be7c132e1c361dc26da5`.
The native code, encoding arithmetic, bucket bridges, and execution/memory proofs here are
original. No `Light` execution theorem or source-machine simulation is assumed.

## Main definitions

* `residueKey`: the unsigned Euclidean key computed by `Count.program`.
* `Place.program`: a fixed scan with runtime bases, length, modulus, tag, and column.
* `Place.heavyList`: compact heavy elements in input order.
* `Place.memory`: exact writes of a prefix of the scan, including both third-column copies.
* `Place.budget`: polynomial envelope for placement addresses and intermediates.

## Main results

* `count_eq_card_bucket`: histogram counts equal bucket cardinalities.
* `mem_heavy_iff_count`: the native count test recognizes the existing heavy subset.
* `Place.tagged_encode`: the unsigned sign/magnitude calculation is the exact tagged integer.
* `Place.exec`: complete native placement in at most `32 * n + 8` instructions.
* `Place.heavyList_nodup`: compact output retains injective enumeration.
* `Place.memory_heavy`: each compact cell contains its original signed integer.
* `Place.memory_arrXY`, `Place.memory_arrZ`: exact packed light columns.

## References

* [T. M. Chan and Q. He, *Reducing 3SUM to Convolution-3SUM*][ChanHe2020]
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe

open Finset Cslib.Algorithms.ThreeSum.ChanHe

/-- The ordinary unsigned remainder of an integer modulo a positive natural modulus. -/
def residueKey (M : ℕ) (z : ℤ) : ℕ := (z % (M : ℤ)).toNat

/-- Interpreting a key as an integer recovers its Euclidean remainder. -/
theorem residueKey_cast {M : ℕ} (hM : 0 < M) (z : ℤ) :
    (residueKey M z : ℤ) = z % (M : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

/-- Every key is a valid histogram address offset. -/
theorem residueKey_lt {M : ℕ} (hM : 0 < M) (z : ℤ) : residueKey M z < M := by
  have := residueKey_cast hM z
  have := Int.emod_lt_of_pos z (show (0 : ℤ) < M by omega)
  omega

/-- Filtering positions before taking their image gives exactly the existing bucket. -/
theorem bucket_image (values : ℕ → ℤ) (n : ℕ) {M : ℕ} (hM : 0 < M) (b : ℕ) :
    bucket ((range n).image values) M b =
      ({i ∈ range n | residueKey M (values i) = b}).image values := by
  ext z
  simp only [bucket, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hb⟩
    exact ⟨i, ⟨hi, by rw [residueKey, hb]; simp⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hb⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, by rw [← residueKey_cast hM, hb]⟩

/-- Injective input enumeration makes the native histogram a set-cardinality computation. -/
theorem count_eq_card_bucket (values : ℕ → ℤ) (n : ℕ) {M : ℕ} (hM : 0 < M)
    (hinj : Set.InjOn values (↑(range n) : Set ℕ)) (b : ℕ) :
    Histogram.count (fun i => residueKey M (values i)) n b =
      (bucket ((range n).image values) M b).card := by
  rw [bucket_image values n hM b, card_image_of_injOn (hinj.mono fun _ hi => (mem_filter.mp hi).1)]
  rfl

/-- A member is heavy precisely when its residue bucket has at least two elements. -/
theorem mem_heavy_iff_bucket {S : Finset ℤ} {M : ℕ} {z : ℤ} (hz : z ∈ S) :
    z ∈ heavy S M ↔ 1 < (bucket S M (z % (M : ℤ))).card := by
  have hzB : z ∈ bucket S M (z % (M : ℤ)) := mem_filter.mpr ⟨hz, rfl⟩
  rw [heavy, mem_filter, and_iff_right hz]
  refine ⟨?_, fun hc => ?_⟩
  · rintro ⟨y, hy, hne, hd⟩
    have h := card_le_card (insert_subset_iff.mpr ⟨hzB, singleton_subset_iff.mpr
      (mem_filter.mpr ⟨hy, ((natCast_dvd_sub_iff_emod_eq M z y).mp hd).symm⟩)⟩)
    exact Nat.lt_of_succ_le (by simpa [hne.symm] using h)
  · obtain ⟨y, hy, hne⟩ := not_subset.mp fun h : bucket S M (z % (M : ℤ)) ⊆ {z} =>
      hc.not_ge ((card_le_card h).trans_eq (card_singleton z))
    exact ⟨y, (mem_filter.mp hy).1, by simpa only [mem_singleton] using hne,
      (natCast_dvd_sub_iff_emod_eq M z y).mpr (mem_filter.mp hy).2.symm⟩

/-- The count test in the native scan selects exactly `ChanHe.heavy`. -/
theorem mem_heavy_iff_count (values : ℕ → ℤ) (n : ℕ) {M : ℕ} (hM : 0 < M)
    (hinj : Set.InjOn values (↑(range n) : Set ℕ)) {i : ℕ} (hi : i < n) :
    values i ∈ heavy ((range n).image values) M ↔
      1 < Histogram.count (fun j => residueKey M (values j)) n (residueKey M (values i)) := by
  rw [count_eq_card_bucket values n hM hinj, residueKey_cast hM]
  exact mem_heavy_iff_bucket (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)

/-- An input position contributes at least one to its own bucket. -/
theorem count_residue_pos (values : ℕ → ℤ) (n M : ℕ) {i : ℕ} (hi : i < n) :
    0 < Histogram.count (fun j => residueKey M (values j)) n (residueKey M (values i)) := by
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, rfl⟩⟩

/-- A singleton histogram bucket gives the exact set and hence its unique light value. -/
theorem bucket_eq_singleton_of_count (values : ℕ → ℤ) (n : ℕ) {M : ℕ} (hM : 0 < M)
    (hinj : Set.InjOn values (↑(range n) : Set ℕ)) {i : ℕ} (hi : i < n)
    (hc : Histogram.count (fun j => residueKey M (values j)) n
      (residueKey M (values i)) = 1) :
    bucket ((range n).image values) M (residueKey M (values i)) = {values i} := by
  obtain ⟨z, hz⟩ := card_eq_one.mp
    ((count_eq_card_bucket values n hM hinj (residueKey M (values i))).symm.trans hc)
  have hm : values i ∈ ({z} : Finset ℤ) :=
    hz ▸ mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩, (residueKey_cast hM _).symm⟩
  exact hz.trans (congrArg singleton (mem_singleton.mp hm).symm)

/-- No two distinct positions can be light in the same bucket, even before injectivity is used. -/
theorem eq_of_count_one (values : ℕ → ℤ) (n M : ℕ) {i j : ℕ}
    (hi : i < n) (hj : j < n)
    (hc : Histogram.count (fun k => residueKey M (values k)) n (residueKey M (values i)) = 1)
    (he : residueKey M (values i) = residueKey M (values j)) : i = j := by
  obtain ⟨k, hk⟩ := card_eq_one.mp hc
  exact (mem_singleton.mp (hk ▸ mem_filter.mpr ⟨mem_range.mpr hi, rfl⟩)).trans
    (mem_singleton.mp (hk ▸ mem_filter.mpr ⟨mem_range.mpr hj, he.symm⟩)).symm

/-- Residue equality is unchanged by simultaneous negation. -/
theorem residueKey_neg_eq_iff {M : ℕ} (hM : 0 < M) (a b : ℤ) :
    residueKey M (-a) = residueKey M (-b) ↔ residueKey M a = residueKey M b := by
  rw [← Int.natCast_inj, residueKey_cast hM, residueKey_cast hM,
    ← Int.natCast_inj, residueKey_cast hM, residueKey_cast hM]
  change -a ≡ -b [ZMOD (M : ℤ)] ↔ a ≡ b [ZMOD (M : ℤ)]
  exact Int.neg_modEq_neg

/-- A histogram built on original residues also classifies the negated third set exactly. -/
theorem count_neg_residue (values : ℕ → ℤ) (n : ℕ) {M : ℕ} (hM : 0 < M) (i : ℕ) :
    Histogram.count (fun j => residueKey M (-values j)) n (residueKey M (-values i)) =
      Histogram.count (fun j => residueKey M (values j)) n (residueKey M (values i)) := by
  simp only [Histogram.count, residueKey_neg_eq_iff hM]

/-- Every bucket at an index beyond the modulus is empty. -/
theorem bucket_eq_empty_of_le (S : Finset ℤ) {M i : ℕ} (hM : 0 < M) (hi : M ≤ i) :
    bucket S M i = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun z hz => by
    have := (mem_filter.mp hz).2
    have := Int.emod_lt_of_pos z (show (0 : ℤ) < M by omega)
    omega

/-- The first two light arrays equal their prescribed padding beyond the modulus. -/
theorem arrXY_eq_pad_of_le (S : Finset ℤ) {M i : ℕ} (hM : 0 < M) (hi : M ≤ i) (U : ℕ) :
    arrXY S M U i = pad U := by
  simp [arrXY, arr, bucket_eq_empty_of_le S hM hi]

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Place

open Cslib.WordRAM Cslib.WordRAM.Signed

/-- Input array base. -/
abbrev src : Fin 32 := 9
/-- Unsigned residue array base. -/
abbrev keys : Fin 32 := 10
/-- Input length. -/
abbrev len : Fin 32 := 11
/-- Histogram base. -/
abbrev hist : Fin 32 := 12
/-- Compact heavy output base. -/
abbrev heavy : Fin 32 := 13
/-- Packed node output base. -/
abbrev packed : Fin 32 := 14
/-- Positive modulus, decoded unsigned. -/
abbrev modulus : Fin 32 := 15
/-- Twice the positive tag added to a light integer. -/
abbrev tag : Fin 32 := 16
/-- Column in a four-cell group. -/
abbrev column : Fin 32 := 17
/-- Distance to the second write: zero for X/Y, `4M` for Z. -/
abbrev distance : Fin 32 := 18
/-- Zero for X/Y, one for Z. -/
abbrev negative : Fin 32 := 19
/-- Input cursor. -/
abbrev idx : Fin 32 := 20
/-- Number of heavy integers already written. -/
abbrev count : Fin 32 := 21
/-- Temporary address. -/
abbrev addr : Fin 32 := 22
/-- Current remainder. -/
abbrev key : Fin 32 := 23
/-- Current value and its tagged encoding. -/
abbrev value : Fin 32 := 24
/-- Twice the current magnitude. -/
abbrev magnitude : Fin 32 := 25
/-- Current input sign. -/
abbrev sign : Fin 32 := 26
/-- Constant one. -/
abbrev one : Fin 32 := 27
/-- Constant two. -/
abbrev two : Fin 32 := 28
/-- Constant four. -/
abbrev four : Fin 32 := 29
/-- Constant zero. -/
abbrev zero : Fin 32 := 30
/-- Current histogram count. -/
abbrev bucketSize : Fin 32 := 31

/-- Negating a Euclidean residue needs only a subtraction and a remainder. -/
def targetKey (M : ℕ) (neg : Bool) (z : ℤ) : ℕ :=
  if neg then (M - residueKey M z) % M else residueKey M z

/-- Integer contribution before the positive tag. -/
def signedValue (neg : Bool) (z : ℤ) : ℤ := if neg then -z else z

/-- The target index is exactly the residue of the signed contribution. -/
theorem targetKey_eq {M : ℕ} (hM : 0 < M) (neg : Bool) (z : ℤ) :
    targetKey M neg z = residueKey M (signedValue neg z) := by
  cases neg
  · rfl
  · apply Int.ofNat_inj.mp
    change (((M - residueKey M z) % M : ℕ) : ℤ) = (residueKey M (-z) : ℤ)
    rw [Int.natCast_emod, Nat.cast_sub (residueKey_lt hM z).le, residueKey_cast hM,
      residueKey_cast hM, Int.sub_emod_emod, Int.sub_emod_left]

/-- A prefix of the compact output; membership is tested against the full histogram. -/
def heavyList (values : ℕ → ℤ) (n M : ℕ) : ℕ → List ℤ
  | 0 => []
  | k + 1 => heavyList values n M k ++
      if 1 < Histogram.count (fun i => residueKey M (values i)) n (residueKey M (values k))
      then [values k] else []

/-- A compact prefix has at most as many cells as the corresponding input prefix. -/
theorem length_heavyList_le (values : ℕ → ℤ) (n M k : ℕ) :
    (heavyList values n M k).length ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [heavyList, List.length_append]
    split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega

/-- The compact array is the input subsequence selected by the histogram test. -/
theorem heavyList_eq_filter (values : ℕ → ℤ) (n M k : ℕ) :
    heavyList values n M k = ((List.range k).filter fun i =>
      decide (1 < Histogram.count (fun j => residueKey M (values j)) n
        (residueKey M (values i)))).map values := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [heavyList, List.range_succ, List.filter_append, List.map_append, ih]
    split_ifs <;> simp_all

/-- The native compact output has exactly the existing heavy subset as its underlying set. -/
theorem heavyList_toFinset (values : ℕ → ℤ) (n : ℕ) {M : ℕ} (hM : 0 < M)
    (hinj : Set.InjOn values (↑(Finset.range n) : Set ℕ)) :
    (heavyList values n M n).toFinset =
      Cslib.Algorithms.ThreeSum.ChanHe.heavy ((Finset.range n).image values) M := by
  ext z
  simp only [heavyList_eq_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  refine ⟨fun ⟨i, ⟨hi, hc⟩, h⟩ => h ▸ (mem_heavy_iff_count values n hM hinj hi).mpr hc,
    fun hz => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
  exact ⟨i, ⟨Finset.mem_range.mp hi,
    (mem_heavy_iff_count values n hM hinj (Finset.mem_range.mp hi)).mp hz⟩, rfl⟩

/-- The exact per-input write, either to the next compact heavy cell or to packed light cells. -/
def write (mem : ℕ → ℕ) (values : ℕ → ℤ) (n M out dst col dist t : ℕ)
    (neg : Bool) (k : ℕ) : ℕ → ℕ :=
  if 1 < Histogram.count (fun i => residueKey M (values i)) n (residueKey M (values k)) then
    Function.update mem (out + (heavyList values n M k).length) (encode (values k))
  else
    let a := dst + 4 * targetKey M neg (values k) + col
    let v := encode (signedValue neg (values k) + (t : ℤ))
    Function.update (Function.update mem a v) (a + dist) v

/-- All writes of the first `k` iterations, framed by arbitrary initial memory. -/
def memory (mem : ℕ → ℕ) (values : ℕ → ℤ) (n M out dst col dist t : ℕ)
    (neg : Bool) : ℕ → ℕ → ℕ
  | 0 => mem
  | k + 1 => write (memory mem values n M out dst col dist t neg k)
      values n M out dst col dist t neg k

/-- Copy a heavy integer without changing its signed encoding. -/
def heavyCode : Code .standard 32 := ram[
  addr ← heavy + count; *addr ← value; count ← count + one ]

/-- Tag a light integer using its magnitude and sign, then write its required cells. -/
def lightCode : Code .standard 32 := ram[
  if negative = zero then [ key ← key ]
  else [ key ← modulus - key; key ← key % modulus ];
  magnitude ← value / two; magnitude ← magnitude + magnitude; sign ← value % two;
  if sign = negative then [ value ← tag + magnitude ] else [ value ← tag - magnitude ];
  addr ← four * key; addr ← packed + addr; addr ← addr + column; *addr ← value;
  addr ← addr + distance; *addr ← value ]

/-- Every iteration reads the original integer, its unsigned key and its exact bucket size. -/
def body : Code .standard 32 := ram[
  addr ← keys + idx; key ← *addr; addr ← hist + key; bucketSize ← *addr;
  addr ← src + idx; value ← *addr;
  if one < bucketSize then [ ⟪heavyCode⟫ ] else [ ⟪lightCode⟫ ];
  idx ← idx + one ]

/-- The same finite code handles every input length, width, modulus and output length. -/
def program : Code .standard 32 :=
  .seq (ram[ idx ← #0; count ← #0; one ← #1; two ← #2; four ← #4; zero ← #0 ])
    (.loop (.lt idx len) body)

/-- All runtime parameters survive the scan. -/
theorem preserves_parameters (i : Fin 32) (hi : 9 ≤ i.val ∧ i.val ≤ 19) :
    program.Preserves i := by
  fin_cases i <;> norm_num at hi <;> decide

/-- A scan can only change its heavy capacity block and its packed output block. -/
theorem memory_outside (mem : ℕ → ℕ) (values : ℕ → ℤ) (n M out dst col dist t N : ℕ)
    (neg : Bool) (hM : 0 < M) (hN : 2 * M ≤ N) (hc : col < 4) (hd : dist ≤ 4 * M)
    {k : ℕ} (hk : k ≤ n) {a : ℕ}
    (ha : ¬(out ≤ a ∧ a < out + n)) (hb : ¬(dst ≤ a ∧ a < dst + 4 * N)) :
    memory mem values n M out dst col dist t neg k a = mem a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh := length_heavyList_le values n M k
    have hr : targetKey M neg (values k) < M := by
      rw [targetKey_eq hM]
      exact residueKey_lt hM _
    simp only [memory, write]
    split_ifs <;> update_simp
    all_goals exact ih (by omega)

/-- The encoded tagged value can be computed without a signed primitive. The positive tag
dominates the integer magnitude, so unsigned subtraction cannot truncate a negative result. -/
theorem tagged_encode (neg : Bool) (z : ℤ) (t : ℕ) (ht : z.natAbs ≤ t) :
    encode (signedValue neg z + (t : ℤ)) =
      if encode z % 2 = (if neg then 1 else 0) then
        2 * t + (encode z / 2 + encode z / 2)
      else 2 * t - (encode z / 2 + encode z / 2) := by
  have hbounds : (z.natAbs : ℤ) = z ∨ (z.natAbs : ℤ) = -z := by
    rcases Int.natAbs_eq z with h | h <;> [exact Or.inl h.symm; exact Or.inr (by omega)]
  have hnon : ¬(signedValue neg z + (t : ℤ) < 0) := by
    cases neg <;> simp only [signedValue, Bool.false_eq_true, ↓reduceIte] <;>
      rcases hbounds with h | h <;> omega
  simp only [encode_mod_two, encode_div_two]
  rw [encode, ite_eq_right hnon]
  have hm := Int.natAbs_of_nonneg (Int.not_lt.mp hnon)
  cases neg <;> by_cases hz : z < 0 <;>
    simp only [signedValue, hz, Bool.false_eq_true, Nat.reduceEqDiff, ↓reduceIte] at hm ⊢ <;>
    rcases hbounds with h | h <;> omega

/-- A polynomial envelope for every value and address produced by the placement scan.
The caller supplies a fit for this sum; no fit of an uncomputed output is assumed. -/
def budget (x : Data 32) (M N U t : ℕ) : ℕ :=
  x.regs src + x.regs keys + x.regs hist + x.regs heavy + x.regs packed + x.regs len +
    M + 4 * N + 2 * t + 2 * U + 16


/-- One complete scan round, including classification, sign/tag work, both light stores,
heavy count maintenance and the input cursor increment. -/
theorem exec_body {w M N U t : ℕ} (x : Data 32) (values : ℕ → ℤ) (neg : Bool)
    (hM : 0 < M) (hN : 2 * M ≤ N) (hc : x.regs column < 4)
    (hd : x.regs distance ≤ 4 * M) (ht : U ≤ t)
    (hmod : x.regs modulus = M) (htag : x.regs tag = 2 * t)
    (hneg : x.regs negative = if neg then 1 else 0)
    (h1 : x.regs one = 1) (h2 : x.regs two = 2) (h4 : x.regs four = 4)
    (h0 : x.regs zero = 0) (hi : x.regs idx < x.regs len)
    (hcount : x.regs count = (heavyList values (x.regs len) M (x.regs idx)).length)
    (hbdd : (values (x.regs idx)).natAbs ≤ U)
    (hfit : Fits w (budget x M N U t))
    (hinput : x.mem (x.regs src + x.regs idx) = encode (values (x.regs idx)))
    (hkey : x.mem (x.regs keys + x.regs idx) = residueKey M (values (x.regs idx)))
    (hhist : x.mem (x.regs hist + residueKey M (values (x.regs idx))) =
      Histogram.count (fun j => residueKey M (values j)) (x.regs len)
        (residueKey M (values (x.regs idx)))) :
    ∃ y, ExecWithin w body x y 30 ∧
      y.mem = write x.mem values (x.regs len) M (x.regs heavy) (x.regs packed)
        (x.regs column) (x.regs distance) t neg (x.regs idx) ∧
      y.regs count = (heavyList values (x.regs len) M (x.regs idx + 1)).length ∧
      y.regs idx = x.regs idx + 1 ∧
      (∀ i, (9 ≤ i.val ∧ i.val ≤ 19) ∨ i = one ∨ i = two ∨ i = four ∨ i = zero →
        y.regs i = x.regs i) := by
  have hpres : ∀ i : Fin 32,
      (9 ≤ i.val ∧ i.val ≤ 19) ∨ i = one ∨ i = two ∨ i = four ∨ i = zero →
        body.Preserves i := by decide +kernel
  have hr : residueKey M (values (x.regs idx)) < M := residueKey_lt hM _
  have hhl := length_heavyList_le values (x.regs len) M (x.regs idx)
  have hmodr := Nat.mod_lt (M - residueKey M (values (x.regs idx))) hM
  have hmod2 := Nat.mod_lt (encode (values (x.regs idx))) (by decide : 0 < 2)
  have hv := tagged_encode neg (values (x.regs idx)) t (hbdd.trans ht)
  have hcp : 0 < Histogram.count (fun j => residueKey M (values j)) (x.regs len)
      (residueKey M (values (x.regs idx))) := count_residue_pos values _ M hi
  dsimp only [budget] at hfit
  obtain ⟨y, he, hym, hyc, hyi⟩ : ∃ y, ExecWithin w body x y 30 ∧
      y.mem = write x.mem values (x.regs len) M (x.regs heavy) (x.regs packed)
        (x.regs column) (x.regs distance) t neg (x.regs idx) ∧
      y.regs count = (heavyList values (x.regs len) M (x.regs idx + 1)).length ∧
      y.regs idx = x.regs idx + 1 := by
    by_cases hh : 1 < Histogram.count (fun j => residueKey M (values j)) (x.regs len)
        (residueKey M (values (x.regs idx)))
    · refine WP.exists_execWithin ?_
      wram_exec [body, heavyCode, h1, hinput, hkey, hhist, hh]
      exact ⟨by wram_simp; simp [write, hh, hcount],
        by wram_simp [hcount]; simp [heavyList, hh], by wram_simp⟩
    · have hc1 : Histogram.count (fun j => residueKey M (values j)) (x.regs len)
          (residueKey M (values (x.regs idx))) = 1 := by omega
      cases neg <;> by_cases hs : values (x.regs idx) < 0
      all_goals
        refine WP.exists_execWithin ?_
        wram_exec [body, lightCode,
          h1, h2, h4, h0, hmod, htag, hneg, hinput, hkey, hhist, hh, hc1, hs,
          encode_div_two, encode_mod_two]
        refine ⟨?_, by wram_simp [hcount]; simp [heavyList, hh], by wram_simp⟩
        wram_simp
        simp only [write, hh, ↓reduceIte]
        simp +decide [targetKey, hs, encode_div_two, encode_mod_two, hv]
  exact ⟨y, he, hym, hyc, hyi, fun i hi => he.regs_eq (hpres i hi)⟩


/-- Complete native placement in at most `32n+8` instructions, excluding halt. All input,
residue and histogram reads are proved from the memory frame, rather than assumed anew at
iterations. The heavy block precedes the packed block, which precedes the counting workspace. -/
theorem exec {w M N U t : ℕ} (x : Data 32) (values : ℕ → ℤ) (neg : Bool)
    (hM : 0 < M) (hN : 2 * M ≤ N) (hc : x.regs column < 4)
    (hd : x.regs distance ≤ 4 * M) (ht : U ≤ t)
    (hmod : x.regs modulus = M) (htag : x.regs tag = 2 * t)
    (hneg : x.regs negative = if neg then 1 else 0)
    (hbdd : ∀ i < x.regs len, (values i).natAbs ≤ U)
    (hfit : Fits w (budget x M N U t))
    (hsh : x.regs src + x.regs len ≤ x.regs heavy)
    (hhp : x.regs heavy + x.regs len ≤ x.regs packed)
    (hpk : x.regs packed + 4 * N ≤ x.regs keys)
    (hkh : x.regs keys + x.regs len ≤ x.regs hist)
    (hinput : ∀ i < x.regs len, x.mem (x.regs src + i) = encode (values i))
    (hkey : ∀ i < x.regs len, x.mem (x.regs keys + i) = residueKey M (values i))
    (hhist : ∀ r < M, x.mem (x.regs hist + r) =
      Histogram.count (fun j => residueKey M (values j)) (x.regs len) r) :
    ∃ y, ExecWithin w program x y (32 * x.regs len + 8) ∧
      y.mem = memory x.mem values (x.regs len) M (x.regs heavy) (x.regs packed)
        (x.regs column) (x.regs distance) t neg (x.regs len) ∧
      y.regs count = (heavyList values (x.regs len) M (x.regs len)).length ∧
      ∀ i, 9 ≤ i.val ∧ i.val ≤ 19 → y.regs i = x.regs i := by
  let Inv (j : ℕ) (y : Data 32) : Prop :=
    y.regs count = (heavyList values (x.regs len) M j).length ∧
    y.mem = memory x.mem values (x.regs len) M (x.regs heavy) (x.regs packed)
      (x.regs column) (x.regs distance) t neg j
  have f4 : Fits w 4 := hfit.of_le (by dsimp only [budget]; omega)
  wram_exec [program]
  wram_loop_count Inv limit (x.regs len) cost 30
  · simp [heavyList, memory]
  · intro j hlt v m hj ⟨hcount, hm⟩
    have hbefore (a : ℕ) (ha : a < x.regs heavy) : m a = x.mem a := by
      rw [hm]
      apply memory_outside _ _ _ _ _ _ _ _ _ N neg hM hN hc hd hlt.le <;> omega
    have hafter (a : ℕ) (ha : x.regs keys ≤ a) : m a = x.mem a := by
      rw [hm]
      apply memory_outside _ _ _ _ _ _ _ _ _ N neg hM hN hc hd hlt.le <;> omega
    have hsrc_v : m (x.regs src + j) = encode (values j) :=
      (hbefore _ (by omega)).trans (hinput _ hlt)
    have hkey_v : m (x.regs keys + j) = residueKey M (values j) :=
      (hafter _ (by omega)).trans (hkey _ hlt)
    have hhist_v : m (x.regs hist + residueKey M (values j)) =
        Histogram.count (fun j => residueKey M (values j)) (x.regs len) (residueKey M (values j)) :=
      (hafter _ (by have := residueKey_lt hM (values j); omega)).trans
        (hhist _ (residueKey_lt hM _))
    wram_call (exec_body (M := M) (N := N) (U := U) (t := t) (values := values) (neg := neg))
      [hM, hN, hc, hd, ht, hmod, htag, hneg, hj, hlt, hcount, hbdd _ hlt, hfit, budget,
        hsrc_v, hkey_v, hhist_v] with z ⟨hzm, hzc, hzi, -⟩
    exact ⟨le_rfl, by wram_simp [hzi, hj], by wram_simp [hzc, hj],
      by wram_simp at hzm; rw [hzm, hj, hm]; rfl⟩
  · rintro v m - ⟨hcount, hm⟩
    refine ⟨by omega, hm, hcount, fun i hi => ?_⟩
    rw [Data.havoc_regs_of_preserves (by decide +kernel +revert)]
    have hne : i ≠ idx ∧ i ≠ count ∧ i ≠ one ∧ i ≠ two ∧ i ≠ four ∧ i ≠ zero := by
      revert i hi; decide +kernel
    wram_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Place

end

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Place

open Cslib.WordRAM.Signed

/-- Selecting a subsequence preserves injective input enumeration. -/
theorem heavyList_nodup (values : ℕ → ℤ) (n M : ℕ)
    (hinj : Set.InjOn values (↑(Finset.range n) : Set ℕ)) :
    (heavyList values n M n).Nodup := by
  rw [heavyList_eq_filter]
  exact (List.nodup_range.filter _).map_on fun i hi j hj =>
    hinj (List.mem_filter.mp hi).1 (List.mem_filter.mp hj).1

/-- The number returned by the scan is the exact cardinality of the existing heavy subset. -/
theorem length_heavyList (values : ℕ → ℤ) (n : ℕ) {M : ℕ} (hM : 0 < M)
    (hinj : Set.InjOn values (↑(Finset.range n) : Set ℕ)) :
    (heavyList values n M n).length =
      (Cslib.Algorithms.ThreeSum.ChanHe.heavy ((Finset.range n).image values) M).card := by
  rw [← heavyList_toFinset values n hM hinj]
  exact (List.toFinset_card_of_nodup (heavyList_nodup values n M hinj)).symm

/-- Every compact cell is written once, without padding or a tag. Unused capacity retains
its arbitrary old contents. -/
theorem memory_heavy (mem : ℕ → ℕ) (values : ℕ → ℤ) (n M out dst col dist t : ℕ)
    (neg : Bool) (hdisj : out + n ≤ dst) {k : ℕ} (hk : k ≤ n)
    {j : ℕ} (hj : j < (heavyList values n M k).length) :
    memory mem values n M out dst col dist t neg k (out + j) =
      encode ((heavyList values n M k)[j]) := by
  induction k generalizing j with
  | zero => simp only [heavyList, List.length_nil] at hj; omega
  | succ k ih =>
    have hl := length_heavyList_le values n M k
    by_cases hh : 1 < Histogram.count (fun i => residueKey M (values i)) n
        (residueKey M (values k)) <;>
      simp only [heavyList, memory, write, hh, ↓reduceIte, List.append_nil] at hj ⊢
    · by_cases hj' : j < (heavyList values n M k).length
      · rw [Function.update_of_ne (by omega), ih (by omega) hj', List.getElem_append_left hj']
      · simp [Nat.eq_of_lt_succ_of_not_lt (by simpa using hj) hj']
    · update_simp using ih (by omega) hj

/-- The signed target keys identify exactly the same buckets as the original keys. -/
theorem targetKey_eq_iff {M : ℕ} (hM : 0 < M) (neg : Bool) (a b : ℤ) :
    targetKey M neg a = targetKey M neg b ↔ residueKey M a = residueKey M b := by
  cases neg <;> simp [targetKey_eq hM, signedValue, residueKey_neg_eq_iff hM]

/-- The two copies cannot alias another bucket's cells. -/
theorem targetKey_eq_of_address_eq {M dst col dist r s : ℕ} (hr : r < M) (hs : s < M)
    (hd : dist = 0 ∨ dist = 4 * M) {a : ℕ}
    (ha : a = dst + 4 * r + col ∨ a = dst + 4 * r + col + dist)
    (hb : a = dst + 4 * s + col ∨ a = dst + 4 * s + col + dist) : r = s := by
  rcases hd with hd | hd <;> rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega

/-- A light entry is written to all of its required cells, and no later input can overwrite it.
The count-one hypothesis itself proves uniqueness of the position. -/
theorem memory_light (mem : ℕ → ℕ) (values : ℕ → ℤ) (n M out dst col dist t : ℕ)
    (neg : Bool) (hM : 0 < M) (hd : dist = 0 ∨ dist = 4 * M) (hdisj : out + n ≤ dst)
    {i k a : ℕ} (hk : k ≤ n) (hi : i < k)
    (hlight : Histogram.count (fun j => residueKey M (values j)) n
      (residueKey M (values i)) = 1)
    (ha : a = dst + 4 * targetKey M neg (values i) + col ∨
      a = dst + 4 * targetKey M neg (values i) + col + dist) :
    memory mem values n M out dst col dist t neg k a =
      encode (signedValue neg (values i) + (t : ℤ)) := by
  have ha' : dst ≤ a := by rcases ha with ha | ha <;> omega
  induction k with
  | zero => omega
  | succ k ih =>
    have hl := length_heavyList_le values n M k
    simp only [memory, write]
    split_ifs with hh
    · rw [Function.update_of_ne (by omega)]
      exact ih (by omega) ((Nat.lt_succ_iff_lt_or_eq.mp hi).resolve_right (by rintro rfl; omega))
    · rcases eq_or_ne i k with rfl | he
      · rcases ha with rfl | rfl <;> simp [Function.update_apply]
      · have hlt (j : ℕ) : targetKey M neg (values j) < M :=
          targetKey_eq hM neg _ ▸ residueKey_lt hM _
        have hne (b : ℕ) (hb : b = dst + 4 * targetKey M neg (values k) + col ∨
            b = dst + 4 * targetKey M neg (values k) + col + dist) : a ≠ b := fun hab =>
          he (eq_of_count_one values n M (by omega) (by omega) hlight
            ((targetKey_eq_iff hM neg (values i) (values k)).mp
              (targetKey_eq_of_address_eq (hlt i) (hlt k) hd ha (hab ▸ hb))))
        rw [Function.update_of_ne (hne _ (Or.inr rfl)),
          Function.update_of_ne (hne _ (Or.inl rfl))]
        exact ih (by omega) (by omega)

/-- A packed cell to which no light input is assigned retains its initialized padding. -/
theorem memory_unwritten (mem : ℕ → ℕ) (values : ℕ → ℤ) (n M out dst col dist t : ℕ)
    (neg : Bool) (hdisj : out + n ≤ dst) {k a : ℕ} (hk : k ≤ n) (ha : dst ≤ a)
    (hnot : ∀ i < k, Histogram.count (fun j => residueKey M (values j)) n
        (residueKey M (values i)) = 1 →
      a ≠ dst + 4 * targetKey M neg (values i) + col ∧
        a ≠ dst + 4 * targetKey M neg (values i) + col + dist) :
    memory mem values n M out dst col dist t neg k a = mem a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl := length_heavyList_le values n M k
    simp only [memory, write]
    split_ifs with hh
    · update_simp using ih (by omega) (fun i hi => hnot i (by omega))
    · have hc : Histogram.count (fun j => residueKey M (values j)) n
          (residueKey M (values k)) = 1 :=
        le_antisymm (not_lt.mp hh) (count_residue_pos values n M (by omega))
      obtain ⟨hne₁, hne₂⟩ := hnot k (by omega) hc
      update_simp using ih (by omega) (fun i hi => hnot i (by omega))

/-- The first or second packed column is exactly the existing `arrXY`, including all padding
beyond the modulus. No initial contents of the output block are required except its pattern. -/
theorem memory_arrXY (mem : ℕ → ℕ) (values : ℕ → ℤ) (n M out dst col t U : ℕ)
    (hM : 0 < M) (hdisj : out + n ≤ dst)
    (hinj : Set.InjOn values (↑(Finset.range n) : Set ℕ)) (i : ℕ)
    (hpad : mem (dst + 4 * i + col) =
      encode (Cslib.Algorithms.ThreeSum.ChanHe.pad U + (t : ℤ))) :
    memory mem values n M out dst col 0 t false n (dst + 4 * i + col) =
      encode (Cslib.Algorithms.ThreeSum.ChanHe.arrXY
        ((Finset.range n).image values) M U i + (t : ℤ)) := by
  let S := (Finset.range n).image values
  by_cases hc : (Cslib.Algorithms.ThreeSum.ChanHe.bucket S M i).card = 1
  · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
    obtain ⟨hS, hres⟩ := Finset.mem_filter.mp (hz.symm.subset (Finset.mem_singleton_self z))
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
    have hkey : residueKey M (values j) = i :=
      (congrArg Int.toNat hres).trans (Int.toNat_natCast i)
    have hlight : Histogram.count (fun k => residueKey M (values k)) n
        (residueKey M (values j)) = 1 := by
      rwa [hkey, count_eq_card_bucket values n hM hinj]
    rw [memory_light mem values n M out dst col 0 t false hM (Or.inl rfl)
      hdisj le_rfl (Finset.mem_range.mp hj) hlight (a := dst + 4 * i + col)
      (Or.inl (by simp only [targetKey, Bool.false_eq_true, ↓reduceIte, hkey]))]
    simp only [S, Cslib.Algorithms.ThreeSum.ChanHe.arrXY, Cslib.Algorithms.ThreeSum.ChanHe.arr,
      ↓reduceIte, hz, Finset.sum_singleton, Finset.card_singleton, signedValue,
      Bool.false_eq_true]
  · simp only [S, Cslib.Algorithms.ThreeSum.ChanHe.arrXY, Cslib.Algorithms.ThreeSum.ChanHe.arr,
      hc, ↓reduceIte, ← hpad]
    refine memory_unwritten mem values n M out dst col 0 t false hdisj le_rfl (by omega) ?_
    intro j _ hlight
    have hne : dst + 4 * i + col ≠ dst + 4 * targetKey M false (values j) + col := fun heq => by
      have hkey : residueKey M (values j) = i := by
        simp only [targetKey, Bool.false_eq_true, ↓reduceIte] at heq; omega
      exact hc (by rwa [← count_eq_card_bucket values n hM hinj, ← hkey])
    exact ⟨hne, by simpa only [Nat.add_zero] using hne⟩

/-- Below `2M`, a residue occurs at exactly its first and second copies. -/
theorem mod_eq_iff_copies {M i r : ℕ} (hi : i < 2 * M) (hr : r < M) :
    i % M = r ↔ i = r ∨ i = r + M := by
  by_cases h : i < M
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : M ≤ i), Nat.mod_eq_of_lt (by omega : i - M < M)]; omega

/-- The duplicated, negated third column is exactly the existing `arrZ`. -/
theorem memory_arrZ (mem : ℕ → ℕ) (values : ℕ → ℤ) (n M out dst col t U : ℕ)
    (hM : 0 < M) (hdisj : out + n ≤ dst)
    (hinj : Set.InjOn values (↑(Finset.range n) : Set ℕ)) (i : ℕ)
    (hpad : mem (dst + 4 * i + col) =
      encode (-Cslib.Algorithms.ThreeSum.ChanHe.pad U + (t : ℤ))) :
    memory mem values n M out dst col (4 * M) t true n (dst + 4 * i + col) =
      encode (Cslib.Algorithms.ThreeSum.ChanHe.arrZ
        ((Finset.range n).image values) M U i + (t : ℤ)) := by
  let vals := fun j => -values j
  let T := (Finset.range n).image vals
  have hT : ((Finset.range n).image values).image (fun z : ℤ => -z) = T := Finset.image_image
  have hinj' : Set.InjOn vals (↑(Finset.range n) : Set ℕ) := fun j hj k hk he =>
    hinj hj hk (neg_injective he)
  have hkey (j : ℕ) : targetKey M true (values j) = residueKey M (vals j) :=
    targetKey_eq hM true _
  have hcount (j : ℕ) :
      Histogram.count (fun k => residueKey M (vals k)) n (residueKey M (vals j)) =
        Histogram.count (fun k => residueKey M (values k)) n (residueKey M (values j)) :=
    count_neg_residue values n hM j
  by_cases hi : i < 2 * M
  · by_cases hc : (Cslib.Algorithms.ThreeSum.ChanHe.bucket T M ((i % M : ℕ) : ℤ)).card = 1
    · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
      obtain ⟨hS, hres⟩ := Finset.mem_filter.mp (hz.symm.subset (Finset.mem_singleton_self z))
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
      have hr : residueKey M (vals j) = i % M :=
        (congrArg Int.toNat hres).trans (Int.toNat_natCast _)
      have hlight : Histogram.count (fun k => residueKey M (values k)) n
          (residueKey M (values j)) = 1 := by
        rwa [← hcount, hr, count_eq_card_bucket vals n hM hinj']
      have hcopies := (mod_eq_iff_copies hi (residueKey_lt hM (vals j))).mp hr.symm
      rw [memory_light mem values n M out dst col (4 * M) t true hM (Or.inr rfl)
        hdisj le_rfl (Finset.mem_range.mp hj) hlight (a := dst + 4 * i + col) (by rw [hkey]; omega)]
      simp only [Cslib.Algorithms.ThreeSum.ChanHe.arrZ, hi, ↓reduceIte, hT,
        Cslib.Algorithms.ThreeSum.ChanHe.arr, hz, Finset.sum_singleton,
        Finset.card_singleton, signedValue, vals]
    · simp only [Cslib.Algorithms.ThreeSum.ChanHe.arrZ, hi, ↓reduceIte, hT,
        Cslib.Algorithms.ThreeSum.ChanHe.arr, hc, ← hpad]
      refine memory_unwritten mem values n M out dst col (4 * M) t true hdisj le_rfl (by omega) ?_
      intro j _ hlight
      have hcopies := (mod_eq_iff_copies hi (residueKey_lt hM (vals j))).not.mp fun heq =>
        hc (by rwa [← count_eq_card_bucket vals n hM hinj', heq, hcount])
      rw [hkey]
      omega
  · simp only [Cslib.Algorithms.ThreeSum.ChanHe.arrZ, hi, ↓reduceIte, ← hpad]
    refine memory_unwritten mem values n M out dst col (4 * M) t true hdisj le_rfl (by omega) ?_
    intro j _ _
    have hr : targetKey M true (values j) < M := hkey j ▸ residueKey_lt hM _
    omega

/-- Placement changes only its own packed column. -/
theorem memory_other_column (mem : ℕ → ℕ) (values : ℕ → ℤ) (n M out dst col dist t : ℕ)
    (neg : Bool) (hdisj : out + n ≤ dst) (hc : col < 4)
    (hd : dist = 0 ∨ dist = 4 * M) (u : ℕ) (hu : u % 4 ≠ col) :
    memory mem values n M out dst col dist t neg n (dst + u) = mem (dst + u) := by
  exact memory_unwritten _ _ _ _ _ _ _ _ _ _ hdisj le_rfl (by omega) fun j hj hlight => by omega

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Place
