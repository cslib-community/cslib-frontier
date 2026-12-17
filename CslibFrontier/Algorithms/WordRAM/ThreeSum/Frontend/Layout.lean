/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.ThreeSets
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.MemorySlice
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite specifications, descriptor layout, and framing for the native frontend

The mathematical sets are the existing `ThreeSum.splitA`, `ThreeSum.splitB`, `ThreeSum.twiceSet`,
and `ThreeSum.zeroSet`. Native keys remain in unsigned encoding order. Descriptors have six words,
three consecutive `(length, pointer)` pairs, with arrays in disjoint blocks of capacity `n + 1`
following the four `n`-word radix buffers. Later native programs may allocate beyond the frontend's
endpoint while preserving all descriptors and compact payloads below it.

## Main definitions

* `Math.label`: compute the shifted label from a canonical signed key.
* `Math.twice`: the canonical key of twice the represented integer.
* `Math.select`: compact selections from full key/count pairs.
* `Math.array`: the compact list represented by one array slot.
* `Layout`: concrete descriptor and payload addresses.
* `Output`: exact descriptor words and payload readback, including empty arrays.
* `readArray`, `readRoots`: read back descriptor entries and decode represented sets.

## Main results

* `Math.label_encode`: native label arithmetic agrees with the existing mathematical label.
* `Math.twice_encode`: doubling has the required positive sign.
* `Output.readback`: the descriptor table reads back as the existing finite frontend list.
* `Output.frame`: preserve all descriptors and compact payloads below the frontend endpoint.
-/

@[expose] public section

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Frontend

open Cslib.WordRAM
namespace Math

/-- Shift a sign-and-magnitude key into the nonnegative label interval. -/
def label (U u : ℕ) : ℕ := if u % 2 = 0 then 2 * U + u / 2 else 2 * U - u / 2

/-- The canonical key for twice the integer represented by a canonical key. -/
def twice (u : ℕ) : ℕ := 2 * u - u % 2

/-- A mode selects A, B₀, B₁, repeated nonzero values, repeated zero, or all values.
Mode six is reserved for the separately written constant singleton zero. -/
def flag (a b v mode : ℕ) (p : ℕ × ℕ) : Bool :=
  match mode with
  | 0 => decide (a = v)
  | 1 => decide (a ≠ v ∧ b = 0)
  | 2 => decide (a ≠ v ∧ b = 1)
  | 3 => decide (p.1 ≠ 0 ∧ 2 ≤ p.2)
  | 4 => decide (p.1 = 0 ∧ 3 ≤ p.2)
  | 5 => true
  | _ => false

/-- Selection from the two native label digits. -/
def keep (U β β' v mode : ℕ) (p : ℕ × ℕ) : Bool :=
  flag ((label U p.1 >>> β) % 2) ((label U p.1 >>> β') % 2) v mode p

/-- Key transformation after selection; only the repeated-nonzero mode doubles values. -/
def value (mode u : ℕ) : ℕ := if mode = 3 then twice u else u

/-- Compact output of one native scan. Multiplicities are never truncated. -/
def select (U β β' v mode : ℕ) (rs : List (ℕ × ℕ)) : List ℕ :=
  ((rs.filter (keep U β β' v mode)).map fun p => value mode p.1)

/-- A single scan writes at most one cell per key/count pair. -/
theorem length_select_le (U β β' v mode : ℕ) (rs : List (ℕ × ℕ)) :
    (select U β β' v mode rs).length ≤ rs.length := by
  simpa only [select, List.length_map] using List.length_filter_le (keep U β β' v mode) rs

/-- Native label arithmetic, including the absence of subtraction underflow. -/
theorem label_encode {U : ℕ} {z : ℤ} (hz : |z| ≤ (U : ℤ)) :
    label U (Signed.encode z) = Cslib.Algorithms.ThreeSum.lab (2 * U) z := by
  obtain ⟨_, _⟩ := abs_le.mp hz
  by_cases hneg : z < 0
  · have := Int.ofNat_natAbs_of_nonpos hneg.le
    simp only [label, Signed.encode_mod_two, hneg, ↓reduceIte, one_ne_zero,
      Signed.encode_div_two, Cslib.Algorithms.ThreeSum.lab]
    omega
  · have := Int.eq_natAbs_of_nonneg (not_lt.mp hneg)
    simp only [label, Signed.encode_mod_two, hneg, ↓reduceIte,
      Signed.encode_div_two, Cslib.Algorithms.ThreeSum.lab]
    omega

/-- The transient unsigned double is corrected by its low sign bit. -/
theorem twice_encode (z : ℤ) : twice (Signed.encode z) = Signed.encode (2 * z) := by
  rw [twice, Signed.encode_mod_two]
  simp only [Signed.encode, Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl,
    show (2 * z < 0) ↔ z < 0 by omega]
  split_ifs <;> omega

/-- Label arithmetic and the transient double stay within a common explicit bound. -/
theorem key_bounds {U : ℕ} {z : ℤ} (hz : |z| ≤ (U : ℤ)) :
    Signed.encode z ≤ 2 * U + 1 ∧ label U (Signed.encode z) ≤ 3 * U ∧
      Signed.encode z / 2 ≤ 2 * U ∧ 2 * Signed.encode z ≤ 4 * U + 2 := by
  obtain ⟨_, _⟩ := abs_le.mp hz
  simp only [label, Signed.encode]
  split_ifs <;> omega

/-- The unsigned transformation is injective, even before restricting to canonical keys. -/
theorem twice_injective : Function.Injective twice := fun a b h => by
  dsimp only [twice] at h; omega

/-- Every output value transformation preserves injectivity. -/
theorem value_injective (mode : ℕ) : Function.Injective (value mode) := by
  intro a b h
  by_cases hm : mode = 3
  · exact twice_injective (by simpa only [value, hm, ↓reduceIte] using h)
  · simpa only [value, hm, ↓reduceIte] using h

/-- Every compact scan enumerates its output without repetitions. -/
theorem select_nodup (U β β' v mode : ℕ) {rs : List (ℕ × ℕ)}
    (h : (rs.map Prod.fst).Nodup) : (select U β β' v mode rs).Nodup := by
  have hk : ((rs.filter (keep U β β' v mode)).map Prod.fst).Nodup :=
    h.sublist ((List.filter_sublist).map _)
  simpa only [select, List.map_map, Function.comp_def] using
    hk.map (value_injective mode)

/-- The supplied radix contracts identify every run with its exact input multiplicity. -/
theorem mem_runs {input : List ℤ} {rs : List (ℕ × ℕ)}
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (hcounts : ∀ p ∈ rs, (input.map Signed.encode).count p.1 = p.2)
    (p : ℕ × ℕ) :
    p ∈ rs ↔ ∃ z ∈ input, p = (Signed.encode z, input.count z) := by
  constructor
  · intro hp
    obtain ⟨z, hz, he⟩ := List.mem_map.mp ((hkeys p.1).mp (List.mem_map.mpr ⟨p, hp, rfl⟩))
    have hc := hcounts p hp
    rw [← he, List.count_map_of_injective _ _ Signed.encode_injective] at hc
    exact ⟨z, hz, Prod.ext he.symm hc.symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨p, hp, he⟩ := List.mem_map.mp ((hkeys (Signed.encode z)).mpr
      (List.mem_map.mpr ⟨z, hz, rfl⟩))
    have hc := hcounts p hp
    rw [he, List.count_map_of_injective _ _ Signed.encode_injective] at hc
    have hp' : p = (Signed.encode z, input.count z) := Prod.ext he hc.symm
    exact hp' ▸ hp

/-- A compact native selection represents precisely its finite filtered image. -/
theorem select_decoded {input : List ℤ} {rs : List (ℕ × ℕ)}
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (hcounts : ∀ p ∈ rs, (input.map Signed.encode).count p.1 = p.2)
    (U β β' v mode : ℕ) :
    ((select U β β' v mode rs).map Signed.decode).toFinset =
      (input.toFinset.filter fun z => keep U β β' v mode
        (Signed.encode z, input.count z) = true).image
          (fun z => Signed.decode (value mode (Signed.encode z))) := by
  ext z
  simp only [List.mem_toFinset, List.mem_map, select, List.mem_filter, Finset.mem_image,
    Finset.mem_filter, mem_runs hkeys hcounts]
  constructor
  · rintro ⟨_, ⟨_, ⟨⟨a, ha, rfl⟩, hkeep⟩, rfl⟩, rfl⟩
    exact ⟨a, ⟨ha, hkeep⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hkeep⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨⟨a, ha, rfl⟩, hkeep⟩, rfl⟩, rfl⟩

/-- List multiplicity is exactly the number of original input positions. -/
theorem count_positions (input : List ℤ) (z : ℤ) :
    (Finset.univ.filter fun i : Fin input.length => input[i] = z).card = input.count z :=
  (List.Vector.count_toList z ⟨input, rfl⟩).symm

/-- Original input values are precisely the image of its positions. -/
theorem input_values (input : List ℤ) :
    Finset.univ.image (fun i : Fin input.length => input[i]) = input.toFinset := by
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨i, rfl⟩
    exact List.getElem_mem i.isLt
  · intro hz
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hz
    exact ⟨⟨i, hi⟩, he⟩

/-- Native division/shift digits agree with the existing Boolean bit operation. -/
theorem digit_eq (u β : ℕ) (v : Bool) : (u >>> β) % 2 = v.toNat ↔ u.testBit β = v := by
  rw [Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit]
  cases u.testBit β <;> cases v <;> decide

/-- Zero has exactly one canonical key. -/
theorem encode_eq_zero (z : ℤ) : Signed.encode z = 0 ↔ z = 0 := by
  change Signed.encode z = Signed.encode 0 ↔ z = 0
  exact Signed.encode_injective.eq_iff

/-- Exact bridge from the repeated-nonzero native scan to the existing `twiceSet`. -/
theorem select_twice {input : List ℤ} {rs : List (ℕ × ℕ)}
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (hcounts : ∀ p ∈ rs, (input.map Signed.encode).count p.1 = p.2)
    (U β β' v : ℕ) :
    ((select U β β' v 3 rs).map Signed.decode).toFinset =
      Cslib.Algorithms.ThreeSum.twiceSet (fun i : Fin input.length => input[i]) := by
  rw [select_decoded hkeys hcounts]
  simp only [keep, flag, decide_eq_true_eq, ne_eq, encode_eq_zero, value, ↓reduceIte,
    twice_encode, Signed.decode_encode, Cslib.Algorithms.ThreeSum.twiceSet,
    input_values, count_positions]

/-- The original-set scan preserves every distinct input value. -/
theorem select_original {input : List ℤ} {rs : List (ℕ × ℕ)}
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (hcounts : ∀ p ∈ rs, (input.map Signed.encode).count p.1 = p.2)
    (U β β' v : ℕ) :
    ((select U β β' v 5 rs).map Signed.decode).toFinset =
      Finset.univ.image (fun i : Fin input.length => input[i]) := by
  rw [select_decoded hkeys hcounts, input_values]
  simp [keep, flag, value]

/-- The zero scan uses the full original multiplicity and threshold three. -/
theorem select_zero {input : List ℤ} {rs : List (ℕ × ℕ)}
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (hcounts : ∀ p ∈ rs, (input.map Signed.encode).count p.1 = p.2)
    (U β β' v : ℕ) :
    ((select U β β' v 4 rs).map Signed.decode).toFinset =
      Cslib.Algorithms.ThreeSum.zeroSet (fun i : Fin input.length => input[i]) := by
  rw [select_decoded hkeys hcounts]
  simp only [keep, flag, decide_eq_true_eq, encode_eq_zero, value, Nat.reduceEqDiff,
    ↓reduceIte, Signed.decode_encode, Finset.image_id', Cslib.Algorithms.ThreeSum.zeroSet,
    count_positions]
  by_cases hc : 3 ≤ input.count 0 <;> ext z <;>
    simp only [hc, ↓reduceIte, Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
  · refine ⟨fun h => h.2.1, ?_⟩
    rintro rfl
    exact ⟨List.count_pos_iff.mp (by omega), rfl, hc⟩
  · rintro _ rfl
    exact hc

/-- The A scan represents the exact existing bit split. -/
theorem select_A {input : List ℤ} {rs : List (ℕ × ℕ)} {U : ℕ}
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (hcounts : ∀ p ∈ rs, (input.map Signed.encode).count p.1 = p.2)
    (hvalues : ∀ z ∈ input, |z| ≤ (U : ℤ)) (β β' : ℕ) (v : Bool) :
    ((select U β β' v.toNat 0 rs).map Signed.decode).toFinset =
      Cslib.Algorithms.ThreeSum.splitA (2 * U) β v
        (Finset.univ.image (fun i : Fin input.length => input[i])) := by
  rw [select_decoded hkeys hcounts, input_values]
  simp only [value, Nat.reduceEqDiff, ↓reduceIte, Signed.decode_encode, Finset.image_id']
  refine Finset.filter_congr fun z hz => ?_
  simp only [keep, flag, decide_eq_true_eq, label_encode (hvalues z (List.mem_toFinset.mp hz)),
    digit_eq]

/-- Both B scans represent the exact existing two-bit split, including `β=β'`. -/
theorem select_B {input : List ℤ} {rs : List (ℕ × ℕ)} {U : ℕ}
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (hcounts : ∀ p ∈ rs, (input.map Signed.encode).count p.1 = p.2)
    (hvalues : ∀ z ∈ input, |z| ≤ (U : ℤ)) (β β' : ℕ) (v w : Bool) :
    ((select U β β' v.toNat (if w then 2 else 1) rs).map Signed.decode).toFinset =
      Cslib.Algorithms.ThreeSum.splitB (2 * U) β β' v w
        (Finset.univ.image (fun i : Fin input.length => input[i])) := by
  rw [select_decoded hkeys hcounts, input_values]
  cases w <;> simp only [Bool.false_eq_true, ↓reduceIte, value, Nat.reduceEqDiff,
    Signed.decode_encode, Finset.image_id'] <;>
    refine Finset.filter_congr fun z hz => ?_
  all_goals
    simp only [keep, flag, decide_eq_true_eq, label_encode (hvalues z (List.mem_toFinset.mp hz)),
      ne_eq, digit_eq _ _ v]
    cases v <;> cases (Cslib.Algorithms.ThreeSum.lab (2 * U) z).testBit β <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false,
        true_and, false_and, Bool.not_true, Bool.not_false]
    all_goals first | exact digit_eq _ _ false | exact digit_eq _ _ true

end Math
end Cslib.Algorithms.WordRAM.ThreeSum.Frontend

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Frontend

open Cslib.WordRAM

/-- Concrete layout at input length `n` and runtime label-bit budget `Λ`. -/
structure Layout where
  /-- Input length. -/
  n : ℕ
  /-- Number of label bits. -/
  digits : ℕ

namespace Layout

/-- Number of bit-split triples. -/
def splits (l : Layout) : ℕ := 2 * l.digits ^ 2
/-- Total descriptor count, including the two multiplicity triples. -/
def count (l : Layout) : ℕ := l.splits + 2
/-- Total compact array count. -/
def arrays (l : Layout) : ℕ := 3 * l.count
/-- Capacity allows singleton zero even when the original input is empty. -/
def capacity (l : Layout) : ℕ := l.n + 1
/-- Descriptor table follows all four radix buffers. -/
def descriptors (l : Layout) : ℕ := 1 + 4 * l.n
/-- Payload blocks follow the complete descriptor table. -/
def payloads (l : Layout) : ℕ := l.descriptors + 2 * l.arrays
/-- Pointer for array slot `j`. -/
def pointer (l : Layout) (j : ℕ) : ℕ := l.payloads + l.capacity * j
/-- One-past-end address of all allocated blocks. -/
def endpoint (l : Layout) : ℕ := l.pointer l.arrays

/-- Payload pointers advance by the full reserved capacity. -/
theorem pointer_succ (l : Layout) (j : ℕ) : l.pointer (j + 1) = l.pointer j + l.capacity := by
  simp only [pointer, Nat.mul_add, Nat.mul_one, Nat.add_assoc]

/-- Payload blocks occur in allocation order. -/
theorem pointer_mono (l : Layout) {i j : ℕ} (h : i ≤ j) : l.pointer i ≤ l.pointer j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

/-- Every descriptor word precedes every payload block. -/
theorem descriptor_before (l : Layout) {j : ℕ} (hj : j < l.arrays) (i : ℕ) :
    l.descriptors + 2 * j + 2 ≤ l.pointer i := by
  dsimp only [pointer, payloads]
  omega

end Layout

namespace Math

/-- Selection mode for a physical array slot. -/
def mode (Λ j : ℕ) : ℕ :=
  let t := j / 3
  let s := j % 3
  if t < 2 * Λ ^ 2 then s
  else if t = 2 * Λ ^ 2 then if s = 0 then 3 else if s = 1 then 6 else 5
  else if s = 0 then 4 else 6

/-- Bit coordinates of a physical slot in the split part of the table. -/
def beta (Λ j : ℕ) : ℕ := (j / 3 / 2) / Λ
@[inherit_doc beta] def beta' (Λ j : ℕ) : ℕ := (j / 3 / 2) % Λ
@[inherit_doc beta] def digit (j : ℕ) : ℕ := j / 3 % 2

/-- Compact encoded list for one physical array slot. -/
def array (U Λ : ℕ) (rs : List (ℕ × ℕ)) (j : ℕ) : List ℕ :=
  if mode Λ j = 6 then [0]
  else select U (beta Λ j) (beta' Λ j) (digit j) (mode Λ j) rs

/-- The two bit coordinates are irrelevant in the three nonsplitting scan modes. -/
theorem select_extra (U β β' v mode : ℕ) (rs : List (ℕ × ℕ)) (hm : 3 ≤ mode) :
    select U β β' v mode rs = select U 0 0 0 mode rs := by
  unfold select
  congr 2 with p : 1
  unfold keep flag
  split <;> first | rfl | omega

/-- Physical array slots within a split triple follow A, B₀, B₁ order. -/
theorem array_split (U Λ : ℕ) (rs : List (ℕ × ℕ)) (t s : ℕ)
    (ht : t < 2 * Λ ^ 2) (hs : s < 3) :
    array U Λ rs (3 * t + s) = select U (t / 2 / Λ) (t / 2 % Λ) (t % 2) s rs := by
  simp [array, mode, show (3 * t + s) / 3 = t by omega, show (3 * t + s) % 3 = s by omega,
    ht, show s ≠ 6 by omega, beta, beta', digit]

/-- Read the three array specifications belonging to a descriptor. -/
def root (U Λ : ℕ) (rs : List (ℕ × ℕ)) (t : ℕ) : Cslib.Algorithms.ThreeSum.ThreeSets (List ℕ) :=
  ⟨array U Λ rs (3 * t), array U Λ rs (3 * t + 1), array U Λ rs (3 * t + 2)⟩

/-- A descriptor in the split prefix has exactly the requested three compact selections. -/
theorem root_split (U Λ : ℕ) (rs : List (ℕ × ℕ)) (t : ℕ) (ht : t < 2 * Λ ^ 2) :
    root U Λ rs t =
      ⟨select U (t / 2 / Λ) (t / 2 % Λ) (t % 2) 0 rs,
        select U (t / 2 / Λ) (t / 2 % Λ) (t % 2) 1 rs,
        select U (t / 2 / Λ) (t / 2 % Λ) (t % 2) 2 rs⟩ := by
  have h0 := array_split U Λ rs t 0 ht (by decide)
  simp only [Nat.add_zero] at h0
  simp only [root, h0, array_split U Λ rs t 1 ht (by decide),
    array_split U Λ rs t 2 ht (by decide)]

/-- The two final descriptors retain their singleton zeros and exact multiplicity scans. -/
theorem root_extras (U Λ : ℕ) (rs : List (ℕ × ℕ)) :
    root U Λ rs (2 * Λ ^ 2) =
      ⟨select U 0 0 0 3 rs, [0], select U 0 0 0 5 rs⟩ ∧
    root U Λ rs (2 * Λ ^ 2 + 1) = ⟨select U 0 0 0 4 rs, [0], [0]⟩ := by
  constructor
  all_goals simp [root, array, mode, select_extra, Nat.add_div, Nat.add_mod,
    show ∀ n, ¬n + 1 < n from fun _ => by omega]

/-- Every array fits in its `n+1` capacity, including empty-input singleton zeros. -/
theorem length_array_le (U Λ : ℕ) (rs : List (ℕ × ℕ)) (j : ℕ) :
    (array U Λ rs j).length ≤ rs.length + 1 := by
  dsimp only [array]
  split_ifs
  · simp
  · exact (length_select_le _ _ _ _ _ _).trans (by omega)

/-- Every descriptor represents an injective enumeration. -/
theorem array_nodup (U Λ : ℕ) {rs : List (ℕ × ℕ)}
    (h : (rs.map Prod.fst).Nodup) (j : ℕ) : (array U Λ rs j).Nodup := by
  dsimp only [array]
  split_ifs
  · simp
  · exact select_nodup _ _ _ _ _ h

/-- Each output word is canonical zero, an original input key, or the key of twice an input. -/
theorem array_values {input : List ℤ} {rs : List (ℕ × ℕ)}
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (U Λ j u : ℕ) (hu : u ∈ array U Λ rs j) :
    u = 0 ∨ ∃ z ∈ input, u = Signed.encode z ∨ u = Signed.encode (2 * z) := by
  unfold array at hu
  split_ifs at hu
  · exact .inl (List.mem_singleton.mp hu)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    obtain ⟨z, hz, he⟩ := List.mem_map.mp ((hkeys p.1).mp
      (List.mem_map_of_mem (List.mem_of_mem_filter hp)))
    refine .inr ⟨z, hz, ?_⟩
    unfold value
    split_ifs <;> simp [← he, twice_encode]

/-- Every compact output word is a canonical signed encoding. -/
theorem array_canonical {input : List ℤ} {rs : List (ℕ × ℕ)}
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (U Λ j u : ℕ) (hu : u ∈ array U Λ rs j) : Signed.encode (Signed.decode u) = u := by
  rcases array_values hkeys U Λ j u hu with rfl | ⟨z, _, rfl | rfl⟩
  · rfl
  all_goals rw [Signed.decode_encode]

/-- Injectivity holds for the represented integer array, as well as its native keys. -/
theorem array_decoded_nodup {input : List ℤ} {rs : List (ℕ × ℕ)}
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (h : (rs.map Prod.fst).Nodup) (U Λ j : ℕ) :
    ((array U Λ rs j).map Signed.decode).Nodup := by
  apply List.Nodup.map_on _ (array_nodup U Λ h j)
  intro u hu v hv he
  rw [← array_canonical hkeys U Λ j u hu, ← array_canonical hkeys U Λ j v hv, he]

/-- Every decoded payload integer has the exact reduction's common magnitude bound `2U`. -/
theorem array_magnitude {input : List ℤ} {rs : List (ℕ × ℕ)} {U : ℕ}
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (hvalues : ∀ z ∈ input, |z| ≤ (U : ℤ)) (Λ j u : ℕ) (hu : u ∈ array U Λ rs j) :
    |Signed.decode u| ≤ (2 * U : ℕ) := by
  rcases array_values hkeys U Λ j u hu with rfl | ⟨z, hz, rfl | rfl⟩
  · simp [Signed.decode]
  · simpa only [Signed.decode_encode] using (hvalues z hz).trans (by omega)
  · rw [Signed.decode_encode, abs_le]
    have := abs_le.mp (hvalues z hz)
    omega

/-- The compact root lists before their native layout is assigned. -/
def roots (U : ℕ) (rs : List (ℕ × ℕ)) : List (Cslib.Algorithms.ThreeSum.ThreeSets (List ℕ)) :=
  let Λ := Cslib.Algorithms.ThreeSum.labelBits (2 * U)
  ((List.range Λ).flatMap fun β => (List.range Λ).flatMap fun β' =>
    [false, true].map fun v =>
      ⟨select U β β' v.toNat 0 rs, select U β β' v.toNat 1 rs,
        select U β β' v.toNat 2 rs⟩) ++
    [⟨select U 0 0 0 3 rs, [0], select U 0 0 0 5 rs⟩,
      ⟨select U 0 0 0 4 rs, [0], [0]⟩]

/-- Decode a compact triple to the finite sets used by the existing reduction. -/
def decodeRoot (T : Cslib.Algorithms.ThreeSum.ThreeSets (List ℕ)) :
    Cslib.Algorithms.ThreeSum.ThreeSets (Finset ℤ) :=
  ⟨(T.first.map Signed.decode).toFinset, (T.second.map Signed.decode).toFinset,
    (T.third.map Signed.decode).toFinset⟩

/-- Exact list equality with `ThreeSum.inputs`, preserving root order and every empty array. -/
theorem roots_decoded {input : List ℤ} {rs : List (ℕ × ℕ)} {U : ℕ}
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (hcounts : ∀ p ∈ rs, (input.map Signed.encode).count p.1 = p.2)
    (hvalues : ∀ z ∈ input, |z| ≤ (U : ℤ)) :
    (roots U rs).map decodeRoot =
      Cslib.Algorithms.ThreeSum.inputs U (fun i : Fin input.length => input[i]) := by
  have hB1 := select_B hkeys hcounts hvalues (w := false)
  have hB2 := select_B hkeys hcounts hvalues (w := true)
  simp only [Bool.false_eq_true, ↓reduceIte] at hB1 hB2
  simp only [roots, Cslib.Algorithms.ThreeSum.inputs, List.map_append, List.map_flatMap,
    decodeRoot, select_A hkeys hcounts hvalues, hB1, hB2, List.map_cons, List.map_nil,
    List.toFinset_cons, List.toFinset_nil, Signed.decode, Nat.zero_mod, ↓reduceIte,
    Nat.zero_div, Int.natCast_zero, Finset.insert_empty, select_twice hkeys hcounts,
    select_original hkeys hcounts, select_zero hkeys hcounts]

private theorem map_range_mul {α : Type*} (a b : ℕ) (f : ℕ → α) :
    (List.range (a * b)).map f =
      (List.range a).flatMap (fun i => (List.range b).map fun j => f (i * b + j)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, ih, List.range_succ,
      List.flatMap_append, List.flatMap_singleton]
    simp [List.map_map, Function.comp_def, Nat.add_comm]

/-- Physical descriptor indices have exactly the nested order of the finite root list. -/
theorem roots_indexed (U : ℕ) (rs : List (ℕ × ℕ)) :
    let Λ := Cslib.Algorithms.ThreeSum.labelBits (2 * U)
    (List.range (2 * Λ ^ 2 + 2)).map (root U Λ rs) = roots U rs := by
  dsimp only
  let Λ := Cslib.Algorithms.ThreeSum.labelBits (2 * U)
  change (List.range (2 * Λ ^ 2 + 2)).map (root U Λ rs) = _
  rw [List.range_add, List.map_append]
  have hprefix : (List.range (2 * Λ ^ 2)).map (root U Λ rs) =
      (List.range Λ).flatMap (fun β => (List.range Λ).flatMap fun β' =>
        [false, true].map fun v =>
          ⟨select U β β' v.toNat 0 rs, select U β β' v.toNat 1 rs,
            select U β β' v.toNat 2 rs⟩) := by
    rw [show 2 * Λ ^ 2 = Λ * (Λ * 2) by ring, map_range_mul]
    refine List.flatMap_congr fun β hβ => ?_
    rw [map_range_mul]
    refine List.flatMap_congr fun β' hβ' => ?_
    have hb : β < Λ := List.mem_range.mp hβ
    have hb' : β' < Λ := List.mem_range.mp hβ'
    have hmul : β * (Λ * 2) = 2 * (β * Λ) := by ring
    simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil,
      root_split _ _ _ _ (by nlinarith : β * (Λ * 2) + (β' * 2 + 0) < 2 * Λ ^ 2),
      root_split _ _ _ _ (by nlinarith : β * (Λ * 2) + (β' * 2 + 1) < 2 * Λ ^ 2),
      show (β * (Λ * 2) + (β' * 2 + 0)) / 2 = β * Λ + β' by rw [hmul]; omega,
      show (β * (Λ * 2) + (β' * 2 + 1)) / 2 = β * Λ + β' by rw [hmul]; omega,
      show (β * (Λ * 2) + (β' * 2 + 0)) % 2 = 0 by rw [hmul]; omega,
      show (β * (Λ * 2) + (β' * 2 + 1)) % 2 = 1 by rw [hmul]; omega,
      Nat.mul_add_div_of_lt β hb', Nat.mul_add_mod_of_lt hb', Bool.toNat_false, Bool.toNat_true]
  rw [hprefix]
  simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil,
    Nat.add_zero, (root_extras U Λ rs).1,
    (root_extras U Λ rs).2]
  rfl

end Math

/-- Exact descriptor and compact payload readback. Unused capacity is unrestricted. -/
def Output (l : Layout) (U : ℕ) (rs : List (ℕ × ℕ)) (mem : ℕ → ℕ) : Prop :=
  ∀ j < l.arrays,
    mem (l.descriptors + 2 * j) = (Math.array U l.digits rs j).length ∧
    mem (l.descriptors + 2 * j + 1) = l.pointer j ∧
    Block.HoldsList (l.pointer j) (Math.array U l.digits rs j) mem

/-- Follow one `(length,pointer)` pair in native memory. This is output interpretation,
not an instruction or an assumed computation by the frontend. -/
def readArray (mem : ℕ → ℕ) (a : ℕ) : List ℕ :=
  readMemSlice mem (mem (a + 1)) (mem a)

/-- Follow all six-word descriptors in order and decode their represented sets. -/
def readRoots (l : Layout) (mem : ℕ → ℕ) : List (Cslib.Algorithms.ThreeSum.ThreeSets (Finset ℤ)) :=
  (List.range l.count).map fun t =>
    let a := l.descriptors + 6 * t
    Math.decodeRoot ⟨readArray mem a, readArray mem (a + 2), readArray mem (a + 4)⟩

/-- Exact slot readback includes zero-length arrays and ignores unused capacity. -/
theorem Output.read_array {l : Layout} {U : ℕ} {rs : List (ℕ × ℕ)} {mem : ℕ → ℕ}
    (h : Output l U rs mem) {j : ℕ} (hj : j < l.arrays) :
    readArray mem (l.descriptors + 2 * j) = Math.array U l.digits rs j := by
  obtain ⟨hl, hp, hm⟩ := h j hj
  refine List.ext_getElem (by simp [readArray, hl]) fun i _ hi' => ?_
  simpa only [readArray, hp, getElem_readMemSlice] using hm.get i hi'

/-- The descriptor table reads back as exactly the existing finite frontend list, in order. -/
theorem Output.readback {n U : ℕ} {input : List ℤ} {rs : List (ℕ × ℕ)} {mem : ℕ → ℕ}
    (h : Output ⟨n, Cslib.Algorithms.ThreeSum.labelBits (2 * U)⟩ U rs mem)
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (hcounts : ∀ p ∈ rs, (input.map Signed.encode).count p.1 = p.2)
    (hvalues : ∀ z ∈ input, |z| ≤ (U : ℤ)) :
    readRoots ⟨n, Cslib.Algorithms.ThreeSum.labelBits (2 * U)⟩ mem =
      Cslib.Algorithms.ThreeSum.inputs U (fun i : Fin input.length => input[i]) := by
  let l : Layout := ⟨n, Cslib.Algorithms.ThreeSum.labelBits (2 * U)⟩
  have he : readRoots l mem =
      ((List.range l.count).map (Math.root U l.digits rs)).map Math.decodeRoot := by
    simp only [readRoots, List.map_map, Function.comp_def]
    refine List.map_congr_left fun t ht => ?_
    have hti : t < l.count := List.mem_range.mp ht
    have hs (s : ℕ) (hs : s < 3) :
        readArray mem (l.descriptors + 6 * t + 2 * s) = Math.array U l.digits rs (3 * t + s) :=
      (show l.descriptors + 6 * t + 2 * s = l.descriptors + 2 * (3 * t + s) by omega) ▸
        h.read_array (by dsimp only [l, Layout.arrays] at hti ⊢; omega)
    have h0 : readArray mem (l.descriptors + 6 * t) = Math.array U l.digits rs (3 * t) :=
      hs 0 (by decide)
    have h1 : readArray mem (l.descriptors + 6 * t + 2) = Math.array U l.digits rs (3 * t + 1) :=
      hs 1 (by decide)
    have h2 : readArray mem (l.descriptors + 6 * t + 4) = Math.array U l.digits rs (3 * t + 2) :=
      hs 2 (by decide)
    rw [Math.root, h0, h1, h2]
  have hi : (List.range l.count).map (Math.root U l.digits rs) = Math.roots U rs :=
    Math.roots_indexed U rs
  rw [he, hi]
  exact Math.roots_decoded hkeys hcounts hvalues

end Cslib.Algorithms.WordRAM.ThreeSum.Frontend

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Frontend

open Cslib.WordRAM

/-- A frame on the frontend allocation preserves every descriptor and actual payload word. -/
theorem Output.frame {l : Layout} {U : ℕ} {rs : List (ℕ × ℕ)} {before after : ℕ → ℕ}
    (h : Output l U rs before) (hcard : rs.length ≤ l.n)
    (hp : ∀ p < l.endpoint, after p = before p) : Output l U rs after := by
  intro j hj
  have hlen : (Math.array U l.digits rs j).length ≤ l.capacity :=
    (Math.length_array_le U l.digits rs j).trans (by dsimp only [Layout.capacity]; omega)
  have hend : l.pointer j + (Math.array U l.digits rs j).length ≤ l.endpoint := by
    calc l.pointer j + (Math.array U l.digits rs j).length
        ≤ l.pointer j + l.capacity := Nat.add_le_add_left hlen _
      _ = l.pointer (j + 1) := (l.pointer_succ j).symm
      _ ≤ l.pointer l.arrays := l.pointer_mono (by omega)
  have hdesc := l.descriptor_before hj j
  refine ⟨?_, ?_, ?_⟩
  · exact (hp _ (by omega)).trans (h j hj).1
  · exact (hp _ (by omega)).trans (h j hj).2.1
  · ram_keep (h j hj).2.2 using hp

end Cslib.Algorithms.WordRAM.ThreeSum.Frontend

end
