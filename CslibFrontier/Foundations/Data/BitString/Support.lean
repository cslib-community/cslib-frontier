/-
Copyright (c) 2026 Anton Kovsharov, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.Finset.Fin

/-!
# Support subsets of list-represented bit strings

Views `word : List Bool` as its support subset `{i : Fin n | ofList n word i = true}` via
`Cslib.BitString.ofList`, padding short lists with `false` and ignoring indices `≥ n`.

Conversely, `Cslib.BitString.indicatorList` is the word of `n` bits that sets bit `i` exactly
when `i ∈ S`; on words of length `n` the two conversions are inverse.

A subset of `range n` is represented as its Boolean indicator on `Fin n`. This identifies the
`w`-element subsets of `range n` with the bit strings of length `n` and weight `w`.

## Main definitions

* `Cslib.BitString.supportOfList`: support subset `{i : Fin n | ofList n word i = true}`.
* `Cslib.BitString.indicatorList`: the indicator word of a subset of `Fin n`.
* `Cslib.BitString.indicatorVector`: the indicator of a finite set of natural-number positions.
* `Cslib.BitString.natSupport`: the natural-number positions set in a bit string.
* `Cslib.BitString.fixedSupportEquiv`: the equivalence between fixed-cardinality supports and
  fixed-weight bit strings.

## Main results

* `Cslib.BitString.mem_supportOfList`, `Cslib.BitString.supportOfList_ofFn_decide`,
  `Cslib.BitString.ofFn_decide_mem_supportOfList`,
  `Cslib.BitString.supportOfList_injective_of_length`,
  `Cslib.BitString.card_supportOfList_of_length`,
  `Cslib.BitString.count_true_take_of_iff`: membership, round-trips, injectivity, card, and prefix
  counts.
* `Cslib.BitString.supportOfList_indicatorList`, `Cslib.BitString.indicatorList_supportOfList`,
  `Cslib.BitString.indicatorList_injective`, `Cslib.BitString.count_true_indicatorList`: the same
  facts for the indicator word.
* `Cslib.BitString.indicatorList_insert`, `Cslib.BitString.indicatorList_erase`: adding or
  removing an element sets or clears its bit.
* `Cslib.BitString.weight_indicatorVector`: the indicator has the cardinality of an in-range set.
* `Cslib.BitString.natSupport_indicatorVector`,
  `Cslib.BitString.indicatorVector_natSupport`: the conversions are inverse on in-range sets.
-/

@[expose] public section

namespace Cslib.BitString

/-- Convert a Boolean indicator list to its support subset in `Fin n` via `BitString.ofList`. -/
def supportOfList (n : ℕ) (word : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => ofList n word i = true

/-- Coordinate `i : Fin n` lies in `supportOfList n word` iff `word.getD i.val false = true`. -/
@[simp] theorem mem_supportOfList {n : ℕ} {word : List Bool} {i : Fin n} :
    i ∈ supportOfList n word ↔ word.getD i.val false = true := by simp [supportOfList, ofList]

/-- Round-trip from `S : Finset (Fin n)` through `List.ofFn (fun i => decide (i ∈ S))`. -/
@[simp] theorem supportOfList_ofFn_decide {n : ℕ} (S : Finset (Fin n)) :
    supportOfList n (List.ofFn fun i => decide (i ∈ S)) = S := by ext i; simp [supportOfList]

/-- On words of length `n`, `List.ofFn (fun i => decide (i ∈ supportOfList n word))` is `word`. -/
theorem ofFn_decide_mem_supportOfList {n : ℕ} {word : List Bool} (hw : word.length = n) :
    (List.ofFn fun i : Fin n => decide (i ∈ supportOfList n word)) = word := by
  have hfun : (fun i : Fin n => decide (i ∈ supportOfList n word)) = ofList n word := by
    funext i; simp only [mem_supportOfList, ofList, Bool.decide_coe]
  rw [hfun, ofFn_ofList hw]

/-- On words of exact length `n`, `supportOfList n` is injective. -/
theorem supportOfList_injective_of_length {n : ℕ} {w₁ w₂ : List Bool}
    (hw₁ : w₁.length = n) (hw₂ : w₂.length = n)
    (heq : supportOfList n w₁ = supportOfList n w₂) : w₁ = w₂ := by
  rw [← ofFn_decide_mem_supportOfList hw₁, ← ofFn_decide_mem_supportOfList hw₂, heq]

/-- On words of exact length `n`, `#(supportOfList n word) = word.count true`. -/
theorem card_supportOfList_of_length {n : ℕ} {word : List Bool} (hw : word.length = n) :
    (supportOfList n word).card = word.count true := by
  change weight (ofList n word) = word.count true
  simpa only [ofFn_ofList hw] using (count_true_ofFn (ofList n word)).symm

/-- The indicator list of a `k`-element subset of `Fin m` has `k` entries `true`. -/
theorem count_true_ofFn_decide_mem {m k : ℕ} {S : Finset (Fin m)} (hS : S.card = k) :
    (List.ofFn fun u : Fin m => decide (u ∈ S)).count true = k := by
  rw [← card_supportOfList_of_length List.length_ofFn, supportOfList_ofFn_decide, hS]

/-- Number of `true` entries in the `u`-prefix of a length-`m` Boolean indicator list matching
`S : Finset (Fin m)`. -/
theorem count_true_take_of_iff {m u : ℕ} (S : Finset (Fin m)) (bs : List Bool)
    (hlen : bs.length = m) (hmem : ∀ i : Fin m, bs.getD i.val false = true ↔ i ∈ S)
    (hu : u ≤ m) :
    (bs.take u).count true = (S.filter fun x : Fin m => x.val < u).card := by
  have htake_len : (bs.take u).length = u := List.length_take_of_le (hlen ▸ hu)
  rw [← card_supportOfList_of_length htake_len,
    ← Finset.card_map ⟨Fin.castLE hu, Fin.castLE_injective hu⟩]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk,
    mem_supportOfList, ← hmem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨?_, i.isLt⟩
    simpa only [Fin.val_castLE, List.getD_eq_getElem?_getD, List.getElem?_take,
      ite_eq_left i.isLt] using hi
  · rintro ⟨hxS, hxu⟩
    exact ⟨⟨x.val, hxu⟩,
      by simpa only [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hxu] using hxS,
      Fin.ext rfl⟩

/-! ### Indicator words -/

/-- The indicator word of `S : Finset (Fin n)`: bit `i` records whether `i ∈ S`. -/
def indicatorList {n : ℕ} (S : Finset (Fin n)) : List Bool :=
  List.ofFn fun i => decide (i ∈ S)

variable {n : ℕ}

@[simp] theorem length_indicatorList (S : Finset (Fin n)) : (indicatorList S).length = n := by
  rw [indicatorList, List.length_ofFn]

@[simp] theorem supportOfList_indicatorList (S : Finset (Fin n)) :
    supportOfList n (indicatorList S) = S :=
  supportOfList_ofFn_decide S

/-- Every word of length `n` is the indicator word of its support. -/
theorem indicatorList_supportOfList {word : List Bool} (hw : word.length = n) :
    indicatorList (supportOfList n word) = word :=
  ofFn_decide_mem_supportOfList hw

theorem indicatorList_injective : Function.Injective (indicatorList (n := n)) := fun S T h => by
  rw [← supportOfList_indicatorList S, h, supportOfList_indicatorList]

@[simp] theorem indicatorList_inj {S T : Finset (Fin n)} :
    indicatorList S = indicatorList T ↔ S = T :=
  indicatorList_injective.eq_iff

theorem count_true_indicatorList (S : Finset (Fin n)) : (indicatorList S).count true = S.card :=
  count_true_ofFn_decide_mem rfl

theorem getD_indicatorList (S : Finset (Fin n)) (i : Fin n) :
    (indicatorList S).getD i false = decide (i ∈ S) := by
  simp [indicatorList]

/-- Adding an element sets its bit. -/
theorem indicatorList_insert (S : Finset (Fin n)) (i : Fin n) :
    indicatorList (insert i S) = (indicatorList S).set i true := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp only [indicatorList, List.getElem_ofFn, List.getElem_set, Finset.mem_insert]
  by_cases h : (i : ℕ) = j
  · simp [h, Fin.ext_iff]
  · simp [h, Fin.ext_iff, Ne.symm h]

/-- Removing an element clears its bit. -/
theorem indicatorList_erase (S : Finset (Fin n)) (i : Fin n) :
    indicatorList (S.erase i) = (indicatorList S).set i false := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp only [indicatorList, List.getElem_ofFn, List.getElem_set, Finset.mem_erase]
  by_cases h : (i : ℕ) = j
  · simp [h, Fin.ext_iff]
  · simp [h, Fin.ext_iff, Ne.symm h]

@[simp] theorem indicatorList_empty :
    indicatorList (∅ : Finset (Fin n)) = List.replicate n false := by
  simp [indicatorList, List.ofFn_const]

/-- The indicator word of `{i}` is the zero word with bit `i` set. -/
theorem indicatorList_singleton (i : Fin n) :
    indicatorList {i} = (List.replicate n false).set i true := by
  rw [← indicatorList_empty, ← indicatorList_insert, insert_empty_eq]

end Cslib.BitString

end

public section

namespace Cslib.BitString

open Finset

/-- The `n`-bit indicator of a finite set of natural-number positions. Positions outside
`range n` are ignored. -/
@[expose] def indicatorVector (n : ℕ) (S : Finset ℕ) : BitString n :=
  fun i => decide (i.val ∈ S)

@[simp] theorem indicatorVector_apply (n : ℕ) (S : Finset ℕ) (i : Fin n) :
    indicatorVector n S i = decide (i.val ∈ S) :=
  rfl

/-- The natural-number positions set in an `n`-bit string. -/
@[expose] def natSupport {n : ℕ} (x : BitString n) : Finset ℕ :=
  (supportOfList n (List.ofFn x)).map Fin.valEmbedding

/-- A coordinate belongs to the natural support exactly when its bit is set. -/
@[simp] theorem mem_natSupport {n : ℕ} (x : BitString n) (i : Fin n) :
    i.val ∈ natSupport x ↔ x i = true := by
  simp [natSupport, ← Fin.ext_iff]

/-- The natural support of an `n`-bit string lies in `range n`. -/
theorem natSupport_subset_range {n : ℕ} (x : BitString n) : natSupport x ⊆ range n := by
  intro j hj
  rw [natSupport, mem_map] at hj
  obtain ⟨i, _, rfl⟩ := hj
  exact mem_range.mpr i.isLt

/-- The natural support has cardinality equal to the Hamming weight. -/
@[simp] theorem card_natSupport {n : ℕ} (x : BitString n) : (natSupport x).card = weight x := by
  rw [natSupport, card_map, card_supportOfList_of_length List.length_ofFn, count_true_ofFn]

/-- The indicator of an in-range set has weight equal to the set's cardinality. -/
theorem weight_indicatorVector {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n) :
    weight (indicatorVector n S) = S.card := by
  have hrange : ∀ j ∈ S, j < n := fun j hj => mem_range.mp (hS hj)
  rw [weight]
  change (univ.filter fun i : Fin n => indicatorVector n S i = true).card = S.card
  rw [show univ.filter (fun i : Fin n => indicatorVector n S i = true) =
      S.attachFin hrange by ext i; simp [indicatorVector], card_attachFin]

/-- Taking the natural support of an in-range indicator returns the original set. -/
@[simp] theorem natSupport_indicatorVector {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n) :
    natSupport (indicatorVector n S) = S := by
  ext j
  by_cases hj : j < n
  · simpa [indicatorVector] using mem_natSupport (indicatorVector n S) ⟨j, hj⟩
  · exact iff_of_false (fun h => hj (mem_range.mp (natSupport_subset_range _ h)))
      (fun h => hj (mem_range.mp (hS h)))

/-- The indicator of the natural support is the original bit string. -/
@[simp] theorem indicatorVector_natSupport {n : ℕ} (x : BitString n) :
    indicatorVector n (natSupport x) = x := by
  funext i
  simp only [indicatorVector, mem_natSupport]
  cases x i <;> rfl

/-- Fixed-cardinality subsets of `range n` are exactly fixed-weight `n`-bit strings. Its body is
exposed so downstream proofs can reduce the forward map to `indicatorVector`. -/
@[expose] def fixedSupportEquiv (n w : ℕ) :
    ↥((range n).powersetCard w) ≃ ↥(weightLayer n w) where
  toFun S := by
    refine ⟨indicatorVector n S.val, mem_weightLayer.mpr ?_⟩
    exact (weight_indicatorVector (mem_powersetCard.mp S.property).1).trans
      (mem_powersetCard.mp S.property).2
  invFun x := by
    refine ⟨natSupport x.val, mem_powersetCard.mpr ⟨natSupport_subset_range x.val, ?_⟩⟩
    exact (card_natSupport x.val).trans (mem_weightLayer.mp x.property)
  left_inv S := by
    apply Subtype.ext
    exact natSupport_indicatorVector (mem_powersetCard.mp S.property).1
  right_inv x := by
    apply Subtype.ext
    exact indicatorVector_natSupport x.val

@[simp] theorem fixedSupportEquiv_apply (n w : ℕ) (S : ↥((range n).powersetCard w)) :
    (fixedSupportEquiv n w S).val = indicatorVector n S.val :=
  rfl

end Cslib.BitString
