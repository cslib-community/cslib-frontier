/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Monotone.Defs

/-!
# Adjacency lemmas for monotone `Fin`-indexed sequences

In a monotone sequence indexed by `Fin n` into a partially ordered type, equal values form
contiguous runs. Consequently, an entry repeats elsewhere in the sequence if and only if it
matches an immediate neighbor, and any two distinct records sharing a key under a monotone key
projection yield an adjacent pair of distinct records with that same key.

## Main results

* `Fin.exists_ne_eq_iff_adjacent`: an entry in a monotone `Fin`-indexed sequence repeats at
  another index iff it equals an adjacent entry.
* `Fin.exists_adjacent_ne_of_monotone_key`: two distinct entries with equal keys in a
  monotone-key `Fin`-indexed array yield an adjacent pair of distinct entries with that key.
-/

public section

/-- In a monotone `Fin`-indexed sequence over a partial order, `f i` equals `f j` for some
`j ≠ i` iff `f i` equals an immediate neighbor `f (i - 1)` or `f (i + 1)`. -/
theorem Fin.exists_ne_eq_iff_adjacent {α : Type*} [PartialOrder α] {count : ℕ}
    (f : Fin count → α) (ordered : Monotone f) (i : Fin count) :
    (∃ j, j ≠ i ∧ f j = f i) ↔
      ((∃ _ : 0 < i.val,
          f ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ = f i) ∨
        (∃ fits : i.val + 1 < count, f ⟨i.val + 1, fits⟩ = f i)) := by
  constructor
  · rintro ⟨j, hji, hfj⟩
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · refine Or.inl ⟨Nat.zero_lt_of_lt hlt, ?_⟩
      exact le_antisymm
        (ordered (show (⟨i.val - 1, _⟩ : Fin count) ≤ i from Nat.sub_le i.val 1))
        (hfj ▸ ordered (show j ≤ ⟨i.val - 1, _⟩ from Nat.le_sub_one_of_lt hlt))
    · refine Or.inr ⟨Nat.lt_of_le_of_lt hgt j.isLt, ?_⟩
      exact le_antisymm
        (hfj ▸ ordered (show ⟨i.val + 1, _⟩ ≤ j from hgt))
        (ordered (show i ≤ ⟨i.val + 1, _⟩ from Nat.le_succ i.val))
  · rintro (⟨hpos, heq⟩ | ⟨hfits, heq⟩)
    · exact ⟨⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩,
        Fin.ne_of_lt (Nat.sub_lt hpos Nat.one_pos), heq⟩
    · exact ⟨⟨i.val + 1, hfits⟩, (Fin.ne_of_lt (Nat.lt_succ_self i.val)).symm, heq⟩

private theorem exists_adjacent_ne_of_monotone_key_lt {α β : Type*} [PartialOrder β] {R : ℕ}
    (records : Fin R → α) (key : α → β)
    (hs : Monotone (key ∘ records)) {i j : Fin R} (hij : i < j)
    (hne : records i ≠ records j) (heq : key (records i) = key (records j)) :
    ∃ (p : ℕ) (hp : p + 1 < R),
      records ⟨p, Nat.lt_of_succ_lt hp⟩ ≠ records ⟨p + 1, hp⟩ ∧
      key (records ⟨p, Nat.lt_of_succ_lt hp⟩) = key (records ⟨p + 1, hp⟩) ∧
      key (records ⟨p, Nat.lt_of_succ_lt hp⟩) = key (records i) := by
  have hconst : ∀ k : Fin R, i ≤ k → k ≤ j → key (records k) = key (records i) :=
    fun k hik hkj => le_antisymm ((hs hkj).trans_eq heq.symm) (hs hik)
  have hstep : ∀ d (hd : i.val + d ≤ j.val),
      (∀ (p : ℕ) (hp : p + 1 < R), i.val ≤ p → p + 1 ≤ j.val →
        records ⟨p, Nat.lt_of_succ_lt hp⟩ = records ⟨p + 1, hp⟩) →
      records ⟨i.val + d, Nat.lt_of_le_of_lt hd j.isLt⟩ = records i := by
    intro d hd hall
    induction d with
    | zero => exact congrArg records (Fin.ext (Nat.add_zero i.val))
    | succ d ih =>
      have hp : i.val + d + 1 < R := Nat.lt_of_le_of_lt hd j.isLt
      exact (hall (i.val + d) hp (Nat.le_add_right i.val d) hd).symm.trans
        (ih (Nat.le_of_succ_le hd))
  refine Classical.byContradiction fun hno => hne ?_
  have hall : ∀ (p : ℕ) (hp : p + 1 < R), i.val ≤ p → p + 1 ≤ j.val →
      records ⟨p, Nat.lt_of_succ_lt hp⟩ = records ⟨p + 1, hp⟩ := by
    intro p hp hip hpj
    refine Classical.byContradiction fun hne' => hno ⟨p, hp, hne', ?_, ?_⟩
    · exact (hconst _ hip (Nat.le_of_succ_le hpj)).trans
        (hconst _ (Nat.le_succ_of_le hip) hpj).symm
    · exact hconst _ hip (Nat.le_of_succ_le hpj)
  have hval : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le (Nat.le_of_lt hij)
  exact ((congrArg records (Fin.ext hval)).symm.trans (hstep (j.val - i.val) hval.le hall)).symm

/-- If `key ∘ records` is monotone into a partial order and `i, j` hold distinct records with the
same key, then some adjacent pair `(p, p + 1)` also holds distinct records with that key. -/
theorem Fin.exists_adjacent_ne_of_monotone_key {α β : Type*} [PartialOrder β] {R : ℕ}
    (records : Fin R → α) (key : α → β)
    (hs : Monotone (key ∘ records)) (i j : Fin R)
    (hne : records i ≠ records j) (heq : key (records i) = key (records j)) :
    ∃ (p : ℕ) (hp : p + 1 < R),
      records ⟨p, Nat.lt_of_succ_lt hp⟩ ≠ records ⟨p + 1, hp⟩ ∧
      key (records ⟨p, Nat.lt_of_succ_lt hp⟩) = key (records ⟨p + 1, hp⟩) ∧
      key (records ⟨p, Nat.lt_of_succ_lt hp⟩) = key (records i) := by
  rcases lt_or_gt_of_ne fun h : i = j => hne (congrArg records h) with hij | hji
  · exact exists_adjacent_ne_of_monotone_key_lt records key hs hij hne heq
  · obtain ⟨p, hp, hd, hk, hj⟩ :=
      exists_adjacent_ne_of_monotone_key_lt records key hs hji hne.symm heq.symm
    exact ⟨p, hp, hd, hk, hj.trans heq.symm⟩
