/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Coding.PrefixFree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kraft's converse for infinite codes with nondecreasing word lengths

Kraft's inequality (Mathlib's `InformationTheory.IsPrefixFree.tsum_one_div_card_pow_length_le_one`)
says that the word lengths of a prefix code over an alphabet with `r` letters satisfy
`∑ r^(-ℓ) ≤ 1`. This module proves the converse for an infinite sequence of nondecreasing
lengths `ℓ 0 ≤ ℓ 1 ≤ ⋯`: if every partial sum of `r^(-ℓ m)` is at most `1`, then there is an
injective sequence `κ` of words with `|κ n| = ℓ n` whose image is a prefix code
(`Cslib.ForMathlib.InformationTheory.exists_injective_isPrefixFree_length_eq`).

The construction is the canonical one: `κ n` is the base-`r` representation, with `ℓ n` digits,
of `a n = ∑_{m < n} r^(ℓ n - ℓ m)`. The bound `a n < r^(ℓ n)` is the Kraft condition, and for
`m < n` the first `ℓ m` digits of `κ n` represent a number of at least `a m + 1`.

## Main results

* `Cslib.ForMathlib.InformationTheory.exists_injective_isPrefixFree_length_eq`: Kraft's converse
  for nondecreasing lengths.

## References

* [L. G. Kraft, *A device for quantizing, grouping, and coding amplitude-modulated
  pulses*][Kraft1949]
-/

public section

namespace Cslib.ForMathlib.InformationTheory

open _root_.InformationTheory

variable {α : Type*}

/-- The value of a word read as a base-`r` numeral, most significant digit first, with digit
values given by `e`. -/
private def numeral (r : ℕ) (e : α → ℕ) (w : List α) : ℕ :=
  w.foldl (fun c x => c * r + e x) 0

private theorem foldl_numeral (r : ℕ) (e : α → ℕ) (c : ℕ) (t : List α) :
    t.foldl (fun c x => c * r + e x) c = c * r ^ t.length + numeral r e t := by
  induction t generalizing c with
  | nil => simp [numeral]
  | cons x t ih =>
    simp only [List.foldl_cons, numeral, List.length_cons] at ih ⊢
    rw [ih, ih (0 * r + e x)]
    ring

private theorem numeral_append (r : ℕ) (e : α → ℕ) (u t : List α) :
    numeral r e (u ++ t) = numeral r e u * r ^ t.length + numeral r e t := by
  rw [numeral, List.foldl_append, foldl_numeral]
  rfl

private theorem numeral_lt (r : ℕ) (e : α → ℕ) (he : ∀ x, e x < r) (t : List α) :
    numeral r e t < r ^ t.length := by
  induction t using List.reverseRecOn with
  | nil => simp [numeral]
  | append_singleton t x ih =>
    have hx : numeral r e [x] = e x := by simp [numeral]
    rw [numeral_append, hx, List.length_append, List.length_singleton, pow_one, pow_succ]
    have := he x
    nlinarith

/-- Every number below `r ^ L` is the numeral of a word of length `L`. -/
private theorem exists_numeral_eq [Fintype α] (e : α ≃ Fin (Fintype.card α)) :
    ∀ L a, a < Fintype.card α ^ L →
      ∃ w : List α, w.length = L ∧ numeral (Fintype.card α) (fun x => e x) w = a
  | 0, a, ha => ⟨[], rfl, by simp_all [numeral]⟩
  | L + 1, a, ha => by
    have hr : 0 < Fintype.card α := by
      rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
      · simp [h] at ha
      · exact h
    obtain ⟨w, hw, hwa⟩ := exists_numeral_eq e L (a / Fintype.card α)
      (Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at ha))
    refine ⟨w ++ [e.symm ⟨a % Fintype.card α, Nat.mod_lt _ hr⟩], by simp [hw], ?_⟩
    rw [numeral_append, hwa]
    simp [numeral, Nat.div_add_mod']

/-- **Kraft's converse for nondecreasing lengths.** If `ℓ` is monotone and every partial sum of
`r^(-ℓ m)` is at most `1`, where `r = |α|`, then there is an injective sequence `κ` of words over
`α` with `|κ n| = ℓ n` whose image is a prefix code. -/
theorem exists_injective_isPrefixFree_length_eq [Fintype α] [Nonempty α] {ℓ : ℕ → ℕ}
    (hℓ : Monotone ℓ)
    (hK : ∀ n, ∑ m ∈ Finset.range n, (1 / (Fintype.card α : ℝ)) ^ ℓ m ≤ 1) :
    ∃ κ : ℕ → List α, Function.Injective κ ∧ IsPrefixFree (Set.range κ) ∧
      ∀ n, (κ n).length = ℓ n := by
  set r := Fintype.card α with hr_def
  have hr : 0 < r := Fintype.card_pos
  let a : ℕ → ℕ := fun n => ∑ m ∈ Finset.range n, r ^ (ℓ n - ℓ m)
  -- the Kraft condition, scaled by `r ^ ℓ n`
  have ha : ∀ n, a n < r ^ ℓ n := by
    intro n
    have h := hK (n + 1)
    have hsc : ((a n + 1 : ℕ) : ℝ) = (r : ℝ) ^ ℓ n *
        ∑ m ∈ Finset.range (n + 1), (1 / (r : ℝ)) ^ ℓ m := by
      simp only [a]
      push_cast
      rw [Finset.mul_sum, Finset.sum_range_succ]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m hm => ?_) ?_
      · rw [pow_sub₀ _ (by positivity) (hℓ (Finset.mem_range.1 hm).le), one_div, inv_pow]
      · rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
    have : ((a n + 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ ℓ n := by
      rw [hsc]
      exact mul_le_of_le_one_right (by positivity) h
    exact_mod_cast Nat.lt_of_succ_le (by exact_mod_cast this)
  -- the numbers `a n` leave room for all words of the earlier indices
  have hgap : ∀ m n, m < n → r ^ (ℓ n - ℓ m) * (a m + 1) ≤ a n := by
    intro m n hmn
    calc r ^ (ℓ n - ℓ m) * (a m + 1)
        = ∑ k ∈ Finset.range (m + 1), r ^ (ℓ n - ℓ k) := by
          rw [Finset.sum_range_succ, mul_add, Finset.mul_sum, mul_one]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => ?_) rfl
          rw [← pow_add]
          have := hℓ (Finset.mem_range.1 hk).le
          have := hℓ hmn.le
          congr 1
          omega
      _ ≤ a n := Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hmn)
  let e := Fintype.equivFin α
  choose κ hκl hκa using fun n => exists_numeral_eq e (ℓ n) (a n) (ha n)
  have he : ∀ x, ((e x : ℕ)) < r := fun x => (e x).isLt
  have key : ∀ m n, m < n → ¬ κ m <+: κ n := by
    rintro m n hmn ⟨t, ht⟩
    have hlen : t.length = ℓ n - ℓ m := by
      have := congrArg List.length ht
      rw [List.length_append, hκl, hκl] at this
      omega
    have hval := congrArg (numeral r fun x => (e x : ℕ)) ht
    rw [numeral_append, hκa, hκa, hlen] at hval
    have hlt := numeral_lt r (fun x => (e x : ℕ)) he t
    rw [hlen] at hlt
    have := hgap m n hmn
    nlinarith
  refine ⟨κ, fun m n h => ?_, ?_, hκl⟩
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hmn | hnm
    · exact key m n hmn (h ▸ List.prefix_refl _)
    · exact key n m hnm (h ▸ List.prefix_refl _)
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hp
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · exact absurd hp (key m n hmn)
    · rfl
    · refine hp.eq_of_length (le_antisymm hp.length_le ?_)
      rw [hκl, hκl]
      exact hℓ hnm.le

end Cslib.ForMathlib.InformationTheory
