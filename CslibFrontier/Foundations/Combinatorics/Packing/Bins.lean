/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-!
# Filling bins with whole items

Two facts about placing finitely many items into bins.

* **Bins up to one item each.** Items `i` of sizes `size i ≤ B` can be placed whole into bins `d`
  of capacities `cap d`, some items left out, so that the placed size falls short of the smaller
  of the total size and the total capacity by at most `B` per bin of positive capacity
  (`Cslib.Packing.exists_assignment_to_bins`). An assignment of maximal placed size works: if
  some item of positive size is left out, it fits into no bin, so every bin is filled to within
  `B` of its capacity.
* **Disjoint stocks.** If elements `a` carry keys `k a`, the stocks `T c` of the keys are
  pairwise disjoint and each stock is at least as large as the elements with its key, then the
  elements can be sent injectively into the stocks of their keys
  (`Cslib.Packing.exists_embedding_mem_of_card_fiber_le`).

## Main results

* `Cslib.Packing.exists_assignment_to_bins`.
* `Cslib.Packing.exists_embedding_mem_of_card_fiber_le`.

## References

* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, module
  `OAI.LinearAlgebra.MatrixExponent.Packing.Suffix` (`into_bins` and `match_units`)
-/

public section

namespace Cslib.Packing

open Finset Function

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]

/-- Items of sizes at most `B` can be placed whole into bins of capacities `cap`, leaving some
out and placing no item of size `0`, so that the placed size is at least the smaller of the
total size and the total capacity, less `B` for each bin of positive capacity. -/
theorem exists_assignment_to_bins (size : I → ℕ) (cap : D → ℕ) {B : ℕ} (hsize : ∀ i, size i ≤ B) :
    ∃ p : I → Option D, (∀ i, (p i).isSome → 0 < size i) ∧
      (∀ d, ∑ i with p i = some d, size i ≤ cap d) ∧
      min (∑ i, size i) (∑ d, cap d) ≤
        ∑ i with (p i).isSome, size i + B * #{d | 0 < cap d} := by
  classical
  let used (p : I → Option D) d := ∑ i with p i = some d, size i
  let total (p : I → Option D) := ∑ i with (p i).isSome, size i
  let valid : Finset (I → Option D) :=
    {p | (∀ i, (p i).isSome → 0 < size i) ∧ ∀ d, used p d ≤ cap d}
  obtain ⟨p, hp, hm⟩ := valid.exists_max_image total ⟨fun _ => none, by simp [valid, used]⟩
  obtain ⟨hpos, hcap⟩ := (mem_filter.mp hp).2
  refine ⟨p, hpos, hcap, ?_⟩
  by_cases hall : ∀ i, p i = none → size i = 0
  · refine (min_le_left _ _).trans (le_add_right ?_)
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    cases he : p i with
    | none => simp [hall i he]
    | some d => simp
  push Not at hall
  obtain ⟨i, hi, hs⟩ := hall
  -- The item `i` of positive size is left out, so by maximality it fits into no bin.
  have small (d : D) : cap d ≤ used p d + B := by
    by_contra! big
    let q := Function.update p i (some d)
    have add (r : Option D → Prop) [DecidablePred r] (hr : ¬r none) :
        ∑ j with r (q j), size j = ∑ j with r (p j), size j + if r (some d) then size i else 0 := by
      simp only [sum_filter]
      rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => if r (p j) then _ else _)
        (mem_univ i)]
      simp only [q, Function.update_self, hi, hr, ↓reduceIte, add_zero]
      congr 1
      exact sum_congr rfl fun j hj => by simp only [Function.update_of_ne (ne_of_mem_erase hj)]
    have hq : q ∈ valid := by
      refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_, fun b => ?_⟩
      · by_cases he : j = i
        · simpa [he] using Nat.pos_of_ne_zero hs
        · exact hpos j (by simpa [q, he] using hj)
      · have he : used q b = used p b + if d = b then size i else 0 := by
          simpa only [Option.some.injEq] using add (· = some b) (by simp)
        rw [he]
        split_ifs with eq
        · subst b
          exact (Nat.add_le_add_left (hsize i) _).trans big.le
        · simpa using hcap b
    have ht : total q = total p + size i := by
      simpa using add (fun r => r.isSome = true) (by simp)
    have := hm q hq
    omega
  have he : ∑ d, used p d = total p := by
    simp only [used, total, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    cases p j <;> simp [sum_ite_eq]
  calc
    _ ≤ ∑ d, cap d := min_le_right _ _
    _ ≤ ∑ d, (used p d + if 0 < cap d then B else 0) :=
      sum_le_sum fun d _ => by split_ifs <;> first | exact small d | omega
    _ = _ := by rw [sum_add_distrib, he, ← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_comm]

/-- Elements with keys can be sent injectively into pairwise disjoint stocks of their keys when
each stock has at least as many elements as there are elements with its key. -/
theorem exists_embedding_mem_of_card_fiber_le {A E κ : Type*} [Fintype A] [DecidableEq κ]
    (k : A → κ) (T : κ → Finset E) (hT : Pairwise (Disjoint on T))
    (hcard : ∀ c, #{a | k a = c} ≤ #(T c)) : ∃ f : A ↪ E, ∀ a, f a ∈ T (k a) := by
  have g (c : κ) : {a // k a = c} ↪ T c := Classical.choice <|
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hcard c)
  have hg (a : A) (c : κ) (h : k a = c) : (g c ⟨a, h⟩ : E) = g (k a) ⟨a, rfl⟩ := by
    subst h
    rfl
  refine ⟨⟨fun a => g (k a) ⟨a, rfl⟩, fun a b hab => ?_⟩, fun a => (g (k a) ⟨a, rfl⟩).property⟩
  change (g (k a) ⟨a, rfl⟩ : E) = g (k b) ⟨b, rfl⟩ at hab
  have hk : k a = k b := by
    by_contra hne
    exact disjoint_left.mp (hT hne) (g (k a) ⟨a, rfl⟩).property (hab ▸ (g (k b) ⟨b, rfl⟩).property)
  rw [← hg a (k b) hk] at hab
  exact congrArg Subtype.val ((g (k b)).injective (Subtype.ext hab))

end Cslib.Packing
