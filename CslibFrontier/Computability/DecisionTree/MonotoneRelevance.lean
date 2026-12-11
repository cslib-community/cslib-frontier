/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Truncate
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Combinatorics.SetFamily.Bollobas
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Computability.DecisionTree.Sensitivity
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Rat.Cast.Order

/-!
# Relevant variables first queried late in a monotone decision tree

Suppose all relevant variables in a set are absent from the first `k` levels. Truncate the tree
after `k` steps on an input witnessing the relevance of one such variable. Fix the remaining
queries on the two paths witnessing relevance, except for the variable itself. On the resulting
face the function is a projection. With just one level left, the fixed coordinates are outside
the entire set. With `b + 1` levels left, at most `2 * b` other variables of the set are fixed.
A greedy selection restores the disjointness at a cost of a factor `4 * b + 1`.

For distinct projections in this selection, the ones fixed by one must meet the zeros fixed by
the other, by monotonicity. The Bollobás inequality [Bollobas1965] now gives a middle-layer
bound. These are original finite bounds. The one-level case is sharp by the construction in
`CslibFrontier.Computability.DecisionTree.MonotoneAddress`.

## Main results

* `Cslib.DecisionTree.card_le_choose_of_notMem_allQueries_truncate` bounds the late variables.
* `Cslib.DecisionTree.card_relevant_lt_of_monotone` includes the early variables as well.

## References

* [Bollobas1965], the two-families inequality.
-/

public section

namespace Cslib.DecisionTree

open Finset Function

variable {ι : Type*} [DecidableEq ι]

-- In a family with at most m forbidden neighbours per index, some index is
-- forbidden by at most m others. Keep it and discard both kinds of neighbours.
private theorem exists_free_subset (s : Finset ι) (P : ι → Finset ι) (m : ℕ)
    (h : ∀ i ∈ s, #(P i ∩ s) ≤ m) :
    ∃ u ⊆ s, #s ≤ (2 * m + 1) * #u ∧ ∀ i ∈ u, ∀ j ∈ u, i ≠ j → j ∉ P i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, Subset.rfl, by simp⟩
    have hm (i) (hi : i ∈ s) : #{j ∈ s | j ∈ P i} ≤ m := by
      simpa only [filter_mem_eq_inter, inter_comm] using h i hi
    obtain ⟨i, hi, hi'⟩ : ∃ i ∈ s, #{j ∈ s | i ∈ P j} ≤ m := by
      by_contra! hbad
      have hlt := card_nsmul_lt_card_nsmul_of_lt_of_le (R := ℕ)
        (fun a b => a ∈ P b) (t := s) hs hbad hm
      exact lt_irrefl _ hlt
    let N := insert i ((P i ∩ s) ∪ {j ∈ s | i ∈ P j})
    have hN : i ∈ N := mem_insert_self _ _
    have hNs : N ⊆ s :=
      insert_subset hi (union_subset inter_subset_right (filter_subset _ _))
    have hcard : #N ≤ 2 * m + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
        ((Nat.add_le_add (h i hi) hi').trans_eq (two_mul _).symm)) _)
    obtain ⟨u, hu, hsize, hfree⟩ := ih (s \ N) (sdiff_ssubset hNs ⟨i, hN⟩)
      (fun j hj => (card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)).trans
        (h j (mem_sdiff.mp hj).1))
    have hiu : i ∉ u := fun hiu => (mem_sdiff.mp (hu hiu)).2 hN
    refine ⟨insert i u, insert_subset hi (hu.trans sdiff_subset), ?_, ?_⟩
    · rw [card_insert_of_notMem hiu, Nat.mul_succ]
      exact card_le_card_sdiff_add_card.trans (Nat.add_le_add hsize hcard)
    · simp only [mem_insert, forall_eq_or_imp]
      have hx (j) (hj : j ∈ u) : j ∉ P i ∧ i ∉ P j := by
        have := mem_sdiff.mp (hu hj)
        simp only [N, mem_insert, mem_union, mem_inter, mem_filter] at this
        tauto
      exact ⟨⟨fun h => (h rfl).elim, fun j hj _ => (hx j hj).1⟩,
        fun j hj => ⟨fun _ => (hx j hj).2, hfree j hj⟩⟩

variable {f : (ι → Bool) → Bool}

omit [DecidableEq ι] in
/-- If fixing at most m bits outside a set of coordinates can isolate each of its projections,
there are at most as many coordinates in the set as elements in the middle layer of the
m-cube. The fixing may depend on the coordinate. -/
private theorem card_le_choose_of_monotone_projections (hf : Monotone f) {s : Finset ι} {m : ℕ}
    (h : ∀ i ∈ s, ∃ (P : Finset ι) (x : ι → Bool), Disjoint P s ∧ #P ≤ m ∧
      ∀ y : ι → Bool, (∀ j ∈ P, y j = x j) → f y = y i) :
    #s ≤ m.choose (m / 2) := by
  classical
  choose! P x hdis hcard heval using h
  let A (i : ι) := {j ∈ P i | x i j = true}
  let B (i : ι) := {j ∈ P i | ¬x i j = true}
  have hd (i) (_ : i ∈ s) : Disjoint (A i) (B i) :=
    disjoint_left.mpr fun _ hj hj' => (mem_filter.mp hj').2 (mem_filter.mp hj).2
  have hc (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hne : i ≠ j) :
      ¬ Disjoint (A i) (B j) := by
    intro hab
    -- Give i the value true, j the value false and extend the two fixings in order.
    let a := fun k => decide (k = i ∨ k ∈ A i)
    let b := fun k => decide (k ≠ j ∧ k ∉ B j)
    have ha : f a = true := by
      rw [heval i hi a]
      · simp [a]
      intro k hk
      have hki := ne_of_mem_of_not_mem hk (disjoint_left.mp (hdis i hi).symm hi)
      simp [a, A, hki, hk]
    have hb : f b = false := by
      rw [heval j hj b]
      · simp [b]
      intro k hk
      have hkj := ne_of_mem_of_not_mem hk (disjoint_left.mp (hdis j hj).symm hj)
      simp [b, B, hkj, hk]
    have hle : a ≤ b := by
      intro k
      simp only [a, b, Bool.le_iff_imp, decide_eq_true_eq]
      rintro (rfl | hk)
      · exact ⟨hne, fun hm => disjoint_left.mp (hdis j hj) (mem_filter.mp hm).1 hi⟩
      · exact ⟨fun e => disjoint_left.mp (hdis i hi) (mem_filter.mp hk).1 (e ▸ hj),
          disjoint_left.mp hab hk⟩
    exact Bool.false_ne_true (hb.symm.trans (Bool.le_iff_imp.mp (hf hle) ha))
  have hm : 0 < m.choose (m / 2) := Nat.choose_pos (Nat.div_le_self _ _)
  have hsum : (#s : ℚ) / m.choose (m / 2) ≤ 1 := by
    rw [div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun i hi => ?_).trans (sum_inv_choose_le_one_of_disjoint hd hc)
    refine inv_anti₀ (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))) ?_
    have hp : #(A i) + #(B i) ≤ m :=
      (card_filter_add_card_filter_not (s := P i) _).trans_le (hcard i hi)
    exact_mod_cast (Nat.choose_le_choose #(A i) hp).trans (Nat.choose_le_middle _ _)
  exact_mod_cast (div_le_one (Nat.cast_pos.mpr hm)).mp hsum

-- The first k steps are common. In the suffix, read at most b additional coordinates
-- on each of the two paths that witness relevance.
private theorem exists_projection (hf : Monotone f) {t : DecisionTree ι Bool} (ht : t.Computes f)
    {k b : ℕ} (hd : t.depth ≤ k + b + 1) {s : Finset ι}
    (hl : ∀ j ∈ s, j ∉ (t.truncate k).allQueries)
    {i : ι} (hi : i ∈ s) {x : ι → Bool} (hx : f (update x i (!x i)) ≠ f x) :
    ∃ P : Finset ι, i ∉ P ∧ #P ≤ k + 2 * b ∧ #(P ∩ s) ≤ 2 * b ∧
      ∀ y : ι → Bool, (∀ j ∈ P, y j = x j) → f y = y i := by
  obtain ⟨Q, hQ, hq, u, hu, he⟩ := exists_prefix_restriction t (k := k) (r := b + 1)
    (by omega) x
  have he' (v : Bool) : u.eval (update x i v) = f (update x i v) := by
    rw [← ht, he _ (fun j hj => update_of_ne (ne_of_mem_of_not_mem (hQ hj) (hl i hi)) _ _)]
  have hne := mt (BitString.apply_update_false_eq_apply_update_true_iff f i x).mp hx
  have hlt := Bool.lt_iff.mp (lt_of_le_of_ne (hf (update_le_update_iff'.mpr (by decide))) hne)
  let R (v : Bool) := (u.queries (update x i v)).erase i
  have hr (v : Bool) : #(R v) ≤ b := by
    have hm : i ∈ u.queries (update x i v) := by
      apply subset_queries_of_forall_update_ne (S := {i}) (t := u) (f := u.eval)
        (fun _ => rfl) _ (mem_singleton_self _)
      simp only [mem_singleton, forall_eq, update_self, update_idem, he']
      cases v <;> simp [hlt.1, hlt.2]
    unfold R
    rw [card_erase_of_mem hm]
    have := u.card_queries_le_depth (update x i v)
    omega
  have hR : #(R false ∪ R true) ≤ 2 * b :=
    (card_union_le _ _).trans ((Nat.add_le_add (hr false) (hr true)).trans_eq (two_mul _).symm)
  refine ⟨Q ∪ (R false ∪ R true), ?_, (card_union_le _ _).trans (Nat.add_le_add hq hR),
    (card_le_card ?_).trans hR, fun y hy => ?_⟩
  · simp [R, show i ∉ Q from fun h => hl i hi (hQ h)]
  · intro j hj
    obtain ⟨hj, hjs⟩ := mem_inter.mp hj
    exact (mem_union.mp hj).resolve_left fun h => hl j hjs (hQ h)
  · have heval : u.eval y = u.eval (update x i (y i)) := by
      apply u.eval_eq_of_forall_mem_queries
      intro j hj
      rcases eq_or_ne j i with rfl | hji
      · simp
      rw [update_of_ne hji]
      have hm : j ∈ R (y i) := mem_erase.mpr ⟨hji, hj⟩
      apply hy j ∘ mem_union_right Q
      cases h : y i <;> rw [h] at hm
      · exact mem_union_left _ hm
      · exact mem_union_right _ hm
    rw [← ht, he _ (fun j hj => hy j (mem_union_left _ hj)), heval, he']
    cases y i
    · exact hlt.1
    · exact hlt.2

/-- In a tree of depth at most k + b + 1 computing a monotone Boolean function,
the relevant variables absent from the first k levels satisfy a middle-layer bound.
For b = 0 this is exactly the middle binomial coefficient of order k. -/
theorem card_le_choose_of_notMem_allQueries_truncate (hf : Monotone f)
    {t : DecisionTree ι Bool} (ht : t.Computes f) {k b : ℕ} (hd : t.depth ≤ k + b + 1)
    {s : Finset ι} (hl : ∀ i ∈ s, i ∉ (t.truncate k).allQueries)
    (hr : ∀ i ∈ s, ∃ x, f (update x i (!x i)) ≠ f x) :
    #s ≤ (4 * b + 1) * (k + 2 * b).choose ((k + 2 * b) / 2) := by
  classical
  choose! x hx using hr
  choose! P hnot hsize hcard he using fun i hi => exists_projection hf ht hd hl hi (hx i hi)
  obtain ⟨u, hus, hu, hfree⟩ := exists_free_subset s P (2 * b) hcard
  rw [show 4 * b = 2 * (2 * b) by omega]
  refine hu.trans (Nat.mul_le_mul_left _ (card_le_choose_of_monotone_projections hf ?_))
  intro i hi
  refine ⟨P i, x i, disjoint_left.mpr ?_, hsize i (hus hi), he i (hus hi)⟩
  intro j hj hju
  exact hfree i hi j hju (ne_of_mem_of_not_mem hj (hnot i (hus hi))).symm hj

/-- A finite depth bound on the number of relevant coordinates, with a free choice of
cutoff between the first k levels and the remaining b + 1 levels. -/
theorem card_relevant_lt_of_monotone [Finite ι] (hf : Monotone f) {k b : ℕ}
    (hd : complexity f ≤ k + b + 1) {s : Finset ι}
    (hr : ∀ i ∈ s, ∃ x, f (update x i (!x i)) ≠ f x) :
    #s < 2 ^ k + (4 * b + 1) * (k + 2 * b).choose ((k + 2 * b) / 2) := by
  obtain ⟨t, ht, htd⟩ := complexity_le_iff.mp hd
  have hl := card_le_choose_of_notMem_allQueries_truncate hf ht htd
    (s := s \ (t.truncate k).allQueries)
    (fun _ hi => (mem_sdiff.mp hi).2) (fun i hi => hr i (mem_sdiff.mp hi).1)
  rw [add_comm]
  exact card_le_card_sdiff_add_card.trans_lt
    (Nat.add_lt_add_of_le_of_lt hl (card_allQueries_truncate_lt t k))

end Cslib.DecisionTree
