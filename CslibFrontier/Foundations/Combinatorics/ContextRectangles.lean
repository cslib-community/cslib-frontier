/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting with context-dependent rectangles

Each test reads its own view of the input as a context and two symbols. At fixed
context, a disjoint union of rectangles describes its accepting pairs. For example,
take tuples of letters and let each test distinguish any two coordinates, using the
other coordinates as context. The two sides of a rectangle then each omit one
coordinate, even though the test as a whole may read every coordinate. The decomposition
is consumed for three-block triangle tensor contractions in
`CslibFrontier.Computability.Complexity.FineGrained.ContextRectangleTriangles`.

## Main results

* `Cslib.exists_sum_eq_context_rectangles` is an original finite decomposition of
  weighted counts. A short list of labels suffices outside a bounded set of exceptional
  solutions. A label may denote unrelated rectangles in different contexts. The number
  of labels depends on the largest local ratio of left incidence to threshold, while the
  exceptional set is controlled by a weighted sum of right incidences.
-/

namespace Cslib

open Finset

/-- Pad a family of rectangles with empty rectangles, preserving all multiplicities and
recording that every slot comes from `H` or is empty. -/
private theorem pad_rectangles {A B : Type*} [DecidableEq A] [DecidableEq B]
    (H : Finset (Finset A × Finset B)) {k : ℕ} (hk : #H ≤ k) :
    ∃ T : Fin k → Finset A × Finset B,
      (∀ j, T j ∈ H ∨ T j = (∅, ∅)) ∧
      ∀ p : A × B, #{j | p ∈ (T j).1 ×ˢ (T j).2} = #{q ∈ H | p ∈ q.1 ×ˢ q.2} := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥H) (β := Fin k) (by simpa using hk)
  refine ⟨Function.extend e Subtype.val (fun _ => (∅, ∅)), fun j => ?_, fun p => ?_⟩
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨q, rfl⟩ := hj
      rw [e.injective.extend_apply]
      exact Or.inl q.property
    · exact Or.inr (Function.extend_apply' _ _ j hj)
  · symm
    rw [card_filter, card_filter, sum_subtype H (p := fun q => q ∈ H) fun _ => Iff.rfl]
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro j hj
      rw [Function.extend_apply' _ _ j hj]
      simp
    · intro q
      rw [e.injective.extend_apply]

/-- Bound the number of inputs in the thin rectangles of one test by summing
their areas over the context fibers. -/
private theorem card_thin_rectangles_le {X A B C : Type*} [Fintype C]
    [DecidableEq A] [DecidableEq B]
    (D : Finset X) (c : X → C) (p : X → A × B) (Q : C → Finset (Finset A × Finset B))
    (h : Set.InjOn (fun x => (c x, p x)) D) (w : C → ℕ) :
    #{x ∈ D | ∃ q ∈ Q (c x), #q.1 ≤ w (c x) ∧ p x ∈ q.1 ×ˢ q.2} ≤
      ∑ z, w z * ∑ q ∈ Q z, #q.2 := by
  classical
  rw [card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_le_sum fun z _ => ?_
  let U := (Q z).filter fun q => #q.1 ≤ w z
  refine le_trans (b := #(U.biUnion fun q => q.1 ×ˢ q.2)) ?_ ?_
  · apply card_le_card_of_injOn p
    · intro x hx
      obtain ⟨hx, hz⟩ := mem_filter.mp hx
      obtain ⟨_, q, hq, hw, hp⟩ := mem_filter.mp hx
      exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hz ▸ hq, hz ▸ hw⟩, hp⟩
    · intro x hx y hy he
      obtain ⟨hx, hzx⟩ := mem_filter.mp hx
      obtain ⟨hy, hzy⟩ := mem_filter.mp hy
      exact h (mem_filter.mp hx).1 (mem_filter.mp hy).1 (Prod.ext (hzx.trans hzy.symm) he)
  rw [mul_sum]
  refine card_biUnion_le.trans (le_trans ?_
    (sum_le_sum_of_subset (show U ⊆ Q z from filter_subset _ _)))
  exact sum_le_sum fun q hq => (card_product _ _).trans_le
    (Nat.mul_le_mul_right _ (mem_filter.mp hq).2)

/-- At an input with at most one hit, losing that hit to the thin part is the
only possible source of error after filtering. -/
private theorem card_retained_hits {A B : Type*} [DecidableEq A] [DecidableEq B]
    (Q : Finset (Finset A × Finset B)) (p : A × B) (w : ℕ) (P : Prop) [Decidable P]
    (h : #{q ∈ Q | p ∈ q.1 ×ˢ q.2} = if P then 1 else 0) :
    #{q ∈ Q.filter (fun q => w < #q.1) | p ∈ q.1 ×ˢ q.2} =
      if P ∧ ¬∃ q ∈ Q, #q.1 ≤ w ∧ p ∈ q.1 ×ˢ q.2 then 1 else 0 := by
  have hs := card_filter_add_card_filter_not
    (s := Q.filter fun q => p ∈ q.1 ×ˢ q.2) (fun q => w < #q.1)
  have ht : (∃ q ∈ Q, #q.1 ≤ w ∧ p ∈ q.1 ×ˢ q.2) ↔
      0 < #{q ∈ Q.filter (fun q => p ∈ q.1 ×ˢ q.2) | ¬w < #q.1} := by
    simp [card_pos, Finset.Nonempty, and_comm, and_assoc]
  rw [filter_comm]
  simp only [ht]
  grind only

/-- On the joint solutions `{x | x ∈ D ∧ ∀ j, P j x}`, each test `i` is identified by its
context `c i` and pair of symbols `p i`. On every input `x ∈ D`, exactly one rectangle of
`Q i (c i x)` contains `p i x` when `P i x` holds, and none otherwise. Rectangles may overlap
away from `D`.

Write `L i z` and `R i z` for the sums of the left and right sizes in context `z`.
For test `i`, use `max_z ⌊L i z / (w i z + 1)⌋` labels; each slot receives either a heavy
rectangle from `Q i z` (`w i z < #q.1`) or the empty rectangle `(∅, ∅)`. For any choice of
additive weights, the weighted solution count splits exactly into a sum over at most
`∑ i, ∑ z, w i z * R i z` exceptional solutions and a sum over label vectors of separate
rectangle tests. -/
public theorem exists_sum_eq_context_rectangles {X I : Type*} [Fintype I] [DecidableEq I]
    {A B C : I → Type*} [∀ i, Fintype (C i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    (D : Finset X) (P : I → X → Prop) [∀ i, DecidablePred (P i)]
    (c : ∀ i, X → C i) (p : ∀ i, X → A i × B i)
    (Q : ∀ i, C i → Finset (Finset (A i) × Finset (B i)))
    (hinj : ∀ i, Set.InjOn (fun x => (c i x, p i x)) {x | x ∈ D ∧ ∀ j, P j x})
    (hQ : ∀ i, ∀ x ∈ D,
      #{q ∈ Q i (c i x) | p i x ∈ q.1 ×ˢ q.2} = if P i x then 1 else 0)
    (w : ∀ i, C i → ℕ) :
    let k := fun i => univ.sup fun z => (∑ q ∈ Q i z, #q.1) / (w i z + 1)
    ∃ (E : Finset X) (T : ∀ i, C i → Fin (k i) → Finset (A i) × Finset (B i)),
      E ⊆ {x ∈ D | ∀ i, P i x} ∧
      #E ≤ ∑ i, ∑ z, w i z * ∑ q ∈ Q i z, #q.2 ∧
      (∀ i z j, (T i z j ∈ Q i z ∧ w i z < #(T i z j).1) ∨ T i z j = (∅, ∅)) ∧
      ∀ {R : Type*} [AddCommMonoid R] (f : X → R),
        (∑ x ∈ D with ∀ i, P i x, f x) =
          (∑ x ∈ E, f x) +
          ∑ t : ∀ i, Fin (k i), ∑ x ∈ D with
            ∀ i, p i x ∈ (T i (c i x) (t i)).1 ×ˢ (T i (c i x) (t i)).2, f x := by
  intro k
  let H := fun i z => (Q i z).filter fun q => w i z < #q.1
  have hk (i z) : #(H i z) ≤ k i := by
    refine le_trans ?_ (le_sup (f := fun z => (∑ q ∈ Q i z, #q.1) / (w i z + 1)) (mem_univ z))
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    rw [← Nat.nsmul_eq_mul]
    exact (card_nsmul_le_sum (H i z) (fun q => #q.1) (w i z + 1)
      fun q hq => (mem_filter.mp hq).2).trans
      (sum_le_sum_of_subset (show H i z ⊆ Q i z from filter_subset _ _))
  choose T hT using fun i z => pad_rectangles (H i z) (hk i z)
  let thin := fun i x => ∃ q ∈ Q i (c i x), #q.1 ≤ w i (c i x) ∧ p i x ∈ q.1 ×ˢ q.2
  let S := D.filter fun x => ∀ i, P i x
  let G := fun x => ∀ i, ¬thin i x
  refine ⟨S.filter fun x => ¬G x, T, filter_subset _ _, ?_,
    fun i z j => ((hT i z).1 j).imp mem_filter.mp id, ?_⟩
  · classical
    refine (card_le_card (t := univ.biUnion fun i => S.filter (thin i)) ?_).trans
      (card_biUnion_le.trans (sum_le_sum fun i _ =>
        card_thin_rectangles_le S (c i) (p i) (Q i)
          (by simpa only [S, coe_filter] using hinj i) (w i)))
    intro x hx
    obtain ⟨hx, h⟩ := mem_filter.mp hx
    obtain ⟨i, hi⟩ := _root_.not_forall_not.mp h
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hx, hi⟩⟩
  intro R _ f
  rw [← sum_filter_add_sum_filter_not S G, add_comm]
  congr 1
  rw [filter_filter, sum_filter]
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter, sum_const, card_filter]
  simp_rw [← Fintype.prod_boole]
  rw [← Fintype.prod_sum (fun i (j : Fin (k i)) =>
    if p i x ∈ (T i (c i x) j).1 ×ˢ (T i (c i x) j).2 then (1 : ℕ) else 0)]
  simp_rw [← card_filter, (hT _ _).2, H,
    fun i => card_retained_hits _ _ (w i (c i x)) _ (hQ i x hx)]
  rw [Fintype.prod_boole]
  simp only [G, thin, forall_and, ite_smul, one_nsmul, zero_nsmul]

end Cslib
