/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field

/-!
# One step of a hash chain is nearly independent of its report

**[OpenAI2026HamiltonianPermanent, proof of Lemma 7.2, property 1 of the hash chain].** Let a
batch `x` be uniform on a finite set `A`, with report `R x` and next batch `σ x ∈ B`. Suppose that
on every typical report cell the fibers of `σ` are within a factor `1 ± ε` of their mean. Then
the joint law of `(R x, σ x)` is within `ε + 2 τ` in `L¹` of the law of `R x` times an independent
uniform batch, where `τ` is the probability of an atypical report
(`Cslib.HashStep.sum_abs_joint_sub_prod_le`).

The comparison propagates along the chain: the `L¹` distance does not grow under a deterministic
map applied to both laws (`Cslib.HashStep.sum_abs_push_le`), so the errors of the successive
steps add up, as in the paper.

Laws on finite sets are functions to `ℝ`; the `L¹` distance is twice the total variation.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.HashStep

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω] [DecidableEq Ω] [DecidableEq B]

/-- **One step of the hash chain.** For a uniform batch, the joint law of the report and the next
batch is within `ε + 2 τ` of the product of the report law and the uniform law on `B`. -/
theorem sum_abs_joint_sub_prod_le [Nonempty A] [Nonempty B] (R : A → Ω) (σ : A → B)
    (T : Finset Ω) {ε : ℝ} (hε : 0 ≤ ε)
    (hfib : ∀ ω ∈ T, ∀ z, |((univ.filter fun x => R x = ω ∧ σ x = z).card : ℝ) -
      (univ.filter fun x => R x = ω).card / Fintype.card B| ≤
        ε * ((univ.filter fun x => R x = ω).card / Fintype.card B)) :
    ∑ ω, ∑ z, |((univ.filter fun x => R x = ω ∧ σ x = z).card : ℝ) / Fintype.card A -
      (univ.filter fun x => R x = ω).card / Fintype.card A * (1 / Fintype.card B)| ≤
        ε + 2 * ((univ.filter fun x => R x ∉ T).card / Fintype.card A) := by
  classical
  set a : ℝ := (Fintype.card A : ℝ)
  set nb : ℝ := (Fintype.card B : ℝ)
  have ha : 0 < a := Nat.cast_pos.2 Fintype.card_pos
  have hb : 0 < nb := Nat.cast_pos.2 Fintype.card_pos
  -- the cells and their fibers
  set c : Ω → ℝ := fun ω => ((univ.filter fun x => R x = ω).card : ℝ)
  set f : Ω → B → ℝ := fun ω z => ((univ.filter fun x => R x = ω ∧ σ x = z).card : ℝ)
  have hfsum (ω : Ω) : ∑ z, f ω z = c ω := by
    simp only [f, c]
    rw [← Nat.cast_sum]
    congr 1
    simpa only [filter_filter] using (card_eq_sum_card_fiberwise
      (s := univ.filter fun x => R x = ω) (fun x _ => mem_univ (σ x))).symm
  have hcsum : ∑ ω, c ω = a := by
    simp only [c, a]
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun x _ => mem_univ (R x)), card_univ]
  have hterm (ω : Ω) (z : B) : |f ω z / a - c ω / a * (1 / nb)| = |f ω z - c ω / nb| / a := by
    rw [show f ω z / a - c ω / a * (1 / nb) = (f ω z - c ω / nb) / a by field_simp, abs_div,
      abs_of_pos ha]
  change ∑ ω, ∑ z, |f ω z / a - c ω / a * (1 / nb)| ≤
    ε + 2 * (((univ.filter fun x => R x ∉ T).card : ℝ) / a)
  simp only [hterm]
  rw [← sum_filter_add_sum_filter_not univ (fun ω => ω ∈ T)]
  have h1 : ∑ ω ∈ univ.filter (fun ω => ω ∈ T), ∑ z, |f ω z - c ω / nb| / a ≤
      ∑ ω ∈ univ.filter (fun ω => ω ∈ T), ε * (c ω / a) := by
    refine sum_le_sum fun ω hω => ?_
    have hωT := (mem_filter.1 hω).2
    calc ∑ z, |f ω z - c ω / nb| / a ≤ ∑ _z : B, ε * (c ω / nb) / a :=
          sum_le_sum fun z _ => div_le_div_of_nonneg_right (hfib ω hωT z) ha.le
      _ = ε * (c ω / a) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          field_simp
          simp only [nb]
          ring
  have h2 : ∑ ω ∈ univ.filter (fun ω => ω ∉ T), ∑ z, |f ω z - c ω / nb| / a ≤
      ∑ ω ∈ univ.filter (fun ω => ω ∉ T), 2 * (c ω / a) := by
    refine sum_le_sum fun ω _ => ?_
    calc ∑ z, |f ω z - c ω / nb| / a ≤ ∑ z, (f ω z + c ω / nb) / a := by
          refine sum_le_sum fun z _ => div_le_div_of_nonneg_right ?_ ha.le
          have hf : 0 ≤ f ω z := Nat.cast_nonneg _
          have hc : 0 ≤ c ω / nb := div_nonneg (Nat.cast_nonneg _) hb.le
          rw [abs_le]
          constructor <;> linarith
      _ = 2 * (c ω / a) := by
          rw [← sum_div, sum_add_distrib, hfsum, sum_const, card_univ, nsmul_eq_mul]
          field_simp
          ring
  have hT : ∑ ω ∈ univ.filter (fun ω => ω ∈ T), ε * (c ω / a) ≤ ε := by
    rw [← mul_sum]
    refine mul_le_of_le_one_right hε ?_
    calc ∑ ω ∈ univ.filter (fun ω => ω ∈ T), c ω / a ≤ ∑ ω, c ω / a :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ =>
            div_nonneg (Nat.cast_nonneg _) ha.le
      _ = 1 := by rw [← sum_div, hcsum, div_self ha.ne']
  have hnT : ∑ ω ∈ univ.filter (fun ω => ω ∉ T), 2 * (c ω / a) =
      2 * ((univ.filter fun x => R x ∉ T).card / a) := by
    rw [← mul_sum, ← sum_div]
    congr 2
    simp only [c]
    rw [← Nat.cast_sum]
    congr 1
    let U := univ.filter fun ω => ω ∉ T
    have hm : (↑(univ.filter fun x => R x ∉ T) : Set A).MapsTo R U :=
      fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    rw [card_eq_sum_card_fiberwise hm]
    refine sum_congr rfl fun ω hω => ?_
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ (mem_filter.mp hω).2, h⟩, And.right⟩
  linarith

/-- **Deterministic maps do not increase `L¹` distances.** -/
theorem sum_abs_push_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (g : α → β)
    (p q : α → ℝ) :
    ∑ y, |∑ x ∈ univ.filter (fun x => g x = y), p x - ∑ x ∈ univ.filter (fun x => g x = y), q x|
      ≤ ∑ x, |p x - q x| := by
  calc ∑ y, |∑ x ∈ univ.filter (fun x => g x = y), p x -
        ∑ x ∈ univ.filter (fun x => g x = y), q x|
      = ∑ y, |∑ x ∈ univ.filter (fun x => g x = y), (p x - q x)| := by
        simp only [sum_sub_distrib]
    _ ≤ ∑ y, ∑ x ∈ univ.filter (fun x => g x = y), |p x - q x| :=
        sum_le_sum fun y _ => abs_sum_le_sum_abs _ _
    _ = ∑ x, |p x - q x| := sum_fiberwise univ g _

end Cslib.HashStep
