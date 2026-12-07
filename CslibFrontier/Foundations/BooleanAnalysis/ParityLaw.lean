/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum

/-!
# The joint law of the parities of disjoint blocks of biased bits

Partition the coordinates of a random mask of rate `p` (`Cslib.BitString.bernoulliAverage`) into
blocks `B_g = {i | grp i = g}` indexed by a finite type `G`. The block parities are independent,
and the parity of `B_g` is `1` with probability `(1 - (1 - 2 p) ^ |B_g|) / 2`:
`Pr[∀ g, parityOn B_g x = y_g] = ∏_g (1 + (-1) ^ y_g (1 - 2 p) ^ |B_g|) / 2`
(`Cslib.BitString.bernoulliAverage_forall_parityOn_eq`). One block is Matsui's piling-up lemma,
already available as `Cslib.BitString.bernoulliAverage_parityOn`; the content here is the joint
law. Taking the coordinates to be the entries of a random matrix with independent rate-`p` entries,
and the blocks to be the parts of a partition of the columns within each row, it gives the law of
the matrix of block parities: its entries are independent.

The proof expands the indicator of the event in characters, `[b = c] = (1 + (-1) ^ b (-1) ^ c) / 2`,
so that it becomes a combination of the characters `χ_S` of the unions `S` of blocks, and averages
each with `Cslib.BitString.bernoulliAverage_chi`. The identity holds for every real `p`, as an
identity of signed weights; it is a probability statement for `0 ≤ p ≤ 1`.

## Main results

* `Cslib.BitString.bernoulliAverage_forall_parityOn_eq`: the joint law of the block parities.
-/

public section

namespace Cslib.BitString

open Finset

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G]

omit [DecidableEq ι] [Fintype G] in
/-- A product over the union of the blocks in `T` is the product over `T` of the block products. -/
private theorem prod_filter_mem_eq_prod_prod (grp : ι → G) (T : Finset G) (f : ι → ℝ) :
    ∏ i ∈ univ.filter (fun i => grp i ∈ T), f i =
      ∏ g ∈ T, ∏ i ∈ univ.filter (fun i => grp i = g), f i := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := grp) (t := T) fun i hi => (mem_filter.1 hi).2]
  refine prod_congr rfl fun g hg => ?_
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hg, h⟩⟩

/-- The indicator of equality of two bits, in characters. -/
private theorem ite_eq_eq_neg_one_pow (b c : Bool) :
    (if b = c then (1 : ℝ) else 0) = (1 + (-1) ^ b.toNat * (-1) ^ c.toNat) / 2 := by
  cases b <;> cases c <;> norm_num

/-- **The joint law of block parities.** For a random mask `x` of rate `p` and blocks
`B_g = {i | grp i = g}`, the probability that every block parity `parityOn B_g x` equals `y g` is
`∏_g (1 + (-1) ^ y_g (1 - 2 p) ^ |B_g|) / 2`. So the block parities are independent, and `B_g`
has odd parity with probability `(1 - (1 - 2 p) ^ |B_g|) / 2`. -/
theorem bernoulliAverage_forall_parityOn_eq (p : ℝ) (grp : ι → G) (y : G → Bool) :
    bernoulliAverage p (fun x => if ∀ g, parityOn {i | grp i = g} x = y g then 1 else 0) =
      ∏ g, (1 + (-1) ^ (y g).toNat * (1 - 2 * p) ^ #{i | grp i = g}) / 2 := by
  set a : G → ℝ := fun g => (-1) ^ (y g).toNat with ha
  have hchi (T : Finset G) (x : ι → Bool) :
      ∏ g ∈ T, chi ℝ {i | grp i = g} x = chi ℝ {i | grp i ∈ T} x := by
    simp only [chi]
    exact (prod_filter_mem_eq_prod_prod grp T _).symm
  have hind (x : ι → Bool) :
      (if ∀ g, parityOn {i | grp i = g} x = y g then (1 : ℝ) else 0) =
        ∑ T ∈ (univ : Finset G).powerset,
          (∏ g ∈ T, a g) / 2 ^ Fintype.card G * chi ℝ {i | grp i ∈ T} x := by
    have h1 : (if ∀ g, parityOn {i | grp i = g} x = y g then (1 : ℝ) else 0) =
        ∏ g, (if parityOn {i | grp i = g} x = y g then (1 : ℝ) else 0) := by
      rw [Finset.prod_boole]
      simp
    rw [h1, prod_congr rfl fun g _ => ite_eq_eq_neg_one_pow _ _, prod_div_distrib, prod_const,
      card_univ, prod_one_add, sum_div]
    refine sum_congr rfl fun T _ => ?_
    rw [← hchi, prod_mul_distrib]
    simp only [chi_eq_neg_one_pow_parityOn, ha]
    ring
  have hpow (T : Finset G) : (1 - 2 * p) ^ #{i | grp i ∈ T} =
      ∏ g ∈ T, (1 - 2 * p) ^ #{i | grp i = g} := by
    rw [← prod_const, prod_filter_mem_eq_prod_prod grp T]
    exact prod_congr rfl fun g _ => prod_const _
  simp_rw [hind]
  rw [bernoulliAverage_sum]
  simp_rw [bernoulliAverage_const_mul, bernoulliAverage_chi, hpow]
  rw [prod_div_distrib, prod_const, card_univ, prod_one_add, sum_div]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_mul_distrib]
  ring

end Cslib.BitString
