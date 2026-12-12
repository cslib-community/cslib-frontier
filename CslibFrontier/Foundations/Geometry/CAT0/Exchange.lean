/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Foundations.Geometry.CAT0.Toolkit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The coordinate-exchange inequality in CAT(0) spaces

Let `f` send the points of a product `∀ i, α i` into a complete CAT(0) space. Draw pairs
`(v_i, v'_i)` independently over the coordinates, each from an exchangeable law, and write
`v^{(r)}` for `v` with coordinate `r` replaced by `v'_r`. Then changing all coordinates costs at
most the sum of the costs of changing one:
`𝔼 d(f v, f v')² ≤ ∑_r 𝔼 d(f v, f v^{(r)})²`
[OpenAI, Equation (5.3), restated as Equation (7.1)][OpenAI2026HamiltonianPermanent].

The proof is the paper's. For a block `t` of coordinates already exchanged and one more coordinate
`r`, the quadrilateral `v, v^{t}, v^{t ∪ {r}}, v^{(r)}` has squared diagonals at most its squared
sides (`Cslib.CAT0.dist_sq_add_dist_sq_le_sides`). Exchanging the block `t`, or the coordinate
`r`, preserves the joint law and swaps the terms in pairs: both diagonals have the same mean
square, and so do opposite sides. Halving gives the step of an induction over the blocks.

Here the laws are finite: nonnegative weights `P i a b`, symmetric in `a, b`, and the joint weight
of `(v, v')` is `∏ i, P i (v i) (v' i)`
(`Cslib.CAT0.sum_mul_dist_sq_le_sum_exchange`). With independent uniform coordinates this is the
mean form (`Cslib.CAT0.expect_dist_sq_le_sum_expect_update`).

## Main results

* `Cslib.CAT0.sum_mul_dist_sq_le_sum_exchange`: the inequality for symmetric pair weights.
* `Cslib.CAT0.expect_dist_sq_le_sum_expect_update`: for uniform independent coordinates.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Equations (5.3) and
  (7.1)][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.CAT0

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- The joint weight of a pair of points: the product over the coordinates of the pair weights. -/
private abbrev weight (P : ∀ i, α i → α i → ℝ) (v v' : ∀ i, α i) : ℝ :=
  ∏ i, P i (v i) (v' i)

/-- Exchanging the coordinates in `t` between the two points of a pair. -/
private def swap (t : Finset ι) (p : (∀ i, α i) × (∀ i, α i)) : (∀ i, α i) × (∀ i, α i) :=
  (t.piecewise p.2 p.1, t.piecewise p.1 p.2)

omit [Fintype ι] [∀ i, Fintype (α i)] in
private theorem swap_involutive (t : Finset ι) :
    Function.Involutive (swap (α := α) t) := by
  intro p
  ext i <;> by_cases hi : i ∈ t <;> simp [swap, hi]

omit [∀ i, Fintype (α i)] in
/-- Exchanging a block of coordinates preserves the joint weight. -/
private theorem weight_swap {P : ∀ i, α i → α i → ℝ} (hP : ∀ i a b, P i a b = P i b a)
    (t : Finset ι) (p : (∀ i, α i) × (∀ i, α i)) :
    weight P (swap t p).1 (swap t p).2 = weight P p.1 p.2 := by
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ t <;> simp [swap, hi, hP i (p.1 i)]

/-- **Exchanging a block preserves the law**: a weighted sum over pairs is unchanged when each
pair has the coordinates of `t` exchanged. -/
private theorem sum_swap {P : ∀ i, α i → α i → ℝ} (hP : ∀ i a b, P i a b = P i b a)
    (t : Finset ι) (g : (∀ i, α i) → (∀ i, α i) → ℝ) :
    ∑ v, ∑ v', weight P v v' * g (swap t (v, v')).1 (swap t (v, v')).2 =
      ∑ v, ∑ v', weight P v v' * g v v' := by
  simp_rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((swap_involutive t).toPerm _) _ _ fun p => ?_
  simp only [Function.Involutive.coe_toPerm, Prod.mk.eta, weight_swap hP]

/-- The point that takes the coordinates of `t` from `v'` and the others from `v`. -/
private abbrev hyb (t : Finset ι) (v v' : ∀ i, α i) : ∀ i, α i := t.piecewise v' v

omit [Fintype ι] [∀ i, Fintype (α i)] in
/-- Exchanging the block `u` turns the point that takes `t` from the second point into the one
that takes `t ∆ u`. -/
private theorem hyb_swap (t u : Finset ι) (v v' : ∀ i, α i) :
    hyb t (swap u (v, v')).1 (swap u (v, v')).2 = hyb (symmDiff t u) v v' := by
  ext i
  by_cases ht : i ∈ t <;> by_cases hu : i ∈ u <;> simp [swap, mem_symmDiff, ht, hu]

/-- **The induction over blocks.** Exchanging the coordinates of `s` costs at most the sum over
`r ∈ s` of the costs of exchanging `r` alone. -/
private theorem sum_mul_dist_sq_hyb_le {P : ∀ i, α i → α i → ℝ} (hP0 : ∀ i a b, 0 ≤ P i a b)
    (hP : ∀ i a b, P i a b = P i b a) (f : (∀ i, α i) → Y) (s : Finset ι) :
    ∑ v, ∑ v', weight P v v' * dist (f v) (f (hyb s v v')) ^ 2 ≤
      ∑ r ∈ s, ∑ v, ∑ v', weight P v v' * dist (f v) (f (Function.update v r (v' r))) ^ 2 := by
  -- The mean square distance between the points that take `x` and `y` from the second point.
  set T : Finset ι → Finset ι → ℝ := fun x y =>
    ∑ v, ∑ v', weight P v v' * dist (f (hyb x v v')) (f (hyb y v v')) ^ 2 with hT
  have hT0 (y : Finset ι) :
      T ∅ y = ∑ v, ∑ v', weight P v v' * dist (f v) (f (hyb y v v')) ^ 2 := by
    simp only [hT, hyb, piecewise_empty]
  -- Exchanging a block `w` preserves the law.
  have hTw (w x y : Finset ι) : T (symmDiff x w) (symmDiff y w) = T x y := by
    simp only [hT, ← hyb_swap _ w]
    exact sum_swap hP w fun v v' => dist (f (hyb x v v')) (f (hyb y v v')) ^ 2
  induction s using Finset.induction_on with
  | empty => simp [hyb]
  | insert r t hr ih =>
    have hT1 : T ∅ {r} =
        ∑ v, ∑ v', weight P v v' * dist (f v) (f (Function.update v r (v' r))) ^ 2 := by
      simp only [hT0, hyb, piecewise_singleton]
    rw [sum_insert hr, ← hT0, ← hT1]
    rw [← hT0] at ih
    -- The quadrilateral inequality on `v, v^{t}, v^{t ∪ {r}}, v^{(r)}`, summed with the weights.
    have hquad : T ∅ (insert r t) + T t {r} ≤
        T ∅ t + T t (insert r t) + T (insert r t) {r} + T ∅ {r} := by
      simp only [hT, ← sum_add_distrib, ← mul_add]
      refine sum_le_sum fun v _ => sum_le_sum fun v' _ => mul_le_mul_of_nonneg_left
        (dist_sq_add_dist_sq_le_sides _ _ _ _) (prod_nonneg fun i _ => hP0 i _ _)
    -- Exchanging `t` swaps the diagonals and `v^{t}, v^{t ∪ {r}}` with `v, v^{(r)}`; exchanging
    -- `r` swaps `v^{t ∪ {r}}, v^{(r)}` with `v^{t}, v`.
    have e (x : Finset ι) : symmDiff x x = ∅ := by simp
    have e₀ : symmDiff ∅ t = t := by ext i; simp [mem_symmDiff]
    have e₁ : symmDiff {r} t = insert r t := by
      ext i; by_cases hi : i = r <;> simp [mem_symmDiff, hi, hr]
    have e₂ : symmDiff (insert r t) t = {r} := by
      ext i; by_cases hi : i = r <;> simp [mem_symmDiff, hi, hr]
    have e₃ : symmDiff (insert r t) {r} = t := by
      ext i; by_cases hi : i = r <;> simp [mem_symmDiff, hi, hr]
    have h₁ := hTw t t {r}
    have h₂ := hTw t t (insert r t)
    have h₃ := hTw {r} (insert r t) {r}
    have h₄ := hTw t ∅ t
    rw [e, e₁] at h₁
    rw [e, e₂] at h₂
    rw [e, e₃] at h₃
    rw [e, e₀] at h₄
    linarith

/-- **The coordinate-exchange inequality** [OpenAI, Equation (5.3)][OpenAI2026HamiltonianPermanent]
for finite laws. Let the pair weights `P i a b` be nonnegative and symmetric, and give a pair of
points `(v, v')` the weight `∏ i, P i (v i) (v' i)`. Then for every map `f` into a complete CAT(0)
space, the weighted sum of `d(f v, f v')²` is at most the sum over the coordinates `r` of the
weighted sums of `d(f v, f v^{(r)})²`, where `v^{(r)}` takes coordinate `r` from `v'`. -/
theorem sum_mul_dist_sq_le_sum_exchange (P : ∀ i, α i → α i → ℝ) (hP0 : ∀ i a b, 0 ≤ P i a b)
    (hP : ∀ i a b, P i a b = P i b a) (f : (∀ i, α i) → Y) :
    ∑ v : ∀ i, α i, ∑ v' : ∀ i, α i, (∏ i, P i (v i) (v' i)) * dist (f v) (f v') ^ 2 ≤
      ∑ r, ∑ v : ∀ i, α i, ∑ v' : ∀ i, α i, (∏ i, P i (v i) (v' i)) *
        dist (f v) (f (Function.update v r (v' r))) ^ 2 := by
  have := sum_mul_dist_sq_hyb_le hP0 hP f univ
  simpa [hyb] using this

/-- The mean of a function of one coordinate over the uniform points of the product. -/
private theorem expect_comp_eval [∀ i, Nonempty (α i)] (r : ι) (φ : α r → ℝ) :
    𝔼 v : ∀ i, α i, φ (v r) = 𝔼 a, φ a := by
  calc _ = 𝔼 p : α r × (∀ i : {j // j ≠ r}, α i), φ p.1 :=
        Fintype.expect_equiv (Equiv.piSplitAt r α) _ _ fun _ => rfl
    _ = _ := by rw [← univ_product_univ, expect_product]; simp

/-- **The coordinate-exchange inequality for uniform coordinates**
[OpenAI, Equations (5.3) and (7.1)][OpenAI2026HamiltonianPermanent]. For independent uniform points
`v, v'` of a finite product and every map `f` into a complete CAT(0) space,
`𝔼 d(f v, f v')² ≤ ∑_r 𝔼_v 𝔼_a d(f v, f (v with coordinate r set to a))²`. -/
theorem expect_dist_sq_le_sum_expect_update (f : (∀ i, α i) → Y) :
    𝔼 v, 𝔼 v', dist (f v) (f v') ^ 2 ≤
      ∑ r, 𝔼 v, 𝔼 a : α r, dist (f v) (f (Function.update v r a)) ^ 2 := by
  rcases isEmpty_or_nonempty (∀ i, α i) with h | ⟨⟨v₀⟩⟩
  · simp
  have : ∀ i, Nonempty (α i) := fun i => ⟨v₀ i⟩
  have h := sum_mul_dist_sq_le_sum_exchange (fun _ _ _ => (1 : ℝ)) (fun _ _ _ => zero_le_one)
    (fun _ _ _ => rfl) f
  simp only [prod_const_one, one_mul] at h
  have hE (g : (∀ i, α i) → (∀ i, α i) → ℝ) :
      𝔼 v, 𝔼 v', g v v' = (∑ v, ∑ v', g v v') / (Fintype.card (∀ i, α i) *
        Fintype.card (∀ i, α i)) := by
    simp only [Fintype.expect_eq_sum_div_card, ← sum_div, div_div]
  calc 𝔼 v, 𝔼 v', dist (f v) (f v') ^ 2
      = (∑ v, ∑ v', dist (f v) (f v') ^ 2) / (Fintype.card (∀ i, α i) *
          Fintype.card (∀ i, α i)) := hE _
    _ ≤ (∑ r, ∑ v, ∑ v' : ∀ i, α i, dist (f v) (f (Function.update v r (v' r))) ^ 2) /
          (Fintype.card (∀ i, α i) * Fintype.card (∀ i, α i)) :=
        div_le_div_of_nonneg_right h (by positivity)
    _ = ∑ r, 𝔼 v, 𝔼 v' : ∀ i, α i, dist (f v) (f (Function.update v r (v' r))) ^ 2 := by
        rw [sum_div]
        exact sum_congr rfl fun r _ => (hE _).symm
    _ = ∑ r, 𝔼 v, 𝔼 a : α r, dist (f v) (f (Function.update v r a)) ^ 2 :=
        sum_congr rfl fun r _ => expect_congr rfl fun v _ =>
          expect_comp_eval r fun a => dist (f v) (f (Function.update v r a)) ^ 2

end Cslib.CAT0
