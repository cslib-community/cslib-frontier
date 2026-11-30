/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Toolkit
public import Mathlib.Algebra.BigOperators.Expect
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

/-- **The induction over blocks.** Exchanging the coordinates of `s` costs at most the sum over
`r ∈ s` of the costs of exchanging `r` alone. -/
private theorem sum_mul_dist_sq_hyb_le {P : ∀ i, α i → α i → ℝ} (hP0 : ∀ i a b, 0 ≤ P i a b)
    (hP : ∀ i a b, P i a b = P i b a) (f : (∀ i, α i) → Y) (s : Finset ι) :
    ∑ v, ∑ v', weight P v v' * dist (f v) (f (hyb s v v')) ^ 2 ≤
      ∑ r ∈ s, ∑ v, ∑ v', weight P v v' * dist (f v) (f (Function.update v r (v' r))) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [hyb]
  | insert r t hr ih =>
    rw [sum_insert hr]
    -- The four corners of the quadrilateral.
    set S : ((∀ i, α i) → (∀ i, α i) → ∀ i, α i) → ((∀ i, α i) → (∀ i, α i) → ∀ i, α i) → ℝ :=
      fun x y => ∑ v, ∑ v', weight P v v' * dist (f (x v v')) (f (y v v')) ^ 2 with hS
    let a : (∀ i, α i) → (∀ i, α i) → ∀ i, α i := fun v _ => v
    let b : (∀ i, α i) → (∀ i, α i) → ∀ i, α i := fun v v' => hyb t v v'
    let c : (∀ i, α i) → (∀ i, α i) → ∀ i, α i := fun v v' => hyb (insert r t) v v'
    let e : (∀ i, α i) → (∀ i, α i) → ∀ i, α i := fun v v' => Function.update v r (v' r)
    have he : ∀ v v' : ∀ i, α i, e v v' = hyb {r} v v' := by
      intro v v'
      funext i
      by_cases hi : i = r
      · subst hi; simp [e, hyb]
      · simp [e, hyb, hi]
    -- The quadrilateral inequality, summed with the weights.
    have hquad : S a c + S b e ≤ S a b + S b c + S c e + S a e := by
      simp only [hS, ← sum_add_distrib, ← mul_add]
      refine sum_le_sum fun v _ => sum_le_sum fun v' _ => mul_le_mul_of_nonneg_left ?_
        (prod_nonneg fun i _ => hP0 i _ _)
      have := dist_sq_add_dist_sq_le_sides (f (a v v')) (f (c v v')) (f (b v v')) (f (e v v'))
      linarith
    -- Exchanging `t` swaps `a ↔ b` and `c ↔ e`; exchanging `r` swaps `a ↔ e` and `b ↔ c`.
    have hswap (u : Finset ι) (x y x' y' : (∀ i, α i) → (∀ i, α i) → ∀ i, α i)
        (hx : ∀ v v', x (swap u (v, v')).1 (swap u (v, v')).2 = x' v v')
        (hy : ∀ v v', y (swap u (v, v')).1 (swap u (v, v')).2 = y' v v') :
        S x y = S x' y' := by
      simp only [hS]
      rw [← sum_swap hP u (fun v v' => dist (f (x v v')) (f (y v v')) ^ 2)]
      simp only [hx, hy]
    have hrt : r ∉ t := hr
    have hbe : S b e = S a c := by
      refine hswap t b e a c (fun v v' => ?_) (fun v v' => ?_)
      · funext i; by_cases hi : i ∈ t <;> simp [swap, b, a, hyb, hi]
      · rw [he]
        funext i
        by_cases hi : i ∈ t
        · have : i ≠ r := fun h => hrt (h ▸ hi)
          simp [swap, hyb, hi, this, c]
        · by_cases hir : i = r
          · subst hir; simp [swap, hyb, hi, c]
          · simp [swap, hyb, hi, hir, c]
    have hsym : ∀ x y, S x y = S y x := fun x y => by
      simp only [hS]
      exact sum_congr rfl fun v _ => sum_congr rfl fun v' _ => by rw [dist_comm]
    have hce : S c e = S a b := by
      rw [hsym a b]
      refine hswap {r} c e b a (fun v v' => ?_) (fun v v' => ?_)
      · funext i
        by_cases hir : i = r
        · subst hir; simp [swap, hyb, hrt, b, c]
        · by_cases hi : i ∈ t <;> simp [swap, hyb, hi, hir, b, c]
      · rw [he]
        funext i
        by_cases hir : i = r
        · subst hir; simp [swap, hyb, a]
        · simp [swap, hyb, hir, a]
    have hbc : S b c = S a e := by
      refine hswap t b c a e (fun v v' => ?_) (fun v v' => ?_)
      · funext i; by_cases hi : i ∈ t <;> simp [swap, b, a, hyb, hi]
      · rw [he]
        funext i
        by_cases hi : i ∈ t
        · have : i ≠ r := fun h => hrt (h ▸ hi)
          simp [swap, hyb, hi, this, c]
        · by_cases hir : i = r
          · subst hir; simp [swap, hyb, hi, c]
          · simp [swap, hyb, hi, hir, c]
    have hstep : S a c ≤ S a b + S a e := by linarith
    have hab : S a b ≤ ∑ r ∈ t, ∑ v, ∑ v', weight P v v' *
        dist (f v) (f (Function.update v r (v' r))) ^ 2 := ih
    have hae : S a e = ∑ v, ∑ v', weight P v v' *
        dist (f v) (f (Function.update v r (v' r))) ^ 2 := rfl
    change S a c ≤ _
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
  classical
  simp only [Fintype.expect_eq_sum_div_card]
  rw [← (Equiv.piSplitAt r α).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.piSplitAt_symm_apply, dite_true, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum, Fintype.card_congr (Equiv.piSplitAt r α), Fintype.card_prod]
  have h : (Fintype.card (∀ i : {j // j ≠ r}, α i) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp

/-- **The coordinate-exchange inequality for uniform coordinates**
[OpenAI, Equations (5.3) and (7.1)][OpenAI2026HamiltonianPermanent]. For independent uniform points
`v, v'` of a finite product and every map `f` into a complete CAT(0) space,
`𝔼 d(f v, f v')² ≤ ∑_r 𝔼_v 𝔼_a d(f v, f (v with coordinate r set to a))²`. -/
theorem expect_dist_sq_le_sum_expect_update [∀ i, Nonempty (α i)] (f : (∀ i, α i) → Y) :
    𝔼 v, 𝔼 v', dist (f v) (f v') ^ 2 ≤
      ∑ r, 𝔼 v, 𝔼 a : α r, dist (f v) (f (Function.update v r a)) ^ 2 := by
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
