/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

/-!
# The edge-isoperimetric inequality for the Hamming cube

A set `A` of the Hamming cube spans few edges: counting each edge from both of its endpoints,
summing over the points of `A` their numbers of neighbours in `A` gives at most `|A| log₂ |A|`
(`BitString.sum_card_filter_update_mem_le`). This is the classical bound behind the
edge-isoperimetric inequality, first proved by Harper (1964) [O'Donnell, Section 2.6][ODonnell2014],
proved here by induction on the dimension:
splitting the cube along one coordinate into halves with `a` and `b` points of `A`, the edges
across the cut number at most `min a b`, and
`a log₂ a + b log₂ b + 2 min a b ≤ (a + b) log₂ (a + b)`.

Read through the total influence, which counts the edges leaving `A`, this is the
**edge-isoperimetric inequality**: a Boolean function with
`α = min (Pr[f = 1], Pr[f = -1])` has `2 α log₂ (1 / α) ≤ I[f]`
(`BitString.two_mul_min_mul_logb_inv_le_totalInfluence`) [O'Donnell, Theorem 2.39][ODonnell2014].
As in Proposition 1.15 (`BitString.two_mul_min_le_expect_sub_expect_sq_signVal`), `α` is
written as the relative Hamming distance to the nearer constant: `signVal false = 1`, so
`Pr[f = 1]` is `hammingDist f (fun _ => true) / 2 ^ n`, and `log` is `log₂` as in the book.
Equivalently, the bound holds with `α` the relative distance to either constant
(`BitString.two_mul_hammingDist_div_mul_logb_inv_le_totalInfluence`). The book notes the bound
is optimal for `α` a power of `1/2` (subcubes); the tests check the conjunction of two bits. The
book states the theorem without proof; its Exercises 10.25 and 11.21 derive weaker forms.

## Main results

* `Cslib.BitString.sum_mul_logb_add_sum_min_le`: weighted edge-isoperimetric inequality on the
  Hamming cube for arbitrary nonnegative real vertex weights `w : (ι → Bool) → ℝ`.
* `Cslib.BitString.sum_card_filter_update_mem_le`: a set of the cube spans at most
  `|A| log₂ |A|` directed edges (the `{0, 1}` special case of `sum_mul_logb_add_sum_min_le`).
* `Cslib.BitString.two_mul_hammingDist_div_mul_logb_inv_le_totalInfluence`,
  `Cslib.BitString.two_mul_min_mul_logb_inv_le_totalInfluence`: the edge-isoperimetric
  inequality.

## Usage

Apply `two_mul_min_mul_logb_inv_le_totalInfluence f` to `f : (ι → Bool) → Bool` over any finite
coordinate type `ι`. Its `α` is the same minimum of relative Hamming distances as in
`two_mul_min_le_expect_sub_expect_sq_signVal`, so the two bounds compose. When the distance to
one constant `b` is known, `two_mul_hammingDist_div_mul_logb_inv_le_totalInfluence f b` gives the
bound for that distance directly; `b = true` gives the book's `Pr[f = 1]`. For a set `A` of the
cube, `sum_card_filter_update_mem_le A` bounds the directed edges inside `A`. The checked clients in
[CslibFrontierTests/BooleanAnalysisEdgeIsoperimetry.lean](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/BooleanAnalysisEdgeIsoperimetry.lean)
count the edges spanned by the square and by three of its corners, apply the inequality to a
dictator on three bits, and show it is attained by the conjunction of two bits, with `α = 1/4` and
total influence `1`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function

/-! ### An inequality of entropies -/

/-- **The splitting inequality**: `a log₂ a + b log₂ b + 2 min a b ≤ (a + b) log₂ (a + b)` for
`a, b ≥ 0`. -/
private theorem mul_logb_add_mul_logb_add_two_mul_min_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.logb 2 a + b * Real.logb 2 b + 2 * min a b ≤ (a + b) * Real.logb 2 (a + b) := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [min_comm, add_comm b a, add_comm (b * _)] using this hb ha (le_of_not_ge hab)
  rw [min_eq_left hab]
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hb' : 0 < b := ha.trans_le hab
  have h₁ : 1 ≤ Real.logb 2 (a + b) - Real.logb 2 a := by
    rw [← Real.logb_div (by positivity) ha.ne',
      Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one, le_div_iff₀ ha]
    linarith
  have h₂ : a / b ≤ Real.logb 2 (a + b) - Real.logb 2 b := by
    rw [← Real.logb_div (by positivity) hb'.ne',
      Real.le_logb_iff_rpow_le one_lt_two (by positivity), add_div, div_self hb'.ne']
    have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num)
      (div_nonneg ha.le hb'.le) ((div_le_one hb').2 hab)
    norm_num at this ⊢
    linarith
  linarith [mul_le_mul_of_nonneg_left h₁ ha.le, mul_le_mul_of_nonneg_left h₂ hb'.le,
    mul_div_cancel₀ a hb'.ne']

/-! ### Weighted and unweighted edges spanned by the cube -/

/-- Directed edge weights summed over the cube: each edge `{x, flip x i}` contributes
`min (w x) (w (flip x i))` from each endpoint. -/
private noncomputable def weightedEdges {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : (ι → Bool) → ℝ) : ℝ :=
  ∑ x, ∑ i, min (w x) (w (update x i !x i))

/-- Total vertex weight `∑ x, w x` on the cube. -/
private noncomputable def totalWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : (ι → Bool) → ℝ) : ℝ :=
  ∑ x, w x

/-- Vertex entropy sum `∑ x, w x * log₂ (w x)`. -/
private noncomputable def vertexEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : (ι → Bool) → ℝ) : ℝ :=
  ∑ x, w x * Real.logb 2 (w x)

/-- The weighted induction on the dimension, on `Fin n`. -/
private theorem weightedEdges_le_fin : ∀ (n : ℕ) (w : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ w x) →
    vertexEntropy w + weightedEdges w ≤ totalWeight w * Real.logb 2 (totalWeight w)
  | 0, w, _ => by simp [vertexEntropy, weightedEdges, totalWeight, Finset.univ_unique]
  | n + 1, w, hw => by
    set w₀ : (Fin n → Bool) → ℝ := fun y => w (Fin.cons false y)
    set w₁ : (Fin n → Bool) → ℝ := fun y => w (Fin.cons true y)
    have hedges : weightedEdges w = weightedEdges w₀ + weightedEdges w₁ +
        2 * ∑ y, min (w₀ y) (w₁ y) := by
      simp only [weightedEdges, Fin.sum_univ_cons_bool, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.update_cons_zero, Fin.cons_succ, ← Fin.cons_update, Bool.not_false, Bool.not_true,
        sum_add_distrib, w₀, w₁]
      rw [sum_congr rfl fun y _ => min_comm (w (Fin.cons true y)) (w (Fin.cons false y))]
      ring
    have hc : (∑ y, min (w₀ y) (w₁ y)) ≤ min (totalWeight w₀) (totalWeight w₁) :=
      le_min (sum_le_sum fun y _ => min_le_left _ _) (sum_le_sum fun y _ => min_le_right _ _)
    rw [hedges,
      show totalWeight w = totalWeight w₀ + totalWeight w₁ from Fin.sum_univ_cons_bool _,
      show vertexEntropy w = vertexEntropy w₀ + vertexEntropy w₁ from Fin.sum_univ_cons_bool _]
    linarith [weightedEdges_le_fin n w₀ (fun y => hw _),
      weightedEdges_le_fin n w₁ (fun y => hw _),
      mul_logb_add_mul_logb_add_two_mul_min_le (a := totalWeight w₀) (b := totalWeight w₁)
        (sum_nonneg fun _ _ => hw _) (sum_nonneg fun _ _ => hw _)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Weighted edge-isoperimetric inequality on the Hamming cube**: for any nonnegative vertex
weights `w : (ι → Bool) → ℝ`,
`∑ x, w x * log₂ (w x) + ∑ x, ∑ i, min (w x) (w (update x i (!x i)))` is at most
`(∑ x, w x) * log₂ (∑ x, w x)`. Each undirected edge `{x, update x i (!x i)}` is counted from
both endpoints. -/
theorem sum_mul_logb_add_sum_min_le (w : (ι → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x, w x * Real.logb 2 (w x)) + ∑ x, ∑ i, min (w x) (w (update x i !x i)) ≤
      (∑ x, w x) * Real.logb 2 (∑ x, w x) := by
  set e := Fintype.equivFin ι
  set E := (e.arrowCongr (Equiv.refl Bool)).symm
  have hE (y) : E y = y ∘ e := rfl
  have htot : totalWeight (w ∘ E) = totalWeight w := Fintype.sum_equiv E _ _ fun _ => rfl
  have hent : vertexEntropy (w ∘ E) = vertexEntropy w := Fintype.sum_equiv E _ _ fun _ => rfl
  have hedges : weightedEdges (w ∘ E) = weightedEdges w :=
    Fintype.sum_equiv E _ _ fun y => Fintype.sum_equiv e.symm _ _ fun j => by
      simp only [comp_apply, hE, update_comp_equiv, e.apply_symm_apply]
  change vertexEntropy w + weightedEdges w ≤ totalWeight w * Real.logb 2 (totalWeight w)
  rw [← htot, ← hent, ← hedges]
  exact weightedEdges_le_fin _ (w ∘ E) fun _ => hw _

/-- The directed edges spanned by `{g = true}`: the pairs `(x, i)` with `x` and its neighbour across
coordinate `i` both in the set. -/
private noncomputable def edges (g : (ι → Bool) → Bool) : ℝ :=
  ∑ x, ∑ i, if g x = true ∧ g (update x i !x i) = true then 1 else 0

/-- The size of `{g = true}`. -/
private noncomputable def size (g : (ι → Bool) → Bool) : ℝ :=
  ∑ x, if g x = true then 1 else 0

/-- The `{0, 1}` specialization of `sum_mul_logb_add_sum_min_le`. -/
private theorem edges_le (g : (ι → Bool) → Bool) : edges g ≤ size g * Real.logb 2 (size g) := by
  let w : (ι → Bool) → ℝ := fun x => if g x = true then 1 else 0
  have hw : ∀ x, 0 ≤ w x := fun x => by dsimp only [w]; split_ifs <;> norm_num
  have hent : ∑ x, w x * Real.logb 2 (w x) = 0 :=
    sum_eq_zero fun x _ => by dsimp only [w]; split_ifs <;> simp
  have hedges : ∑ x, ∑ i, min (w x) (w (update x i !x i)) = edges g :=
    sum_congr rfl fun x _ => sum_congr rfl fun i _ => by
      dsimp only [w]
      cases g x <;> cases g (update x i !x i) <;> norm_num
  simpa only [hent, zero_add, hedges, size, w] using sum_mul_logb_add_sum_min_le w hw

/-- **Sets of the cube span few edges**: summing over the points `x` of a set `A` of the Hamming
cube the number of neighbours of `x` in `A` gives at most `|A| log₂ |A|`. -/
theorem sum_card_filter_update_mem_le (A : Finset (ι → Bool)) :
    ∑ x ∈ A, (#{i | update x i (!x i) ∈ A} : ℝ) ≤ #A * Real.logb 2 #A := by
  simpa only [edges, size, sum_boole, decide_eq_true_eq, filter_mem_eq_inter, univ_inter, ite_and,
    sum_ite_irrel, sum_const_zero, Fintype.sum_ite_mem, ← natCast_card_filter] using
    edges_le fun x => decide (x ∈ A)

/-! ### The edge-isoperimetric inequality -/

/-- **The edge-isoperimetric inequality**, for either constant: a Boolean function read as signs
at relative Hamming distance `α` from the constant `b` has `2 α log₂ (1 / α) ≤ I[f]`, a form of
[O'Donnell, Theorem 2.39][ODonnell2014]. Here `α = Pr[f ≠ b] = Pr[f = !b]`. -/
theorem two_mul_hammingDist_div_mul_logb_inv_le_totalInfluence (f : (ι → Bool) → Bool) (b : Bool) :
    2 * ((hammingDist f (fun _ => b) : ℝ) / 2 ^ Fintype.card ι) *
        Real.logb 2 ((hammingDist f (fun _ => b) : ℝ) / 2 ^ Fintype.card ι)⁻¹ ≤
      totalInfluence (fun x => signVal (f x)) := by
  set g : (ι → Bool) → Bool := fun x => decide (f x ≠ b)
  set n := Fintype.card ι
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hdist : (hammingDist f (fun _ => b) : ℝ) = size g := by
    simp only [size, sum_boole]
    simp [g, hammingDist]
  -- The total influence counts the edges leaving `{g = true}`, from both sides.
  have hflip (x : ι → Bool) (i : ι) : (if f (update x i !x i) = f x then (0 : ℝ) else 1) =
      (if g x = true then 1 else 0) + (if g (update x i !x i) = true then 1 else 0) -
        2 * (if g x = true ∧ g (update x i !x i) = true then 1 else 0) := by
    simp only [g, decide_eq_true_eq]
    cases f x <;> cases f (update x i !x i) <;> cases b <;> norm_num
  have hI : totalInfluence (fun x => signVal (f x)) = 2 * (n * size g - edges g) / 2 ^ n := by
    simp only [totalInfluence, influence_signVal, Fintype.expect_eq_sum_div_card,
      show (Fintype.card (ι → Bool) : ℝ) = 2 ^ n by simp [n], ← sum_div]
    congr 1
    rw [show edges g = ∑ i, ∑ x,
        (if g x = true ∧ g (update x i !x i) = true then (1 : ℝ) else 0) from sum_comm]
    simp only [hflip, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      sum_update_not (F := fun y => if g y = true then (1 : ℝ) else 0), sum_const, card_univ,
      nsmul_eq_mul, size]
    ring
  rcases (show 0 ≤ size g from sum_nonneg fun _ _ => by positivity).eq_or_lt with hs | hs
  · rw [hdist, ← hs, zero_div, mul_zero, zero_mul]
    exact totalInfluence_nonneg _
  have hE := edges_le g
  rw [hI, hdist, inv_div, Real.logb_div h2.ne' hs.ne', Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one, mul_div_assoc', div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) h2.le

/-- **The edge-isoperimetric inequality**: a Boolean function read as signs with
`α = min (Pr[f = 1], Pr[f = -1])` has `2 α log₂ (1 / α) ≤ I[f]`
[O'Donnell, Theorem 2.39][ODonnell2014]. As in
`BitString.two_mul_min_le_expect_sub_expect_sq_signVal`, `α` is the relative Hamming distance to
the nearer constant. -/
theorem two_mul_min_mul_logb_inv_le_totalInfluence (f : (ι → Bool) → Bool) :
    2 * min ((hammingDist f (fun _ => false) : ℝ) / 2 ^ Fintype.card ι)
          (hammingDist f (fun _ => true) / 2 ^ Fintype.card ι) *
        Real.logb 2 (min ((hammingDist f (fun _ => false) : ℝ) / 2 ^ Fintype.card ι)
          (hammingDist f (fun _ => true) / 2 ^ Fintype.card ι))⁻¹ ≤
      totalInfluence (fun x => signVal (f x)) := by
  rcases min_choice ((hammingDist f (fun _ => false) : ℝ) / 2 ^ Fintype.card ι)
      (hammingDist f (fun _ => true) / 2 ^ Fintype.card ι) with h | h <;>
    simpa only [h] using two_mul_hammingDist_div_mul_logb_inv_le_totalInfluence f _

end Cslib.BitString
