/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.SupportGrowth.Basic
import CslibFrontier.Foundations.BooleanAnalysis.Mobius

/-!
# Real multilinear polynomials: monomials, derivatives and restrictions

A real multilinear polynomial on the cube `ι → Bool` has one coefficient for each set of
variables (`Cslib.BitString.Multilinear`). Its mixed partial derivative `∂_W Q` by a set `W` of
variables is again a function on the cube (`Cslib.BitString.Multilinear.deriv`), and setting the
variables outside `T` to `0` is `Cslib.BitString.Multilinear.restrict`. Every function of degree
at most `k` is the evaluation of a multilinear polynomial whose monomials have at most `k`
variables (`Cslib.BitString.Multilinear.exists_eval_eq`), its Möbius coefficients.

This is Lemma 3.1(a,b) of [AnthropicCryptoNotes2026OrProbabilisticDegree]: a derivative by `W` has
degree at most `k` when every monomial containing `W` has at most `#W + k` variables, it is nonzero
somewhere when some monomial contains `W`, and differentiating by further variables `V` stays inside
the cylinder along `V`.

## Main definitions

* `Cslib.BitString.Multilinear`, with `eval`, `monomials`, `deriv` and `restrict`.

## Main results

* `Cslib.BitString.Multilinear.exists_eval_eq`: passing to the multilinear polynomial does not
  increase the degree.
* `Cslib.BitString.Multilinear.deriv_mem_lowDegree`: **Lemma 3.1(a)**, the degree of a derivative.
* `Cslib.BitString.Multilinear.support_deriv_nonempty`: **Lemma 3.1(a)**, a derivative by a
  subset of a monomial is nonzero somewhere.
* `Cslib.BitString.Multilinear.support_deriv_union`: **Lemma 3.1(b)**.

## References

* [Claude (Anthropic crypto-notes 000209), *The probabilistic degree of OR over the reals is
  logarithmic*, Section 3][AnthropicCryptoNotes2026OrProbabilisticDegree]
-/

public section

namespace Cslib.BitString

open Finset Function

/-- A real multilinear polynomial on the cube `ι → Bool`, with one coefficient for each set of
variables. -/
structure Multilinear (ι : Type*) where
  /-- The coefficient of the monomial of each set of variables. -/
  coeff : Finset ι → ℝ

namespace Multilinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

variable (Q : Multilinear ι) {S T W : Finset ι}

/-- The value of a multilinear polynomial at a point of the cube. -/
@[expose] noncomputable def eval (x : ι → Bool) : ℝ :=
  ∑ S, Q.coeff S * monomial ℝ S x

/-- The sets of variables whose monomials have a nonzero coefficient. -/
@[expose] noncomputable def monomials : Finset (Finset ι) :=
  open Classical in {S | Q.coeff S ≠ 0}

/-- The mixed partial derivative `∂_W Q`, as a function on the cube. -/
@[expose] noncomputable def deriv (W : Finset ι) (x : ι → Bool) : ℝ :=
  ∑ S with W ⊆ S, Q.coeff S * monomial ℝ (S \ W) x

/-- Set the variables outside `T` to `0`. -/
@[expose] def restrict (T : Finset ι) : Multilinear ι :=
  ⟨fun S => if S ⊆ T then Q.coeff S else 0⟩

@[simp]
theorem deriv_empty : Q.deriv ∅ = Q.eval := by
  ext x
  simp [deriv, eval]

/-- Differentiating by one more variable `i` is the difference of the values at `i = 1` and
`i = 0`. -/
theorem deriv_insert {i : ι} (hi : i ∉ W) (x : ι → Bool) :
    Q.deriv (insert i W) x = Q.deriv W (update x i true) - Q.deriv W (update x i false) := by
  simp only [deriv, sum_filter, ← sum_sub_distrib, monomial_apply, insert_subset_iff]
  refine sum_congr rfl fun S _ => ?_
  have value (b : Bool) : (∀ j ∈ S \ W, update x i b j = true) ↔
      (i ∈ S → b = true) ∧ ∀ j ∈ S \ insert i W, x j = true := by
    simp only [update_apply, mem_sdiff, mem_insert]
    grind
  simp only [value]
  generalize S \ insert i W = V
  by_cases h : i ∈ S <;> simp [h]

/-- The derivative by `S` at the all-false point is the coefficient of `S`. -/
theorem deriv_false (S : Finset ι) : Q.deriv S (fun _ => false) = Q.coeff S := by
  rw [deriv, sum_eq_single_of_mem S (by simp)]
  · simp [monomial]
  intro S' hS' ne
  obtain ⟨i, hi⟩ : (S' \ S).Nonempty :=
    sdiff_nonempty.2 fun h => ne (h.antisymm (mem_filter.1 hS').2)
  have hz : monomial ℝ (S' \ S) (fun _ => false) = 0 := by
    rw [monomial_apply]
    exact ite_eq_right fun h => absurd (h i hi) (by simp)
  rw [hz, mul_zero]

/-- The value at the indicator of `T` is the sum of the coefficients of the subsets of `T`. -/
theorem eval_indicator (T : Finset ι) :
    Q.eval (fun i => decide (i ∈ T)) = ∑ S with S ⊆ T, Q.coeff S := by
  simp only [eval, monomial_apply, decide_eq_true_eq, mul_ite, mul_one, mul_zero, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> grind

/-- Restricting to `T` evaluates at the point with the variables outside `T` set to `0`. -/
theorem eval_restrict (T : Finset ι) (x : ι → Bool) :
    (Q.restrict T).eval x = Q.eval fun i => decide (i ∈ T) && x i := by
  refine sum_congr rfl fun S _ => ?_
  simp only [restrict, monomial_apply, Bool.and_eq_true, decide_eq_true_eq]
  grind

variable {Q}

omit [Fintype ι] [DecidableEq ι] in
theorem mem_monomials [Fintype ι] : S ∈ Q.monomials ↔ Q.coeff S ≠ 0 := by
  classical
  simp [monomials]

theorem mem_monomials_restrict : S ∈ (Q.restrict T).monomials ↔ S ⊆ T ∧ S ∈ Q.monomials := by
  simp [mem_monomials, restrict]

omit [DecidableEq ι] in
theorem empty_mem_monomials (h : Q.eval (fun _ => false) ≠ 0) : ∅ ∈ Q.monomials := by
  classical
  rwa [mem_monomials, ← deriv_false, deriv_empty]

omit [DecidableEq ι] in
/-- Passing to the multilinear polynomial does not increase the degree: a function of degree at
most `k` is the evaluation of a multilinear polynomial whose monomials have at most `k`
variables. -/
theorem exists_eval_eq {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι k) :
    ∃ Q : Multilinear ι, (∀ S ∈ Q.monomials, #S ≤ k) ∧ Q.eval = f := by
  classical
  refine ⟨⟨subsetMobius fun T => f fun i => decide (i ∈ T)⟩, fun S hS => ?_, ?_⟩
  · by_contra! h
    exact mem_monomials.1 hS (subsetMobius_eq_zero_of_mem_lowDegree hf h)
  · conv_rhs => rw [eq_sum_subsetMobius_smul_monomial f]
    ext x
    simp only [eval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **Lemma 3.1(a)**, as a bound on the degree of a derivative: if every monomial containing `W`
has at most `#W + k` variables, then `∂_W Q` has degree at most `k`. -/
theorem deriv_mem_lowDegree (h : ∀ S ∈ Q.monomials, W ⊆ S → #S ≤ #W + k) :
    Q.deriv W ∈ lowDegree ℝ ι k := by
  have hsum : Q.deriv W = ∑ S with W ⊆ S, Q.coeff S • monomial ℝ (S \ W) := by
    ext x
    simp only [deriv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  refine Submodule.sum_mem _ fun S hS => ?_
  by_cases zero : Q.coeff S = 0
  · simp [zero]
  · have sub : W ⊆ S := (mem_filter.1 hS).2
    have := h S (mem_monomials.2 zero) sub
    have := card_sdiff_add_card_eq_card sub
    exact Submodule.smul_mem _ _ (monomial_mem_lowDegree (by omega))

omit [DecidableEq ι] in
/-- A multilinear polynomial whose monomials have at most `k` variables has degree at most `k`. -/
theorem eval_mem_lowDegree (h : ∀ S ∈ Q.monomials, #S ≤ k) : Q.eval ∈ lowDegree ℝ ι k := by
  classical
  rw [← deriv_empty]
  exact deriv_mem_lowDegree fun S hS _ => by simpa using h S hS

/-- **Lemma 3.1(b).** Differentiating by further variables `V` stays inside the cylinder along
`V`. -/
theorem support_deriv_union (Q : Multilinear ι) (V W : Finset ι) :
    support (Q.deriv (V ∪ W)) ⊆ cylinder (support (Q.deriv W)) V := by
  induction V using Finset.induction_on with
  | empty => simp
  | insert i V _ ih =>
    intro x hx
    obtain ⟨b, hb⟩ : ∃ b, Q.deriv (V ∪ W) (update x i b) ≠ 0 := by
      rw [insert_union, mem_support] at hx
      by_cases hi : i ∈ V ∪ W
      · exact ⟨x i, by rwa [update_eq_self, ← insert_eq_of_mem hi]⟩
      · by_contra! zero
        simp [deriv_insert Q hi, zero] at hx
    obtain ⟨y, hy, agree⟩ := ih hb
    refine ⟨y, hy, fun j hj => ?_⟩
    rw [mem_insert, not_or] at hj
    rw [agree j hj.2, update_of_ne hj.1]

/-- **Lemma 3.1(a)**, as a criterion for a derivative to be nonzero: the derivative by a subset
of a monomial is nonzero somewhere. -/
theorem support_deriv_nonempty (hS : S ∈ Q.monomials) (hW : W ⊆ S) :
    (support (Q.deriv W)).Nonempty := by
  have : (fun _ => false) ∈ support (Q.deriv (S ∪ W)) := by
    rwa [union_eq_left.2 hW, mem_support, deriv_false, ← mem_monomials]
  obtain ⟨y, hy, -⟩ := Q.support_deriv_union S W this
  exact ⟨y, hy⟩

/-- A derivative that is nonzero somewhere comes from a monomial. -/
theorem exists_monomial_of_deriv_ne_zero {x : ι → Bool} (h : Q.deriv W x ≠ 0) :
    ∃ S ∈ Q.monomials, W ⊆ S := by
  obtain ⟨S, hS, ne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨S, mem_monomials.2 (left_ne_zero_of_mul ne), (mem_filter.1 hS).2⟩

end Multilinear

end Cslib.BitString
