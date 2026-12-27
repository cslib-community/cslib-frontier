/-
Copyright (c) 2026 Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.DNF.Complexity
public import CslibFrontier.Logics.Propositional.DNF.ModelCount
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.BooleanAnalysis.Concentration
import CslibFrontier.Foundations.BooleanAnalysis.Pivotal
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Influence of narrow and small DNFs

On a true input, every pivotal coordinate occurs in every satisfied term.
Thus the number of such coordinates is at most the width. For a bound in
terms of size, exponentiate the count with base two. Each term contributes
at most one in expectation, since its satisfaction probability cancels
the exponential of its number of distinct variables.

## Main results

* `totalInfluence_signVal_eq_two_mul_expect_true` and
  `totalInfluence_signVal_le_two_mul_of_forall_true` reduce influence bounds
  to the sensitivity of true inputs.
* `totalInfluence_dnf_le_two_mul` and `totalInfluence_cnf_le_two_mul` bound
  total influence by twice the width in distinct variables.
* `totalInfluence_le_two_mul_minWidth` and `sum_fourierCoeff_sq_le_of_minWidth`
  give the width and spectral bounds.
* `totalInfluence_le_two_mul_logb_minSize` bounds influence by twice the
  base-two logarithm of one plus the minimum number of terms.

## References

* [R. B. Boppana, *The average sensitivity of bounded-depth circuits*][Boppana1997]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Proposition 4.7,
  Corollary 4.8 and Theorem 4.20, pp. 95, 99–100.
-/

public section

namespace Cslib.BitString

open Logic.PL Finset Function
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

private def pivots (φ : DNF ι) (x : ι → Bool) : Finset ι :=
  {i | φ.eval x = true ∧ φ.eval (update x i (!x i)) ≠ true}

private theorem card_pivots_le {φ : DNF ι} {t : Term ι} (ht : t ∈ φ)
    {x : ι → Bool} (he : t.eval x = true) :
    #(pivots φ x) ≤ t.varWidth := by
  refine card_le_card fun i hi => ?_
  by_contra h
  have hne : ∀ l ∈ t, l.1 ≠ i := fun l hl hli =>
    h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, hli⟩))
  exact (mem_filter.mp hi).2.2 ((DNF.eval_eq_true_iff _ _).mpr
    ⟨t, ht, (Term.eval_update_of_forall_ne hne x _).trans he⟩)

/-- **Boundary-edge symmetry**: the total influence of a Boolean function equals twice the
expected sensitivity restricted to `1`-inputs (`f x = true`), because flipping a sensitive bit
bijects `(true, false)` boundary edges with `(false, true)` boundary edges. -/
theorem totalInfluence_signVal_eq_two_mul_expect_true (f : (ι → Bool) → Bool) :
    totalInfluence (fun x => signVal (f x)) =
      2 * 𝔼 x, if f x = true then (#{i | f (update x i (!x i)) ≠ f x} : ℝ) else 0 := by
  rw [totalInfluence_signVal_eq_two_mul_expect_pivotal f true]
  apply congrArg (fun a : ℝ => 2 * a)
  refine expect_congr rfl fun x _ => ?_
  cases f x <;> simp

/-- If every `1`-input of `f` has at most `w` sensitive coordinates, then `I[f] ≤ 2 * w`. -/
theorem totalInfluence_signVal_le_two_mul_of_forall_true (f : (ι → Bool) → Bool) {w : ℕ}
    (hw : ∀ x, f x = true → #{i | f (update x i (!x i)) ≠ f x} ≤ w) :
    totalInfluence (fun x => signVal (f x)) ≤ 2 * (w : ℝ) := by
  rw [totalInfluence_signVal_eq_two_mul_expect_true]
  refine mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun x _ => ?_) zero_le_two
  split_ifs with hx
  · exact_mod_cast hw x hx
  · exact Nat.cast_nonneg w

/-- **Boppana (1997) `w`-DNF total influence bound**: every formula in disjunctive normal form
whose terms each mention at most `w` distinct variables has total influence at most `2 * w`
[Boppana1997], [ODonnell2014, Proposition 4.7]. -/
theorem totalInfluence_dnf_le_two_mul (φ : Logic.PL.DNF ι) {w : ℕ}
    (hw : ∀ t ∈ φ, t.varWidth ≤ w) :
    totalInfluence (fun x : ι → Bool => signVal (φ.eval x)) ≤ 2 * (w : ℝ) := by
  refine totalInfluence_signVal_le_two_mul_of_forall_true (fun x => φ.eval x) fun x hx => ?_
  obtain ⟨t, htφ, htx⟩ := (Logic.PL.DNF.eval_eq_true_iff x φ).1 hx
  simpa only [pivots, hx, true_and] using (card_pivots_le htφ htx).trans (hw t htφ)

/-- **Dual `w`-CNF total influence bound**: every formula in conjunctive normal form whose clauses
each mention at most `w` distinct variables has total influence at most `2 * w` [Boppana1997],
[ODonnell2014, Proposition 4.7]. -/
theorem totalInfluence_cnf_le_two_mul (φ : Logic.PL.CNF ι) {w : ℕ}
    (hw : ∀ c ∈ φ, Logic.PL.Term.varWidth c ≤ w) :
    totalInfluence (fun x : ι → Bool => signVal (φ.eval x)) ≤ 2 * (w : ℝ) := by
  have h : ∀ t ∈ φ.negate, t.varWidth ≤ w := by
    intro t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
    simpa only [Logic.PL.Term.varWidth, Logic.PL.Clause.map_fst_negate] using hw c hc
  simpa only [totalInfluence_signVal, Logic.PL.CNF.eval_negate, ne_eq, Bool.not_inj_iff]
    using totalInfluence_dnf_le_two_mul φ.negate h

/-- **Proposition 4.7** [O'Donnell][ODonnell2014]. The total influence of a
Boolean function is at most twice its minimum DNF width. -/
theorem totalInfluence_le_two_mul_minWidth (f : BooleanFunction n) :
    totalInfluence (fun x => signVal (f x)) ≤ 2 * DNF.minWidth f := by
  obtain ⟨φ, hf, hw, -⟩ := DNF.minWidth_le_iff.mp (le_refl (DNF.minWidth f))
  have hb : totalInfluence (fun x => signVal (φ.eval x)) ≤ 2 * (DNF.minWidth f : ℝ) :=
    totalInfluence_dnf_le_two_mul φ fun t ht =>
      (List.toFinset_card_le _).trans ((List.length_map _).trans_le (DNF.width_le_iff.mp hw t ht))
  simpa only [hf] using hb

/-- **Corollary 4.8** [O'Donnell][ODonnell2014]. The Fourier weight above
degree `2w/ε` is at most `ε` for a function with DNF width at most `w`. -/
theorem sum_fourierCoeff_sq_le_of_minWidth {f : BooleanFunction n} {w : ℕ}
    (hw : DNF.minWidth f ≤ w) {ε : ℝ} (hε : 0 < ε) :
    ∑ S with ⌊2 * (w : ℝ) / ε⌋₊ < #S, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ ε := by
  refine sum_fourierCoeff_sq_le_of_totalInfluence_le
    ((totalInfluence_le_two_mul_minWidth f).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) zero_le_two)) ?_
  rw [mul_comm ε, ← div_le_iff₀ hε]
  exact (Nat.lt_floor_add_one _).le

private theorem expect_weight_le (t : Term ι) :
    (𝔼 x : ι → Bool, if t.eval x then (2 : ℝ) ^ t.varWidth else 0) ≤ 1 := by
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    div_le_iff₀ (by positivity), one_mul]
  have h : (#{x : ι → Bool | t.eval x = true} : ℝ) ≤ 2 ^ (Fintype.card ι - t.varWidth) := by
    exact_mod_cast Term.card_filter_eval_le t
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2 : ℝ) ^ t.varWidth)).trans_eq ?_
  rw [← pow_add, Nat.sub_add_cancel (show t.varWidth ≤ Fintype.card ι from card_le_univ _)]

private theorem expect_pow_pivots_le (φ : DNF ι) :
    (𝔼 x, (2 : ℝ) ^ #(pivots φ x)) ≤ φ.length + 1 := by
  let weight := fun (x : ι → Bool) (t : Term ι) => if t.eval x then (2 : ℝ) ^ t.varWidth else 0
  have h (x : ι → Bool) : (2 : ℝ) ^ #(pivots φ x) ≤ (∑ t ∈ φ.toFinset, weight x t) + 1 := by
    have hn (t : Term ι) : 0 ≤ weight x t := by
      unfold weight
      split <;> positivity
    by_cases hx : φ.eval x = true
    · obtain ⟨t, ht, he⟩ := (DNF.eval_eq_true_iff _ _).mp hx
      have hw : (2 : ℝ) ^ #(pivots φ x) ≤ weight x t := by
        simp only [weight, ite_eq_left he]
        exact pow_le_pow_right₀ one_le_two (card_pivots_le ht he)
      exact hw.trans ((single_le_sum (fun s _ => hn s) (List.mem_toFinset.mpr ht)).trans
        (le_add_of_nonneg_right zero_le_one))
    · simpa [pivots, hx] using sum_nonneg (s := φ.toFinset) (fun t _ => hn t)
  refine (expect_le_expect fun x _ => h x).trans ?_
  rw [expect_add_distrib, expect_sum_comm, Fintype.expect_const]
  have hs := sum_le_sum (s := φ.toFinset) fun t _ => expect_weight_le t
  rw [sum_const, nsmul_eq_mul, mul_one] at hs
  exact add_le_add_left (hs.trans (Nat.cast_le.mpr (List.toFinset_card_le φ))) _

/-- **Theorem 4.20** [O'Donnell][ODonnell2014]. The logarithmic size bound
with explicit constants, also valid for the empty DNF. -/
theorem totalInfluence_le_two_mul_logb_minSize (f : BooleanFunction n) :
    totalInfluence (fun x => signVal (f x)) ≤ 2 * Real.logb 2 (DNF.minSize f + 1) := by
  obtain ⟨φ, hf, hs, -⟩ := DNF.minSize_le_iff.mp (le_refl (DNF.minSize f))
  let M := (DNF.minSize f : ℝ) + 1
  have hm : 0 < M := by
    unfold M
    positivity
  have he : (𝔼 x, (2 : ℝ) ^ #(pivots φ x)) ≤ M :=
    (expect_pow_pivots_le φ).trans (add_le_add_left (Nat.cast_le.mpr hs) _)
  have h (x : BitString n) :
      (#(pivots φ x) : ℝ) * Real.log 2 - Real.log M ≤ 2 ^ #(pivots φ x) / M - 1 := by
    rw [← Real.log_pow, ← Real.log_div (by positivity) hm.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have ha := expect_le_expect (s := univ) fun x _ => h x
  rw [expect_sub_distrib, ← expect_mul, Fintype.expect_const, expect_sub_distrib,
    ← expect_div, Fintype.expect_const] at ha
  rw [totalInfluence_signVal_eq_two_mul_expect_pivotal f true, Real.logb]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  simp only [← hf]
  exact sub_nonpos.mp (ha.trans (sub_nonpos.mpr ((div_le_one hm).mpr he)))

end Cslib.BitString
