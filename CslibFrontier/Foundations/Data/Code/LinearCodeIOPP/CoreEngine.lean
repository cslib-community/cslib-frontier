/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete-Jensen collinearity engine for linear-code proximity gaps

Provides the shared algebraic-combinatorial core driving both the positive weighted Mutual
Correlated Agreement theorems and the universal relaxed correlated-agreement ceiling, together
with shared Lagrange biorthogonality and polynomial evaluation-moment helpers:

1. Global convexity of the truncated falling factorial `fallingMax k x = ∏_{j < k} max 0 (x - j)`,
   the scaled falling-factorial lower bound `fallingMax_scaled_lower_bound`, and the discrete
   Jensen inequality `jensen_choose_sum` for coordinatewise binomial counts `∑_i C(g i, k)`.
2. Double-counting of shared curve-agreement counts (`sum_sharedAgree_powersetCard`), average
   coordinate agreement (`weighted_avg_agree_le`), and `powersetCard` extension counting
   (`sum_powersetCard_extensions`).
3. Coordinatewise Lagrange codeword-tuple interpolation (`lagrangeCodeTuple`), biorthogonal
   Lagrange basis identities (`lagrange_biorthog_basis`), polynomial moment expansion
   (`sum_mul_poly_eval_eq_sum_coeff`), the `(r + 2)`-point Lagrange collinearity criterion
   (`collinear_of_shared_agree_gt`), and the weighted double-counting upgrade to weighted
   correlated agreement (`corrAgreeWt_of_collinear_subset`, `corrAgreeWt_of_good_extensions`).

## Main definitions

* `Cslib.Code.LinearCodeIOPP.fallingMax`: truncated falling factorial `∏_{j < k} max 0 (x - j)`.
* `Cslib.Code.LinearCodeIOPP.lagrangeCodeTuple`: Lagrange codeword-valued polynomial interpolant
  on a finite node set `R ⊆ F`.

## Main results

* `Cslib.Code.LinearCodeIOPP.fallingMax_convexOn`, `Cslib.Code.LinearCodeIOPP.fallingMax_natCast`,
  `Cslib.Code.LinearCodeIOPP.fallingMax_scaled_lower_bound`,
  `Cslib.Code.LinearCodeIOPP.jensen_choose_sum`: global convexity of truncated falling factorials
  and discrete Jensen averaging for binomial counts.
* `Cslib.Code.LinearCodeIOPP.sum_sharedAgree_powersetCard`,
  `Cslib.Code.LinearCodeIOPP.weighted_avg_agree_le`,
  `Cslib.Code.LinearCodeIOPP.sum_powersetCard_extensions`: double-counting identities for shared
  curve-agreement sets across `k`-subsets of challenges.
* `Cslib.Code.LinearCodeIOPP.lagrange_biorthog_basis`,
  `Cslib.Code.LinearCodeIOPP.sum_mul_poly_eval_eq_sum_coeff`: shared Lagrange biorthogonality and
  polynomial evaluation-moment identities.
* `Cslib.Code.LinearCodeIOPP.collinear_of_shared_agree_gt`,
  `Cslib.Code.LinearCodeIOPP.corrAgreeWt_of_collinear_subset`,
  `Cslib.Code.LinearCodeIOPP.corrAgreeWt_of_good_extensions`: `(r + 2)`-tuple Lagrange
  collinearity and weighted correlated agreement upgrade.
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Product monotonicity for nonnegative real functions on a `Finset`. -/
theorem prod_le_prod_nonneg {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  Finset.prod_le_prod₀ hf hfg

/-- Coefficient of a finite sum of polynomials. -/
theorem poly_finset_sum_coeff {F α : Type*} [Semiring F] (s : Finset α)
    (f : α → Polynomial F) (k : ℕ) :
    (∑ a ∈ s, f a).coeff k = ∑ a ∈ s, (f a).coeff k :=
  map_sum (Polynomial.lcoeff F k) f s

/-- Evaluation of a finite sum of polynomials. -/
theorem poly_eval_finset_sum {F α : Type*} [CommSemiring F] (s : Finset α)
    (f : α → Polynomial F) (x : F) :
    (∑ a ∈ s, f a).eval x = ∑ a ∈ s, (f a).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- Every point on a curve spanned by codewords of `C` lies in `C`. -/
theorem curveEval_mem_of_mem {F ι : Type*} [Field F] {C : Submodule F (ι → F)} {r : ℕ}
    {v : Fin (r + 1) → ι → F} (hv : ∀ j, v j ∈ C) (β : F) :
    curveEval v β ∈ C := by
  have heq : curveEval v β = ∑ j : Fin (r + 1), (β ^ (j : ℕ)) • v j := by
    ext i
    simp only [curveEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact C.sum_mem (fun j _ => C.smul_mem _ (hv j))

/-- Multiplying a polynomial of degree `< k` by `X ^ m` yields a polynomial of degree `< k + m`. -/
theorem degree_mul_X_pow_lt {F : Type*} [Field F] {p : Polynomial F} {k m : ℕ}
    (hp : p.degree < (k : WithBot ℕ)) :
    (p * Polynomial.X ^ m).degree < ((k + m : ℕ) : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_mul_le p _) ?_
  cases hpd : p.degree with
  | bot =>
    rw [WithBot.bot_add]
    exact WithBot.bot_lt_coe _
  | coe d =>
    rw [hpd] at hp
    have hd : d < k := WithBot.coe_lt_coe.mp hp
    have h2 : (Polynomial.X ^ m : Polynomial F).degree ≤ (m : ℕ) := Polynomial.degree_X_pow_le m
    calc (d : WithBot ℕ) + (Polynomial.X ^ m : Polynomial F).degree
        ≤ (d : WithBot ℕ) + (m : ℕ) := add_le_add_right h2 _
      _ < ((k + m : ℕ) : WithBot ℕ) := by
          have hlt : d + m < k + m := by omega
          exact_mod_cast hlt

/-- Biorthogonality of Lagrange basis polynomial coefficients against monomial powers on an
injective `k`-point node set `R`. -/
theorem lagrange_biorthog_basis {F ι : Type*} [Field F] [DecidableEq ι]
    {k : ℕ} {R : Finset ι} (hR : R.card = k) {α : ι → F} (hα : Set.InjOn α R)
    (s m : Fin k) :
    ∑ i ∈ R, (Lagrange.basis R α i).coeff (s : ℕ) * (α i) ^ (m : ℕ) =
      if s = m then 1 else 0 := by
  have hXm_deg : (Polynomial.X ^ (m : ℕ) : Polynomial F).degree < R.card := by
    rw [hR]
    exact lt_of_le_of_lt (Polynomial.degree_X_pow_le _) (WithBot.coe_lt_coe.mpr m.isLt)
  have hinterp := Lagrange.eq_interpolate (s := R) (v := α) hα hXm_deg
  have hcoeff := congr_arg (fun Q : Polynomial F => Q.coeff (s : ℕ)) hinterp
  rw [Polynomial.coeff_X_pow, Lagrange.interpolate_apply, poly_finset_sum_coeff] at hcoeff
  have hsum_eq :
      ∑ i ∈ R, (Lagrange.basis R α i).coeff (s : ℕ) * (α i) ^ (m : ℕ) =
        ∑ i ∈ R, (Polynomial.C ((Polynomial.X ^ (m : ℕ) : Polynomial F).eval (α i)) *
          Lagrange.basis R α i).coeff (s : ℕ) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_C_mul, mul_comm]
  rw [hsum_eq, ← hcoeff]
  by_cases hsm : s = m
  · subst hsm
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · have hne : (s : ℕ) ≠ (m : ℕ) := Fin.val_ne_of_ne hsm
    rw [ite_eq_right hne, ite_eq_right hsm]

/-- Expanding a weighted polynomial evaluation sum `∑ i, μ i * P.eval (α i)` in terms of the
weighted power moments `∑ i, μ i * (α i)^m` for `P.natDegree < k`. -/
theorem sum_mul_poly_eval_eq_sum_coeff {F ι : Type*} [CommSemiring F] [Fintype ι]
    {k : ℕ} (μ α : ι → F) (P : Polynomial F) (hP : P.natDegree < k) :
    ∑ i : ι, μ i * P.eval (α i) =
      ∑ m : Fin k, P.coeff (m : ℕ) * ∑ i : ι, μ i * (α i) ^ (m : ℕ) := by
  have hP_exp : ∀ x : F, P.eval x = ∑ m : Fin k, P.coeff (m : ℕ) * x ^ (m : ℕ) := fun x => by
    rw [Polynomial.eval_eq_sum_range' hP, ← Fin.sum_univ_eq_sum_range]
  calc ∑ i : ι, μ i * P.eval (α i)
      = ∑ i : ι, ∑ m : Fin k, P.coeff (m : ℕ) * (μ i * (α i) ^ (m : ℕ)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hP_exp (α i), Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
    _ = ∑ m : Fin k, P.coeff (m : ℕ) * ∑ i : ι, μ i * (α i) ^ (m : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun _ _ => by rw [Finset.mul_sum])

/-- Truncated falling-factorial function `x ↦ ∏_{j < k} max 0 (x - j)`. -/
@[expose] def fallingMax (k : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.range k, max (0 : ℝ) (x - (j : ℝ))

/-- `fallingMax k x` is everywhere nonnegative. -/
theorem fallingMax_nonneg (k : ℕ) (x : ℝ) : 0 ≤ fallingMax k x :=
  Finset.prod_nonneg (fun _ _ => le_max_left _ _)

/-- `fallingMax k` is monotone nondecreasing on `ℝ`. -/
theorem fallingMax_mono (k : ℕ) : Monotone (fallingMax k) := by
  intro x y hxy
  unfold fallingMax
  exact prod_le_prod_nonneg (fun _ _ => le_max_left _ _)
    (fun _ _ => max_le_max_left 0 (by linarith))

private lemma convexOn_mul_of_nonneg_mono {g h : ℝ → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hgm : Monotone g) (hhm : Monotone h)
    (hgc : ConvexOn ℝ Set.univ g) (hhc : ConvexOn ℝ Set.univ h) :
    ConvexOn ℝ Set.univ (fun x => g x * h x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : g (a * x + b * y) ≤ a * g x + b * g y := by
    simpa only [smul_eq_mul] using hgc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have h2 : h (a * x + b * y) ≤ a * h x + b * h y := by
    simpa only [smul_eq_mul] using hhc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hcheb : 0 ≤ (g x - g y) * (h x - h y) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hgm hxy)) (sub_nonpos.mpr (hhm hxy))
    · exact mul_nonneg (sub_nonneg.mpr (hgm hyx)) (sub_nonneg.mpr (hhm hyx))
  have hprod : g (a * x + b * y) * h (a * x + b * y) ≤
      (a * g x + b * g y) * (a * h x + b * h y) :=
    mul_le_mul h1 h2 (hh0 _) (add_nonneg (mul_nonneg ha (hg0 x)) (mul_nonneg hb (hg0 y)))
  have hexp : (a * g x + b * g y) * (a * h x + b * h y) ≤
      a * (g x * h x) + b * (g y * h y) := by
    have hdiff : a * (g x * h x) + b * (g y * h y) -
        (a * g x + b * g y) * (a * h x + b * h y) =
        a * b * ((g x - g y) * (h x - h y)) := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]
      ring
    linarith [mul_nonneg (mul_nonneg ha hb) hcheb]
  simpa only [smul_eq_mul] using le_trans hprod hexp

private lemma convexOn_max_sub (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => max (0 : ℝ) (x - c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine max_le ?_ ?_
  · exact add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))
  · have hx : x - c ≤ max 0 (x - c) := le_max_right _ _
    have hy : y - c ≤ max 0 (y - c) := le_max_right _ _
    have hlin : a * x + b * y - c = a * (x - c) + b * (y - c) := by
      calc a * x + b * y - c = a * x + b * y - (a + b) * c := by rw [hab, one_mul]
        _ = a * (x - c) + b * (y - c) := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- `fallingMax k` is globally convex on `ℝ`. -/
theorem fallingMax_convexOn (k : ℕ) : ConvexOn ℝ Set.univ (fallingMax k) := by
  induction k with
  | zero =>
    have : fallingMax 0 = fun _ => (1 : ℝ) := by
      ext x
      simp only [fallingMax, Finset.range_zero, Finset.prod_empty]
    rw [this]
    exact convexOn_const (1 : ℝ) convex_univ
  | succ k ih =>
    have hfun : fallingMax (k + 1) = fun x => fallingMax k x * max (0 : ℝ) (x - (k : ℝ)) := by
      ext x
      simp only [fallingMax, Finset.prod_range_succ]
    rw [hfun]
    exact convexOn_mul_of_nonneg_mono
      (fallingMax_nonneg k) (fun _ => le_max_left _ _)
      (fallingMax_mono k) (fun _ _ hxy => max_le_max_left 0 (by linarith))
      ih (convexOn_max_sub (k : ℝ))

/-- On natural numbers `m ≥ k`, `fallingMax k m = ∏_{j < k} (m - j)`. -/
theorem fallingMax_natCast_eq_prod {k m : ℕ} (hkm : k ≤ m) :
    fallingMax k (m : ℝ) = ∏ j ∈ Finset.range k, ((m : ℝ) - (j : ℝ)) := by
  unfold fallingMax
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hjm : (j : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast le_trans (le_of_lt (Finset.mem_range.mp hj)) hkm
  exact max_eq_right (by linarith)

/-- On natural numbers `m`, `fallingMax k m = k! * C(m, k)`. -/
theorem fallingMax_natCast (k m : ℕ) :
    fallingMax k (m : ℝ) = ((Nat.factorial k : ℕ) : ℝ) * ((Nat.choose m k : ℕ) : ℝ) := by
  by_cases hkm : k ≤ m
  · have hprod : fallingMax k (m : ℝ) = ∏ j ∈ Finset.range k, ((m - j : ℕ) : ℝ) := by
      rw [fallingMax_natCast_eq_prod hkm]
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hjm : j ≤ m := le_trans (le_of_lt (Finset.mem_range.mp hj)) hkm
      exact (Nat.cast_sub hjm).symm
    rw [hprod, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  · have hmlt : m < k := Nat.lt_of_not_ge hkm
    have hzero : fallingMax k (m : ℝ) = 0 := by
      unfold fallingMax
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hmlt) ?_
      simp only [sub_self, max_self]
    rw [hzero, Nat.choose_eq_zero_of_lt hmlt, Nat.cast_zero, mul_zero]

/-- Discrete Jensen inequality for binomial counts `∑_{i ∈ ι} C(g i, k)`. -/
theorem jensen_choose_sum {ι : Type*} [Fintype ι] (hn : 0 < Fintype.card ι)
    (k : ℕ) (g : ι → ℕ) (μ : ℝ) (hμ : μ ≤ (∑ i : ι, (g i : ℝ)) / (Fintype.card ι : ℝ)) :
    (Fintype.card ι : ℝ) * fallingMax k μ ≤
      ((Nat.factorial k : ℕ) : ℝ) * (∑ i : ι, ((Nat.choose (g i) k : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hn
  have hconv := (fallingMax_convexOn k).map_sum_le
    (t := (Finset.univ : Finset ι))
    (w := fun _ => (1 : ℝ) / (Fintype.card ι : ℝ))
    (p := fun i => (g i : ℝ))
    (fun _ _ => by positivity)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hn_pos.ne'])
    (fun _ _ => Set.mem_univ _)
  have havg : ∑ i : ι, ((1 : ℝ) / (Fintype.card ι : ℝ)) • (g i : ℝ) =
      (∑ i : ι, (g i : ℝ)) / (Fintype.card ι : ℝ) := by
    simp only [smul_eq_mul, one_div]
    rw [← Finset.mul_sum, inv_mul_eq_div]
  have hstep1 : fallingMax k μ ≤
      ∑ i : ι, ((1 : ℝ) / (Fintype.card ι : ℝ)) * fallingMax k (g i : ℝ) := by
    calc fallingMax k μ
        ≤ fallingMax k ((∑ i : ι, (g i : ℝ)) / (Fintype.card ι : ℝ)) := fallingMax_mono k hμ
      _ = fallingMax k (∑ i : ι, ((1 : ℝ) / (Fintype.card ι : ℝ)) • (g i : ℝ)) := by rw [havg]
      _ ≤ ∑ i : ι, ((1 : ℝ) / (Fintype.card ι : ℝ)) • fallingMax k (g i : ℝ) := hconv
      _ = ∑ i : ι, ((1 : ℝ) / (Fintype.card ι : ℝ)) * fallingMax k (g i : ℝ) := by
          simp only [smul_eq_mul]
  have hstep2 : (Fintype.card ι : ℝ) * fallingMax k μ ≤ ∑ i : ι, fallingMax k (g i : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hstep1 hn_pos.le
    rw [Finset.mul_sum] at hmul
    refine le_trans hmul (le_of_eq (Finset.sum_congr rfl (fun _ _ => ?_)))
    field_simp [hn_pos.ne']
  calc (Fintype.card ι : ℝ) * fallingMax k μ
      ≤ ∑ i : ι, fallingMax k (g i : ℝ) := hstep2
    _ = ∑ i : ι, ((Nat.factorial k : ℕ) : ℝ) * ((Nat.choose (g i) k : ℕ) : ℝ) :=
        Finset.sum_congr rfl (fun i _ => fallingMax_natCast k (g i))
    _ = ((Nat.factorial k : ℕ) : ℝ) * (∑ i : ι, ((Nat.choose (g i) k : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]

/-- Bernoulli-type lower bound `(a - x)^k ≥ a^k - k * x` for `0 ≤ x ≤ a ≤ 1`. -/
theorem pow_sub_ge_sub_mul {a x : ℝ} (hx0 : 0 ≤ x) (hxa : x ≤ a) (ha1 : a ≤ 1) :
    ∀ k : ℕ, a ^ k - (k : ℝ) * x ≤ (a - x) ^ k
  | 0 => by simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, le_refl]
  | k + 1 => by
    have ih := pow_sub_ge_sub_mul hx0 hxa ha1 k
    have hax0 : 0 ≤ a - x := by linarith
    have hak0 : 0 ≤ a ^ k := pow_nonneg (by linarith) k
    have hak1 : a ^ k ≤ 1 := pow_le_one₀ (by linarith) ha1
    have h1 : (a - x) * (a ^ k - (k : ℝ) * x) ≤ (a - x) ^ (k + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih hax0
    have h2 : a ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * x ≤ (a - x) * (a ^ k - (k : ℝ) * x) := by
      have hdiff : (a - x) * (a ^ k - (k : ℝ) * x) - (a ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * x) =
          x * (1 - a ^ k) + (k : ℝ) * x * (1 - a) + (k : ℝ) * x ^ 2 := by
        push_cast
        ring
      have hnn : 0 ≤ x * (1 - a ^ k) + (k : ℝ) * x * (1 - a) + (k : ℝ) * x ^ 2 := by
        positivity
      linarith
    exact le_trans h2 h1

/-- Scaled falling-factorial lower bound comparing `fallingMax (r + 2) (M * α)` against
`(α^(r + 2) - η / 2) * (r + 2)! * C(M, r + 2)`. -/
private lemma fallingMax_scaled_lower_bound {r M : ℕ} {α η : ℝ}
    (hM_ge : r + 2 ≤ M) (hα1 : α ≤ 1)
    (hMsub_pos : (0 : ℝ) < (M : ℝ) - (r + 1 : ℝ))
    (hrx_le : ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℝ) / ((M : ℝ) - (r + 1 : ℝ))) ≤ η / 2)
    (hx_le_α : (r + 1 : ℝ) / ((M : ℝ) - (r + 1 : ℝ)) ≤ α) :
    (α ^ (r + 2) - η / 2) *
        (((Nat.factorial (r + 2) : ℕ) : ℝ) * ((Nat.choose M (r + 2) : ℕ) : ℝ)) ≤
      fallingMax (r + 2) ((M : ℝ) * α) := by
  set x : ℝ := (r + 1 : ℝ) / ((M : ℝ) - (r + 1 : ℝ))
  have hx0 : 0 ≤ x := by positivity
  rw [← fallingMax_natCast (r + 2) M]
  have hprod_M : fallingMax (r + 2) (M : ℝ) =
      ∏ j ∈ Finset.range (r + 2), ((M : ℝ) - (j : ℝ)) :=
    fallingMax_natCast_eq_prod hM_ge
  have hterm_ge : ∀ j ∈ Finset.range (r + 2),
      (α - x) * ((M : ℝ) - (j : ℝ)) ≤ max (0 : ℝ) ((M : ℝ) * α - (j : ℝ)) := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (r + 1 : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hstep1 : (r + 1 : ℝ) ≤ x * ((M : ℝ) - (j : ℝ)) := by
      have hsub : (M : ℝ) - (r + 1 : ℝ) ≤ (M : ℝ) - (j : ℝ) := by linarith
      calc (r + 1 : ℝ) = x * ((M : ℝ) - (r + 1 : ℝ)) := by
            simp only [x]
            field_simp [hMsub_pos.ne']
        _ ≤ x * ((M : ℝ) - (j : ℝ)) := mul_le_mul_of_nonneg_left hsub hx0
    have hstep2 : (j : ℝ) * (1 - α) ≤ (r + 1 : ℝ) := by
      calc (j : ℝ) * (1 - α) ≤ (j : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j)
        _ = (j : ℝ) := mul_one _
        _ ≤ (r + 1 : ℝ) := hj_le
    exact le_trans (by nlinarith) (le_max_right _ _)
  have hprod_le : (α - x) ^ (r + 2) * fallingMax (r + 2) (M : ℝ) ≤
      fallingMax (r + 2) ((M : ℝ) * α) := by
    rw [hprod_M, show (α - x) ^ (r + 2) = ∏ _j ∈ Finset.range (r + 2), (α - x) by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
    unfold fallingMax
    refine prod_le_prod_nonneg (fun j hj => ?_) hterm_ge
    have hjM : (j : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_trans (le_of_lt (Finset.mem_range.mp hj)) hM_ge
    exact mul_nonneg (by linarith) (by linarith)
  have hbern := pow_sub_ge_sub_mul hx0 hx_le_α hα1 (r + 2)
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (fallingMax_nonneg _ _)) hprod_le

/-- Double-counting lower bound on average coordinate agreement frequency from bounded integer
weights `w i ≤ B` and per-point agreement threshold `A_thr`. -/
theorem weighted_avg_agree_le {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {r B A_thr : ℕ} (hn : 0 < Fintype.card ι) (hB : 0 < B)
    (w : ι → ℕ) (hw : ∀ i, w i ≤ B)
    (u : Fin (r + 1) → ι → F) (c : F → ι → F) (S : Finset F)
    (hc : ∀ β ∈ S, A_thr ≤ wtAgree w (curveEval u β) (c β)) :
    (S.card : ℝ) * ((A_thr : ℝ) / ((B : ℝ) * Fintype.card ι)) ≤
      (∑ i : ι, ((S.filter (fun β => curveEval u β i = c β i)).card : ℝ)) /
        (Fintype.card ι : ℝ) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hn
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hnat_sum : S.card * A_thr ≤
      B * ∑ i : ι, (S.filter (fun β => curveEval u β i = c β i)).card := by
    calc S.card * A_thr
        = ∑ _β ∈ S, A_thr := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ β ∈ S, wtAgree w (curveEval u β) (c β) := Finset.sum_le_sum hc
      _ ≤ ∑ β ∈ S, B * (Finset.univ.filter (fun i => curveEval u β i = c β i)).card := by
          refine Finset.sum_le_sum (fun β _ => ?_)
          unfold wtAgree
          calc ∑ i ∈ Finset.univ.filter (fun i => curveEval u β i = c β i), w i
              ≤ ∑ _i ∈ Finset.univ.filter (fun i => curveEval u β i = c β i), B :=
                Finset.sum_le_sum (fun i _ => hw i)
            _ = B * (Finset.univ.filter (fun i => curveEval u β i = c β i)).card := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = B * ∑ β ∈ S, (Finset.univ.filter (fun i => curveEval u β i = c β i)).card := by
          rw [Finset.mul_sum]
      _ = B * ∑ i : ι, (S.filter (fun β => curveEval u β i = c β i)).card := by
          congr 1
          simp only [Finset.card_filter]
          exact Finset.sum_comm
  have hreal : (S.card : ℝ) * (A_thr : ℝ) ≤
      (B : ℝ) * ∑ i : ι, ((S.filter (fun β => curveEval u β i = c β i)).card : ℝ) := by
    exact_mod_cast hnat_sum
  rw [le_div_iff₀ hn_pos]
  have hcancel : (S.card : ℝ) * ((A_thr : ℝ) / ((B : ℝ) * Fintype.card ι)) * Fintype.card ι =
      ((S.card : ℝ) * (A_thr : ℝ)) / (B : ℝ) := by
    field_simp [hB_pos.ne', hn_pos.ne']
  rw [hcancel, div_le_iff₀ hB_pos]
  linarith

/-- Double-counting identity for shared curve-agreement counts across `k`-subsets of `S`. -/
theorem sum_sharedAgree_powersetCard {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {r k : ℕ} (u : Fin (r + 1) → ι → F) (c : F → ι → F) (S : Finset F) :
    ∑ T ∈ S.powersetCard k,
        (Finset.univ.filter (fun i : ι => ∀ β ∈ T, curveEval u β i = c β i)).card =
      ∑ i : ι, Nat.choose (S.filter (fun β => curveEval u β i = c β i)).card k := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hsub : (S.powersetCard k).filter (fun T => ∀ β ∈ T, curveEval u β i = c β i) =
      (S.filter (fun β => curveEval u β i = c β i)).powersetCard k := by
    ext T
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hTS, hcard⟩, hagr⟩
      exact ⟨fun β hβ => Finset.mem_filter.mpr ⟨hTS hβ, hagr β hβ⟩, hcard⟩
    · rintro ⟨hTsub, hcard⟩
      exact ⟨⟨fun β hβ => (Finset.mem_filter.mp (hTsub hβ)).1, hcard⟩,
        fun β hβ => (Finset.mem_filter.mp (hTsub hβ)).2⟩
  rw [← Finset.card_filter, hsub, Finset.card_powersetCard, Finset.card_filter]

/-- Double-counting identity between `k`-subsets of `S` extending into
`Good ⊆ S.powersetCard (k + 1)` and elements of `Good`. -/
private lemma sum_powersetCard_extensions {α : Type*} [DecidableEq α]
    (S : Finset α) (k : ℕ) (Good : Finset (Finset α))
    (hGood : Good ⊆ S.powersetCard (k + 1)) :
    ∑ R ∈ S.powersetCard k, (S.filter (fun β => β ∉ R ∧ insert β R ∈ Good)).card =
      (k + 1) * Good.card := by
  have hL : ∑ R ∈ S.powersetCard k, (S.filter (fun β => β ∉ R ∧ insert β R ∈ Good)).card =
      ((S.powersetCard k).sigma
        (fun R => S.filter (fun β => β ∉ R ∧ insert β R ∈ Good))).card := by
    rw [Finset.card_sigma]
  have hR : (k + 1) * Good.card = (Good.sigma (fun T => T)).card := by
    rw [Finset.card_sigma]
    have hcards : ∑ T ∈ Good, T.card = ∑ _T ∈ Good, (k + 1) :=
      Finset.sum_congr rfl (fun T hT => (Finset.mem_powersetCard.mp (hGood hT)).2)
    rw [hcards, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hL, hR]
  refine Finset.card_bij (fun p _ => ⟨insert p.snd p.fst, p.snd⟩) ?_ ?_ ?_
  · rintro ⟨R, β⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
    exact ⟨hp.2.2.2, Finset.mem_insert_self β R⟩
  · rintro ⟨R₁, β₁⟩ hp₁ ⟨R₂, β₂⟩ hp₂ heq
    simp only [Sigma.mk.inj_iff] at heq
    rcases heq with ⟨hins, hβeq⟩
    have hβeq' : β₁ = β₂ := eq_of_heq hβeq
    subst hβeq'
    simp only [Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
    have hR1 : R₁ = (insert β₁ R₁).erase β₁ := (Finset.erase_insert hp₁.2.2.1).symm
    have hR2 : R₂ = (insert β₁ R₂).erase β₁ := (Finset.erase_insert hp₂.2.2.1).symm
    ext
    · rw [hR1, hR2, hins]
    · rfl
  · rintro ⟨T, β⟩ hTβ
    simp only [Finset.mem_sigma] at hTβ
    refine ⟨⟨T.erase β, β⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter]
      have hTS := (Finset.mem_powersetCard.mp (hGood hTβ.1)).1
      have hTcard := (Finset.mem_powersetCard.mp (hGood hTβ.1)).2
      refine ⟨⟨Finset.Subset.trans (Finset.erase_subset β T) hTS, ?_⟩,
        hTS hTβ.2, Finset.notMem_erase β T, ?_⟩
      · rw [Finset.card_erase_of_mem hTβ.2, hTcard]
        omega
      · rw [Finset.insert_erase hTβ.2]
        exact hTβ.1
    · simp only [Finset.insert_erase hTβ.2]

/-- Lagrange codeword-valued polynomial interpolant of `c : F → ι → F` on a finite set `R ⊆ F` of
size `r + 1`. -/
@[expose] noncomputable def lagrangeCodeTuple {F ι : Type*} [Field F] [DecidableEq F]
    {r : ℕ} (R : Finset F) (c : F → ι → F) : Fin (r + 1) → ι → F :=
  fun j i => (Lagrange.interpolate R id (fun β => c β i)).coeff (j : ℕ)

/-- Every coordinate component of `lagrangeCodeTuple R c` lies in `C` whenever `c β ∈ C` for
all `β ∈ R`. -/
theorem lagrangeCodeTuple_mem {F ι : Type*} [Field F] [DecidableEq F]
    {C : Submodule F (ι → F)} {r : ℕ} (R : Finset F) (c : F → ι → F)
    (hc : ∀ β ∈ R, c β ∈ C) (j : Fin (r + 1)) :
    lagrangeCodeTuple (r := r) R c j ∈ C := by
  have heq : lagrangeCodeTuple (r := r) R c j =
      ∑ β ∈ R, ((Lagrange.basis R id β).coeff (j : ℕ)) • c β := by
    ext i
    simp only [lagrangeCodeTuple, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Lagrange.interpolate_apply, poly_finset_sum_coeff]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [Polynomial.coeff_C_mul, mul_comm]
  rw [heq]
  exact C.sum_mem (fun β hβ => C.smul_mem _ (hc β hβ))

/-- Evaluating the degree-`r` curve of `lagrangeCodeTuple R c` at `x` equals evaluating the
coordinatewise Lagrange interpolant at `x`. -/
theorem curveEval_lagrangeCodeTuple {F ι : Type*} [Field F] [DecidableEq F]
    {r : ℕ} {R : Finset F} (hR : R.card = r + 1) (c : F → ι → F) (x : F) (i : ι) :
    curveEval (lagrangeCodeTuple (r := r) R c) x i =
      (Lagrange.interpolate R id (fun β => c β i)).eval x := by
  unfold curveEval lagrangeCodeTuple
  set P := Lagrange.interpolate R id (fun β => c β i)
  have hdeg : P.degree < (r + 1 : ℕ) := by
    rw [← hR]
    exact Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
  have hnat : P.natDegree < r + 1 := by
    by_cases hP : P = 0
    · simp only [hP, Polynomial.natDegree_zero, Nat.zero_lt_succ]
    · rw [Polynomial.degree_eq_natDegree hP] at hdeg
      exact WithBot.coe_lt_coe.mp hdeg
  rw [Polynomial.eval_eq_sum_range' hnat]
  rw [Fin.sum_univ_eq_sum_range (fun k => x ^ k * P.coeff k)]
  refine Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- `curveEval (lagrangeCodeTuple R c)` reproduces `c β` at every node `β ∈ R`. -/
theorem curveEval_lagrangeCodeTuple_at_node {F ι : Type*} [Field F] [DecidableEq F]
    {r : ℕ} {R : Finset F} (hR : R.card = r + 1) (c : F → ι → F) {β : F} (hβ : β ∈ R) :
    curveEval (lagrangeCodeTuple (r := r) R c) β = c β := by
  ext i
  rw [curveEval_lagrangeCodeTuple hR c β i]
  exact Lagrange.eval_interpolate_at_node (fun γ => c γ i) (Set.injOn_id _) hβ

/-- Any `u : Fin (r + 1) → ι → F` is reconstructed identically by Lagrange interpolation on any
`(r + 1)`-element set `R`. -/
theorem lagrange_interpolate_curveEval {F ι : Type*} [Field F] [DecidableEq F]
    {r : ℕ} {R : Finset F} (hR : R.card = r + 1) (u : Fin (r + 1) → ι → F) (i : ι) :
    Lagrange.interpolate R id (fun β => curveEval u β i) =
      ∑ j : Fin (r + 1), Polynomial.C (u j i) * Polynomial.X ^ (j : ℕ) := by
  set Q : Polynomial F := ∑ j : Fin (r + 1), Polynomial.C (u j i) * Polynomial.X ^ (j : ℕ)
  have hdeg : Q.degree < R.card := by
    rw [hR]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (r + 1))).mpr (fun j _ => ?_)
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    have h1 : (Polynomial.C (u j i)).degree ≤ 0 := Polynomial.degree_C_le
    have h2 : (Polynomial.X ^ (j : ℕ) : Polynomial F).degree ≤ (j : ℕ) :=
      Polynomial.degree_X_pow_le _
    calc (Polynomial.C (u j i)).degree + (Polynomial.X ^ (j : ℕ) : Polynomial F).degree
        ≤ 0 + (j : ℕ) := add_le_add h1 h2
      _ = (j : ℕ) := zero_add _
      _ < (r + 1 : ℕ) := WithBot.coe_lt_coe.mpr j.isLt
  have heval : ∀ β, Q.eval β = curveEval u β i := by
    intro β
    simp only [Q, curveEval, poly_eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have heq := Lagrange.eq_interpolate (s := R) (v := id) (Set.injOn_id _) hdeg
  simpa only [heval, id_eq] using heq.symm

/-- If `curveEval u β i = c β i` on all `r + 1` nodes `β ∈ R`, then the Lagrange interpolant
recovers every coefficient `u j i`. -/
theorem lagrange_coeff_eq_of_agree {F ι : Type*} [Field F] [DecidableEq F]
    {r : ℕ} {R : Finset F} (hR : R.card = r + 1) (u : Fin (r + 1) → ι → F)
    (c : F → ι → F) (i : ι) (hi : ∀ β ∈ R, curveEval u β i = c β i) (j : Fin (r + 1)) :
    u j i = lagrangeCodeTuple (r := r) R c j i := by
  have hinterp : Lagrange.interpolate R id (fun β => c β i) =
      Lagrange.interpolate R id (fun β => curveEval u β i) := by
    rw [Lagrange.interpolate_apply, Lagrange.interpolate_apply]
    refine Finset.sum_congr rfl (fun β hβ => by rw [hi β hβ])
  rw [lagrange_interpolate_curveEval hR u i] at hinterp
  have hcoeff := congr_arg (fun q : Polynomial F => q.coeff (j : ℕ)) hinterp
  simp only [poly_finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simpa only [lagrangeCodeTuple, ↓reduceIte, mul_one] using hcoeff.symm
  · intro j' _ hj'
    have hne : (j : ℕ) ≠ (j' : ℕ) := fun h => hj' (Fin.ext h.symm)
    simp only [hne, ↓reduceIte, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Key collinearity criterion: if `T` has `r + 2` distinct points and `c` agrees with `curveEval u`
on strictly more than `n - d` shared coordinates across all `β ∈ T`, then `c` is a single
degree-`≤ r` codeword curve on all of `T`. -/
theorem collinear_of_shared_agree_gt {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d r : ℕ} (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (u : Fin (r + 1) → ι → F) (c : F → ι → F)
    (T : Finset F) (_hT : T.card = r + 2) (hc : ∀ β ∈ T, c β ∈ C)
    (hagree : Fintype.card ι - d <
      (Finset.univ.filter (fun i => ∀ β ∈ T, curveEval u β i = c β i)).card) :
    ∀ R ⊆ T, R.card = r + 1 → ∀ β ∈ T, c β = curveEval (lagrangeCodeTuple (r := r) R c) β := by
  classical
  intro R hRT hR β hβT
  by_cases hβR : β ∈ R
  · exact (curveEval_lagrangeCodeTuple_at_node hR c hβR).symm
  · set v := lagrangeCodeTuple (r := r) R c
    have hv : ∀ j, v j ∈ C := fun j => lagrangeCodeTuple_mem R c (fun γ hγ => hc γ (hRT hγ)) j
    have hdiff_mem : c β - curveEval v β ∈ C := C.sub_mem (hc β hβT) (curveEval_mem_of_mem hv β)
    have hzero_on : ∀ i, (∀ γ ∈ T, curveEval u γ i = c γ i) → (c β - curveEval v β) i = 0 := by
      intro i hi
      have hveq : curveEval v β i = curveEval u β i := by
        simp only [curveEval]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [show v j i = u j i from
          (lagrange_coeff_eq_of_agree hR u c i (fun γ hγ => hi γ (hRT hγ)) j).symm]
      simp only [Pi.sub_apply, hveq, hi β hβT, sub_self]
    have hwt : hammingDist (c β - curveEval v β) 0 < d := by
      set A := Finset.univ.filter (fun i : ι => ∀ γ ∈ T, curveEval u γ i = c γ i)
      have hsub : Finset.univ.filter (fun i : ι => (c β - curveEval v β) i ≠ 0) ⊆ Aᶜ := by
        intro i hi
        simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact fun h => hi (hzero_on i h)
      have hcard_le : hammingDist (c β - curveEval v β) 0 ≤ Fintype.card ι - A.card := by
        rw [hammingDist]
        calc (Finset.univ.filter (fun i : ι => (c β - curveEval v β) i ≠ (0 : ι → F) i)).card
            ≤ (Aᶜ).card := Finset.card_le_card hsub
          _ = Fintype.card ι - A.card := by rw [Finset.card_compl]
      have hAle : A.card ≤ Fintype.card ι := Finset.card_le_univ A
      omega
    have hdiff0 : c β - curveEval v β = 0 := by
      by_contra hne
      exact not_le_of_gt hwt (le_hammingDist_zero_of_le_minDist hmin hdiff_mem hne)
    exact sub_eq_zero.mp hdiff0

/-- Coordinate-wise root bound: if `u` and `v` disagree at coordinate `i`, then `curveEval u β i =
curveEval v β i` holds for at most `r` values of `β ∈ A'`. -/
theorem card_agree_at_disagree_coord_le {F ι : Type*} [Field F] [DecidableEq F]
    {r : ℕ} (u v : Fin (r + 1) → ι → F) (i : ι) (hne : ∃ j, u j i ≠ v j i) (A' : Finset F) :
    (A'.filter (fun β => curveEval u β i = curveEval v β i)).card ≤ r := by
  set P : Polynomial F :=
    ∑ j : Fin (r + 1), Polynomial.C (u j i - v j i) * Polynomial.X ^ (j : ℕ)
  have hcoeff : ∀ k : ℕ, P.coeff k =
      if hk : k < r + 1 then u ⟨k, hk⟩ i - v ⟨k, hk⟩ i else 0 := by
    intro k
    simp only [P, poly_finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k < r + 1
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp only [↓reduceIte, mul_one]
      · intro j _ hjk
        have : k ≠ (j : ℕ) := fun h => hjk (Fin.ext h.symm)
        simp only [this, ↓reduceIte, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have : k ≠ (j : ℕ) := fun h => hk (h ▸ j.isLt)
      simp only [this, ↓reduceIte, mul_zero]
  have hPne : P ≠ 0 := by
    rcases hne with ⟨j, hj⟩
    intro hP0
    have := congr_arg (fun q : Polynomial F => q.coeff (j : ℕ)) hP0
    rw [hcoeff (j : ℕ), Polynomial.coeff_zero] at this
    simp only [j.isLt, ↓reduceDIte] at this
    exact hj (sub_eq_zero.mp this)
  have hdeg : P.natDegree ≤ r := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff k]
    have hnot : ¬ k < r + 1 := by omega
    simp only [hnot, ↓reduceDIte]
  have hroots : ∀ β ∈ A'.filter (fun β => curveEval u β i = curveEval v β i), β ∈ P.roots := by
    intro β hβ
    rw [Polynomial.mem_roots hPne, Polynomial.IsRoot]
    have hβeq := (Finset.mem_filter.mp hβ).2
    have hev : P.eval β = curveEval u β i - curveEval v β i := by
      simp only [P, curveEval, poly_eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hev, hβeq, sub_self]
  calc (A'.filter (fun β => curveEval u β i = curveEval v β i)).card
      = (A'.filter (fun β => curveEval u β i = curveEval v β i)).val.card := rfl
    _ ≤ P.roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr
        (fun β hβ => hroots β (Finset.mem_def.mpr hβ)))
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ r := hdeg

/-- Weighted double-counting step on a collinear subset `A'`: if `A'.card > r * (B * n - A_thr + 1)`
and `curveEval v β` agrees with `curveEval u β` with weight `≥ A_thr` for all `β ∈ A'`, then
`IsCorrAgreeWt C w A_thr u v`. -/
theorem corrAgreeWt_of_collinear_subset {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {r B A_thr : ℕ}
    (w : ι → ℕ) (hw : ∀ i, w i ≤ B)
    (u v : Fin (r + 1) → ι → F) (hv : ∀ j, v j ∈ C)
    (A' : Finset F) (hK : r * (B * Fintype.card ι - A_thr + 1) < A'.card)
    (hagree : ∀ β ∈ A', A_thr ≤ wtAgree w (curveEval u β) (curveEval v β)) :
    IsCorrAgreeWt C w A_thr u v := by
  classical
  refine ⟨hv, ?_⟩
  set D' := Finset.univ.filter (fun i : ι => ∀ j, u j i = v j i)
  set S_agr := ∑ i ∈ D', w i
  by_contra hlt
  push Not at hlt
  have hS_lt : S_agr < A_thr := by
    convert hlt using 2
    ext i
    simp only [D', Finset.mem_filter, Finset.mem_univ, true_and]
  have hW_le : ∑ i : ι, w i ≤ B * Fintype.card ι :=
    (Finset.sum_le_sum (fun i _ => hw i)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm])
  have hsplit : ∑ i : ι, w i = S_agr + ∑ i ∈ D'ᶜ, w i := (Finset.sum_add_sum_compl D' w).symm
  have hLHS : A'.card * A_thr ≤ ∑ β ∈ A', wtAgree w (curveEval u β) (curveEval v β) :=
    (by rw [Finset.sum_const, smul_eq_mul] : A'.card * A_thr = ∑ _β ∈ A', A_thr).trans_le
      (Finset.sum_le_sum hagree)
  have hswap : ∑ β ∈ A', wtAgree w (curveEval u β) (curveEval v β) =
      ∑ i : ι, w i * (A'.filter (fun β => curveEval u β i = curveEval v β i)).card := by
    simp only [wtAgree, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hRHS : ∑ i : ι, w i * (A'.filter (fun β => curveEval u β i = curveEval v β i)).card ≤
      A'.card * S_agr + r * (∑ i ∈ D'ᶜ, w i) := by
    rw [← Finset.sum_add_sum_compl D']
    refine add_le_add ?_ ?_
    · calc ∑ i ∈ D', w i * (A'.filter (fun β => curveEval u β i = curveEval v β i)).card
          ≤ ∑ i ∈ D', w i * A'.card :=
            Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Finset.card_filter_le _ _))
        _ = A'.card * S_agr := by rw [← Finset.sum_mul, mul_comm]
    · calc ∑ i ∈ D'ᶜ, w i * (A'.filter (fun β => curveEval u β i = curveEval v β i)).card
          ≤ ∑ i ∈ D'ᶜ, w i * r := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hne : ∃ j, u j i ≠ v j i := by
              simp only [D', Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
                not_forall] at hi
              exact hi
            exact Nat.mul_le_mul_left _ (card_agree_at_disagree_coord_le u v i hne A')
        _ = r * (∑ i ∈ D'ᶜ, w i) := by rw [← Finset.sum_mul, mul_comm]
  have hstep : A'.card * (A_thr - S_agr) ≤ r * (B * Fintype.card ι - S_agr) := by
    have : A'.card * S_agr + A'.card * (A_thr - S_agr) = A'.card * A_thr := by
      rw [← mul_add, Nat.add_sub_of_le (le_of_lt hS_lt)]
    have hmul : r * (∑ i ∈ D'ᶜ, w i) ≤ r * (B * Fintype.card ι - S_agr) :=
      Nat.mul_le_mul_left r (by omega)
    omega
  by_cases hAB : A_thr ≤ B * Fintype.card ι
  · have hdecomp : B * Fintype.card ι - S_agr =
        (B * Fintype.card ι - A_thr) + (A_thr - S_agr) := by omega
    rw [hdecomp] at hstep
    have hle1 : r * ((B * Fintype.card ι - A_thr) + (A_thr - S_agr)) ≤
        r * (B * Fintype.card ι - A_thr + 1) * (A_thr - S_agr) := by
      have : r * (B * Fintype.card ι - A_thr + 1) * (A_thr - S_agr) =
          r * (B * Fintype.card ι - A_thr) * (A_thr - S_agr) + r * (A_thr - S_agr) := by ring
      rw [this, mul_add]
      refine Nat.add_le_add_right ?_ _
      exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)
    have hlt2 : r * (B * Fintype.card ι - A_thr + 1) * (A_thr - S_agr) <
        A'.card * (A_thr - S_agr) := Nat.mul_lt_mul_of_pos_right hK (by omega)
    omega
  · obtain ⟨β, hβ⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
    have h1 := hagree β hβ
    have h2 : wtAgree w (curveEval u β) (curveEval v β) ≤ B * Fintype.card ι :=
      (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans hW_le
    omega

/-- Discrete-Jensen lower bound on the number of `(r + 2)`-subsets of `S` with shared curve
agreement strictly exceeding `n - d`: whenever `|S| > r + 1 + 2 (r + 1)(r + 2) / η`, at least a
fraction `η / (2 δ)` of `S.powersetCard (r + 2)` has shared agreement `> n - d`. -/
theorem card_goodTuples_ge_of_jensen {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {d r B A_thr : ℕ} (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (hB : 0 < B) (hA : A_thr ≤ B * Fintype.card ι)
    (w : ι → ℕ) (hw : ∀ i, w i ≤ B)
    (u : Fin (r + 1) → ι → F) (c : F → ι → F) (S : Finset F)
    (hc_agree : ∀ β ∈ S, A_thr ≤ wtAgree w (curveEval u β) (c β))
    (hη : 0 < ((A_thr : ℝ) / ((B : ℝ) * Fintype.card ι)) ^ (r + 2) -
      (1 - (d : ℝ) / Fintype.card ι))
    (hM_ge : r + 2 ≤ S.card)
    (hM2 : 2 * (r + 1 : ℝ) * (r + 2 : ℝ) /
        (((A_thr : ℝ) / ((B : ℝ) * Fintype.card ι)) ^ (r + 2) -
          (1 - (d : ℝ) / Fintype.card ι)) < (S.card : ℝ) - (r + 1 : ℝ)) :
    let n := Fintype.card ι
    let η := ((A_thr : ℝ) / ((B : ℝ) * n)) ^ (r + 2) - (1 - (d : ℝ) / n)
    let δ := (d : ℝ) / n
    let PT := S.powersetCard (r + 2)
    let GoodT := PT.filter (fun T =>
      n - d < (Finset.univ.filter (fun i : ι => ∀ β ∈ T, curveEval u β i = c β i)).card)
    (η / (2 * δ)) * (PT.card : ℝ) ≤ (GoodT.card : ℝ) := by
  classical
  intro n η δ PT GoodT
  set M := S.card
  set α : ℝ := (A_thr : ℝ) / ((B : ℝ) * n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_le1 : α ≤ 1 := (div_le_one (mul_pos hB_pos hn_pos)).mpr (by exact_mod_cast hA)
  have hδ_le1 : δ ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hdn)
  have hη_le_α : η ≤ α := by
    have h1 : α ^ (r + 2) ≤ α := by
      rw [pow_succ']
      exact mul_le_of_le_one_right hα_nonneg (pow_le_one₀ hα_nonneg hα_le1)
    linarith
  have hMsub_pos : (0 : ℝ) < (M : ℝ) - (r + 1 : ℝ) := lt_trans (by positivity) hM2
  set x : ℝ := (r + 1 : ℝ) / ((M : ℝ) - (r + 1 : ℝ))
  have hrx_le : ((r + 2 : ℕ) : ℝ) * x ≤ η / 2 := by
    have hmul := (div_lt_iff₀ hη).mp hM2
    rw [show ((r + 2 : ℕ) : ℝ) * x = ((r + 2 : ℝ) * (r + 1 : ℝ)) / ((M : ℝ) - (r + 1 : ℝ)) by
      simp only [x]
      push_cast
      ring, div_le_iff₀ hMsub_pos]
    linarith
  have hx_le_α : x ≤ α := by
    have h1 : (r + 2 : ℝ) * x ≤ η / 2 := by exact_mod_cast hrx_le
    have h2 : x ≤ (r + 2 : ℝ) * x := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  let g : ι → ℕ := fun i => (S.filter (fun β => curveEval u β i = c β i)).card
  have hjensen := jensen_choose_sum hn (r + 2) g ((M : ℝ) * α)
    (weighted_avg_agree_le hn hB w hw u c S hc_agree)
  have hfall := fallingMax_scaled_lower_bound hM_ge hα_le1 hMsub_pos hrx_le hx_le_α
  let sharedAgree : Finset F → ℕ :=
    fun T => (Finset.univ.filter (fun i : ι => ∀ β ∈ T, curveEval u β i = c β i)).card
  have hPT_card : PT.card = Nat.choose M (r + 2) := Finset.card_powersetCard _ _
  have hsum_lb : (n : ℝ) * (α ^ (r + 2) - η / 2) * (PT.card : ℝ) ≤
      ∑ T ∈ PT, (sharedAgree T : ℝ) := by
    have hfact_pos : (0 : ℝ) < ((Nat.factorial (r + 2) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hcast_double : (∑ T ∈ PT, (sharedAgree T : ℝ)) =
        ∑ i : ι, ((Nat.choose (g i) (r + 2) : ℕ) : ℝ) := by
      exact_mod_cast sum_sharedAgree_powersetCard u c S
    refine le_of_mul_le_mul_left ?_ hfact_pos
    rw [hcast_double]
    calc ((Nat.factorial (r + 2) : ℕ) : ℝ) * ((n : ℝ) * (α ^ (r + 2) - η / 2) * (PT.card : ℝ))
        = (n : ℝ) * ((α ^ (r + 2) - η / 2) *
            (((Nat.factorial (r + 2) : ℕ) : ℝ) * ((Nat.choose M (r + 2) : ℕ) : ℝ))) := by
          rw [hPT_card]
          ring
      _ ≤ (n : ℝ) * fallingMax (r + 2) ((M : ℝ) * α) := mul_le_mul_of_nonneg_left hfall hn_pos.le
      _ ≤ ((Nat.factorial (r + 2) : ℕ) : ℝ) * ∑ i : ι, ((Nat.choose (g i) (r + 2) : ℕ) : ℝ) :=
          hjensen
  have hGoodT_eq : GoodT = PT.filter (fun T => ((n - d : ℕ) : ℝ) < (sharedAgree T : ℝ)) := by
    ext T
    simp only [GoodT, sharedAgree, Finset.mem_filter, Nat.cast_lt]
  have hsum_ub := sum_filter_split_le_of_threshold PT (fun T => (sharedAgree T : ℝ))
    (n : ℝ) ((n - d : ℕ) : ℝ) (fun _ _ => by exact_mod_cast Finset.card_filter_le Finset.univ _)
  rw [← hGoodT_eq, Nat.cast_sub hdn] at hsum_ub
  have hηdef : α ^ (r + 2) = 1 - (d : ℝ) / n + η := by
    simp only [η]
    ring
  have h3 : (n : ℝ) * (α ^ (r + 2) - η / 2) - ((n : ℝ) - (d : ℝ)) = (n : ℝ) * (η / 2) := by
    rw [hηdef]
    field_simp [hn_pos.ne']
    ring
  have h2 : (n : ℝ) * (η / 2) * (PT.card : ℝ) ≤ (GoodT.card : ℝ) * (d : ℝ) := by nlinarith
  have hdiv : (η / (2 * δ)) * (PT.card : ℝ) = ((n : ℝ) * (η / 2) * (PT.card : ℝ)) / (d : ℝ) := by
    simp only [δ]
    field_simp [hn_pos.ne', hd_pos.ne']
  rw [hdiv, div_le_iff₀ hd_pos]
  exact h2

/-- Averaging over `(r + 1)`-subsets: if `GoodT ⊆ S.powersetCard (r + 2)` has density at least `ρ`,
then some `R ∈ S.powersetCard (r + 1)` extends into `GoodT` in at least `ρ * (|S| - (r + 1))`
ways. -/
theorem exists_good_extension_base {α : Type*} [DecidableEq α]
    (S : Finset α) (r : ℕ) (hM : r + 2 ≤ S.card)
    (GoodT : Finset (Finset α)) (hGood : GoodT ⊆ S.powersetCard (r + 2))
    {ρ : ℝ} (hGood_lb : ρ * ((S.powersetCard (r + 2)).card : ℝ) ≤ (GoodT.card : ℝ)) :
    ∃ R ∈ S.powersetCard (r + 1),
      ρ * ((S.card : ℝ) - (r + 1 : ℝ)) ≤
        ((S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card : ℝ) := by
  let PR := S.powersetCard (r + 1)
  let PT := S.powersetCard (r + 2)
  have hPR_ne : PR.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos (by omega))
  have hchoose_real : ((r + 2 : ℕ) : ℝ) * (PT.card : ℝ) =
      ((S.card : ℝ) - (r + 1 : ℝ)) * (PR.card : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_powersetCard]
    have hid : (r + 2) * Nat.choose S.card (r + 2) =
        (S.card - (r + 1)) * Nat.choose S.card (r + 1) := by
      linarith [Nat.choose_succ_right_eq S.card (r + 1)]
    have hsub : ((S.card - (r + 1) : ℕ) : ℝ) = (S.card : ℝ) - (r + 1 : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [← hsub]
    exact_mod_cast hid
  have hsum_ext : (PR.card : ℝ) * (ρ * ((S.card : ℝ) - (r + 1 : ℝ))) ≤
      ∑ R ∈ PR, ((S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card : ℝ) := by
    have hcast : ∑ R ∈ PR, ((S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card : ℝ) =
        ((r + 2 : ℕ) : ℝ) * (GoodT.card : ℝ) := by
      exact_mod_cast sum_powersetCard_extensions S (r + 1) GoodT hGood
    rw [hcast]
    calc (PR.card : ℝ) * (ρ * ((S.card : ℝ) - (r + 1 : ℝ)))
        = ρ * (((S.card : ℝ) - (r + 1 : ℝ)) * (PR.card : ℝ)) := by ring
      _ = ((r + 2 : ℕ) : ℝ) * (ρ * (PT.card : ℝ)) := by
          rw [← hchoose_real]
          ring
      _ ≤ ((r + 2 : ℕ) : ℝ) * (GoodT.card : ℝ) :=
          mul_le_mul_of_nonneg_left hGood_lb (Nat.cast_nonneg _)
  exact Finset.exists_le_of_card_mul_le_sum hPR_ne hsum_ext

/-- Upgrade an `(r + 1)`-subset `R ⊆ S` with strictly more than `r * (B * n - A_thr + 1)` total
collinear extensions into `(r + 2)`-subsets of shared agreement `> n - d` to a weighted correlated
agreement codeword tuple explaining every `β ∈ R`. -/
theorem corrAgreeWt_of_good_extensions {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d r B A_thr : ℕ}
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (w : ι → ℕ) (hw : ∀ i, w i ≤ B)
    (u : Fin (r + 1) → ι → F) (c : F → ι → F) (S R : Finset F)
    (hRS : R ⊆ S) (hRcard : R.card = r + 1)
    (hc_mem : ∀ β ∈ S, c β ∈ C) (hc_agree : ∀ β ∈ S, A_thr ≤ wtAgree w (curveEval u β) (c β))
    (GoodT : Finset (Finset F))
    (hGood : ∀ T ∈ GoodT, T ⊆ S ∧ T.card = r + 2 ∧
      Fintype.card ι - d <
        (Finset.univ.filter (fun i : ι => ∀ β ∈ T, curveEval u β i = c β i)).card)
    (hKgt : r * (B * Fintype.card ι - A_thr + 1) <
      r + 1 + (S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card) :
    let v := lagrangeCodeTuple (r := r) R c
    IsCorrAgreeWt C w A_thr u v ∧ ∀ β ∈ R, c β = curveEval v β := by
  intro v
  let ExtR := S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)
  let A' := R ∪ ExtR
  have hdisj : Disjoint R ExtR :=
    Finset.disjoint_left.mpr (fun _ hR hE => (Finset.mem_filter.mp hE).2.1 hR)
  have hA'sub : A' ⊆ S := Finset.union_subset hRS (Finset.filter_subset _ _)
  have hA'card : A'.card = r + 1 + ExtR.card := by
    rw [Finset.card_union_of_disjoint hdisj, hRcard]
  have hA'coll : ∀ β ∈ A', c β = curveEval v β := by
    intro β hβ
    rcases Finset.mem_union.mp hβ with hβR | hβE
    · exact (curveEval_lagrangeCodeTuple_at_node hRcard c hβR).symm
    · rcases hGood (insert β R) (Finset.mem_filter.mp hβE).2.2 with ⟨hTS, hTcard, hTagree⟩
      exact collinear_of_shared_agree_gt hmin u c (insert β R) hTcard
        (fun γ hγ => hc_mem γ (hTS hγ)) hTagree
        R (Finset.subset_insert β R) hRcard β (Finset.mem_insert_self β R)
  have hv_mem : ∀ j, v j ∈ C :=
    fun j => lagrangeCodeTuple_mem R c (fun β hβ => hc_mem β (hRS hβ)) j
  refine ⟨corrAgreeWt_of_collinear_subset w hw u v hv_mem A' (hA'card ▸ hKgt) (fun β hβ => ?_),
    fun β hβ => hA'coll β (Finset.mem_union_left _ hβ)⟩
  rw [← hA'coll β hβ]
  exact hc_agree β (hA'sub hβ)

/-- Specialization of unit-weight correlated agreement (`w ≡ 1`, `A_thr = |ι| - e`) to
`IsCorrAgree`. -/
theorem isCorrAgree_of_wt_one {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ] [DecidableEq F]
    {C : Submodule F (ι → F)} {e : ℕ} (he : e ≤ Fintype.card ι)
    {u v : κ → ι → F} (hv : IsCorrAgreeWt C (fun _ => 1) (Fintype.card ι - e) u v) :
    IsCorrAgree C e u v := by
  refine ⟨hv.1, ?_⟩
  have hv2 := hv.2
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hv2
  have hcompl := card_disagree_add_agree u v
  omega

end Cslib.Code.LinearCodeIOPP
