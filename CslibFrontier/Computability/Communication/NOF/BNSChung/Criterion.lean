/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.Cube
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sharp `(k - 1)`-cube BNS–Chung correlation core

Defines the anchor `(k - 1)`-cube expectations `anchorCubeExpectationPMF` and
`anchorCubeExpectation`, and proves the weighted `(k - 1)`-cube correlation bound
`abs_sum_pi_mul_prod_pow_pred_le` leaving one anchor player `i₀` un-doubled to halve the exponent
from `2 ^ k` to `2 ^ (k - 1)` [Raz2000], [Jukna2012], [BabaiNisanSzegedy1992], [Chung1990].

## Main definitions

* `Cslib.Communication.NOF.anchorCubeExpectationPMF`: the sharp `(k - 1)`-cube expectation
  relative to an anchor player `i₀` under a product distribution `PMF.pi ν`.
* `Cslib.Communication.NOF.anchorCubeExpectation`: its uniform-distribution specialization.

## Main results

* `Cslib.Communication.NOF.sum_pi_cube_resample`: resampling identity doubling a coordinate in a
  product-measure cube expectation.
* `Cslib.Communication.NOF.pow_sum_pi_mul_prod_le`: weighted cube lemma for any player subset `T`
  and product distribution `PMF.pi ν`.
* `Cslib.Communication.NOF.abs_sum_pi_mul_prod_pow_pred_le`: sharp `(k - 1)`-cube correlation
  bound for any product distribution `PMF.pi ν` and anchor player `i₀`.

## References

* [R. Raz, *The BNS–Chung criterion for multi-party communication complexity*, Computational
  Complexity 9(2), pp. 113–122][Raz2000]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992]
* [F. R. K. Chung, *Quasi-random classes of hypergraphs*][Chung1990]
-/

public section

namespace Cslib.Communication.NOF

open Finset Function BitString Probability
open scoped BigOperators

universe u v

/-! ### Weighted Cauchy–Schwarz, Jensen, and product-distribution resampling -/

section WeightedHelpers

private theorem sq_sum_pmf_mul_le {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    (∑ x, (p x).toReal * (f x * g x)) ^ 2 ≤
      (∑ x, (p x).toReal * f x ^ 2) * ∑ x, (p x).toReal * g x ^ 2 := by
  have hrewrite : ∀ x, (p x).toReal * (f x * g x) =
      (Real.sqrt (p x).toReal * f x) * (Real.sqrt (p x).toReal * g x) := fun x => by
    have hsq := Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := p x))
    calc (p x).toReal * (f x * g x)
        = (Real.sqrt (p x).toReal * Real.sqrt (p x).toReal) * (f x * g x) := by rw [hsq]
      _ = (Real.sqrt (p x).toReal * f x) * (Real.sqrt (p x).toReal * g x) := by ring
  have hsq : ∀ (h : α → ℝ) (x : α),
      (Real.sqrt (p x).toReal * h x) ^ 2 = (p x).toReal * h x ^ 2 := fun h x => by
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  simpa only [hrewrite, hsq] using
    Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset α)
      (fun x => Real.sqrt (p x).toReal * f x) (fun x => Real.sqrt (p x).toReal * g x)

private theorem sq_sum_pmf_le {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    (∑ x, (p x).toReal * f x) ^ 2 ≤ ∑ x, (p x).toReal * f x ^ 2 := by
  have h := sq_sum_pmf_mul_le p f (fun _ => 1)
  simpa only [mul_one, one_pow, PMF.sum_toReal] using h

private theorem pow_two_pow_sum_pmf_le {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) (m : ℕ) :
    (∑ x, (p x).toReal * f x) ^ (2 ^ m) ≤ ∑ x, (p x).toReal * f x ^ (2 ^ m) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have hpow : ∀ r : ℝ, r ^ (2 ^ (m + 1)) = (r ^ 2) ^ (2 ^ m) := fun r => by
      rw [pow_succ', pow_mul]
    rw [hpow]
    have h1 := pow_le_pow_left₀ (sq_nonneg _) (sq_sum_pmf_le p f) (2 ^ m)
    have h2 := ih (fun x => f x ^ 2)
    refine h1.trans (h2.trans_eq ?_)
    refine sum_congr rfl fun x _ => ?_
    rw [hpow]

private theorem piecewise_update_left_of_notMem {ι : Type u} {X : ι → Type v} [DecidableEq ι]
    {S : Finset ι} {j : ι} (hj : j ∉ S) (a b : ∀ i, X i) (c : X j) :
    S.piecewise b (update a j c) = update (S.piecewise b a) j c := by
  funext i
  rcases eq_or_ne i j with rfl | hij
  · simp [hj]
  · by_cases hi : i ∈ S <;> simp [hi, hij]

private theorem sum_pi_resample_step {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (X i)] (ν : ∀ i, PMF (X i)) {T : Finset ι} {j : ι} (hj : j ∉ T)
    (F : (∀ i, X i) → ℝ) (g : ι → (∀ i, X i) → ℝ)
    (hgj : ∀ x (e : X j), g j (update x j e) = g j x) (hg1j : ∀ x, |g j x| ≤ 1) :
    (∑ x, (PMF.pi ν x).toReal * (F x * ∏ i ∈ insert j T, g i x)) ^ 2 ≤
      ∑ c : X j, (ν j c).toReal * ∑ d : X j, (ν j d).toReal *
        ∑ x, (PMF.pi ν x).toReal *
          ((F (update x j c) * F (update x j d)) *
            ∏ i ∈ T, (g i (update x j c) * g i (update x j d))) := by
  have hres : ∑ x, (PMF.pi ν x).toReal * (F x * ∏ i ∈ insert j T, g i x) =
      ∑ x, (PMF.pi ν x).toReal * (g j x *
        ∑ c : X j, (ν j c).toReal * (F (update x j c) * ∏ i ∈ T, g i (update x j c))) := by
    rw [Probability.PMF.sum_pi_mul_update ν j]
    refine sum_congr rfl fun x _ => congrArg _ ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [prod_insert hj, hgj x c]
    ring
  have hcs : (∑ x, (PMF.pi ν x).toReal * (F x * ∏ i ∈ insert j T, g i x)) ^ 2 ≤
      ∑ x, (PMF.pi ν x).toReal *
        (∑ c : X j, (ν j c).toReal * (F (update x j c) * ∏ i ∈ T, g i (update x j c))) ^ 2 := by
    rw [hres]
    refine (sq_sum_pmf_mul_le (PMF.pi ν) (g j) _).trans ?_
    refine mul_le_of_le_one_left
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) ?_
    exact Probability.PMF.sum_toReal_mul_le_of_support (PMF.pi ν) fun x _ =>
      (sq_abs _).symm.trans_le (pow_le_one₀ (abs_nonneg _) (hg1j x))
  refine hcs.trans_eq ?_
  sum_ring [prod_mul_distrib]

/-- Resampling identity doubling a coordinate `j ∉ T` in a product-measure cube expectation. -/
theorem sum_pi_cube_resample {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (X i)] (ν : ∀ i, PMF (X i)) {T : Finset ι} {j : ι} (hj : j ∉ T)
    (F : (∀ i, X i) → ℝ) :
    ∑ c : X j, (ν j c).toReal * ∑ d : X j, (ν j d).toReal *
        ∑ a, (PMF.pi ν a).toReal * ∑ b, (PMF.pi ν b).toReal *
          ∏ S ∈ T.powerset, (F (update (S.piecewise b a) j c) * F (update (S.piecewise b a) j d)) =
      ∑ a, (PMF.pi ν a).toReal * ∑ b, (PMF.pi ν b).toReal *
        ∏ S ∈ (insert j T).powerset, F (S.piecewise b a) := by
  symm
  have h1 : ∑ a, (PMF.pi ν a).toReal * ∑ b, (PMF.pi ν b).toReal *
        ∏ S ∈ (insert j T).powerset, F (S.piecewise b a) =
      ∑ a, (PMF.pi ν a).toReal * ∑ c : X j, (ν j c).toReal *
        ∑ b, (PMF.pi ν b).toReal * ∑ d : X j, (ν j d).toReal *
          ∏ S ∈ (insert j T).powerset, F (S.piecewise (update b j d) (update a j c)) := by
    rw [Probability.PMF.sum_pi_mul_update ν j]
    refine sum_congr rfl fun a _ => congrArg _ (sum_congr rfl fun c _ => congrArg _ ?_)
    exact Probability.PMF.sum_pi_mul_update ν j fun b => ∏ S ∈ (insert j T).powerset,
      F (S.piecewise b (update a j c))
  rw [h1]
  have hprod : ∀ a b (c d : X j),
      ∏ S ∈ (insert j T).powerset, F (S.piecewise (update b j d) (update a j c)) =
        ∏ S ∈ T.powerset,
          (F (update (S.piecewise b a) j c) * F (update (S.piecewise b a) j d)) := fun a b c d => by
    rw [prod_powerset_insert hj, ← prod_mul_distrib]
    refine prod_congr rfl fun S hS => ?_
    have hjS : j ∉ S := fun h => hj (mem_powerset.mp hS h)
    have hp₁ : S.piecewise (update b j d) (update a j c) = update (S.piecewise b a) j c := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [hjS]
      · by_cases hi : i ∈ S <;> simp [hi, hij]
    have hp₂ : (insert j S).piecewise (update b j d) (update a j c) =
        update (S.piecewise b a) j d := by
      rw [piecewise_insert, hp₁, update_idem, update_self]
    rw [hp₁, hp₂]
  sum_ring [hprod]

end WeightedHelpers

/-! ### Weighted cube lemma and sharp `(k - 1)`-cube BNS–Chung criterion -/

section BNSChung

variable {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]

/-- **Weighted cube lemma for product distributions**: under `PMF.pi ν`, the `2 ^ |T|`-th power of
the correlation of `F` with a product of bounded functions `g i` (`i ∈ T`, with `g i` independent
of coordinate `i`) is bounded by the `2 ^ |T|`-corner cube expectation over `a, b ~ PMF.pi ν`. -/
theorem pow_sum_pi_mul_prod_le (ν : ∀ i, PMF (X i)) (T : Finset ι) (F : (∀ i, X i) → ℝ)
    (g : ι → (∀ i, X i) → ℝ) (hg : ∀ i ∈ T, ∀ x (e : X i), g i (update x i e) = g i x)
    (hg1 : ∀ i ∈ T, ∀ x, |g i x| ≤ 1) :
    (∑ x, (PMF.pi ν x).toReal * (F x * ∏ i ∈ T, g i x)) ^ (2 ^ #T) ≤
      ∑ a, (PMF.pi ν a).toReal * ∑ b, (PMF.pi ν b).toReal *
        ∏ S ∈ T.powerset, F (S.piecewise b a) := by
  induction T using Finset.induction_on generalizing F g with
  | empty =>
    simp only [card_empty, pow_zero, pow_one, prod_empty, mul_one, powerset_empty, prod_singleton,
      piecewise_empty]
    refine le_of_eq (sum_congr rfl fun a _ => ?_)
    rw [← sum_mul, PMF.sum_toReal, one_mul]
  | @insert j T hj ih =>
    rw [card_insert_of_notMem hj, pow_succ', pow_mul]
    have hstep := sum_pi_resample_step ν hj F g
      (hg j (mem_insert_self j T)) (hg1 j (mem_insert_self j T))
    have hih (c d : X j) :
        (∑ x, (PMF.pi ν x).toReal * ((F (update x j c) * F (update x j d)) *
          ∏ i ∈ T, (g i (update x j c) * g i (update x j d)))) ^ (2 ^ #T) ≤
        ∑ a, (PMF.pi ν a).toReal * ∑ b, (PMF.pi ν b).toReal *
          ∏ S ∈ T.powerset,
            (F (update (S.piecewise b a) j c) * F (update (S.piecewise b a) j d)) :=
      ih (fun x => F (update x j c) * F (update x j d))
        (fun i x => g i (update x j c) * g i (update x j d))
        (fun i hi x e => by
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          rw [update_comm hij e c x, update_comm hij e d x,
            hg i (mem_insert_of_mem hi), hg i (mem_insert_of_mem hi)])
        (fun i hi x => by
          rw [abs_mul]
          nlinarith [hg1 i (mem_insert_of_mem hi) (update x j c),
            hg1 i (mem_insert_of_mem hi) (update x j d),
            abs_nonneg (g i (update x j c)), abs_nonneg (g i (update x j d))])
    calc ((∑ x, (PMF.pi ν x).toReal * (F x * ∏ i ∈ insert j T, g i x)) ^ 2) ^ (2 ^ #T)
        ≤ (∑ c : X j, (ν j c).toReal * ∑ d : X j, (ν j d).toReal *
            ∑ x, (PMF.pi ν x).toReal * ((F (update x j c) * F (update x j d)) *
              ∏ i ∈ T, (g i (update x j c) * g i (update x j d)))) ^ (2 ^ #T) :=
          pow_le_pow_left₀ (sq_nonneg _) hstep _
      _ ≤ ∑ c : X j, (ν j c).toReal * ∑ d : X j, (ν j d).toReal *
            (∑ x, (PMF.pi ν x).toReal * ((F (update x j c) * F (update x j d)) *
              ∏ i ∈ T, (g i (update x j c) * g i (update x j d)))) ^ (2 ^ #T) := by
          refine (pow_two_pow_sum_pmf_le (ν j) _ _).trans ?_
          exact sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left (pow_two_pow_sum_pmf_le (ν j) _ _) ENNReal.toReal_nonneg
      _ ≤ ∑ c : X j, (ν j c).toReal * ∑ d : X j, (ν j d).toReal *
            ∑ a, (PMF.pi ν a).toReal * ∑ b, (PMF.pi ν b).toReal *
              ∏ S ∈ T.powerset,
                (F (update (S.piecewise b a) j c) * F (update (S.piecewise b a) j d)) :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
            (sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hih c d) ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg
      _ = ∑ a, (PMF.pi ν a).toReal * ∑ b, (PMF.pi ν b).toReal *
            ∏ S ∈ (insert j T).powerset, F (S.piecewise b a) :=
          sum_pi_cube_resample ν hj F

/-- **Sharp `(k - 1)`-cube correlation bound** (strengthening the uniform `2 ^ k`-exponent
criterion of [Raz2000], §3, Theorem 3.2): leaving an anchor player `i₀` un-doubled halves the
exponent from `2 ^ k` to `2 ^ (k - 1)` and extends from the uniform measure to every finite product
distribution `PMF.pi ν` and every `k ≥ 1` (including `k = 1`). -/
theorem abs_sum_pi_mul_prod_pow_pred_le (i₀ : ι) (ν : ∀ i, PMF (X i)) (F : (∀ i, X i) → ℝ)
    (g : ι → (∀ i, X i) → ℝ) (hg : ∀ i, ∀ x (e : X i), g i (update x i e) = g i x)
    (hg1 : ∀ i, ∀ x, |g i x| ≤ 1) :
    |∑ x, (PMF.pi ν x).toReal * (F x * ∏ i, g i x)| ^ (2 ^ (Fintype.card ι - 1)) ≤
      ∑ a, (PMF.pi ν a).toReal * ∑ b, (PMF.pi ν b).toReal *
        |∑ c : X i₀, (ν i₀ c).toReal *
          ∏ S ∈ (univ.erase i₀).powerset, F (update (S.piecewise b a) i₀ c)| := by
  set T : Finset ι := univ.erase i₀
  have hTcard : #T = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ i₀), card_univ]
  have hi₀T : i₀ ∉ T := notMem_erase i₀ univ
  have hsplit : ∀ x, F x * ∏ i, g i x = (F x * g i₀ x) * ∏ i ∈ T, g i x := fun x => by
    rw [← mul_prod_erase univ (fun i => g i x) (mem_univ i₀)]
    ring
  rw [← hTcard]
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · rw [hTe, card_empty, pow_zero, pow_one]
    have hsum : ∑ x, (PMF.pi ν x).toReal * (F x * ∏ i, g i x) =
        ∑ a, (PMF.pi ν a).toReal * (g i₀ a *
          ∑ c : X i₀, (ν i₀ c).toReal * F (update a i₀ c)) := by
      rw [Probability.PMF.sum_pi_mul_update ν i₀]
      refine sum_congr rfl fun a _ => congrArg _ ?_
      rw [mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [hsplit, hTe, prod_empty, mul_one, hg i₀ a c]
      ring
    rw [hsum]
    calc |∑ a, (PMF.pi ν a).toReal * (g i₀ a * ∑ c : X i₀, (ν i₀ c).toReal * F (update a i₀ c))|
        ≤ ∑ a, |(PMF.pi ν a).toReal * (g i₀ a * ∑ c : X i₀, (ν i₀ c).toReal * F (update a i₀ c))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, (PMF.pi ν a).toReal * |∑ c : X i₀, (ν i₀ c).toReal * F (update a i₀ c)| := by
          refine sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (abs_nonneg _) (hg1 i₀ a)) ENNReal.toReal_nonneg
      _ = ∑ a, (PMF.pi ν a).toReal * ∑ b, (PMF.pi ν b).toReal *
            |∑ c : X i₀, (ν i₀ c).toReal *
              ∏ S ∈ (∅ : Finset ι).powerset, F (update (S.piecewise b a) i₀ c)| := by
          refine sum_congr rfl fun a _ => congrArg _ ?_
          simp only [powerset_empty, prod_singleton, piecewise_empty, ← sum_mul, PMF.sum_toReal,
            one_mul]
  · have hTpos : #T ≠ 0 := Finset.card_ne_zero.mpr hTne
    rw [(Nat.even_pow' hTpos |>.mpr even_two).pow_abs]
    simp_rw [hsplit]
    refine (pow_sum_pi_mul_prod_le ν T (fun x => F x * g i₀ x) g
      (fun i _ => hg i) (fun i _ => hg1 i)).trans ?_
    rw [Probability.PMF.sum_pi_mul_update ν i₀]
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    calc ∑ c : X i₀, (ν i₀ c).toReal * ∑ b, (PMF.pi ν b).toReal *
          ∏ S ∈ T.powerset, (F (S.piecewise b (update a i₀ c)) *
            g i₀ (S.piecewise b (update a i₀ c)))
        = ∑ b, (PMF.pi ν b).toReal *
            ((∏ S ∈ T.powerset, g i₀ (S.piecewise b a)) *
              ∑ c : X i₀, (ν i₀ c).toReal *
                ∏ S ∈ T.powerset, F (update (S.piecewise b a) i₀ c)) := by
          calc _ = ∑ c : X i₀, (ν i₀ c).toReal * ∑ b, (PMF.pi ν b).toReal *
                ((∏ S ∈ T.powerset, g i₀ (S.piecewise b a)) *
                  ∏ S ∈ T.powerset, F (update (S.piecewise b a) i₀ c)) := by
                refine sum_congr rfl fun c _ => congrArg _ (sum_congr rfl fun b _ => congrArg _ ?_)
                rw [prod_mul_distrib]
                have hF : ∏ S ∈ T.powerset, F (S.piecewise b (update a i₀ c)) =
                    ∏ S ∈ T.powerset, F (update (S.piecewise b a) i₀ c) :=
                  prod_congr rfl fun S hS => by
                    rw [piecewise_update_left_of_notMem (fun h => hi₀T (mem_powerset.mp hS h))]
                have hG : ∏ S ∈ T.powerset, g i₀ (S.piecewise b (update a i₀ c)) =
                    ∏ S ∈ T.powerset, g i₀ (S.piecewise b a) :=
                  prod_congr rfl fun S hS => by
                    rw [piecewise_update_left_of_notMem (fun h => hi₀T (mem_powerset.mp hS h)),
                      hg i₀]
                rw [hF, hG, mul_comm]
            _ = _ := by sum_ring
      _ ≤ ∑ b, (PMF.pi ν b).toReal *
            |∑ c : X i₀, (ν i₀ c).toReal *
              ∏ S ∈ T.powerset, F (update (S.piecewise b a) i₀ c)| := by
          refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hG_le : |∏ S ∈ T.powerset, g i₀ (S.piecewise b a)| ≤ 1 := by
            refine Finset.induction_on T.powerset (by simp) fun S s hS ih => ?_
            rw [prod_insert hS, abs_mul]
            exact (mul_le_mul (hg1 i₀ _) ih (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          calc (∏ S ∈ T.powerset, g i₀ (S.piecewise b a)) *
                ∑ c : X i₀, (ν i₀ c).toReal *
                  ∏ S ∈ T.powerset, F (update (S.piecewise b a) i₀ c)
              ≤ |(∏ S ∈ T.powerset, g i₀ (S.piecewise b a)) *
                  ∑ c : X i₀, (ν i₀ c).toReal *
                    ∏ S ∈ T.powerset, F (update (S.piecewise b a) i₀ c)| := le_abs_self _
            _ = |∏ S ∈ T.powerset, g i₀ (S.piecewise b a)| *
                  |∑ c : X i₀, (ν i₀ c).toReal *
                    ∏ S ∈ T.powerset, F (update (S.piecewise b a) i₀ c)| := abs_mul _ _
            _ ≤ |∑ c : X i₀, (ν i₀ c).toReal *
                  ∏ S ∈ T.powerset, F (update (S.piecewise b a) i₀ c)| :=
                mul_le_of_le_one_left (abs_nonneg _) hG_le

/-- The sharp `(k - 1)`-cube expectation of `f : (∀ i, X i) → Bool` relative to an anchor player
`i₀` under a product distribution `PMF.pi ν`:
`𝔼_{a, b ~ π ν} |𝔼_{c ~ ν i₀} ∏_{S ⊆ univ.erase i₀} (-1) ^ f ((S.piecewise b a)[i₀ := c])|`. -/
@[expose] noncomputable def anchorCubeExpectationPMF (i₀ : ι) (ν : ∀ i, PMF (X i))
    (f : (∀ i, X i) → Bool) : ℝ :=
  ∑ a, (PMF.pi ν a).toReal * ∑ b, (PMF.pi ν b).toReal *
    |∑ c : X i₀, (ν i₀ c).toReal *
      ∏ S ∈ (univ.erase i₀).powerset, signVal (f (update (S.piecewise b a) i₀ c))|

/-- The uniform-distribution sharp `(k - 1)`-cube expectation of `f : (∀ i, X i) → Bool` relative
to an anchor player `i₀`:
`𝔼 a, 𝔼 b, |𝔼 c : X i₀, ∏ S ∈ (univ.erase i₀).powerset, (-1) ^ f ((S.piecewise b a)[i₀ := c])|`. -/
@[expose] noncomputable def anchorCubeExpectation (i₀ : ι) (f : (∀ i, X i) → Bool) : ℝ :=
  𝔼 a, 𝔼 b, |𝔼 c : X i₀,
    ∏ S ∈ (univ.erase i₀).powerset, signVal (f (update (S.piecewise b a) i₀ c))|

theorem anchorCubeExpectationPMF_nonneg (i₀ : ι) (ν : ∀ i, PMF (X i))
    (f : (∀ i, X i) → Bool) : 0 ≤ anchorCubeExpectationPMF i₀ ν f :=
  sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)

theorem anchorCubeExpectationPMF_le_one (i₀ : ι) (ν : ∀ i, PMF (X i))
    (f : (∀ i, X i) → Bool) : anchorCubeExpectationPMF i₀ ν f ≤ 1 := by
  refine Probability.PMF.sum_toReal_mul_le_of_support (PMF.pi ν) fun a _ =>
    Probability.PMF.sum_toReal_mul_le_of_support (PMF.pi ν) fun b _ =>
      Probability.PMF.abs_sum_toReal_mul_le_of_support (ν i₀) fun c _ => ?_
  rw [abs_prod, prod_eq_one fun _ _ => abs_signVal _]

theorem anchorCubeExpectation_nonneg (i₀ : ι) (f : (∀ i, X i) → Bool) :
    0 ≤ anchorCubeExpectation i₀ f :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => abs_nonneg _

theorem anchorCubeExpectationPMF_uniformOfFintype [∀ i, Nonempty (X i)] (i₀ : ι)
    (f : (∀ i, X i) → Bool) :
    anchorCubeExpectationPMF i₀ (fun i => PMF.uniformOfFintype (X i)) f =
      anchorCubeExpectation i₀ f := by
  simp only [anchorCubeExpectationPMF, anchorCubeExpectation, PMF.pi_uniformOfFintype,
    Probability.PMF.sum_uniformOfFintype_toReal_mul]

theorem anchorCubeExpectation_le_one [∀ i, Nonempty (X i)] (i₀ : ι) (f : (∀ i, X i) → Bool) :
    anchorCubeExpectation i₀ f ≤ 1 := by
  rw [← anchorCubeExpectationPMF_uniformOfFintype]
  exact anchorCubeExpectationPMF_le_one i₀ _ f

end BNSChung

end Cslib.Communication.NOF
