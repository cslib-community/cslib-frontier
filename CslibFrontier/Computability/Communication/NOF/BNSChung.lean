/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.Cube
public import CslibFrontier.Computability.Communication.NOF.GeneralizedInnerProduct
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.Product.Resample
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp `(k - 1)`-cube BNS–Chung discrepancy criterion

`CslibFrontier.Computability.Communication.NOF.Cube` formalizes the uniform `k`-cube BNS–Chung
discrepancy bound `disc(f) ^ (2 ^ k) ≤ E(f)` (`NOF.discrepancy_uniformOfFintype_pow_le`), matching
[Raz, §3, Theorem 3.2 (preprint p. 4; proof in §§4–5, pp. 4–7)][Raz2000] and
[Jukna, §5.5, Theorem 5.12 (draft `bool-V7.pdf`, printed p. 142 / PDF p. 149)][Jukna2012]
(which credit [Chung1990] and [BabaiNisanSzegedy1992], whose primary PDFs were not inspected here).
In Raz [Raz2000], both Theorem 3.2 and the resulting public-coin communication bound
`C_{1/2 - ε}(f) = Ω(2 ^ (-k) log₂ (1 / E(f)) + log₂ ε)` (§3, Theorem 3.1, p. 4, via §2,
Lemma 2.1, p. 3) are stated for the **uniform** distribution over `X₁ × ... × Xₖ` with exponent
`2 ^ k`.

This module proves two strict strengthenings of that criterion by leaving one designated anchor
player `i₀` un-doubled — applying Cauchy–Schwarz only to the remaining `k - 1` players
`i ∈ univ.erase i₀` and bounding player `i₀`'s cylinder indicator by `1` after resampling `x i₀`:

1. **Exponent halving (`2 ^ (k - 1)` vs `2 ^ k`)**: under the uniform distribution
   (`PMF.uniformOfFintype`), `disc(f) ^ (2 ^ (k - 1)) ≤ anchorCubeExpectation i₀ f`
   (`NOF.discrepancy_uniformOfFintype_pow_pred_le`), which strictly strengthens Raz's Theorem 3.2
   since `anchorCubeExpectation i₀ f ^ 2 ≤ cubeExpectation f` by Cauchy–Schwarz on the inner
   expectation (`NOF.anchorCubeExpectation_sq_le_cubeExpectation`), and yields explicit-constant
   non-asymptotic sharpenings of Raz's Theorem 3.1 for public-coin and deterministic protocols
   (`NOF.PublicCoin.log_bound_of_anchorCubeExpectation_le`,
   `NOF.Protocol.log_bound_of_anchorCubeExpectation_le`).
2. **Arbitrary product-measure extension (`PMF.pi ν` vs uniform)**: whereas Raz's Theorems 3.1–3.2
   and Jukna's Theorem 5.12 are stated strictly for the uniform measure, the full `(k - 1)`-cube
   criterion here holds for every finite product distribution `PMF.pi ν`
   (`NOF.discrepancy_pi_pow_pred_le`,
   `NOF.PublicCoin.pow_two_mul_le_anchorCubeExpectationPMF`,
   `NOF.Protocol.one_le_two_pow_mul_anchorCubeExpectationPMF`):

`disc_{π ν}(f) ^ (2 ^ (k - 1))`
`  ≤ 𝔼_{a, b ~ π ν} |𝔼_{c ~ ν i₀} ∏_{S ⊆ univ.erase i₀} (-1) ^ f ((S.piecewise b a)[i₀ := c])|`

For the generalized inner product `NOF.gip` ([Jukna, §5.6, Theorem 5.15, p. 144][Jukna2012]),
this immediately sharpens the discrepancy exponent to
`disc(GIP) ^ (2 ^ (k - 1)) ≤ (1 - 1 / 2 ^ (k - 1)) ^ n` (`NOF.discrepancy_gip_pow_pred_le`),
improving the deterministic and randomized BNS bounds by a factor of `2`
(`n ≤ 4 ^ (k - 1) * c` and `n < 4 ^ (k - 1) * (c + 2)`). For multiparty matrix multiplication
([Raz, §6, pp. 7–8][Raz2000]), leaving player `0` un-doubled yields Raz's `Ω(m / 2 ^ k)` lower
bound with the sharper `2 ^ (k - 1)` exponent.

## Main definitions

* `Cslib.Communication.NOF.anchorCubeExpectationPMF`: the sharp `(k - 1)`-cube expectation
  relative to an anchor player `i₀` under a product distribution `PMF.pi ν`.
* `Cslib.Communication.NOF.anchorCubeExpectation`: its uniform-distribution specialization.

## Main results

* `Cslib.Communication.NOF.pow_sum_pi_mul_prod_le`: weighted cube lemma for any player subset `T`
  and product distribution `PMF.pi ν`.
* `Cslib.Communication.NOF.abs_sum_pi_mul_prod_pow_pred_le`: sharp `(k - 1)`-cube correlation
  bound for any product distribution `PMF.pi ν` and anchor player `i₀`.
* `Cslib.Communication.NOF.discrepancy_pi_pow_pred_le`,
  `Cslib.Communication.NOF.discrepancy_uniformOfFintype_pow_pred_le`,
  `Cslib.Communication.NOF.pow_le_pow_mul_anchorCubeExpectation`: sharp `(k - 1)`-cube
  BNS–Chung discrepancy criterion (arbitrary product measure and uniform specialization) and
  uniform discrepancy-to-anchor-cube bridge.
* `Cslib.Communication.NOF.anchorCubeExpectation_sq_le_cubeExpectation`: strict refinement of the
  `2 ^ k`-exponent `NOF.cubeExpectation` of [Raz, §3, Theorem 3.2][Raz2000].
* `Cslib.Communication.NOF.PublicCoin.pow_two_mul_le_anchorCubeExpectationPMF`,
  `Cslib.Communication.NOF.PublicCoin.pow_two_mul_le_anchorCubeExpectation`,
  `Cslib.Communication.NOF.Protocol.one_le_two_pow_mul_anchorCubeExpectationPMF`,
  `Cslib.Communication.NOF.Protocol.one_le_two_pow_mul_anchorCubeExpectation`,
  `Cslib.Communication.NOF.PublicCoin.log_bound_of_anchorCubeExpectation_le`,
  `Cslib.Communication.NOF.Protocol.log_bound_of_anchorCubeExpectation_le`: randomized and
  deterministic communication-complexity lower bounds sharpening [Raz, §3, Theorem 3.1][Raz2000].
* `Cslib.Communication.NOF.anchorCubeExpectation_gip`,
  `Cslib.Communication.NOF.discrepancy_gip_pow_pred_le`,
  `Cslib.Communication.NOF.Protocol.le_four_pow_pred_mul_of_ecomplexityFun_gip_le`,
  `Cslib.Communication.NOF.PublicCoin.lt_four_pow_pred_mul_of_ecomplexityFun_gip_le`: sharper
  `4 ^ (k - 1)` BNS lower bounds for `NOF.gip`.

## References

* [R. Raz, *The BNS–Chung criterion for multi-party communication complexity*, Computational
  Complexity 9(2), pp. 113–122][Raz2000] (preprint `raz-bns-chung.pdf`, §§1–5, pp. 1–7:
  Lemma 2.1, Theorems 3.1 and 3.2)
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012] (author draft
  `bool-V7.pdf`, §5.5 Theorem 5.12, printed pp. 142–144 / PDF pp. 149–151; §5.6 Theorem 5.15,
  printed pp. 144–145 / PDF pp. 151–152)
* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992] (cited historically via [Raz2000] and
  [Jukna2012]; primary PDF not inspected)
* [F. R. K. Chung, *Quasi-random classes of hypergraphs*][Chung1990] (cited historically via
  [Raz2000] and [Jukna2012]; primary PDF not inspected)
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

private theorem sum_mul_four {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (w₁ : α → ℝ) (w₂ : β → ℝ) (w₃ : γ → ℝ) (w₄ : δ → ℝ) (F : α → β → γ → δ → ℝ) :
    ∑ a, w₁ a * ∑ b, w₂ b * ∑ c, w₃ c * ∑ d, w₄ d * F a b c d =
      ∑ a, ∑ b, ∑ c, ∑ d, w₁ a * w₂ b * w₃ c * w₄ d * F a b c d := by
  simp only [mul_sum, mul_assoc]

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
    calc ∑ x, (PMF.pi ν x).toReal * g j x ^ 2
        ≤ ∑ x, (PMF.pi ν x).toReal * 1 := sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left
            ((sq_abs _).symm.trans_le (pow_le_one₀ (abs_nonneg _) (hg1j x)))
            ENNReal.toReal_nonneg
      _ = 1 := by simp only [mul_one, PMF.sum_toReal]
  refine hcs.trans_eq ?_
  calc ∑ x, (PMF.pi ν x).toReal *
        (∑ c : X j, (ν j c).toReal * (F (update x j c) * ∏ i ∈ T, g i (update x j c))) ^ 2
      = ∑ x, ∑ c : X j, ∑ d : X j, (ν j c).toReal * ((ν j d).toReal *
          ((PMF.pi ν x).toReal * ((F (update x j c) * F (update x j d)) *
            ∏ i ∈ T, (g i (update x j c) * g i (update x j d))))) := by
        refine sum_congr rfl fun x _ => ?_
        rw [sq, sum_mul, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [prod_mul_distrib]
        ring
    _ = ∑ c : X j, ∑ x, ∑ d : X j, (ν j c).toReal * ((ν j d).toReal *
          ((PMF.pi ν x).toReal * ((F (update x j c) * F (update x j d)) *
            ∏ i ∈ T, (g i (update x j c) * g i (update x j d))))) := sum_comm
    _ = ∑ c : X j, (ν j c).toReal * ∑ d : X j, (ν j d).toReal *
          ∑ x, (PMF.pi ν x).toReal * ((F (update x j c) * F (update x j d)) *
            ∏ i ∈ T, (g i (update x j c) * g i (update x j d))) := by
        refine sum_congr rfl fun c _ => ?_
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum, mul_sum]

private theorem sum_pi_cube_resample {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι]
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
  simp_rw [hprod]
  rw [sum_mul_four, sum_mul_four, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  calc ∑ a, ∑ b, ∑ d : X j,
        (PMF.pi ν a).toReal * (ν j c).toReal * (PMF.pi ν b).toReal * (ν j d).toReal *
          ∏ S ∈ T.powerset,
            (F (update (S.piecewise b a) j c) * F (update (S.piecewise b a) j d))
      = ∑ a, ∑ d : X j, ∑ b,
          (PMF.pi ν a).toReal * (ν j c).toReal * (PMF.pi ν b).toReal * (ν j d).toReal *
            ∏ S ∈ T.powerset,
              (F (update (S.piecewise b a) j c) * F (update (S.piecewise b a) j d)) :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ d : X j, ∑ a, ∑ b,
          (PMF.pi ν a).toReal * (ν j c).toReal * (PMF.pi ν b).toReal * (ν j d).toReal *
            ∏ S ∈ T.powerset,
              (F (update (S.piecewise b a) j c) * F (update (S.piecewise b a) j d)) := sum_comm
    _ = ∑ d : X j, ∑ a, ∑ b,
          (ν j c).toReal * (ν j d).toReal * (PMF.pi ν a).toReal * (PMF.pi ν b).toReal *
            ∏ S ∈ T.powerset,
              (F (update (S.piecewise b a) j c) * F (update (S.piecewise b a) j d)) :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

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
  · -- `k = 1`: `T = ∅`, `2 ^ 0 = 1`; resample `i₀` directly and bound `|g i₀| ≤ 1`.
    rw [hTe, card_empty, pow_zero, pow_one]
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
  · -- `k ≥ 2`: `2 ^ #T` is even, so `|·| ^ (2 ^ #T) = (·) ^ (2 ^ #T)`.
    have hTpos : #T ≠ 0 := Finset.card_ne_zero.mpr hTne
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
          calc _ = ∑ c : X i₀, ∑ b, (PMF.pi ν b).toReal * ((ν i₀ c).toReal *
                ((∏ S ∈ T.powerset, g i₀ (S.piecewise b a)) *
                  ∏ S ∈ T.powerset, F (update (S.piecewise b a) i₀ c))) := by
                refine sum_congr rfl fun c _ => ?_
                rw [mul_sum]
                refine sum_congr rfl fun b _ => ?_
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
                rw [hF, hG]
                ring
            _ = ∑ b, ∑ c : X i₀, (PMF.pi ν b).toReal * ((ν i₀ c).toReal *
                  ((∏ S ∈ T.powerset, g i₀ (S.piecewise b a)) *
                    ∏ S ∈ T.powerset, F (update (S.piecewise b a) i₀ c))) := sum_comm
            _ = _ := by
                refine sum_congr rfl fun b _ => ?_
                rw [mul_sum, mul_sum]
                refine sum_congr rfl fun c _ => by ring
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
  have hinner : ∀ a b : ∀ i, X i,
      |∑ c : X i₀, (ν i₀ c).toReal *
        ∏ S ∈ (univ.erase i₀).powerset, signVal (f (update (S.piecewise b a) i₀ c))| ≤ 1 := by
    intro a b
    calc _ ≤ ∑ c : X i₀, |(ν i₀ c).toReal *
              ∏ S ∈ (univ.erase i₀).powerset, signVal (f (update (S.piecewise b a) i₀ c))| :=
            abs_sum_le_sum_abs _ _
      _ = ∑ c : X i₀, (ν i₀ c).toReal := sum_congr rfl fun c _ => by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_prod,
              prod_eq_one fun _ _ => abs_signVal _, mul_one]
      _ = 1 := PMF.sum_toReal (ν i₀)
  calc anchorCubeExpectationPMF i₀ ν f
      ≤ ∑ a, (PMF.pi ν a).toReal * ∑ b, (PMF.pi ν b).toReal * 1 :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hinner a b) ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg
    _ = 1 := by simp only [mul_one, PMF.sum_toReal]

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

/-- **Strict refinement of `NOF.cubeExpectation`**: by Cauchy–Schwarz on the inner expectation
over player `i₀`'s input, `anchorCubeExpectation i₀ f ^ 2 ≤ cubeExpectation f`. -/
theorem anchorCubeExpectation_sq_le_cubeExpectation [∀ i, Nonempty (X i)] (i₀ : ι)
    (f : (∀ i, X i) → Bool) :
    anchorCubeExpectation i₀ f ^ 2 ≤ cubeExpectation f := by
  set T : Finset ι := univ.erase i₀
  have hi₀T : i₀ ∉ T := notMem_erase i₀ univ
  have hTins : insert i₀ T = univ := insert_erase (mem_univ i₀)
  let Z : (∀ i, X i) → (∀ i, X i) → ℝ := fun a b =>
    𝔼 c : X i₀, ∏ S ∈ T.powerset, signVal (f (update (S.piecewise b a) i₀ c))
  calc anchorCubeExpectation i₀ f ^ 2
      = (𝔼 a, 𝔼 b, |Z a b|) ^ 2 := rfl
    _ ≤ 𝔼 a, (𝔼 b, |Z a b|) ^ 2 := sq_expect_le_expect_sq _ _
    _ ≤ 𝔼 a, 𝔼 b, |Z a b| ^ 2 := Finset.expect_le_expect fun a _ => sq_expect_le_expect_sq _ _
    _ = 𝔼 a, 𝔼 b, Z a b ^ 2 :=
        Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => sq_abs _
    _ = 𝔼 c : X i₀, 𝔼 d : X i₀, 𝔼 a, 𝔼 b, ∏ S ∈ T.powerset,
          (signVal (f (update (S.piecewise b a) i₀ c)) *
            signVal (f (update (S.piecewise b a) i₀ d))) := by
        calc 𝔼 a, 𝔼 b, Z a b ^ 2
            = 𝔼 a, 𝔼 b, 𝔼 c : X i₀, 𝔼 d : X i₀, ∏ S ∈ T.powerset,
                (signVal (f (update (S.piecewise b a) i₀ c)) *
                  signVal (f (update (S.piecewise b a) i₀ d))) := by
              refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => ?_
              dsimp only [Z]
              rw [sq, Fintype.expect_mul_expect]
              refine Finset.expect_congr rfl fun c _ => Finset.expect_congr rfl fun d _ => ?_
              rw [prod_mul_distrib]
          _ = 𝔼 a, 𝔼 c : X i₀, 𝔼 b, 𝔼 d : X i₀, ∏ S ∈ T.powerset,
                (signVal (f (update (S.piecewise b a) i₀ c)) *
                  signVal (f (update (S.piecewise b a) i₀ d))) :=
              Finset.expect_congr rfl fun a _ => Finset.expect_comm _ _ _
          _ = 𝔼 c : X i₀, 𝔼 a, 𝔼 b, 𝔼 d : X i₀, ∏ S ∈ T.powerset,
                (signVal (f (update (S.piecewise b a) i₀ c)) *
                  signVal (f (update (S.piecewise b a) i₀ d))) := Finset.expect_comm _ _ _
          _ = 𝔼 c : X i₀, 𝔼 a, 𝔼 d : X i₀, 𝔼 b, ∏ S ∈ T.powerset,
                (signVal (f (update (S.piecewise b a) i₀ c)) *
                  signVal (f (update (S.piecewise b a) i₀ d))) :=
              Finset.expect_congr rfl fun c _ =>
                Finset.expect_congr rfl fun a _ => Finset.expect_comm _ _ _
          _ = _ := Finset.expect_congr rfl fun c _ => Finset.expect_comm _ _ _
    _ = cubeExpectation f := by
        have hsum := sum_pi_cube_resample (fun i => PMF.uniformOfFintype (X i)) hi₀T
          (fun x => signVal (f x))
        simp only [PMF.pi_uniformOfFintype, Probability.PMF.sum_uniformOfFintype_toReal_mul, hTins,
          powerset_univ] at hsum
        exact hsum

/-- **The sharp `(k - 1)`-cube BNS–Chung discrepancy criterion for arbitrary product distributions**
(strictly strengthening the uniform `2 ^ k`-exponent bound of [Raz2000], §3, Theorem 3.2 and
[Jukna2012], §5.5, Theorem 5.12): for any anchor player `i₀ : ι` and any product distribution
`PMF.pi ν`, `disc_{π ν}(f) ^ (2 ^ (k - 1)) ≤ anchorCubeExpectationPMF i₀ ν f`. -/
theorem discrepancy_pi_pow_pred_le (i₀ : ι) (ν : ∀ i, PMF (X i)) (f : (∀ i, X i) → Bool) :
    discrepancy (PMF.pi ν) f ^ (2 ^ (Fintype.card ι - 1)) ≤
      anchorCubeExpectationPMF i₀ ν f := by
  obtain ⟨φ, hφ⟩ := ViewProtocol.exists_abs_sum_eq_discrepancy view (PMF.pi ν) f
  rw [discrepancy, ← hφ]
  have hsum : ∑ x with x ∈ cylinderIntersection φ, (PMF.pi ν x).toReal * signVal (f x) =
      ∑ x, (PMF.pi ν x).toReal *
        (signVal (f x) * ∏ i, if φ i (view i x) = true then (1 : ℝ) else 0) := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ cylinderIntersection φ
    · rw [ite_eq_left hx,
        prod_eq_one fun i _ => ite_eq_left (ViewProtocol.mem_viewCylinder.mp hx i), mul_one]
    · rw [ite_eq_right hx]
      obtain ⟨i, hi⟩ := not_forall.mp (ViewProtocol.mem_viewCylinder.not.mp hx)
      rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), mul_zero, mul_zero]
  rw [hsum]
  exact abs_sum_pi_mul_prod_pow_pred_le i₀ ν (fun x => signVal (f x))
    (fun i x => if φ i (view i x) = true then (1 : ℝ) else 0)
    (fun i x e => by rw [view_update_self])
    (fun i x => by split_ifs <;> simp)

/-- **The sharp `(k - 1)`-cube BNS–Chung discrepancy criterion under the uniform distribution**
(refining the uniform `2 ^ k`-exponent criterion of [Raz2000], §3, Theorem 3.2 and
[Jukna2012], §5.5, Theorem 5.12): for any anchor player `i₀ : ι`,
`disc(f) ^ (2 ^ (k - 1)) ≤ anchorCubeExpectation i₀ f`. -/
theorem discrepancy_uniformOfFintype_pow_pred_le [∀ i, Nonempty (X i)] (i₀ : ι)
    (f : (∀ i, X i) → Bool) :
    discrepancy (PMF.uniformOfFintype (∀ i, X i)) f ^ (2 ^ (Fintype.card ι - 1)) ≤
      anchorCubeExpectation i₀ f := by
  rw [← PMF.pi_uniformOfFintype, ← anchorCubeExpectationPMF_uniformOfFintype]
  exact discrepancy_pi_pow_pred_le i₀ (fun i => PMF.uniformOfFintype (X i)) f

end BNSChung

/-! ### Communication-complexity lower bounds from `anchorCubeExpectation` -/

section CommunicationBounds

variable {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]

private theorem pow_le_pow_mul_anchorCubeExpectationPMF (i₀ : ι) (ν : ∀ i, PMF (X i))
    {f : (∀ i, X i) → Bool} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A ≤ B * discrepancy (PMF.pi ν) f) :
    A ^ (2 ^ (Fintype.card ι - 1)) ≤
      B ^ (2 ^ (Fintype.card ι - 1)) * anchorCubeExpectationPMF i₀ ν f :=
  calc A ^ (2 ^ (Fintype.card ι - 1))
      ≤ (B * discrepancy (PMF.pi ν) f) ^ (2 ^ (Fintype.card ι - 1)) :=
        pow_le_pow_left₀ hA h _
    _ = B ^ (2 ^ (Fintype.card ι - 1)) *
          discrepancy (PMF.pi ν) f ^ (2 ^ (Fintype.card ι - 1)) := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (discrepancy_pi_pow_pred_le i₀ ν f) (pow_nonneg hB _)

/-- **Sharp `(k - 1)`-cube anchor bridge from uniform NOF discrepancy**: if
`A ≤ B * disc_unif(f)` (`0 ≤ A`, `0 ≤ B`), then
`A ^ (2 ^ (k - 1)) ≤ B ^ (2 ^ (k - 1)) * anchorCubeExpectation i₀ f`. -/
theorem pow_le_pow_mul_anchorCubeExpectation [∀ i, Nonempty (X i)] (i₀ : ι)
    {f : (∀ i, X i) → Bool} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A ≤ B * discrepancy (PMF.uniformOfFintype (∀ i, X i)) f) :
    A ^ (2 ^ (Fintype.card ι - 1)) ≤
      B ^ (2 ^ (Fintype.card ι - 1)) * anchorCubeExpectation i₀ f := by
  rw [← anchorCubeExpectationPMF_uniformOfFintype]
  rw [← PMF.pi_uniformOfFintype] at h
  exact pow_le_pow_mul_anchorCubeExpectationPMF i₀ (fun i => PMF.uniformOfFintype (X i)) hA hB h

private theorem pow_le_two_pow_mul_anchorCubeExpectationPMF (i₀ : ι) (ν : ∀ i, PMF (X i))
    {f : (∀ i, X i) → Bool} {c : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (h : A ≤ 2 ^ c * discrepancy (PMF.pi ν) f) :
    A ^ (2 ^ (Fintype.card ι - 1)) ≤
      2 ^ (c * 2 ^ (Fintype.card ι - 1)) * anchorCubeExpectationPMF i₀ ν f := by
  simpa only [pow_mul] using
    pow_le_pow_mul_anchorCubeExpectationPMF i₀ ν hA (by positivity) h

/-- **Public-coin communication trade-off from `anchorCubeExpectationPMF`**: if a public-coin
protocol sends at most `c` bits and achieves worst-case error at most `1 / 2 - γ` (`γ ≥ 0`), then
`(2 γ) ^ (2 ^ (k - 1)) ≤ 2 ^ (c * 2 ^ (k - 1)) * anchorCubeExpectationPMF i₀ ν f`. -/
theorem PublicCoin.pow_two_mul_le_anchorCubeExpectationPMF (i₀ : ι) (ν : ∀ i, PMF (X i))
    {f : (∀ i, X i) → Bool} {c : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (h : PublicCoin.ecomplexityFun (1 / 2 - γ) f ≤ c) :
    (2 * γ) ^ (2 ^ (Fintype.card ι - 1)) ≤
      2 ^ (c * 2 ^ (Fintype.card ι - 1)) * anchorCubeExpectationPMF i₀ ν f :=
  pow_le_two_pow_mul_anchorCubeExpectationPMF i₀ ν (by positivity)
    (ViewProtocol.PublicCoin.two_mul_le_two_pow_mul_discrepancy h (PMF.pi ν))

/-- Uniform-distribution specialization of `PublicCoin.pow_two_mul_le_anchorCubeExpectationPMF`. -/
theorem PublicCoin.pow_two_mul_le_anchorCubeExpectation [∀ i, Nonempty (X i)] (i₀ : ι)
    {f : (∀ i, X i) → Bool} {c : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (h : PublicCoin.ecomplexityFun (1 / 2 - γ) f ≤ c) :
    (2 * γ) ^ (2 ^ (Fintype.card ι - 1)) ≤
      2 ^ (c * 2 ^ (Fintype.card ι - 1)) * anchorCubeExpectation i₀ f := by
  rw [← anchorCubeExpectationPMF_uniformOfFintype]
  exact PublicCoin.pow_two_mul_le_anchorCubeExpectationPMF i₀
    (fun i => PMF.uniformOfFintype (X i)) hγ h

/-- **Deterministic communication trade-off from `anchorCubeExpectationPMF`**: an exact protocol
sending at most `c` bits satisfies
`1 ≤ 2 ^ (c * 2 ^ (k - 1)) * anchorCubeExpectationPMF i₀ ν f`. -/
theorem Protocol.one_le_two_pow_mul_anchorCubeExpectationPMF (i₀ : ι) (ν : ∀ i, PMF (X i))
    {f : (∀ i, X i) → Bool} {c : ℕ} (h : Protocol.ecomplexityFun f ≤ c) :
    1 ≤ 2 ^ (c * 2 ^ (Fintype.card ι - 1)) * anchorCubeExpectationPMF i₀ ν f := by
  simpa only [one_pow] using pow_le_two_pow_mul_anchorCubeExpectationPMF i₀ ν zero_le_one
    (ViewProtocol.one_le_two_pow_mul_discrepancy_of_ecomplexityFun_le h (PMF.pi ν))

/-- Uniform-distribution specialization of
`Protocol.one_le_two_pow_mul_anchorCubeExpectationPMF`. -/
theorem Protocol.one_le_two_pow_mul_anchorCubeExpectation [∀ i, Nonempty (X i)] (i₀ : ι)
    {f : (∀ i, X i) → Bool} {c : ℕ} (h : Protocol.ecomplexityFun f ≤ c) :
    1 ≤ 2 ^ (c * 2 ^ (Fintype.card ι - 1)) * anchorCubeExpectation i₀ f := by
  rw [← anchorCubeExpectationPMF_uniformOfFintype]
  exact Protocol.one_le_two_pow_mul_anchorCubeExpectationPMF i₀
    (fun i => PMF.uniformOfFintype (X i)) h

/-- **Logarithmic randomized communication lower bound from `anchorCubeExpectation`** (sharpening
[Raz2000], §3, Theorem 3.1 from `2 ^ k` to `2 ^ (k - 1)` with explicit constants under the uniform
distribution): if `anchorCubeExpectation i₀ f ≤ B` (`B > 0`), any public-coin protocol with
worst-case per-input error at most `1 / 2 - γ` (`γ > 0`) uses at least
`log (1 / B) / (log 2 * 2 ^ (k - 1)) - log (1 / (2 γ)) / log 2` bits. -/
theorem PublicCoin.log_bound_of_anchorCubeExpectation_le [∀ i, Nonempty (X i)] (i₀ : ι)
    {f : (∀ i, X i) → Bool} {c : ℕ} {γ B : ℝ} (hγ : 0 < γ) (hB : 0 < B)
    (hE : anchorCubeExpectation i₀ f ≤ B) (h : PublicCoin.ecomplexityFun (1 / 2 - γ) f ≤ c) :
    Real.log (1 / B) / (Real.log 2 * 2 ^ (Fintype.card ι - 1)) -
      Real.log (1 / (2 * γ)) / Real.log 2 ≤ c := by
  have hK : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card ι - 1) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp := (PublicCoin.pow_two_mul_le_anchorCubeExpectation i₀ hγ.le h).trans
    (mul_le_mul_of_nonneg_left hE (by positivity))
  have hlog := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_mul (by positivity) hB.ne', Real.log_pow] at hlog
  push_cast at hlog
  have hinvB : Real.log (1 / B) = -Real.log B := by rw [one_div, Real.log_inv]
  have hinvγ : Real.log (1 / (2 * γ)) = -Real.log (2 * γ) := by rw [one_div, Real.log_inv]
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  have hmul :
      ((c : ℝ) + Real.log (1 / (2 * γ)) / Real.log 2) *
          (Real.log 2 * (2 : ℝ) ^ (Fintype.card ι - 1)) =
        (c : ℝ) * (2 : ℝ) ^ (Fintype.card ι - 1) * Real.log 2 +
          (2 : ℝ) ^ (Fintype.card ι - 1) * Real.log (1 / (2 * γ)) := by
    rw [add_mul, ← mul_assoc (Real.log (1 / (2 * γ)) / Real.log 2) (Real.log 2),
      div_mul_cancel₀ _ hlog2.ne']
    ring
  rw [hmul, hinvB, hinvγ]
  linarith

/-- **Logarithmic deterministic communication lower bound from `anchorCubeExpectation`** (sharpening
[Raz2000], §3, Theorem 3.1 and [Jukna2012], §5.5, Theorem 5.12 from `2 ^ k` to `2 ^ (k - 1)` under
the uniform distribution): if `anchorCubeExpectation i₀ f ≤ B` (`B > 0`), any exact deterministic
protocol computing `f` uses at least `log (1 / B) / (log 2 * 2 ^ (k - 1))` bits. -/
theorem Protocol.log_bound_of_anchorCubeExpectation_le [∀ i, Nonempty (X i)] (i₀ : ι)
    {f : (∀ i, X i) → Bool} {c : ℕ} {B : ℝ} (hB : 0 < B)
    (hE : anchorCubeExpectation i₀ f ≤ B) (h : Protocol.ecomplexityFun f ≤ c) :
    Real.log (1 / B) / (Real.log 2 * 2 ^ (Fintype.card ι - 1)) ≤ c := by
  set K : ℕ := 2 ^ (Fintype.card ι - 1)
  have hK : (0 : ℝ) < K := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp := (Protocol.one_le_two_pow_mul_anchorCubeExpectation i₀ h).trans
    (mul_le_mul_of_nonneg_left hE (by positivity))
  have hlog := Real.log_le_log zero_lt_one hp
  rw [Real.log_one, Real.log_mul (by positivity) hB.ne', Real.log_pow] at hlog
  push_cast at hlog
  rw [div_le_iff₀ (by positivity), one_div, Real.log_inv]
  linarith

end CommunicationBounds

/-! ### Bonus: sharper `4 ^ (k - 1)` BNS lower bound for `NOF.gip` -/

section SharperGIP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sharp `(k - 1)`-cube expectation of the generalized inner product**: leaving player `i₀`
un-doubled yields `(1 - 1 / 2 ^ (k - 1)) ^ n`, improving the `2 ^ k`-cube bound
`(1 - 2 / 2 ^ k) ^ n` by halving the exponent to `2 ^ (k - 1)`. -/
theorem anchorCubeExpectation_gip (i₀ : ι) (n : ℕ) :
    anchorCubeExpectation (X := fun _ : ι => BitString n) i₀ gip =
      (1 - 1 / 2 ^ (Fintype.card ι - 1)) ^ n := by
  set T : Finset ι := univ.erase i₀
  have hTcard : #T = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ i₀), card_univ]
  -- Sum of `gip` over the `2 ^ (k - 1)` corners equals `c ⬝ᵥ u` with
  -- `u r = ∏_{i ∈ T} (b i r + a i r)`.
  have hcorner : ∀ (a b : ι → BitString n) (c : BitString n),
      ∏ S ∈ T.powerset, signVal (gip (update (S.piecewise b a) i₀ c)) =
        ∏ r : Fin n, signVal (c r * ∏ i ∈ T, (b i r + a i r)) := fun a b c => by
    rw [← signVal_sum, ← signVal_sum]
    congr 1
    simp only [gip]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun r _ => ?_
    have hpull : ∀ S ∈ T.powerset,
        (∏ i, update (S.piecewise b a) i₀ c i r) =
          c r * ∏ i ∈ T, S.piecewise b a i r := fun S _ => by
      rw [← mul_prod_erase univ _ (mem_univ i₀), update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
    rw [sum_congr rfl hpull, ← mul_sum]
    congr 1
    rw [Finset.prod_add]
    refine sum_congr rfl fun S hS => ?_
    rw [← Finset.prod_sdiff (mem_powerset.mp hS), mul_comm]
    exact congrArg₂ (· * ·)
      (prod_congr rfl fun i hi => by rw [piecewise_eq_of_mem _ _ _ hi])
      (prod_congr rfl fun i hi => by rw [piecewise_eq_of_notMem _ _ _ (mem_sdiff.mp hi).2])
  -- Averaging over `c : BitString n` evaluates to the `{0, 1}` indicator `∏ r, 1[u r = false]`.
  have hinner : ∀ a b : ι → BitString n,
      (𝔼 c : BitString n, ∏ S ∈ T.powerset, signVal (gip (update (S.piecewise b a) i₀ c))) =
        ∏ r : Fin n, if (∏ i ∈ T, (b i r + a i r)) = false then (1 : ℝ) else 0 := fun a b => by
    simp_rw [hcorner a b]
    rw [← Fintype.prod_expect (fun (r : Fin n) (cr : Bool) =>
      signVal (cr * ∏ i ∈ T, (b i r + a i r)))]
    refine prod_congr rfl fun r _ => ?_
    rw [Fintype.expect_bool]
    cases h : ∏ i ∈ T, (b i r + a i r)
    · rw [show false * false = false by decide, show true * false = false by decide]
      simp [signVal]
    · rw [show false * true = false by decide, show true * true = true by decide]
      simp [signVal]
  have habs : ∀ a b : ι → BitString n,
      |∏ r : Fin n, if (∏ i ∈ T, (b i r + a i r)) = false then (1 : ℝ) else 0| =
        ∏ r : Fin n, if (∏ i ∈ T, (b i r + a i r)) = false then (1 : ℝ) else 0 := fun a b =>
    abs_of_nonneg (prod_nonneg fun r _ => by split_ifs <;> norm_num)
  rw [anchorCubeExpectation]
  simp only [show univ.erase i₀ = T from rfl, hinner, habs]
  -- Shift `b ↦ b + a` and factor across the `n` independent coordinates.
  have hshift : ∀ a : ι → BitString n,
      (𝔼 b : ι → BitString n,
          ∏ r : Fin n, if (∏ i ∈ T, (b i r + a i r)) = false then (1 : ℝ) else 0) =
        𝔼 d : ι → BitString n,
          ∏ r : Fin n, if (∏ i ∈ T, d i r) = false then (1 : ℝ) else 0 := fun a =>
    Fintype.expect_equiv (Equiv.addRight a)
      (fun b => ∏ r : Fin n, if (∏ i ∈ T, (b i r + a i r)) = false then (1 : ℝ) else 0)
      (fun d => ∏ r : Fin n, if (∏ i ∈ T, d i r) = false then (1 : ℝ) else 0)
      fun _ => rfl
  simp only [hshift, Fintype.expect_const]
  rw [Fintype.expect_equiv (Equiv.piComm fun (_ : ι) (_ : Fin n) => Bool)
    (fun d : ι → Fin n → Bool => ∏ r : Fin n, if (∏ i ∈ T, d i r) = false then (1 : ℝ) else 0)
    (fun d' : Fin n → ι → Bool => ∏ r : Fin n, if (∏ i ∈ T, d' r i) = false then (1 : ℝ) else 0)
    fun _ => rfl,
    ← Fintype.prod_expect (fun (_ : Fin n) (v : ι → Bool) =>
      if (∏ i ∈ T, v i) = false then (1 : ℝ) else 0),
    prod_const, card_univ, Fintype.card_fin]
  congr 1
  have hind : ∀ v : ι → Bool,
      (if (∏ i ∈ T, v i) = false then (1 : ℝ) else 0) =
        1 - ∏ i, if i ∈ T then bitVal ℝ (v i) else 1 := fun v => by
    have hbv : (if (∏ i ∈ T, v i) = false then (1 : ℝ) else 0) = 1 - bitVal ℝ (∏ i ∈ T, v i) := by
      cases ∏ i ∈ T, v i <;> simp
    rw [hbv, bitVal_prod, prod_ite, prod_const_one, mul_one]
    congr 1
    exact prod_congr (by ext i; simp) fun _ _ => rfl
  simp_rw [hind]
  rw [Finset.expect_sub_distrib, Fintype.expect_const,
    ← Fintype.prod_expect (fun (i : ι) (b : Bool) => if i ∈ T then bitVal ℝ b else 1)]
  congr 1
  have hcoord : ∀ i : ι, (𝔼 b : Bool, if i ∈ T then bitVal ℝ b else 1) =
      if i ∈ T then (1 / 2 : ℝ) else 1 := fun i => by
    by_cases hi : i ∈ T
    · simp only [hi, ↓reduceIte, Fintype.expect_bool, bitVal_false, bitVal_true]
      norm_num
    · simp only [hi, ↓reduceIte, Fintype.expect_const]
  simp_rw [hcoord, prod_ite, prod_const_one, mul_one, prod_const]
  rw [show (univ.filter (· ∈ T)) = T by ext i; simp, hTcard, one_div, inv_pow, ← one_div]

/-- **Sharp `(k - 1)`-cube discrepancy bound for the generalized inner product**:
`disc(GIP) ^ (2 ^ (k - 1)) ≤ (1 - 1 / 2 ^ (k - 1)) ^ n` for every `k ≥ 1` and `n : ℕ`. -/
theorem discrepancy_gip_pow_pred_le [Nonempty ι] (n : ℕ) :
    discrepancy (PMF.uniformOfFintype (ι → BitString n)) gip ^ (2 ^ (Fintype.card ι - 1)) ≤
      (1 - 1 / 2 ^ (Fintype.card ι - 1)) ^ n := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [← anchorCubeExpectation_gip i₀ n]
  exact discrepancy_uniformOfFintype_pow_pred_le (X := fun _ : ι => BitString n) i₀ gip

private theorem le_four_pow_pred_of_pow_le {m n c : ℕ} {A t : ℝ} (hA : 0 < A)
    (hAt : A⁻¹ ≤ Real.exp t)
    (h : A ^ (2 ^ m) ≤ 2 ^ (c * 2 ^ m) * (1 - 1 / 2 ^ m) ^ n) :
    (n : ℝ) ≤ 4 ^ m * (c + t) := by
  have hsq : A ^ (2 ^ (m + 1)) ≤
      2 ^ (c * 2 ^ (m + 1)) * (1 - 2 / 2 ^ (m + 1)) ^ (2 * n) := by
    have hfrac : (1 : ℝ) / 2 ^ m = 2 / 2 ^ (m + 1) := by
      rw [pow_succ', ← div_div, div_self (by norm_num : (2 : ℝ) ≠ 0)]
    calc A ^ (2 ^ (m + 1)) = (A ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (2 ^ (c * 2 ^ m) * (1 - 1 / 2 ^ m) ^ n) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg hA.le _) h 2
      _ = 2 ^ (c * 2 ^ (m + 1)) * (1 - 2 / 2 ^ (m + 1)) ^ (2 * n) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← hfrac, mul_comm n 2, pow_succ, mul_assoc]
  have hle := two_mul_le_of_pow_le (Nat.succ_ne_zero m) hA hAt hsq
  push_cast at hle
  rw [pow_succ'] at hle
  linarith

omit [DecidableEq ι] in
/-- **Sharper deterministic BNS bound for `NOF.gip`**: a deterministic `k`-player NOF protocol
computing `GIP` on `n`-bit inputs uses at least `n / 4 ^ (k - 1)` bits (`n ≤ 4 ^ (k - 1) * c`),
improving `NOF.Protocol.two_mul_le_four_pow_mul_of_ecomplexityFun_gip_le` by a factor of `2`. -/
theorem Protocol.le_four_pow_pred_mul_of_ecomplexityFun_gip_le [Nonempty ι] {n c : ℕ}
    (h : Protocol.ecomplexityFun (gip : (ι → BitString n) → Bool) ≤ c) :
    n ≤ 4 ^ (Fintype.card ι - 1) * c := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 := Protocol.one_le_two_pow_mul_anchorCubeExpectation i₀ h
  rw [anchorCubeExpectation_gip] at h1
  have hle := le_four_pow_pred_of_pow_le zero_lt_one (by rw [inv_one, Real.exp_zero])
    (by simpa only [one_pow] using h1)
  rw [add_zero] at hle
  exact_mod_cast hle

omit [DecidableEq ι] in
/-- **Sharper randomized BNS bound for `NOF.gip`**: a public-coin `k`-player NOF protocol
computing `GIP` on `n`-bit inputs with error at most `1 / 3` satisfies `n < 4 ^ (k - 1) * (c + 2)`,
improving `NOF.PublicCoin.two_mul_lt_four_pow_mul_of_ecomplexityFun_gip_le` by a factor of `2`. -/
theorem PublicCoin.lt_four_pow_pred_mul_of_ecomplexityFun_gip_le [Nonempty ι] {n c : ℕ}
    (h : PublicCoin.ecomplexityFun (1 / 3) (gip : (ι → BitString n) → Bool) ≤ c) :
    n < 4 ^ (Fintype.card ι - 1) * (c + 2) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hp := PublicCoin.pow_two_mul_le_anchorCubeExpectation i₀ (γ := 1 / 6) (by norm_num)
    (by rwa [show (1 : ℝ) / 2 - 1 / 6 = 1 / 3 by norm_num])
  rw [anchorCubeExpectation_gip] at hp
  have hm : (2 * (1 / 6 : ℝ))⁻¹ ≤ Real.exp (3 / 2) := by
    have h12 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hcube : (3 / 2 : ℝ) ^ 3 ≤ Real.exp (3 / 2) :=
      (pow_le_pow_left₀ (by norm_num) h12 3).trans_eq
        (by rw [← Real.exp_natCast_mul]; norm_num)
    linarith [show (2 * (1 / 6 : ℝ))⁻¹ = 3 by norm_num, show (3 : ℝ) ≤ (3 / 2) ^ 3 by norm_num]
  have hle := le_four_pow_pred_of_pow_le (by norm_num) hm hp
  have hk : (0 : ℝ) < 4 ^ (Fintype.card ι - 1) := by positivity
  exact_mod_cast (by nlinarith : (n : ℝ) < 4 ^ (Fintype.card ι - 1) * (c + 2))

end SharperGIP

end Cslib.Communication.NOF
