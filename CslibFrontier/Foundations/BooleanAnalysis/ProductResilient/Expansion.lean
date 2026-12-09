/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
import CslibFrontier.Foundations.Data.BitString.Toggle
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heterogeneous product-Bernoulli orthogonal expansion and two-face equations

This helper module provides the algebraic core for classifying product `(k - 2)`-resilient
Boolean functions:

* `Cslib.BitString.prodBernoulliWeight`, `Cslib.BitString.prodBernoulliAvg`: weights and
  expectations under heterogeneous product Bernoulli distributions `⨂_i Ber(p_i)`, coinciding with
  expectations under `PMF.pi (fun i => coin (p i))` (`sum_pi_coin_mul`).
* `Cslib.BitString.eq_top_add_sum_erase_of_orthog`, `Cslib.BitString.eq_top_of_orthog`:
  heterogeneous biased orthogonal expansion showing that any function orthogonal to all characters
  `chi ℝ T` of size `≤ |ι| - 2` (respectively `≤ |ι| - 1`) under an interior product measure
  `p_i ∈ (0, 1)` is a linear combination of `∏_i (z_i - μ_i)` and the degree-`(|ι| - 1)` basis
  elements `∏_{j ≠ r} (z_j - μ_j)` (respectively `b * ∏_i (z_i - μ_i)` alone).
* `Cslib.BitString.twoFace_eq_zero_of_additive`: the exact two-face bilinear equation
  `α_i α_j s_{++} + α_i β_j s_{+-} + β_i α_j s_{-+} + β_i β_j s_{--} = 0` satisfied on every
  coordinate pair `{i, j}`, together with the sign-pattern classification on `{-1, +1} ^ 4`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Chapter 8][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Cslib.Probability.PMF
open scoped BigOperators unitInterval

section ProductBernoulli

variable {ι : Type*} [Fintype ι]

/-- Product-Bernoulli mass of bit string `x : ι → Bool` under per-coordinate probabilities
`p : ι → ℝ`. -/
@[expose] def prodBernoulliWeight (p : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i, if x i then p i else 1 - p i

/-- Expectation of `g : (ι → Bool) → ℝ` under the product-Bernoulli weights `p : ι → ℝ`. -/
@[expose] def prodBernoulliAvg [DecidableEq ι] (p : ι → ℝ) (g : (ι → Bool) → ℝ) : ℝ :=
  ∑ x, prodBernoulliWeight p x * g x

variable [DecidableEq ι]

/-- Under `p : ι → I`, `PMF.pi (fun i => coin (p i))` expectation equals `prodBernoulliAvg`. -/
theorem sum_pi_coin_mul (p : ι → I) (g : (ι → Bool) → ℝ) :
    ∑ x, ((pi fun i => coin (p i)) x).toReal * g x =
      prodBernoulliAvg (fun i => (p i : ℝ)) g := by
  refine sum_congr rfl fun x _ => congrArg (· * g x) ?_
  rw [pi_apply, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => coin_apply_toReal (p i) (x i)

/-- Product-Bernoulli expectation of a product of single-coordinate functions factors as a product
of coordinate expectations. -/
theorem prodBernoulliAvg_prod (p : ι → ℝ) (h : ι → Bool → ℝ) :
    prodBernoulliAvg p (fun x => ∏ i, h i (x i)) =
      ∏ i, ((1 - p i) * h i false + p i * h i true) := by
  simp only [prodBernoulliAvg, prodBernoulliWeight, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun i (b : Bool) => (if b then p i else 1 - p i) * h i b]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, add_comm]

theorem prodBernoulliAvg_add (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    prodBernoulliAvg p (fun x => f x + g x) = prodBernoulliAvg p f + prodBernoulliAvg p g := by
  simp only [prodBernoulliAvg, mul_add, sum_add_distrib]

theorem prodBernoulliAvg_const_mul (p : ι → ℝ) (c : ℝ) (f : (ι → Bool) → ℝ) :
    prodBernoulliAvg p (fun x => c * f x) = c * prodBernoulliAvg p f := by
  simp only [prodBernoulliAvg, mul_sum, mul_left_comm]

theorem prodBernoulliAvg_sum {κ : Type*} (s : Finset κ) (p : ι → ℝ) (f : κ → (ι → Bool) → ℝ) :
    prodBernoulliAvg p (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, prodBernoulliAvg p (f a) := by
  simp only [prodBernoulliAvg, mul_sum]
  exact sum_comm

/-- Product-Bernoulli average of a character `chi ℝ S` is `∏ i ∈ S, (1 - 2 * p i)`. -/
theorem prodBernoulliAvg_chi (p : ι → ℝ) (S : Finset ι) :
    prodBernoulliAvg p (chi ℝ S) = ∏ i ∈ S, (1 - 2 * p i) := by
  have hchi :
      chi ℝ S = fun x => ∏ i, if i ∈ S then signVal (x i) else 1 := funext fun x => by
    rw [chi_eq_prod_signVal, Fintype.prod_ite_mem]
  rw [hchi, prodBernoulliAvg_prod p (fun i b => if i ∈ S then signVal b else 1)]
  rw [← Fintype.prod_ite_mem S fun i => 1 - 2 * p i]
  refine prod_congr rfl fun i _ => ?_
  split_ifs
  · simp only [signVal_false, signVal_true]; ring
  · ring

/-- Conditioning `prodBernoulliAvg p g` on a single coordinate `i`. -/
theorem prodBernoulliAvg_eq_update (p : ι → ℝ) (i : ι) (g : (ι → Bool) → ℝ) :
    prodBernoulliAvg p g =
      (1 - p i) * prodBernoulliAvg p (fun x => g (Function.update x i false)) +
        p i * prodBernoulliAvg p (fun x => g (Function.update x i true)) := by
  have hR := Finset.prod_apply_update_of_notMem (notMem_erase i univ)
    (fun j (b : Bool) => if b then p j else 1 - p j)
  have hW (x : ι → Bool) : prodBernoulliWeight p x =
      (if x i then p i else 1 - p i) * ∏ j ∈ univ.erase i, if x j then p j else 1 - p j :=
    (mul_prod_erase univ _ (mem_univ i)).symm
  refine mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_
  rw [two_mul]
  calc prodBernoulliAvg p g + prodBernoulliAvg p g
      = ∑ x, (prodBernoulliWeight p (Function.update x i false) * g (Function.update x i false) +
          prodBernoulliWeight p (Function.update x i true) * g (Function.update x i true)) := by
        dsimp only [prodBernoulliAvg]
        rw [← sum_update_false_add_true i]
    _ = ∑ x, (∏ j ∈ univ.erase i, if x j then p j else 1 - p j) *
          ((1 - p i) * g (Function.update x i false) + p i * g (Function.update x i true)) := by
        refine sum_congr rfl fun x _ => ?_
        rw [hW (Function.update x i false), hW (Function.update x i true),
          Function.update_self, Function.update_self]
        simp only [hR, Bool.false_eq_true, ite_false, ite_true]
        ring
    _ = ∑ x, prodBernoulliWeight p x *
          ((1 - p i) * g (Function.update x i false) + p i * g (Function.update x i true)) +
        ∑ x, prodBernoulliWeight p x *
          ((1 - p i) * g (Function.update x i false) + p i * g (Function.update x i true)) := by
        rw [← sum_update_false_add_true i]
        refine sum_congr rfl fun x _ => ?_
        rw [hW (Function.update x i false), hW (Function.update x i true),
          Function.update_self, Function.update_self, hR, hR]
        simp only [Function.update_idem, Bool.false_eq_true, ite_false, ite_true]
        ring
    _ = 2 * ((1 - p i) * prodBernoulliAvg p (fun x => g (Function.update x i false)) +
          p i * prodBernoulliAvg p (fun x => g (Function.update x i true))) := by
        simp only [prodBernoulliAvg, mul_add, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => by ring

end ProductBernoulli

section Expansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem one_bit_point_indicator {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b c : Bool) :
    let μ := 1 - 2 * p
    (if c then p else 1 - p) * (1 + (signVal b - μ) * (signVal c - μ) / (1 - μ ^ 2)) =
      if b = c then (1 : ℝ) else 0 := by
  intro μ
  have hden : 1 - μ ^ 2 ≠ 0 := by
    have hmul : 1 - μ ^ 2 = 4 * p * (1 - p) := by dsimp [μ]; ring
    rw [hmul]
    positivity
  cases b <;> cases c <;>
    simp only [signVal_false, signVal_true, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
    field_simp <;> dsimp [μ] <;> ring

omit [DecidableEq ι] in
private theorem prodBernoulliWeight_mul_sum_psi (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (x y : ι → Bool) :
    let μ := fun i => 1 - 2 * p i
    let ψ : Finset ι → (ι → Bool) → ℝ := fun T z => ∏ i ∈ T, (signVal (z i) - μ i)
    let w : Finset ι → ℝ := fun T => ∏ i ∈ T, (1 - μ i ^ 2)
    prodBernoulliWeight p y * ∑ T : Finset ι, ψ T x * ψ T y / w T =
      if x = y then (1 : ℝ) else 0 := by
  intro μ ψ w
  have hsum :
      ∑ T : Finset ι, ψ T x * ψ T y / w T =
        ∏ i, (1 + (signVal (x i) - μ i) * (signVal (y i) - μ i) / (1 - μ i ^ 2)) := by
    rw [prod_one_add, powerset_univ]
    refine sum_congr rfl fun T _ => ?_
    dsimp only [ψ, w]
    rw [← prod_mul_distrib, ← prod_div_distrib]
  rw [hsum, prodBernoulliWeight, ← prod_mul_distrib]
  have hprod_eq :
      (∏ i, (if y i then p i else 1 - p i) *
        (1 + (signVal (x i) - μ i) * (signVal (y i) - μ i) / (1 - μ i ^ 2))) =
        ∏ i, (if x i = y i then (1 : ℝ) else 0) :=
    prod_congr rfl fun i _ => one_bit_point_indicator (hp i).1 (hp i).2 (x i) (y i)
  rw [hprod_eq, prod_boole]
  simp only [mem_univ, forall_const, ← funext_iff]

/-- Orthogonal expansion under an interior product-Bernoulli distribution `p_i ∈ (0, 1)` in terms
of the centered coordinate basis `ψ_T(x) = ∏_{i ∈ T} (signVal (x i) - (1 - 2 p i))`. -/
theorem eq_sum_prodBernoulliAvg_psi {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    let μ := fun i => 1 - 2 * p i
    let ψ : Finset ι → (ι → Bool) → ℝ := fun T z => ∏ i ∈ T, (signVal (z i) - μ i)
    let w : Finset ι → ℝ := fun T => ∏ i ∈ T, (1 - μ i ^ 2)
    g x = ∑ T : Finset ι, (prodBernoulliAvg p (fun y => g y * ψ T y) / w T) * ψ T x := by
  intro μ ψ w
  simp only [prodBernoulliAvg, div_eq_mul_inv, mul_assoc, sum_mul]
  symm
  rw [sum_comm]
  calc ∑ y, ∑ T, prodBernoulliWeight p y * (g y * (ψ T y * ((w T)⁻¹ * ψ T x)))
      = ∑ y, g y * (prodBernoulliWeight p y * ∑ T, ψ T x * ψ T y / w T) := by
          refine sum_congr rfl fun y _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun T _ => by ring
    _ = ∑ y, g y * (if x = y then 1 else 0) := by
          refine sum_congr rfl fun y _ => by rw [prodBernoulliWeight_mul_sum_psi p hp]
    _ = g x := by simp

private theorem prodBernoulliAvg_mul_psi_eq_sum_chi (p : ι → ℝ) (g : (ι → Bool) → ℝ)
    (T : Finset ι) :
    let μ := fun i => 1 - 2 * p i
    prodBernoulliAvg p (fun y => g y * ∏ i ∈ T, (signVal (y i) - μ i)) =
      ∑ U ∈ T.powerset, (∏ i ∈ T \ U, (-μ i)) * prodBernoulliAvg p (fun y => g y * chi ℝ U y) := by
  intro μ
  have hprod (y : ι → Bool) :
      (∏ i ∈ T, (signVal (y i) - μ i)) =
        ∑ U ∈ T.powerset, (∏ i ∈ T \ U, (-μ i)) * chi ℝ U y := by
    have hadd : (∏ i ∈ T, (signVal (y i) + (-μ i))) =
        ∑ U ∈ T.powerset, (∏ i ∈ U, signVal (y i)) * (∏ i ∈ T \ U, (-μ i)) :=
      Finset.prod_add (fun i => signVal (y i)) (fun i => -μ i) T
    simp_rw [sub_eq_add_neg]
    rw [hadd]
    refine sum_congr rfl fun U _ => ?_
    rw [chi_eq_prod_signVal, mul_comm]
  have hfun : (fun y => g y * ∏ i ∈ T, (signVal (y i) - μ i)) =
      fun y => ∑ U ∈ T.powerset, (∏ i ∈ T \ U, (-μ i)) * (g y * chi ℝ U y) := by
    funext y
    rw [hprod y, mul_sum]
    exact sum_congr rfl fun U _ => by ring
  rw [hfun, prodBernoulliAvg_sum]
  refine sum_congr rfl fun U _ => prodBernoulliAvg_const_mul p _ _

private lemma prodBernoulliAvg_mul_psi_eq_zero_of_orthog {p : ι → ℝ} {g : (ι → Bool) → ℝ}
    {d : ℕ} {T : Finset ι} (hT : T.card + d ≤ Fintype.card ι)
    (horth : ∀ U : Finset ι, U.card + d ≤ Fintype.card ι →
      prodBernoulliAvg p (fun y => g y * chi ℝ U y) = 0) :
    prodBernoulliAvg p (fun y => g y * ∏ i ∈ T, (signVal (y i) - (1 - 2 * p i))) = 0 := by
  rw [prodBernoulliAvg_mul_psi_eq_sum_chi]
  refine sum_eq_zero fun U hU => ?_
  have hUcard : U.card + d ≤ Fintype.card ι :=
    (Nat.add_le_add_right (card_le_card (mem_powerset.mp hU)) d).trans hT
  rw [horth U hUcard, mul_zero]

/-- If `g` is orthogonal to every character `chi ℝ U` of cardinality `≤ |ι| - 2` under an interior
product-Bernoulli distribution, then `g` is a linear combination of `∏ i, (signVal (x i) - μ i)`
and the `|ι|` leave-one-out products `∏ j ∈ univ.erase r, (signVal (x j) - μ j)`. -/
theorem eq_top_add_sum_erase_of_orthog {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    {g : (ι → Bool) → ℝ}
    (horth : ∀ T : Finset ι, T.card + 2 ≤ Fintype.card ι →
      prodBernoulliAvg p (fun y => g y * chi ℝ T y) = 0) :
    let μ := fun i => 1 - 2 * p i
    ∃ (b : ℝ) (a : ι → ℝ), ∀ x,
      g x = b * (∏ i, (signVal (x i) - μ i)) +
        ∑ r, a r * ∏ j ∈ Finset.univ.erase r, (signVal (x j) - μ j) := by
  classical
  intro μ
  let ψ : Finset ι → (ι → Bool) → ℝ := fun T z => ∏ i ∈ T, (signVal (z i) - μ i)
  let w : Finset ι → ℝ := fun T => ∏ i ∈ T, (1 - μ i ^ 2)
  let c : Finset ι → ℝ := fun T => prodBernoulliAvg p (fun y => g y * ψ T y) / w T
  have hzero {T : Finset ι} (hT : T.card + 2 ≤ Fintype.card ι) : c T = 0 := by
    dsimp only [c, ψ, μ]
    rw [prodBernoulliAvg_mul_psi_eq_zero_of_orthog hT horth, zero_div]
  refine ⟨c univ, fun r => c (univ.erase r), fun x => ?_⟩
  rw [eq_sum_prodBernoulliAvg_psi hp g x]
  have hsplit :
      ∑ T : Finset ι, c T * ψ T x =
        c univ * ψ univ x + ∑ T ∈ univ.erase univ, c T * ψ T x :=
    (add_sum_erase univ (fun T => c T * ψ T x) (mem_univ univ)).symm
  rw [hsplit]
  congr 1
  have hfilter :
      ∑ T ∈ univ.erase univ, c T * ψ T x =
        ∑ T ∈ (univ.erase univ).filter (fun T : Finset ι => T.card + 1 = Fintype.card ι),
          c T * ψ T x := by
    rw [← sum_filter_add_sum_filter_not (univ.erase univ)
      (fun T : Finset ι => T.card + 1 = Fintype.card ι) (fun T => c T * ψ T x)]
    have hrest :
        ∑ T ∈ (univ.erase univ).filter (fun T : Finset ι => ¬ T.card + 1 = Fintype.card ι),
          c T * ψ T x = 0 := by
      refine sum_eq_zero fun T hT => ?_
      have hTmem := (mem_filter.mp hT).1
      have hTne : T ≠ univ := (mem_erase.mp hTmem).1
      have hTlt : T.card < Fintype.card ι := card_lt_card (ssubset_univ_iff.mpr hTne)
      have hTne1 : T.card + 1 ≠ Fintype.card ι := (mem_filter.mp hT).2
      rw [hzero (by omega), zero_mul]
    rw [hrest, add_zero]
  rw [hfilter]
  refine (sum_bij (fun r _ => univ.erase r) ?_ ?_ ?_ ?_).symm
  · intro r _
    have hne : univ.erase r ≠ univ := fun h => by
      have hm : r ∈ univ.erase r := h.symm ▸ mem_univ r
      exact notMem_erase r univ hm
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne, mem_univ _⟩, ?_⟩
    rw [card_erase_of_mem (mem_univ r), card_univ]
    exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨r⟩)
  · intro r₁ _ r₂ _ h
    by_contra hne
    have hm : r₁ ∈ univ.erase r₂ := mem_erase.mpr ⟨hne, mem_univ r₁⟩
    rw [← h] at hm
    exact notMem_erase r₁ univ hm
  · intro T hT
    have hcard : (univ \ T).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ T), card_univ]
      have hTeq := (mem_filter.mp hT).2
      omega
    obtain ⟨r, hr⟩ := card_eq_one.mp hcard
    refine ⟨r, mem_univ r, ?_⟩
    ext i
    have hmem : i ∈ univ \ T ↔ i = r := by rw [hr, mem_singleton]
    simp only [mem_erase, mem_univ, and_true, mem_sdiff, true_and] at hmem ⊢
    tauto
  · intro r _
    rfl

/-- Top-degree specialization: if `g` is orthogonal to every character of cardinality `≤ |ι| - 1`
under an interior product-Bernoulli distribution, then `g` is a scalar multiple of
`∏ i, (signVal (x i) - μ i)`. -/
theorem eq_top_of_orthog {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    {g : (ι → Bool) → ℝ}
    (horth : ∀ T : Finset ι, T.card + 1 ≤ Fintype.card ι →
      prodBernoulliAvg p (fun y => g y * chi ℝ T y) = 0) :
    let μ := fun i => 1 - 2 * p i
    ∃ b : ℝ, ∀ x, g x = b * ∏ i, (signVal (x i) - μ i) := by
  intro μ
  let ψ : Finset ι → (ι → Bool) → ℝ := fun T z => ∏ i ∈ T, (signVal (z i) - μ i)
  let w : Finset ι → ℝ := fun T => ∏ i ∈ T, (1 - μ i ^ 2)
  refine ⟨prodBernoulliAvg p (fun y => g y * ψ univ y) / w univ, fun x => ?_⟩
  rw [eq_sum_prodBernoulliAvg_psi hp g x]
  refine sum_eq_single univ (fun T _ hT => ?_) (by simp)
  have hTlt : T.card + 1 ≤ Fintype.card ι := card_lt_card (ssubset_univ_iff.mpr hT)
  dsimp only [ψ, μ]
  rw [prodBernoulliAvg_mul_psi_eq_zero_of_orthog hTlt horth, zero_div, zero_mul]

private lemma twoFace_bilinear_prod_eq_zero_of_mem_left {ι : Type*} [DecidableEq ι]
    (μ : ι → ℝ) {i j : ι} (hij : i ≠ j) (z : ι → Bool) {S : Finset ι} (hi : i ∈ S) :
    let α := fun r => 1 + μ r
    let β := fun r => 1 - μ r
    let P := fun bi bj =>
      ∏ s ∈ S, (signVal (Function.update (Function.update z i bi) j bj s) - μ s)
    α i * α j * P false false + α i * β j * P false true +
      β i * α j * P true false + β i * β j * P true true = 0 := by
  intro α β P
  have hprod (bi bj : Bool) :
      P bi bj = (signVal bi - μ i) *
        ∏ s ∈ S.erase i, (signVal (Function.update z j bj s) - μ s) := by
    dsimp only [P]
    rw [← mul_prod_erase S _ hi, Function.update_of_ne hij, Function.update_self]
    congr 1
    refine prod_congr rfl fun s hs => ?_
    have hsi : s ≠ i := (mem_erase.mp hs).1
    by_cases hsj : s = j
    · subst hsj; simp [Function.update_self]
    · rw [Function.update_of_ne hsj, Function.update_of_ne hsi, Function.update_of_ne hsj]
  simp only [hprod, signVal_false, signVal_true]
  dsimp only [α, β]
  ring

private lemma twoFace_bilinear_prod_eq_zero {ι : Type*} [DecidableEq ι]
    (μ : ι → ℝ) {i j : ι} (hij : i ≠ j) (z : ι → Bool) {S : Finset ι} (hmem : i ∈ S ∨ j ∈ S) :
    let α := fun r => 1 + μ r
    let β := fun r => 1 - μ r
    let P := fun bi bj =>
      ∏ s ∈ S, (signVal (Function.update (Function.update z i bi) j bj s) - μ s)
    α i * α j * P false false + α i * β j * P false true +
      β i * α j * P true false + β i * β j * P true true = 0 := by
  rcases hmem with hi | hj
  · exact twoFace_bilinear_prod_eq_zero_of_mem_left μ hij z hi
  · have hsym := twoFace_bilinear_prod_eq_zero_of_mem_left μ hij.symm z hj
    dsimp only at hsym ⊢
    have hcomm (bi bj : Bool) :
        Function.update (Function.update z j bj) i bi =
          Function.update (Function.update z i bi) j bj :=
      Function.update_comm hij.symm _ _ _
    simp_rw [hcomm] at hsym
    linarith

/-- The two-face equation `(⋆_{i,j})` satisfied by any function of the form
`b ∏ (z_r - μ_r) + ∑_r a_r ∏_{s ≠ r} (z_s - μ_s)` on any distinct pair `i ≠ j`. -/
theorem twoFace_eq_zero_of_additive {p : ι → ℝ} {b : ℝ} {a : ι → ℝ} {g : (ι → Bool) → ℝ}
    (hg : ∀ x, g x = b * (∏ r, (signVal (x r) - (1 - 2 * p r))) +
      ∑ r, a r * ∏ s ∈ univ.erase r, (signVal (x s) - (1 - 2 * p s)))
    {i j : ι} (hij : i ≠ j) (z : ι → Bool) :
    let μ := fun r => 1 - 2 * p r
    let α := fun r => 1 + μ r
    let β := fun r => 1 - μ r
    let eval2 := fun bi bj => g (Function.update (Function.update z i bi) j bj)
    α i * α j * eval2 false false + α i * β j * eval2 false true +
      β i * α j * eval2 true false + β i * β j * eval2 true true = 0 := by
  intro μ α β eval2
  let P := fun r bi bj =>
    ∏ s ∈ univ.erase r, (signVal (Function.update (Function.update z i bi) j bj s) - μ s)
  let Q := fun bi bj =>
    ∏ r, (signVal (Function.update (Function.update z i bi) j bj r) - μ r)
  have htop_zero :
      α i * α j * Q false false + α i * β j * Q false true +
        β i * α j * Q true false + β i * β j * Q true true = 0 :=
    twoFace_bilinear_prod_eq_zero μ hij z (Or.inl (mem_univ i))
  have hterm_zero (r : ι) :
      α i * α j * P r false false + α i * β j * P r false true +
        β i * α j * P r true false + β i * β j * P r true true = 0 := by
    refine twoFace_bilinear_prod_eq_zero μ hij z ?_
    by_cases hri : r = i
    · subst hri; exact Or.inr (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
    · exact Or.inl (mem_erase.mpr ⟨Ne.symm hri, mem_univ i⟩)
  simp only [eval2, hg, mul_add, mul_sum]
  have hsum_comm :
      (∑ r, α i * α j * (a r * P r false false)) +
        (∑ r, α i * β j * (a r * P r false true)) +
        (∑ r, β i * α j * (a r * P r true false)) +
        (∑ r, β i * β j * (a r * P r true true)) =
      ∑ r, a r * (α i * α j * P r false false + α i * β j * P r false true +
        β i * α j * P r true false + β i * β j * P r true true) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun r _ => by ring
  calc
    _ = b * (α i * α j * Q false false + α i * β j * Q false true +
          β i * α j * Q true false + β i * β j * Q true true) +
        ((∑ r, α i * α j * (a r * P r false false)) +
          (∑ r, α i * β j * (a r * P r false true)) +
          (∑ r, β i * α j * (a r * P r true false)) +
          (∑ r, β i * β j * (a r * P r true true))) := by
          dsimp only [P, Q]; ring
    _ = b * 0 + ∑ r, a r * 0 := by
          rw [htop_zero, hsum_comm]
          congr 1
          exact sum_congr rfl fun r _ => by rw [hterm_zero r]
    _ = 0 := by simp

/-- On an interior two-face (`0 < μ_i` and `0 < μ_j`, with `μ_i, μ_j < 1`), the only Boolean sign
patterns `(s₀₀, s₀₁, s₁₀, s₁₁)` satisfying `(⋆_{i,j})` have `s₀₀ ≠ s₀₁ = s₁₀ = s₁₁` (unique
minority at `(false, false)`), forcing `(1 + μ_i)(1 + μ_j) = 2`. -/
theorem twoFace_sign_pattern_pos_pos {μi μj : ℝ} (hi0 : 0 < μi) (hi1 : μi < 1)
    (hj0 : 0 < μj) (hj1 : μj < 1) {b₀₀ b₀₁ b₁₀ b₁₁ : Bool}
    (heq : (1 + μi) * (1 + μj) * signVal b₀₀ + (1 + μi) * (1 - μj) * signVal b₀₁ +
      (1 - μi) * (1 + μj) * signVal b₁₀ + (1 - μi) * (1 - μj) * signVal b₁₁ = 0) :
    b₀₁ = b₁₀ ∧ b₁₀ = b₁₁ ∧ b₀₀ ≠ b₀₁ ∧ (1 + μi) * (1 + μj) = 2 := by
  cases b₀₀ <;> cases b₀₁ <;> cases b₁₀ <;> cases b₁₁ <;>
    simp only [signVal_false, signVal_true, mul_one, mul_neg] at heq
  all_goals
    first
    | exact ⟨rfl, rfl, by decide, by
        have h1 : (1 + μi) * (1 + μj) = 1 + μi + μi * μj + μj := by ring
        have h2 : (1 + μi) * (1 - μj) = 1 + μi - μi * μj - μj := by ring
        have h3 : (1 - μi) * (1 + μj) = 1 - μi - μi * μj + μj := by ring
        have h4 : (1 - μi) * (1 - μj) = 1 - μi + μi * μj - μj := by ring
        linarith⟩
    | (exfalso; ring_nf at heq; nlinarith)

/-- On an interior two-face with `μ_i = 0` and `0 < μ_j < 1`, any Boolean sign pattern satisfying
`(⋆_{i,j})` must flip value when flipping coordinate `i` (`b₀₀ ≠ b₁₀ ∧ b₀₁ ≠ b₁₁`). -/
theorem twoFace_sign_pattern_zero_pos {μj : ℝ} (hj0 : 0 < μj) (hj1 : μj < 1)
    {b₀₀ b₀₁ b₁₀ b₁₁ : Bool}
    (heq : (1 + 0) * (1 + μj) * signVal b₀₀ + (1 + 0) * (1 - μj) * signVal b₀₁ +
      (1 - 0) * (1 + μj) * signVal b₁₀ + (1 - 0) * (1 - μj) * signVal b₁₁ = 0) :
    b₀₀ ≠ b₁₀ ∧ b₀₁ ≠ b₁₁ := by
  cases b₀₀ <;> cases b₀₁ <;> cases b₁₀ <;> cases b₁₁ <;>
    simp only [signVal_false, signVal_true, mul_one, mul_neg, add_zero, sub_zero,
      one_mul] at heq <;>
    ring_nf at heq
  all_goals
    first
    | exact ⟨by decide, by decide⟩
    | exfalso; nlinarith

end Expansion

end Cslib.BitString
