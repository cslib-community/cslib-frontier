/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.CoordinateOperators
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.SymmDiff
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivative, influence, Laplacian, and sensitivity identities

This file collects eight basic identities for discrete derivatives, coordinate influences, the
Laplacian, and sensitivity on the Boolean cube
[O'Donnell, Definition 2.18, Proposition 2.37, and
Exercises 2.11, 2.12, 2.14, 2.19–2.21][ODonnell2014]:

* **Real-valued relevant coordinates** (Definition 2.18): `0 < Infᵢ[f]` iff flipping coordinate `i`
  changes `f` on some input (`BitString.influence_pos_iff_exists_update_ne`).
* **Nonzero Fourier coefficient implies relevance** (Exercise 2.11): if `f̂(S) ≠ 0` and `i ∈ S`,
  then `i` is relevant for `f` (`BitString.exists_update_ne_of_fourierCoeff_ne_zero`).
* **Expected influence of a uniformly random Boolean function** (Exercise 2.12):
  `𝔼_f Infᵢ[f] = 1/2` (`BitString.expect_influence_signVal`) and `𝔼_f I[f] = n/2`
  (`BitString.expect_totalInfluence_signVal`).
* **Contraction under absolute value** (Exercise 2.14): `|Dᵢ |f|| ≤ |Dᵢ f|` pointwise
  (`BitString.abs_derivative_abs_le`), hence `Infᵢ[|f|] ≤ Infᵢ[f]` (`BitString.influence_abs_le`)
  and `I[|f|] ≤ I[f]` (`BitString.totalInfluence_abs_le`).
* **Pointwise Laplacian on Boolean functions** (Proposition 2.37):
  `L f(x) = f(x) · sens_f(x)` (`BitString.laplacian_signVal`).
* **Shifted derivative inner product** (Exercise 2.19): when `f` ignores `i` and `g` ignores `j`
  (`i ≠ j`), `𝔼[xᵢ xⱼ f g] = 𝔼[Dⱼ f · Dᵢ g]`
  (`BitString.expect_chi_mul_chi_mul_eq_expect_derivative_mul`).
* **Second moment of sensitivity and third-moment counterexample** (Exercise 2.20):
  `𝔼[sens_f(x)²] = ∑_S |S|² f̂(S)²` (`BitString.expect_sensitivity_sq_eq_sum_card_sq`), while the
  third-moment analogue fails on `AND₃`
  (`BitString.exists_expect_sensitivity_cube_ne_sum_card_cube`).
* **Conditional variance and Efron–Stein forms of influence** (Exercise 2.21):
  `Varᵢ f(x) = Var_{b}[f(x[i := b])]` (`BitString.coordVar`), `Infᵢ[f] = 𝔼_x Varᵢ f(x)`
  (`BitString.influence_eq_expect_coordVar`), and
  `Infᵢ[f] = (1/2) 𝔼_{b, b'} 𝔼_{y} (f|_b(y) - f|_{b'}(y))²`
  (`BitString.influence_eq_half_expect_restrict_sub_sq`).

## Main definitions

* `Cslib.BitString.coordVar`: the conditional variance `Varᵢ f(x)` over coordinate `i`.

## Main results

* `Cslib.BitString.influence_pos_iff_exists_update_ne`: Definition 2.18 for real functions.
* `Cslib.BitString.exists_update_ne_of_fourierCoeff_ne_zero`: Exercise 2.11.
* `Cslib.BitString.expect_influence_signVal`, `Cslib.BitString.expect_totalInfluence_signVal`:
  Exercise 2.12.
* `Cslib.BitString.abs_derivative_abs_le`, `Cslib.BitString.influence_abs_le`,
  `Cslib.BitString.totalInfluence_abs_le`: Exercise 2.14.
* `Cslib.BitString.laplacian_signVal`: pointwise bullet of Proposition 2.37.
* `Cslib.BitString.expect_chi_mul_chi_mul_eq_expect_derivative_mul`: Exercise 2.19.
* `Cslib.BitString.expect_sensitivity_sq_eq_sum_card_sq`,
  `Cslib.BitString.exists_expect_sensitivity_cube_ne_sum_card_cube`: Exercise 2.20.
* `Cslib.BitString.influence_eq_expect_coordVar`,
  `Cslib.BitString.influence_eq_half_expect_restrict_sub_sq`: Exercise 2.21.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

section Pointwise

variable {ι : Type*} [DecidableEq ι]

/-- **Exercise 2.14 (pointwise)**: taking absolute values does not increase the magnitude of any
discrete derivative, `|Dᵢ |f|(x)| ≤ |Dᵢ f(x)|` [O'Donnell, Exercise 2.14][ODonnell2014]. -/
theorem abs_derivative_abs_le (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    |derivative i (fun y => |f y|) x| ≤ |derivative i f x| := by
  simp only [derivative, abs_div, abs_two]
  exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) zero_le_two

/-- The **conditional variance** `Varᵢ f(x) = Var_{b ∼ Bool}[f(x[i := b])]` along coordinate `i`
[O'Donnell, Exercise 2.21(a)][ODonnell2014]. -/
noncomputable def coordVar (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  𝔼 b : Bool, (f (update x i b) - 𝔼 b' : Bool, f (update x i b')) ^ 2

/-- Defining equation for `coordVar`. -/
theorem coordVar_apply (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    coordVar i f x = 𝔼 b : Bool, (f (update x i b) - 𝔼 b' : Bool, f (update x i b')) ^ 2 := by
  rfl

/-- Along a single Boolean coordinate, the conditional variance equals the squared discrete
derivative: `Varᵢ f(x) = (Dᵢ f(x))²`. -/
theorem coordVar_eq_derivative_sq (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    coordVar i f x = derivative i f x ^ 2 := by
  simp only [coordVar, derivative, Fintype.expect_eq_sum_div_card, Fintype.sum_bool,
    Fintype.card_bool, Nat.cast_ofNat]
  ring

end Pointwise

section Finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Definition 2.18 (real-valued relevance)**: a coordinate `i` has positive influence on a real
function `f` if and only if flipping bit `i` changes `f` on some input
[O'Donnell, Definition 2.18][ODonnell2014]. -/
theorem influence_pos_iff_exists_update_ne (f : (ι → Bool) → ℝ) (i : ι) :
    0 < influence i f ↔ ∃ x, f (update x i (!x i)) ≠ f x := by
  have hpos : 0 < influence i f ↔ ∃ x, derivative i f x ≠ 0 := by
    rw [influence, Fintype.expect_eq_sum_div_card,
      div_pos_iff_of_pos_right (Nat.cast_pos.2 Fintype.card_pos)]
    constructor
    · intro h
      by_contra h0
      push Not at h0
      have : ∑ x : ι → Bool, derivative i f x ^ 2 = 0 :=
        sum_eq_zero fun x _ => by simp [h0 x]
      linarith
    · rintro ⟨x, hx⟩
      exact sum_pos' (fun y _ => sq_nonneg _) ⟨x, mem_univ x, sq_pos_of_ne_zero hx⟩
  rw [hpos]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun heq => hx ?_⟩
    rw [derivative]
    cases hxi : x i
    · rw [show update x i false = x from update_eq_self_iff.2 hxi.symm]
      rw [hxi, Bool.not_false] at heq
      rw [heq, sub_self, zero_div]
    · rw [show update x i true = x from update_eq_self_iff.2 hxi.symm]
      rw [hxi, Bool.not_true] at heq
      rw [heq, sub_self, zero_div]
  · rintro ⟨x, hx⟩
    refine ⟨x, fun h0 => hx ?_⟩
    rw [derivative, div_eq_zero_iff] at h0
    have heq : f (update x i false) = f (update x i true) := by
      rcases h0 with h0 | h0
      · linarith
      · norm_num at h0
    cases hxi : x i
    · rw [Bool.not_false, ← heq, update_eq_self_iff.2 hxi.symm]
    · rw [Bool.not_true, heq, update_eq_self_iff.2 hxi.symm]

/-- **Exercise 2.11**: if `f̂(S) ≠ 0`, then every coordinate `i ∈ S` is relevant for `f`
[O'Donnell, Exercise 2.11][ODonnell2014]. -/
theorem exists_update_ne_of_fourierCoeff_ne_zero {f : (ι → Bool) → ℝ} {S : Finset ι}
    (hS : fourierCoeff f S ≠ 0) {i : ι} (hi : i ∈ S) :
    ∃ x, f (update x i (!x i)) ≠ f x := by
  rw [← influence_pos_iff_exists_update_ne, influence_eq_sum_fourierCoeff_sq]
  exact sum_pos' (fun T _ => sq_nonneg _) ⟨S, mem_filter.2 ⟨mem_univ S, hi⟩, sq_pos_of_ne_zero hS⟩

/-- **Exercise 2.12 (coordinate influence)**: for a uniformly random Boolean function
`f : (ι → Bool) → Bool`, the expected influence of any coordinate `i` is `1 / 2`
[O'Donnell, Exercise 2.12][ODonnell2014]. -/
theorem expect_influence_signVal (i : ι) :
    𝔼 f : (ι → Bool) → Bool, influence i (fun x => signVal (f x)) = 1 / 2 := by
  simp only [influence_signVal]
  rw [expect_comm]
  have hinner (x : ι → Bool) :
      (𝔼 f : (ι → Bool) → Bool, if f (update x i (!x i)) = f x then (0 : ℝ) else 1) = 1 / 2 := by
    let x' : ι → Bool := update x i (!x i)
    have hne : x' ≠ x := fun h => by
      have hi := congrFun h i
      simp [x'] at hi
    let g : ((ι → Bool) → Bool) → ℝ := fun f => if f x' = f x then 0 else 1
    have hinv : 𝔼 f : (ι → Bool) → Bool, g (update f x (!f x)) = 𝔼 f, g f := by
      simp only [Fintype.expect_eq_sum_div_card]
      congr 1
      exact sum_update_not x g
    have hadd (f : (ι → Bool) → Bool) : g f + g (update f x (!f x)) = 1 := by
      simp only [g, update_self, update_of_ne hne]
      cases f x' <;> cases f x <;> norm_num
    have hsum : (𝔼 f : (ι → Bool) → Bool, g f) + 𝔼 f, g (update f x (!f x)) = 1 := by
      rw [← expect_add_distrib]
      simp [hadd]
    linarith
  simp [hinner]

/-- **Exercise 2.12 (total influence)**: for a uniformly random Boolean function on `n` bits,
the expected total influence is `n / 2` [O'Donnell, Exercise 2.12][ODonnell2014]. -/
theorem expect_totalInfluence_signVal :
    𝔼 f : (ι → Bool) → Bool, totalInfluence (fun x => signVal (f x)) = Fintype.card ι / 2 := by
  simp only [totalInfluence, expect_sum_comm, expect_influence_signVal, sum_const, card_univ,
    nsmul_eq_mul]
  ring

/-- **Exercise 2.14 (coordinate influence)**: `Infᵢ[|f|] ≤ Infᵢ[f]`
[O'Donnell, Exercise 2.14][ODonnell2014]. -/
theorem influence_abs_le (i : ι) (f : (ι → Bool) → ℝ) :
    influence i (fun y => |f y|) ≤ influence i f :=
  expect_le_expect fun x _ => by
    rw [← sq_abs (derivative i (fun y => |f y|) x), ← sq_abs (derivative i f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_derivative_abs_le i f x) 2

/-- **Exercise 2.14 (total influence)**: `I[|f|] ≤ I[f]`
[O'Donnell, Exercise 2.14][ODonnell2014]. -/
theorem totalInfluence_abs_le (f : (ι → Bool) → ℝ) :
    totalInfluence (fun y => |f y|) ≤ totalInfluence f :=
  sum_le_sum fun i _ => influence_abs_le i f

/-- **Proposition 2.37 (pointwise Laplacian)**: for a Boolean function read as signs,
`L f(x) = f(x) · sens_f(x)`, where `sens_f(x)` counts coordinates whose flip changes `f(x)`
[O'Donnell, Proposition 2.37][ODonnell2014]. -/
theorem laplacian_signVal (f : (ι → Bool) → Bool) (x : ι → Bool) :
    laplacian (fun y => signVal (f y)) x =
      signVal (f x) * (#{i | f (update x i (!x i)) ≠ f x} : ℝ) := by
  rw [laplacian, natCast_card_filter, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coordLaplacian_eq_flip]
  by_cases h : f (update x i (!x i)) = f x
  · simp [h]
  · have hnot : f (update x i (!x i)) = !f x := by
      cases h1 : f (update x i (!x i)) <;> cases h2 : f x <;> simp_all
    simp only [h, ne_eq, not_false_eq_true, ite_true, mul_one]
    rw [hnot, signVal_not]
    ring

/-- **Exercise 2.19**: if `f` does not depend on coordinate `i` and `g` does not depend on
coordinate `j` with `i ≠ j`, then `𝔼[xᵢ xⱼ f(x) g(x)] = 𝔼[Dⱼ f(x) · Dᵢ g(x)]`
[O'Donnell, Exercise 2.19][ODonnell2014]. -/
theorem expect_chi_mul_chi_mul_eq_expect_derivative_mul {i j : ι} (hij : i ≠ j)
    {f g : (ι → Bool) → ℝ} (hf : ∀ x, f (update x i (!x i)) = f x)
    (hg : ∀ x, g (update x j (!x j)) = g x) :
    𝔼 x, chi ℝ {i} x * chi ℝ {j} x * f x * g x =
      𝔼 x, derivative j f x * derivative i g x := by
  have hf0 : ∀ S : Finset ι, i ∈ S → fourierCoeff f S = 0 := by
    intro S hiS
    by_contra hne
    obtain ⟨x, hx⟩ := exists_update_ne_of_fourierCoeff_ne_zero hne hiS
    exact hx (hf x)
  have hg0 : ∀ S : Finset ι, j ∈ S → fourierCoeff g S = 0 := by
    intro S hjS
    by_contra hne
    obtain ⟨x, hx⟩ := exists_update_ne_of_fourierCoeff_ne_zero hne hjS
    exact hx (hg x)
  have hrewrite :
      (𝔼 x, chi ℝ {i} x * chi ℝ {j} x * f x * g x) =
        𝔼 x, (chi ℝ {j} x * f x) * (chi ℝ {i} x * g x) :=
    expect_congr rfl fun x _ => by ring
  rw [hrewrite, expect_mul_eq_sum_fourierCoeff_mul, expect_mul_eq_sum_fourierCoeff_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_chi_mul, fourierCoeff_chi_mul, fourierCoeff_derivative, fourierCoeff_derivative]
  by_cases hiS : i ∈ S
  · have hi' : i ∈ symmDiff {j} S := by
      rw [mem_symmDiff]
      exact Or.inr ⟨hiS, by simp [hij]⟩
    simp [hiS, hf0 _ hi']
  · by_cases hjS : j ∈ S
    · have hj' : j ∈ symmDiff {i} S := by
        rw [mem_symmDiff]
        exact Or.inr ⟨hjS, by simp [hij.symm]⟩
      simp [hjS, hg0 _ hj']
    · have hdj : symmDiff {j} S = insert j S := by
        simp [symmDiff_comm, symmDiff_singleton_eq, hjS]
      have hdi : symmDiff {i} S = insert i S := by
        simp [symmDiff_comm, symmDiff_singleton_eq, hiS]
      simp [hiS, hjS, hdj, hdi]

/-- **Exercise 2.20 (second moment)**: for a Boolean function read as signs, the second moment of
sensitivity equals the second spectral moment `𝔼[sens_f(x)²] = ∑_S |S|² f̂(S)²`
[O'Donnell, Exercise 2.20][ODonnell2014]. -/
theorem expect_sensitivity_sq_eq_sum_card_sq (f : (ι → Bool) → Bool) :
    𝔼 x, (#{i | f (update x i (!x i)) ≠ f x} : ℝ) ^ 2 =
      ∑ S, (#S : ℝ) ^ 2 * fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
  have hsq :
      (𝔼 x, (#{i | f (update x i (!x i)) ≠ f x} : ℝ) ^ 2) =
        𝔼 x, laplacian (fun y => signVal (f y)) x ^ 2 := by
    refine expect_congr rfl fun x _ => ?_
    rw [laplacian_signVal, mul_pow, sq (signVal (f x)), signVal_mul_self, one_mul]
  rw [hsq, expect_sq_eq_sum_fourierCoeff_sq]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_laplacian, mul_pow]

/-- **Exercise 2.20 (third-moment counterexample)**: the third moment of sensitivity does not in
general equal the third spectral moment, witnessed by 3-bit `AND` (`15/4 ≠ 27/8`)
[O'Donnell, Exercise 2.20][ODonnell2014]. -/
theorem exists_expect_sensitivity_cube_ne_sum_card_cube :
    ∃ f : (Fin 3 → Bool) → Bool,
      𝔼 x, (#{i | f (update x i (!x i)) ≠ f x} : ℝ) ^ 3 ≠
        ∑ S, (#S : ℝ) ^ 3 * fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
  let f : (Fin 3 → Bool) → Bool := fun x => x 0 && x 1 && x 2
  refine ⟨f, ?_⟩
  have hlhs_nat : ∑ x : Fin 3 → Bool, #{i | f (update x i (!x i)) ≠ f x} ^ 3 = 30 := by decide
  have hlhs : 𝔼 x, (#{i | f (update x i (!x i)) ≠ f x} : ℝ) ^ 3 = 15 / 4 := by
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (Fin 3 → Bool) : ℝ) = 8 := by norm_num
    have hsum : (∑ x : Fin 3 → Bool, (#{i | f (update x i (!x i)) ≠ f x} : ℝ) ^ 3) = 30 := by
      exact_mod_cast hlhs_nat
    rw [hcard, hsum]
    norm_num
  have hcoeff (S : Finset (Fin 3)) :
      fourierCoeff (fun x => signVal (f x)) S =
        ((∑ x : Fin 3 → Bool,
          (if f x then (-1 : ℤ) else 1) * (if parityOn S x then (-1 : ℤ) else 1) : ℤ) : ℝ) / 8 := by
    rw [fourierCoeff, Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (Fin 3 → Bool) : ℝ) = 8 := by norm_num
    rw [hcard]
    congr 1
    rw [Int.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [chi_eq_signVal_parityOn]
    cases f x <;> cases parityOn S x <;> simp [signVal]
  have hrhs_int :
      ∑ S : Finset (Fin 3), (#S : ℤ) ^ 3 *
        (∑ x : Fin 3 → Bool,
          (if f x then (-1 : ℤ) else 1) * (if parityOn S x then (-1 : ℤ) else 1)) ^ 2 = 216 := by
    decide
  have hrhs : ∑ S, (#S : ℝ) ^ 3 * fourierCoeff (fun x => signVal (f x)) S ^ 2 = 27 / 8 := by
    simp only [hcoeff, div_eq_mul_inv, mul_pow, ← mul_assoc, ← sum_mul]
    have hnum : (∑ S : Finset (Fin 3), (#S : ℝ) ^ 3 *
        ((∑ x : Fin 3 → Bool,
          (if f x then (-1 : ℤ) else 1) * (if parityOn S x then (-1 : ℤ) else 1) : ℤ) : ℝ) ^ 2) =
        216 := by
      exact_mod_cast hrhs_int
    rw [hnum]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-- **Exercise 2.21(a)**: the influence of coordinate `i` equals the expected conditional variance
along coordinate `i`, `Infᵢ[f] = 𝔼_x Varᵢ f(x)` [O'Donnell, Exercise 2.21(a)][ODonnell2014]. -/
theorem influence_eq_expect_coordVar (i : ι) (f : (ι → Bool) → ℝ) :
    influence i f = 𝔼 x, coordVar i f x :=
  expect_congr rfl fun x _ => (coordVar_eq_derivative_sq i f x).symm

/-- **Exercise 2.21(b)**: the influence of coordinate `i` equals half the expected squared `L²`
distance between independent restrictions `f|_{b}` and `f|_{b'}` on the remaining coordinates
`{j // j ≠ i}` [O'Donnell, Exercise 2.21(b)][ODonnell2014]. -/
theorem influence_eq_half_expect_restrict_sub_sq (i : ι) (f : (ι → Bool) → ℝ) :
    influence i f =
      1 / 2 * 𝔼 b : Bool, 𝔼 b' : Bool,
        𝔼 y : {j : ι // j ≠ i} → Bool,
          (f (fun j => if h : j = i then b else y ⟨j, h⟩) -
            f (fun j => if h : j = i then b' else y ⟨j, h⟩)) ^ 2 := by
  have hrest (b b' : Bool) :
      (𝔼 y : {j : ι // j ≠ i} → Bool,
        (f (fun j => if h : j = i then b else y ⟨j, h⟩) -
          f (fun j => if h : j = i then b' else y ⟨j, h⟩)) ^ 2) =
        𝔼 x : ι → Bool, (f (update x i b) - f (update x i b')) ^ 2 := by
    let e : (ι → Bool) ≃ Bool × ({j : ι // j ≠ i} → Bool) :=
      Equiv.piSplitAt i (fun _ => Bool)
    have hsplit :
        (𝔼 x : ι → Bool, (f (update x i b) - f (update x i b')) ^ 2) =
          𝔼 p : Bool × ({j : ι // j ≠ i} → Bool),
            (f (update (e.symm p) i b) - f (update (e.symm p) i b')) ^ 2 := by
      exact (Fintype.expect_equiv e.symm _ _ fun _ => rfl).symm
    rw [hsplit, Fintype.expect_prod_type]
    have hpoint (c : Bool) (y : {j : ι // j ≠ i} → Bool) (d : Bool) :
        update (e.symm (c, y)) i d = fun j => if h : j = i then d else y ⟨j, h⟩ := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [e, hj, Equiv.piSplitAt]
    simp only [hpoint, Fintype.expect_const]
  simp only [hrest]
  simp only [Fintype.expect_eq_sum_div_card (ι := Bool), Fintype.sum_bool,
    Fintype.card_bool, Nat.cast_ofNat]
  have hdiag (b : Bool) :
      (𝔼 x : ι → Bool, (f (update x i b) - f (update x i b)) ^ 2) = 0 := by
    simp
  have hsymm :
      (𝔼 x : ι → Bool, (f (update x i true) - f (update x i false)) ^ 2) =
        𝔼 x : ι → Bool, (f (update x i false) - f (update x i true)) ^ 2 :=
    expect_congr rfl fun x _ => by ring
  rw [hdiag, hdiag, hsymm, influence]
  have hderiv :
      (𝔼 x : ι → Bool, (f (update x i false) - f (update x i true)) ^ 2) =
        4 * 𝔼 x, derivative i f x ^ 2 := by
    rw [mul_expect]
    exact expect_congr rfl fun x _ => by rw [derivative]; ring
  rw [hderiv]
  ring

end Finite

end Cslib.BitString
