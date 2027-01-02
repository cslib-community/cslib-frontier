/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Foundations.BooleanAnalysis.StandardMonomials
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Combinatorics.SetFamily.WilsonRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LeadingPart
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# How well can a polynomial modulo 2 count modulo 3?

Let `x` be a uniformly random string of `n` bits and `|x|` its weight (`BitString.weight`), and
write `e(t) = exp (2 π i t)`. How much does a polynomial `P` over `𝔽₂ = ZMod 2` know about `|x|`
modulo `3`? It is measured by the *correlation* `|𝔼ₓ (-1)^P(x) e(|x| / 3)|`, which is small exactly
when `P` takes the value `1` about equally often on each residue class. For `D = 2 ^ a`, a
polynomial of degree less than `D` can compute `|x|` modulo `D`, and this gives it a faint hint
about `|x|` modulo `3`. This module proves that no such polynomial does better than the bound
`cosⁿ (π / 3D)` [Theorem 1.1][AnthropicCryptoNotes2026ModThreeCorrelation]
(`Cslib.BitString.norm_expect_neg_one_pow_mul_exp_weight_div_three_le`), and more generally that
at every frequency `θ = j / D + δ` with `|δ| ≤ 1 / 2D` the correlation with the wave `e(θ |x|)` is
at most `cosⁿ (π δ)` [Theorem 3.1][AnthropicCryptoNotes2026ModThreeCorrelation]
(`Cslib.BitString.norm_expect_neg_one_pow_mul_exp_weight_le`).

## The first digit out of reach

The sum `σ_D` of all monomials of degree `D` has the value `C(|x|, D)` modulo `2`, which by Lucas's
theorem is the binary digit of `|x|` worth `D`. The inputs where a polynomial `P` of degree less
than `D` differs from `σ_D` are the points where `σ_D - P` is nonzero, and their number is the rank
of multiplication by `σ_D - P` on the functions on the cube. In the basis of monomials ordered by
degree this matrix raises degrees by at most `D`, and its leading blocks, which raise the degree by
exactly `D`, do not depend on `P`: they are the inclusion matrices `W_{j,j+D}`
[Section 2.1][AnthropicCryptoNotes2026ModThreeCorrelation]. The staircase bound
(`Cslib.ForMathlib.Matrix.sum_rank_submatrix_le_rank`, Lemma 2.1) and Wilson's rank formula
(`Cslib.ForMathlib.Finset.rank_inclusionMatrix_eq_sum`, Theorem 2.2) count at least as many mistakes
as there are *blue* inputs: cut the weights into stripes of `D` consecutive values, coloured white
and blue in turn, with `(n - D) / 2 < w ≤ (n + D) / 2` white. Since a function that changes sign
with the stripes has only the `D` frequencies `c / 2D` with odd `c`, this bounds the correlation of
`(-1)^P` with `(-1)^σ_D` by `D cosⁿ (π / 2D)`
[Theorem 2.3][AnthropicCryptoNotes2026ModThreeCorrelation]
(`Cslib.BitString.abs_expect_neg_one_pow_choose_add_le`).

## From one digit to every frequency

If the coefficients `cᵢ` are odd, the digit worth `D` of `c₀ + ∑ cᵢ xᵢ` is `σ_D` plus terms of
lower degree [Lemma 3.2][AnthropicCryptoNotes2026ModThreeCorrelation], so a square wave in
`∑ cᵢ xᵢ` of frequency `1 / 2D` is hard for `P` as well. The wave of frequency `j / D + δ` in each
bit is a blend of the two hardest frequencies `(2 j ± 1) / 2D` next to it, with coefficients whose
absolute values add up to `cos (π δ) / cos (π / 2D)`. This bounds the correlation by
`π D / 2 · cosⁿ (π δ)`, and taking `k` copies of `P` on disjoint bits removes the constant
[Theorem 3.1, Steps 1–3][AnthropicCryptoNotes2026ModThreeCorrelation]. The frequency `1 / 3` lies at
distance `1 / 3D` from the nearest multiple of `1 / D`.

## Main results

* `Cslib.BitString.abs_expect_neg_one_pow_choose_add_le`: Theorem 2.3, the correlation of a
  polynomial of degree less than `D` with the digit of the weight worth `D`.
* `Cslib.BitString.norm_expect_neg_one_pow_mul_exp_weight_le`: Theorem 3.1, the upper bound at
  every frequency.
* `Cslib.BitString.norm_expect_neg_one_pow_mul_exp_weight_div_three_le`: Theorem 1.1, the upper
  bound for counting modulo `3`.

## Implementation notes

The source states its theorems for `D ≥ 2`; here `D = 2 ^ a` for every `a`, since for `D = 1` a
polynomial of degree `0` is constant and the bounds hold with equality. The source writes
`(-1)^P(x)` for the sign of `P x : ZMod 2`; here it is `(-1) ^ (P x).val`. The proof follows the
Lean files of the source, rebuilt on the monomials and low-degree spaces of
`CslibFrontier.Foundations.BooleanAnalysis.LowDegree`, with one change: Step 1 of Theorem 3.1
rounds the wave by the square wave of Step 4, which gives the constant `π D / 2` in place of `D²`.

## References

* [Claude, *How well can a polynomial modulo 2 count modulo 3?*, crypto-notes 000207, Theorems 1.1,
  2.3 and 3.1][AnthropicCryptoNotes2026ModThreeCorrelation]
-/

public section

namespace Cslib.BitString

open Finset Real Module
open scoped BigOperators

variable {ι Ω : Type*}

/-! ### Waves -/

/-- `e(t) = exp (2 π i t)`. -/
private noncomputable def e (t : ℝ) : ℂ := Real.fourierChar t

private theorem e_eq_exp (t : ℝ) : e t = Complex.exp (2 * π * Complex.I * t) := by
  rw [e, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

private theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by
  simp [e, AddChar.map_add_eq_mul]

@[simp] private theorem e_zero : e 0 = 1 := by simp [e]

@[simp] private theorem norm_e (t : ℝ) : ‖e t‖ = 1 := Circle.norm_coe _

private theorem e_congr {s t : ℝ} (j : ℤ) (h : s = t + j) : e s = e t := by
  rw [h, e_add, e_eq_exp j, mul_comm _ ((j : ℝ) : ℂ), Complex.ofReal_intCast,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem e_sum (s : Finset ι) (t : ι → ℝ) : e (∑ i ∈ s, t i) = ∏ i ∈ s, e (t i) := by
  simp [e_eq_exp, mul_sum, Complex.exp_sum]

private theorem e_div_two (t : ℝ) :
    e (t / 2) = (cos (π * t) : ℝ) + (sin (π * t) : ℝ) * Complex.I := by
  rw [← Complex.exp_ofReal_mul_I, e_eq_exp]
  congr 1
  push_cast
  ring

private theorem e_half : e (1 / 2) = -1 := by
  rw [e_div_two]
  simp

/-- A wave of frequency `-1 / 2D` changes sign whenever its argument grows by `D`. -/
private theorem e_flips {D : ℝ} (nonzero : D ≠ 0) (w : ℝ) :
    e (-(w + D) / (2 * D)) = -e (-w / (2 * D)) := by
  rw [← mul_neg_one (e _), ← e_half, ← e_add]
  exact e_congr (-1) (by push_cast; field_simp; ring)

private theorem stdAddChar_intCast {N : ℕ} [NeZero N] (j : ℤ) :
    ZMod.stdAddChar (j : ZMod N) = e (j / N) := by
  simp [ZMod.stdAddChar_coe, e_eq_exp, mul_div_assoc]

private theorem norm_e_sub_one (t : ℝ) : ‖e t - 1‖ = 2 * |sin (π * t)| := by
  rw [e, Real.fourierChar_apply, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one]
  simp [mul_assoc]

private theorem norm_e_add_one (t : ℝ) : ‖e t + 1‖ = 2 * |cos (π * t)| := by
  have := norm_e_sub_one (t + 1 / 2)
  rwa [e_add, e_half, mul_add, mul_one_div, sin_add_pi_div_two, mul_neg_one, ← neg_add',
    norm_neg] at this

/-! ### Means over the cube -/

section Means

variable [Fintype Ω]

/-- The coordinates of a random point are independent. -/
private theorem expect_prod [Fintype ι] [DecidableEq ι] (f : Ω → ℂ) :
    𝔼 x : ι → Ω, ∏ i, f (x i) = (𝔼 a, f a) ^ Fintype.card ι := by
  simp [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum fun (_ : ι) => f, div_pow]

private theorem norm_expect_le_of_forall_le [Nonempty Ω] {F : Ω → ℂ} {M : ℝ}
    (h : ∀ x, ‖F x‖ ≤ M) : ‖𝔼 x, F x‖ ≤ M :=
  (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun x _ => h x)

/-- A combination of functions with small means has a small mean. -/
private theorem norm_expect_le_of_eq_sum {κ : Type*} {F : Ω → ℂ} {M : ℝ} (s : Finset κ)
    (a : κ → ℂ) (g : κ → Ω → ℂ) (eq : ∀ x, F x = ∑ i ∈ s, a i * g i x)
    (small : ∀ i ∈ s, ‖𝔼 x, g i x‖ ≤ M) : ‖𝔼 x, F x‖ ≤ (∑ i ∈ s, ‖a i‖) * M := by
  simp only [eq, expect_sum_comm, ← mul_expect, sum_mul]
  exact norm_sum_le_of_le _ fun i hi => norm_mul_le_of_le le_rfl (small i hi)

end Means

section Cube

variable [Fintype ι]

private theorem cast_weight {R : Type*} [CommSemiring R] (x : ι → Bool) :
    (weight x : R) = ∑ i, bitVal R (x i) := by
  rw [weight_eq_sum_toNat, Nat.cast_sum]
  exact sum_congr rfl fun i _ => by cases x i <;> simp [bitVal]

/-- The bits are independent, and each multiplies the mean of a wave by `|cos π θ|`. -/
private theorem norm_mean_wave [DecidableEq ι] (θ : ℝ) :
    ‖𝔼 x : ι → Bool, e (θ * weight x)‖ = |cos (π * θ)| ^ Fintype.card ι := by
  simp only [cast_weight, mul_sum, e_sum]
  rw [expect_prod fun b => e (θ * bitVal ℝ b), norm_pow, Fintype.expect_eq_sum_div_card]
  simp [norm_e_add_one, bitVal]

end Cube

/-! ### Signs of bits modulo `2` -/

/-- The sign `(-1) ^ a` of `a : ZMod 2`. -/
private noncomputable def sgn (a : ZMod 2) : ℝ := (-1) ^ a.val

private theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rw [sgn, sgn, sgn, ZMod.val_add, ← pow_add, neg_one_pow_eq_pow_mod_two (n := a.val + b.val)]

@[simp] private theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

@[simp] private theorem sgn_one : sgn 1 = -1 := by simp [sgn, ZMod.val_one]

@[simp] private theorem abs_sgn (a : ZMod 2) : |sgn a| = 1 := by simp [sgn]

private theorem neg_one_pow_val (a : ZMod 2) : (-1 : ℂ) ^ a.val = (sgn a : ℂ) := by
  simp [sgn]

private theorem sgn_sum (s : Finset ι) (b : ι → ZMod 2) :
    sgn (∑ i ∈ s, b i) = ∏ i ∈ s, sgn (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, sgn_add, ih]

/-- The mean of the sign of `a + b` counts the points where `a` and `b` differ. -/
private theorem expect_sgn_add [Fintype Ω] [Nonempty Ω] (a b : Ω → ZMod 2) :
    𝔼 x, sgn (a x + b x) = 1 - 2 * (hammingDist a b : ℝ) / Fintype.card Ω := by
  have h (x : Ω) : sgn (a x + b x) = 1 - 2 * (if a x ≠ b x then 1 else 0) := by
    rcases (by decide : ∀ c d : ZMod 2, c + d = 0 ∧ c = d ∨ c + d = 1 ∧ c ≠ d) (a x) (b x)
      with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁] <;> norm_num [h₂]
  simp only [h, hammingDist, Fintype.expect_eq_sum_div_card, sum_sub_distrib, ← mul_sum,
    sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### Degrees of binomial coefficients and digits -/

section Digits

variable {R : Type*} [CommRing R]

/-- Every function of one bit has degree at most `1`. -/
private theorem comp_apply_mem_lowDegree (g : Bool → R) (i : ι) :
    (fun x : ι → Bool => g (x i)) ∈ lowDegree R ι 1 := by
  have : (fun x : ι → Bool => g (x i)) =
      (fun _ => g false) + (g true - g false) • fun x => bitVal R (x i) :=
    funext fun x => by cases h : x i <;> simp [bitVal, h]
  rw [this]
  exact add_mem (const_mem_lowDegree 1 _) (Submodule.smul_mem _ _ (bitVal_mem_lowDegree i))

/-- For a weighted count `L = c₀ + ∑ cᵢ xᵢ`, the function `C(L, k)` has degree at most `k`. -/
private theorem choose_mem_lowDegree (c₀ : ℕ) (c : ι → ℕ) (s : Finset ι) (k : ℕ) :
    (fun x : ι → Bool => (((c₀ + ∑ i ∈ s, c i * bitVal ℕ (x i)).choose k : ℕ) : R)) ∈
      lowDegree R ι k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using const_mem_lowDegree k ((c₀.choose k : ℕ) : R)
  | insert i s hi ih =>
    have term (j : ℕ) :
        (fun x : ι → Bool => (((c i * bitVal ℕ (x i)).choose j : ℕ) : R)) ∈ lowDegree R ι j := by
      cases j with
      | zero => simpa using const_mem_lowDegree (R := R) (ι := ι) 0 1
      | succ j =>
        exact lowDegree_mono (by omega)
          (comp_apply_mem_lowDegree (fun b => (((c i * bitVal ℕ b).choose (j + 1) : ℕ) : R)) i)
    have eq : (fun x : ι → Bool => (((c₀ + ∑ i ∈ insert i s, c i * bitVal ℕ (x i)).choose k : ℕ) :
        R)) = ∑ jl ∈ Finset.antidiagonal k,
          (fun x : ι → Bool => (((c i * bitVal ℕ (x i)).choose jl.1 : ℕ) : R)) *
            fun x => (((c₀ + ∑ i ∈ s, c i * bitVal ℕ (x i)).choose jl.2 : ℕ) : R) := by
      funext x
      rw [sum_insert hi, add_left_comm, Nat.add_choose_eq, Nat.cast_sum, Finset.sum_apply]
      simp
    rw [eq]
    exact sum_mem_lowDegree _ fun jl hjl =>
      lowDegree_mono (Finset.mem_antidiagonal.1 hjl).le (mul_mem_lowDegree (term _) (ih _))

/-- The binary digit `⌊L / E⌋ mod 2` of `L` that is worth `E`. -/
private def digit (E : ℕ) (L : ℤ) : ZMod 2 := ((L / E : ℤ) : ZMod 2)

private theorem digit_add_mul {E : ℕ} (pos : 0 < E) (L t : ℤ) :
    digit E (L + t * E) = digit E L + t := by
  rw [digit, Int.add_mul_ediv_right _ _ (by omega), Int.cast_add, digit]

private theorem digit_add_self {E : ℕ} (pos : 0 < E) (L : ℤ) : digit E (L + E) = digit E L + 1 := by
  simpa using digit_add_mul pos L 1

private theorem digit_congr {E : ℕ} (pos : 0 < E) {L L' : ℤ} (h : (L : ZMod (2 * E)) = L') :
    digit E L = digit E L' := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
  rw [show L' = L + 2 * t * E by push_cast at ht; linarith, digit_add_mul pos, Int.cast_mul,
    show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul, add_zero]

private theorem digit_eq_of_mem {D : ℕ} {L : ℤ} (k : ℤ) (low : k * D ≤ L) (high : L < k * D + D) :
    digit D L = k := by
  rw [← sub_add_cancel L (k * D), digit_add_mul (by omega), digit,
    Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  simp

/-- **Lucas's theorem** modulo `2`: `C(L, 2 ^ a)` is the digit of `L` worth `2 ^ a`. -/
private theorem choose_two_pow_eq_digit (a L : ℕ) :
    (L.choose (2 ^ a) : ZMod 2) = digit (2 ^ a) L := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  suffices h : (L.choose (2 ^ a) : ZMod 2) = ((L / 2 ^ a : ℕ) : ZMod 2) by
    rw [h, digit, ← Int.natCast_div, Int.cast_natCast]
  induction a generalizing L with
  | zero => simp
  | succ a ih =>
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2
        (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := L)),
      pow_succ', Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos, Nat.choose_zero_right,
      one_mul, ih, Nat.div_div_eq_div_mul, mul_comm]

/-- `C(|x|, D)` modulo `2` is the sum of all the monomials of degree `D`. -/
private theorem choose_weight_eq_sum_monomial [Fintype ι] (D : ℕ) :
    (fun x : ι → Bool => ((weight x).choose D : ZMod 2)) =
      ∑ S ∈ powersetCard D univ, monomial (ZMod 2) S := by
  classical
  funext x
  have h (S : Finset ι) :
      monomial (ZMod 2) S x = if S ⊆ ({i | x i = true} : Finset ι) then 1 else 0 := by
    simp [monomial_apply, subset_iff]
  rw [Finset.sum_apply, sum_congr rfl fun S _ => h S, sum_boole, weight, ← card_powersetCard]
  congr 2
  ext S
  simp [mem_powersetCard, and_comm]

private theorem choose_weight_mem_lowDegree [Fintype ι] (D : ℕ) :
    (fun x : ι → Bool => ((weight x).choose D : ZMod 2)) ∈ lowDegree (ZMod 2) ι D := by
  rw [choose_weight_eq_sum_monomial]
  exact sum_mem_lowDegree _ fun S hS => monomial_mem_lowDegree (mem_powersetCard.1 hS).2.le

/-- Only the coefficients modulo `2 E` matter to the digit worth `E`, so they may be taken to be
natural numbers. -/
private theorem digit_eq_choose [Fintype ι] (a : ℕ) (c₀ : ℤ) (c : ι → ℤ) (x : ι → Bool) :
    digit (2 ^ a) (c₀ + ∑ i, c i * bitVal ℤ (x i)) =
      ((c₀ : ZMod (2 * 2 ^ a)).val + ∑ i, (c i : ZMod (2 * 2 ^ a)).val * bitVal ℕ (x i)).choose
        (2 ^ a) := by
  rw [choose_two_pow_eq_digit]
  refine digit_congr (Nat.two_pow_pos a) ?_
  push_cast [ZMod.natCast_zmod_val]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> simp [bitVal]

/-- **Lemma 3.2** [AnthropicCryptoNotes2026ModThreeCorrelation]: if the coefficients `cᵢ` are odd,
the digit of `c₀ + ∑ cᵢ xᵢ` that is worth `E = 2 ^ a` is `σ_E = C(|x|, E)` plus terms of degree
less than `E`. -/
private theorem digit_sub_choose_weight_mem_lowDegree [Fintype ι] (a : ℕ) (c₀ : ℤ) {c : ι → ℤ}
    (odd : ∀ i, Odd (c i)) :
    (fun x : ι → Bool => digit (2 ^ a) (c₀ + ∑ i, c i * bitVal ℤ (x i)) -
      ((weight x).choose (2 ^ a) : ZMod 2)) ∈ lowDegree (ZMod 2) ι (2 ^ a - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have odd' (i) : Odd (c i : ZMod (2 * 2 ^ a)).val := by
    rw [← Int.odd_natCast, ZMod.val_intCast, Int.odd_iff, Int.emod_emod_of_dvd _ (by simp),
      ← Int.odd_iff]
    exact odd i
  choose m hm using odd'
  simp only [digit_eq_choose, hm]
  generalize (c₀ : ZMod (2 * 2 ^ a)).val = m₀
  generalize 2 ^ a = E
  -- The count is `M + |x|`, where `M` has even coefficients. By Lucas's theorem, `C(M, j)` has
  -- degree only `j / 2`.
  let M (x : ι → Bool) := m₀ + 2 * ∑ i, m i * bitVal ℕ (x i)
  have even (j : ℕ) :
      (fun x : ι → Bool => ((M x).choose j : ZMod 2)) ∈ lowDegree (ZMod 2) ι (j / 2) := by
    have h := Submodule.smul_mem _ ((m₀ % 2).choose (j % 2) : ZMod 2)
      (choose_mem_lowDegree (R := ZMod 2) (m₀ / 2) m univ (j / 2))
    convert h using 1
    funext x
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := M x))]
    simp [M, Nat.add_mul_div_left, Nat.add_mul_mod_self_left]
  have split (x : ι → Bool) : m₀ + ∑ i, (2 * m i + 1) * bitVal ℕ (x i) = M x + weight x := by
    have hw : weight x = ∑ i, bitVal ℕ (x i) := by simpa using cast_weight (R := ℕ) x
    simp [M, hw, add_mul, sum_add_distrib, mul_sum, mul_assoc, add_assoc]
  have eq : (fun x : ι → Bool => (((m₀ + ∑ i, (2 * m i + 1) * bitVal ℕ (x i)).choose E : ℕ) :
      ZMod 2) - ((weight x).choose E : ZMod 2)) = ∑ j ∈ range E,
        (fun x : ι → Bool => ((M x).choose (j + 1) : ZMod 2)) *
          fun x => ((weight x).choose (E - (j + 1)) : ZMod 2) := by
    funext x
    rw [split, Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ',
      Finset.sum_apply]
    simp
  rw [eq]
  refine sum_mem_lowDegree _ fun j hj => lowDegree_mono ?_
    (mul_mem_lowDegree (even (j + 1)) (choose_weight_mem_lowDegree (E - (j + 1))))
  have := mem_range.1 hj
  omega

end Digits

/-! ### The number of mistakes is a rank -/

section Mistakes

/-- In every basis, the rank of multiplication by `g` is the number of points where `g` is not
zero. -/
private theorem rank_leftMulMatrix {K I : Type*} [Field K] [DecidableEq K] [Fintype I]
    [DecidableEq I] [Fintype Ω] (b : Basis I K (Ω → K)) (g : Ω → K) :
    (Algebra.leftMulMatrix b g).rank = hammingNorm g := by
  classical
  have on_points : Algebra.lmul K (Ω → K) g = (Matrix.diagonal g).mulVecLin :=
    LinearMap.ext fun h => funext fun x => (Matrix.mulVec_diagonal g h x).symm
  rw [Matrix.rank_eq_finrank_range_toLin _ b b, Algebra.leftMulMatrix_apply, Matrix.toLin_toMatrix,
    on_points, Matrix.finrank_range_mulVecLin, Matrix.rank_diagonal, Fintype.card_subtype,
    hammingNorm]

variable [Fintype ι] [DecidableEq ι]

private theorem leftMulMatrix_monomial {K : Type*} [Field K] (R S T : Finset ι) :
    Algebra.leftMulMatrix (monomialBasis K ι) (monomial K R) T S = if R ∪ S = T then 1 else 0 := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, monomialBasis_apply, monomial_mul, ← monomialBasis_apply,
    Basis.repr_self_apply]

/-- Multiplication by a function of degree at most `d` raises the degrees of monomials by at most
`d`. -/
private theorem leftMulMatrix_eq_zero {K : Type*} [Field K] {P : (ι → Bool) → K} {d : ℕ}
    (hP : P ∈ lowDegree K ι d) {S T : Finset ι} (h : #S + d < #T) :
    Algebra.leftMulMatrix (monomialBasis K ι) P T S = 0 := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, monomialBasis_apply]
  by_contra ne
  have := (mem_lowDegree_iff_repr.1 (mul_mem_lowDegree hP
    (monomial_mem_lowDegree (R := K) (le_refl #S)))) T ne
  omega

/-- The leading blocks of multiplication by `σ_D` are the inclusion matrices. -/
private theorem leftMulMatrix_choose_weight {D : ℕ} {S T : Finset ι} (h : #T = #S + D) :
    Algebra.leftMulMatrix (monomialBasis (ZMod 2) ι)
      (fun x : ι → Bool => ((weight x).choose D : ZMod 2)) T S = if S ⊆ T then 1 else 0 := by
  rw [choose_weight_eq_sum_monomial, map_sum, Matrix.sum_apply]
  simp only [leftMulMatrix_monomial]
  split_ifs with sub
  · have card : #(T \ S) = D := by rw [card_sdiff_of_subset sub]; omega
    rw [sum_eq_single_of_mem (T \ S) (by simpa using card), ite_eq_left (sdiff_union_of_subset sub)]
    exact fun R hR ne => ite_eq_right fun eq => ne (eq_of_subset_of_card_le (by grind)
      (by simp_all)).symm
  · exact sum_eq_zero fun R _ => ite_eq_right fun eq : R ∪ S = T => sub (eq ▸ subset_union_right)

/-- The colour of a weight `w` among `n` bits: the stripes of `D` consecutive weights are white
(`0`) and blue (`1`) in turn, and the stripe `(n - D) / 2 < w ≤ (n + D) / 2` is white. -/
private def colour (n D w : ℕ) : ZMod 2 := digit D ((w : ℤ) - ((n : ℤ) + 2 - D) / 2)

/-- The number of inputs whose weight has a property. -/
private theorem card_filter_weight (Q : ℕ → Prop) [DecidablePred Q] :
    #{x : ι → Bool | Q (weight x)} =
      ∑ w ∈ range (Fintype.card ι + 1), if Q w then (Fintype.card ι).choose w else 0 := by
  rw [card_eq_sum_card_fiberwise (f := weight) (t := range (Fintype.card ι + 1))
    fun x _ => mem_range.2 (Nat.lt_succ_of_le (weight_le x))]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with hQ
  · rw [← card_filter_weight_eq w]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ hQ, h⟩⟩
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx h => hQ (h ▸ (mem_filter.1 hx).2))

/-! #### Adding up the ranks -/

/-- The ballot number `C(n, i) - C(n, i - 1)`, with `C(n, -1) = 0`. -/
private def ballot (n i : ℕ) : ℤ := n.choose i - if i = 0 then 0 else (n.choose (i - 1) : ℤ)

private theorem exists_stripe {D : ℕ} (pos : 0 < D) (L : ℤ) : ∃ k : ℤ, k * D ≤ L ∧ L < k * D + D :=
  ⟨L / D, Int.ediv_mul_le L (by omega), by
    simpa [add_mul] using Int.lt_ediv_add_one_mul_self L (b := D) (by omega)⟩

/-- The stripes to the left of `0` mirror those to the right, with the colours exchanged. -/
private theorem digit_mirror {D : ℕ} (pos : 0 < D) {L L' : ℤ} (h : L + L' = -1) :
    digit D L = digit D L' + 1 := by
  obtain ⟨k, low, high⟩ := exists_stripe pos L'
  rw [digit_eq_of_mem k low high, digit_eq_of_mem (-(k + 1)) (by linarith) (by linarith)]
  push_cast
  generalize (k : ZMod 2) = k
  revert k
  decide

/-- For a fixed `t = j - i`, the sum over `j` telescopes. -/
private theorem telescope (A : ℕ → Prop) [DecidablePred A] (n m : ℕ) :
    (∑ j ∈ range m, ∑ i ∈ range (j + 1), if A (j - i) then ballot n i else 0) =
      ∑ w ∈ range m, if A (m - 1 - w) then (n.choose w : ℤ) else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ', sum_range_succ', ← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun w _ => ?_
      simp only [show m - 1 - w = m - (w + 1) by omega, Nat.add_sub_cancel, ballot,
        Nat.add_one_ne_zero, ite_false]
      split_ifs <;> ring

/-- The first `m` blocks, as far as the middle. By Lucas's theorem, Wilson's condition on
`t = j - i` is a digit. -/
private theorem sum_rank_first_blocks {D : ℕ} (hD : ∃ a, D = 2 ^ a) {m : ℕ}
    (le : ∀ j < m, 2 * j + D ≤ Fintype.card ι) :
    ∑ j ∈ range m, (Cslib.ForMathlib.Finset.inclusionMatrix (ZMod 2) (univ : Finset ι) j
      (j + D)).rank =
      ∑ w ∈ range m,
        if digit D ((m - 1 - w : ℕ) + D) ≠ 0 then (Fintype.card ι).choose w else 0 := by
  apply Int.natCast_inj.1
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  rw [← telescope fun t => digit D ((t : ℤ) + D) ≠ 0]
  refine sum_congr rfl fun j hj => ?_
  have := le j (mem_range.1 hj)
  rw [Cslib.ForMathlib.Finset.rank_inclusionMatrix_eq_sum _ (Nat.le_add_right j _)
      (by rw [card_univ]; omega), card_univ]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  obtain ⟨a, rfl⟩ := hD
  rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 hi), Nat.choose_symm_add, choose_two_pow_eq_digit]
  push_cast
  rfl

/-- The ranks of the leading blocks add up to the number of blue inputs. The first blocks count
those to the left of the middle stripe. Each of the others has the rank of one of the first, by
complements, and they count those to the right. -/
private theorem sum_rank_eq_card_blue {D : ℕ} (hD : ∃ a, D = 2 ^ a) :
    ∑ j ∈ range (Fintype.card ι + 1 - D), (Cslib.ForMathlib.Finset.inclusionMatrix (ZMod 2)
      (univ : Finset ι) j (j + D)).rank =
      #{x : ι → Bool | colour (Fintype.card ι) D (weight x) ≠ 0} := by
  have pos : 0 < D := by obtain ⟨a, rfl⟩ := hD; exact Nat.two_pow_pos a
  rw [card_filter_weight (fun w => colour (Fintype.card ι) D w ≠ 0)]
  simp only [colour]
  set n := Fintype.card ι
  have hn : n = Fintype.card ι := rfl
  have white {L : ℤ} (low : 0 ≤ L) (high : L < D) : ¬digit D L ≠ 0 := by
    simp [digit_eq_of_mem 0 (L := L) (D := D) (by omega) (by omega)]
  rcases Nat.lt_or_ge n D with small | large
  · rw [show n + 1 - D = 0 by omega]
    exact (sum_eq_zero fun w hw => ite_eq_right (white (by omega) (by grind))).symm
  obtain ⟨left, right, total, middle⟩ : ∃ left right : ℕ,
      n + 1 = left + D + right ∧ ((n : ℤ) + 2 - D) / 2 = left :=
    ⟨(n + 2 - D) / 2, (n + 1 - D) / 2, by omega, by omega⟩
  rw [show n + 1 - D = left + right by omega, total]
  simp only [middle]
  rw [sum_range_add, sum_range_add, sum_range_add,
    sum_eq_zero (s := range D) fun w hw => ite_eq_right (white (by omega) (by grind)), add_zero]
  congr 1
  · rw [sum_rank_first_blocks hD (by omega)]
    refine sum_congr rfl fun w hw => ?_
    rw [digit_add_self pos, ← digit_mirror pos (L := w - left) (by grind)]
  · rw [← sum_range_reflect, sum_congr rfl fun j hj =>
        Cslib.ForMathlib.Finset.rank_inclusionMatrix_compl (K := ZMod 2) (univ : Finset ι)
          (j' := j) (k' := j + D) (by rw [card_univ]; grind) (by rw [card_univ]; grind),
      sum_rank_first_blocks hD (by omega), eq_comm, ← sum_range_reflect]
    refine sum_congr rfl fun w hw => ?_
    rw [Nat.choose_symm_of_eq_add (b := w) (by grind)]
    congr 3
    omega

/-- Every `P` of degree less than `D = 2 ^ a` differs from `σ_D = C(|x|, D)` on at least as many
inputs as there are blue inputs [Theorem 2.3][AnthropicCryptoNotes2026ModThreeCorrelation]. -/
private theorem card_blue_le_hammingDist (a : ℕ) {P : (ι → Bool) → ZMod 2}
    (hP : P ∈ lowDegree (ZMod 2) ι (2 ^ a - 1)) :
    #{x : ι → Bool | colour (Fintype.card ι) (2 ^ a) (weight x) ≠ 0} ≤
      hammingDist P fun x => ((weight x).choose (2 ^ a) : ZMod 2) := by
  set D := 2 ^ a
  have pos : 0 < D := Nat.two_pow_pos a
  set σ : (ι → Bool) → ZMod 2 := fun x => ((weight x).choose D : ZMod 2)
  let A := Algebra.leftMulMatrix (monomialBasis (ZMod 2) ι) (σ - P)
  have staircase : ∀ T S : Finset ι, (#S : ℤ) + D < #T → A T S = 0 := fun T S h =>
    leftMulMatrix_eq_zero (sub_mem (choose_weight_mem_lowDegree D)
      (lowDegree_mono (Nat.sub_le D 1) hP)) (by omega)
  -- `P` does not reach the leading blocks.
  have blocks (j : ℕ) : (Cslib.ForMathlib.Finset.inclusionMatrix (ZMod 2) (univ : Finset ι) j
      (j + D)).rank = (A.submatrix (Subtype.val : {T : Finset ι // (#T : ℤ) = (j : ℤ) + D} → _)
        (Subtype.val : {S : Finset ι // (#S : ℤ) = j} → _)).rank := by
    let eT : (powersetCard (j + D) (univ : Finset ι)) ≃ {T : Finset ι // (#T : ℤ) = (j : ℤ) + D} :=
      Equiv.subtypeEquivRight fun T => by simp only [mem_powersetCard, subset_univ, true_and]; omega
    let eS : (powersetCard j (univ : Finset ι)) ≃ {S : Finset ι // (#S : ℤ) = j} :=
      Equiv.subtypeEquivRight fun S => by simp only [mem_powersetCard, subset_univ, true_and]; omega
    rw [← Matrix.rank_transpose, ← Matrix.rank_submatrix _ eT eS]
    congr 1
    ext T S
    have hT : #T.val = #S.val + D := by
      have := (mem_powersetCard.1 T.property).2
      have := (mem_powersetCard.1 S.property).2
      omega
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, A, map_sub, Matrix.sub_apply,
      Cslib.ForMathlib.Finset.inclusionMatrix, eT, eS, Equiv.subtypeEquivRight_apply_coe]
    rw [leftMulMatrix_choose_weight hT, leftMulMatrix_eq_zero hP (by omega), sub_zero]
  calc _ = ∑ j ∈ range (Fintype.card ι + 1 - D), (Cslib.ForMathlib.Finset.inclusionMatrix
          (ZMod 2) (univ : Finset ι) j (j + D)).rank := (sum_rank_eq_card_blue ⟨a, rfl⟩).symm
    _ = ∑ t ∈ (range (Fintype.card ι + 1 - D)).map Nat.castEmbedding, (A.submatrix
          (Subtype.val : {T : Finset ι // (#T : ℤ) = t + D} → _)
          (Subtype.val : {S : Finset ι // (#S : ℤ) = t} → _)).rank := by
      rw [sum_map]
      exact sum_congr rfl fun j _ => blocks j
    _ ≤ A.rank := Cslib.ForMathlib.Matrix.sum_rank_submatrix_le_rank staircase _
    _ = _ := by rw [rank_leftMulMatrix, hammingDist_eq_hammingNorm, neg_add_eq_sub]

end Mistakes

/-! ### The correlation with the digit (Theorem 2.3) -/

section OneDigit

/-- If `ψ` changes sign whenever its argument grows by `D`, its Fourier expansion has only the `D`
odd multiples of `1 / 2D` as frequencies. -/
private theorem exists_fourier_expansion {D : ℕ} [NeZero D] (ψ : ℕ → ℂ)
    (bounded : ∀ w, ‖ψ w‖ ≤ 1) (flips : Function.Antiperiodic ψ D) :
    ∃ a : ZMod D → ℂ, (∀ c, ‖a c‖ ≤ 1) ∧
      ∀ w : ℕ, ψ w = ∑ c, a c * e ((2 * c.val + 1) / (2 * D) * w) := by
  have nonzero : (D : ℝ) ≠ 0 := NeZero.ne _
  let g (w : ℕ) := ψ w * e (-w / (2 * D))
  have periodic : Function.Periodic g D := fun w => by
    simp only [g, flips w, Nat.cast_add, e_flips nonzero, neg_mul_neg]
  let a (c : ZMod D) := 𝔼 s : ZMod D, ZMod.stdAddChar (-(s * c)) * g s.val
  have inversion (w : ℕ) : ∑ c : ZMod D, a c * ZMod.stdAddChar (c * (w : ZMod D)) = g w := by
    rw [← periodic.map_mod_nat, ← ZMod.val_natCast,
      ← congrFun (ZMod.dft.symm_apply_apply fun s : ZMod D => g s.val) w, ZMod.invDFT_apply,
      smul_sum]
    refine sum_congr rfl fun c _ => ?_
    simp only [a, ZMod.dft_apply, Fintype.expect_eq_sum_div_card, ZMod.card, smul_eq_mul]
    ring
  refine ⟨a, fun c => norm_expect_le_of_forall_le fun s => ?_, fun w => ?_⟩
  · simpa [g, AddChar.norm_apply] using bounded s.val
  · rw [show ψ w = g w * e (w / (2 * D)) by simp [g, mul_assoc, ← e_add, neg_div], ← inversion,
      sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [show c * w = ((c.val * w : ℕ) : ℤ) by
        rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val],
      stdAddChar_intCast, mul_assoc, ← e_add, Int.cast_natCast, Nat.cast_mul]
    congr 2
    field_simp

/-- At each of these frequencies, a bit multiplies the size of the mean by at most
`cos (π / 2D)`. -/
private theorem abs_cos_odd_le {D c : ℕ} (lt : c < D) :
    |cos (π * ((2 * c + 1) / (2 * D)))| ≤ cos (π / (2 * D)) := by
  have lt : (c : ℝ) + 1 ≤ D := by exact_mod_cast lt
  have nonneg : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have pos : 0 < π / (2 * D) := div_pos pi_pos (by linarith)
  have whole : π = π / (2 * D) * (2 * D) := (div_mul_cancel₀ _ (by linarith)).symm
  rw [show π * ((2 * c + 1) / (2 * D)) = π / (2 * D) * (2 * c + 1) by ring, abs_le',
    ← cos_pi_sub]
  generalize π / (2 * D) = τ at *
  constructor <;> apply cos_le_cos_of_nonneg_of_le_pi pos.le <;>
    nlinarith only [lt, nonneg, pos, whole]

/-- So such a function of the weight has a mean of size at most `D cosⁿ (π / 2D)`. -/
private theorem norm_mean_le_of_antiperiodic [Fintype ι] [DecidableEq ι] {D : ℕ} (pos : 0 < D)
    (ψ : ℕ → ℂ) (bounded : ∀ w, ‖ψ w‖ ≤ 1) (flips : Function.Antiperiodic ψ D) :
    ‖𝔼 x : ι → Bool, ψ (weight x)‖ ≤ D * cos (π / (2 * D)) ^ Fintype.card ι := by
  have : NeZero D := ⟨pos.ne'⟩
  obtain ⟨a, small, expansion⟩ := exists_fourier_expansion ψ bounded flips
  calc _ ≤ (∑ c, ‖a c‖) * cos (π / (2 * D)) ^ Fintype.card ι :=
        norm_expect_le_of_eq_sum univ a _ (fun x => expansion (weight x)) fun c _ =>
          (norm_mean_wave _).trans_le
            (pow_le_pow_left₀ (abs_nonneg _) (abs_cos_odd_le c.val_lt) _)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((sum_le_sum fun c _ => small c).trans (by simp))
          (pow_nonneg ((abs_nonneg _).trans (abs_cos_odd_le pos)) _)

/-- **The first digit out of reach** [Theorem 2.3][AnthropicCryptoNotes2026ModThreeCorrelation]:
for `D = 2 ^ a`, a polynomial `P` over `ZMod 2` of degree less than `D` has correlation at most
`D cosⁿ (π / 2D)` with the digit `σ_D(x) = C(|x|, D) mod 2` of the weight that is worth `D`,
where `n` is the number of bits and the mean is over the uniform cube. -/
theorem abs_expect_neg_one_pow_choose_add_le [Fintype ι] [DecidableEq ι] (a : ℕ)
    {P : (ι → Bool) → ZMod 2} (hP : P ∈ lowDegree (ZMod 2) ι (2 ^ a - 1)) :
    |𝔼 x, (-1 : ℝ) ^ (((weight x).choose (2 ^ a) : ZMod 2) + P x).val| ≤
      2 ^ a * cos (π / (2 * 2 ^ a)) ^ Fintype.card ι := by
  classical
  change |𝔼 x, sgn (((weight x).choose (2 ^ a) : ZMod 2) + P x)| ≤ _
  have pos : 0 < 2 ^ a := Nat.two_pow_pos a
  set σ : (ι → Bool) → ZMod 2 := fun x => ((weight x).choose (2 ^ a) : ZMod 2)
  set c : ℕ → ZMod 2 := colour (Fintype.card ι) (2 ^ a)
  have one_sided {Q : (ι → Bool) → ZMod 2} (hQ : Q ∈ lowDegree (ZMod 2) ι (2 ^ a - 1)) :
      𝔼 x, sgn (σ x + Q x) ≤ 𝔼 x : ι → Bool, sgn (c (weight x) + 0) := by
    rw [expect_sgn_add, expect_sgn_add (fun x => c (weight x))]
    have mistakes := card_blue_le_hammingDist a hQ
    rw [hammingDist_comm] at mistakes
    have : hammingDist (fun x : ι → Bool => c (weight x)) (fun _ => 0) =
        #{x : ι → Bool | c (weight x) ≠ 0} := rfl
    rw [this]
    gcongr
  have stripes := norm_mean_le_of_antiperiodic (ι := ι) pos (fun w => (sgn (c w) : ℂ))
    (fun w => by simp) fun w => by
      simp only [c, colour, Nat.cast_add, add_sub_right_comm (w : ℤ), digit_add_self pos,
        sgn_add, sgn_one]
      push_cast
      ring
  rw [← Complex.ofReal_expect, Complex.norm_real, Real.norm_eq_abs] at stripes
  refine le_trans (abs_le'.2 ⟨(one_sided hP).trans_eq (by simp), ?_⟩)
    ((le_abs_self (𝔼 x : ι → Bool, sgn (c (weight x)))).trans (by simpa using stripes))
  have := one_sided (Q := fun x => P x + 1) (add_mem hP (const_mem_lowDegree _ 1))
  simp only [← add_assoc, sgn_add _ 1, sgn_one, mul_neg_one, expect_neg_distrib, add_zero]
    at this
  linarith

end OneDigit

/-! ### From one digit to every frequency (Theorem 3.1) -/

section EveryFrequency

/-- A combination of the shifts of a square wave picks out its fundamental. -/
private theorem exists_fundamental {E : ℕ} (pos : 0 < E) : ∃ c : ℂ, 2 / π * E ≤ ‖c‖ ∧
    ∀ w : ℤ, c * e (w / (2 * E)) =
      ∑ s ∈ range E, e (-s / (2 * E)) * (sgn (digit E (s + w)) : ℂ) := by
  have pos' : (0 : ℝ) < E := by exact_mod_cast pos
  let u (w : ℤ) : ℂ := e (-w / (2 * E)) * (sgn (digit E w) : ℂ)
  have periodic (w : ℤ) : u (w + E) = u w := by
    simp only [u, Int.cast_add, Int.cast_natCast, e_flips pos'.ne', digit_add_self pos, sgn_add,
      sgn_one]
    push_cast
    ring
  have shift (w : ℤ) : ∑ s ∈ range E, u (s + (w + 1)) = ∑ s ∈ range E, u (s + w) := by
    have := (sum_range_succ' (fun s => u (s + w)) E).symm.trans (sum_range_succ _ E)
    simpa [add_comm (E : ℤ), periodic, add_assoc, add_comm (1 : ℤ)] using this
  have constant (w : ℤ) : ∑ s ∈ range E, u (s + w) = ∑ s ∈ range E, u s := by
    induction w using Int.induction_on with
    | zero => simp
    | succ w ih => rw [shift, ih]
    | pred w ih => rw [← shift, sub_add_cancel, ih]
  refine ⟨∑ s ∈ range E, u s, ?_, fun w => ?_⟩
  · have geometric : (∑ s ∈ range E, u s) * (e (-1 / (2 * E)) - 1) = -2 := by
      rw [sum_mul, sum_congr rfl (g := fun s : ℕ => e (-(s + 1 : ℕ) / (2 * E)) - e (-s / (2 * E)))
        fun s hs => ?_, sum_range_sub fun s : ℕ => e (-s / (2 * E)),
        e_congr (t := 1 / 2) (-1) (by push_cast; field_simp; ring), e_half]
      · norm_num
      · simp [u, digit_eq_of_mem 0 (D := E) (L := s) (by omega) (by grind), mul_sub, ← e_add,
          add_div, add_comm]
    have size := congrArg norm geometric
    rw [norm_mul, norm_e_sub_one] at size
    have : |sin (π * (-1 / (2 * E)))| ≤ π / (2 * E) := abs_sin_le_abs.trans_eq (by
      rw [neg_div, mul_neg, abs_neg, mul_one_div, abs_of_pos (div_pos pi_pos (by linarith))])
    calc 2 / π * E = ‖∑ s ∈ range E, u s‖ * (2 * |sin (π * (-1 / (2 * E)))|) / π * E := by
          rw [size]; simp
      _ ≤ ‖∑ s ∈ range E, u s‖ * (2 * (π / (2 * E))) / π * E := by gcongr
      _ = _ := by field_simp
  · rw [← constant w, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_right_comm, ← e_add]
    congr 2
    push_cast
    ring

/-- Whatever correlates with the wave `e(L / 2E)` correlates at least `2 / π` as well with the digit
worth `E` of some shift of `L`. -/
private theorem rounding [Fintype Ω] {E : ℕ} (pos : 0 < E) (g : Ω → ℂ) (L : Ω → ℤ) : ∃ s : ℕ,
    2 / π * ‖𝔼 x, g x * e (L x / (2 * E))‖ ≤ ‖𝔼 x, g x * (sgn (digit E (s + L x)) : ℂ)‖ := by
  obtain ⟨c, large, fundamental⟩ := exists_fundamental pos
  obtain ⟨s, -, best⟩ := (range E).exists_max_image
    (fun s : ℕ => ‖𝔼 x, g x * (sgn (digit E (s + L x)) : ℂ)‖) ⟨0, mem_range.2 pos⟩
  have average := norm_expect_le_of_eq_sum (F := fun x => c * (g x * e (L x / (2 * E)))) _
    (fun s : ℕ => e (-s / (2 * E))) _
    (fun x => by simp only [mul_left_comm _ (g x), fundamental, mul_sum]) best
  simp only [← mul_expect, norm_mul, norm_e, sum_const, card_range, nsmul_eq_mul, mul_one]
    at average
  refine ⟨s, le_of_mul_le_mul_left (le_trans ?_ average) (by exact_mod_cast pos)⟩
  rw [← mul_assoc, mul_comm (E : ℝ)]
  exact mul_le_mul_of_nonneg_right large (norm_nonneg _)

/-- **Step 1: the hardest frequencies**. Each bit may have its own odd multiple of `1 / 2D`. -/
private theorem hardest_frequencies [Fintype ι] [DecidableEq ι] (a : ℕ) {P : (ι → Bool) → ZMod 2}
    (hP : P ∈ lowDegree (ZMod 2) ι (2 ^ a - 1)) {c : ι → ℤ} (odd : ∀ i, Odd (c i)) :
    ‖𝔼 x, (sgn (P x) : ℂ) * e ((∑ i, c i * bitVal ℤ (x i) : ℤ) / (2 * (2 ^ a : ℕ)))‖ ≤
      π / 2 * (2 ^ a * cos (π / (2 * 2 ^ a)) ^ Fintype.card ι) := by
  obtain ⟨s, rounded⟩ := rounding (Nat.two_pow_pos a) (fun x => (sgn (P x) : ℂ))
    fun x => ∑ i, c i * bitVal ℤ (x i)
  have lower := digit_sub_choose_weight_mem_lowDegree a s odd
  have hard := abs_expect_neg_one_pow_choose_add_le a (add_mem hP lower)
  change |𝔼 x, sgn (_ + (P x + (_ - _)))| ≤ _ at hard
  simp only [add_left_comm (((weight _).choose (2 ^ a) : ℕ) : ZMod 2), add_sub_cancel,
    sgn_add (P _)] at hard
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_expect, Complex.norm_real,
    Real.norm_eq_abs] at rounded
  rw [← inv_div, le_inv_mul_iff₀ (div_pos two_pos pi_pos)]
  exact rounded.trans (by exact_mod_cast hard)

/-- On one bit, the frequency `φ + δ` is a blend of the frequencies `φ ± h`, with coefficients whose
absolute values add up to `cos π δ / cos π h`. -/
private theorem exists_blend (φ : ℝ) {δ h : ℝ} (pos : 0 < h) (lt : h < 1 / 2) (between : |δ| ≤ h) :
    ∃ a : Bool → ℂ, ∑ s, ‖a s‖ = cos (π * δ) / cos (π * h) ∧
      ∀ b, e ((φ + δ) * bitVal ℝ b) = ∑ s, a s * e ((φ + signVal s * h) * bitVal ℝ b) := by
  obtain ⟨low, high⟩ := abs_le.1 between
  have cos_pos : 0 < cos (π * h) :=
    cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have sin_pos : 0 < sin (π * h) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos pos)
    (by nlinarith [pi_pos])
  obtain ⟨a, nonneg, sum, difference⟩ : ∃ a : Bool → ℝ, (∀ s, 0 ≤ a s) ∧
      (a false + a true) * cos (π * h) = cos (π * δ) ∧
        (a false - a true) * sin (π * h) = sin (π * δ) := by
    refine ⟨fun s => sin (π * (h + signVal s * δ)) / (2 * sin (π * h) * cos (π * h)),
      fun s => ?_, ?_, ?_⟩
    · exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg pi_pos.le (by cases s <;> simp <;> linarith))
        (mul_le_of_le_one_right pi_pos.le (by cases s <;> simp <;> linarith))) (by positivity)
    all_goals
      simp only [signVal_false, signVal_true, one_mul, neg_one_mul, mul_add, mul_neg, sin_add,
        sin_neg, cos_neg]
      field_simp
      ring
  have centred (b : Bool) :
      e (signVal b * δ / 2) = ∑ s, a s * e (signVal b * (signVal s * h) / 2) := by
    cases b <;>
    · simp only [Fintype.sum_bool, e_div_two, signVal_false, signVal_true, one_mul, neg_one_mul,
        mul_neg, sin_neg, cos_neg, ← sum, ← difference, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_neg]
      ring
  refine ⟨fun s => a s * e ((δ - signVal s * h) / 2), ?_, fun b => ?_⟩
  · simp [abs_of_nonneg (nonneg _), ← sum, cos_pos.ne', add_comm]
  · rw [show (φ + δ) * bitVal ℝ b = signVal (!b) * δ / 2 + (φ * bitVal ℝ b + δ / 2) by
        cases b <;> simp [bitVal] <;> ring, e_add, centred, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    simp only [mul_assoc, ← e_add]
    congr 2
    cases b <;> simp [bitVal] <;> ring

/-- **Blending**. Suppose that `g` has correlation at most `M` with every wave in the bits `f i`
that has one of the frequencies `φ ± h` on each bit. Then at the frequency `φ + δ` in between, each
bit costs a factor `cos π δ / cos π h`. -/
private theorem blending [Fintype ι] [Fintype Ω] (g : Ω → ℂ) (f : ι → Ω → Bool) {φ δ h M : ℝ}
    (pos : 0 < h) (lt : h < 1 / 2) (between : |δ| ≤ h)
    (ends : ∀ s : ι → Bool,
      ‖𝔼 x, g x * e (∑ i, (φ + signVal (s i) * h) * bitVal ℝ (f i x))‖ ≤ M) :
    ‖𝔼 x, g x * e (∑ i, (φ + δ) * bitVal ℝ (f i x))‖ ≤
      (cos (π * δ) / cos (π * h)) ^ Fintype.card ι * M := by
  classical
  obtain ⟨a, total, blend⟩ := exists_blend φ pos lt between
  refine (norm_expect_le_of_eq_sum univ (fun s : ι → Bool => ∏ i, a (s i)) _ (fun x => ?_)
    fun s _ => ends s).trans_eq ?_
  · simp only [e_sum, blend, Fintype.prod_sum, mul_sum, prod_mul_distrib, mul_left_comm (g x)]
  · rw [← total, ← card_univ, ← prod_const, Fintype.prod_sum]
    simp only [norm_prod]

/-- The correlation of `P` with the wave of frequency `θ`. -/
private noncomputable def corr [Fintype ι] [DecidableEq ι] (P : (ι → Bool) → ZMod 2) (θ : ℝ) : ℝ :=
  ‖𝔼 x, (sgn (P x) : ℂ) * e (θ * weight x)‖

/-- **Step 2: blending** the two hardest frequencies next to `j / D + δ`. -/
private theorem corr_le_const_mul [Fintype ι] [DecidableEq ι] (a : ℕ) (ha : 1 ≤ a)
    {P : (ι → Bool) → ZMod 2} (hP : P ∈ lowDegree (ZMod 2) ι (2 ^ a - 1)) (j : ℤ) {δ : ℝ}
    (near : |δ| ≤ 1 / (2 * 2 ^ a)) :
    corr P (j / 2 ^ a + δ) ≤ π / 2 * 2 ^ a * cos (π * δ) ^ Fintype.card ι := by
  have two_le : (2 : ℝ) ≤ 2 ^ a := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha
  have pos : (0 : ℝ) < 1 / (2 * 2 ^ a) := by positivity
  have lt : (1 / (2 * 2 ^ a) : ℝ) < 1 / 2 := one_div_lt_one_div_of_lt two_pos (by linarith)
  have cos_pos : 0 < cos (π * (1 / (2 * 2 ^ a))) :=
    cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  simp only [corr, cast_weight, mul_sum]
  refine (blending _ _ (M := π / 2 * (2 ^ a * cos (π / (2 * 2 ^ a)) ^ Fintype.card ι)) pos lt near
    fun s => ?_).trans_eq ?_
  · have neighbours (x : ι → Bool) :
        ∑ i, ((j : ℝ) / 2 ^ a + signVal (s i) * (1 / (2 * 2 ^ a))) * bitVal ℝ (x i) =
          ((∑ i, (2 * (j - bitVal ℤ (s i)) + 1) * bitVal ℤ (x i) : ℤ) : ℝ) /
            (2 * ((2 ^ a : ℕ) : ℝ)) := by
      push_cast [sum_div, signVal_eq_one_sub_two_mul_bitVal]
      refine sum_congr rfl fun i _ => ?_
      cases s i <;> cases x i <;> simp [bitVal] <;> field_simp
      ring
    simp only [neighbours]
    exact hardest_frequencies a hP fun i => ⟨_, rfl⟩
  · rw [mul_one_div] at cos_pos ⊢
    rw [div_pow]
    field_simp

/-- The sum of `k` copies of `P`, on disjoint sets of bits, has the `k`-th power of its
correlation. -/
private theorem corr_copies [Fintype ι] [DecidableEq ι] (P : (ι → Bool) → ZMod 2) (θ : ℝ)
    (k : ℕ) :
    corr (fun x : Fin k × ι → Bool => ∑ b, P fun i => x (b, i)) θ = corr P θ ^ k := by
  unfold corr
  rw [← norm_pow, expect_pow, Fintype.piFinset_univ]
  refine congrArg _ (Fintype.expect_equiv (Equiv.curry (Fin k) ι Bool).symm _ _ fun x => ?_).symm
  simp [sgn_sum, prod_mul_distrib, ← e_sum, cast_weight, Fintype.sum_prod_type, mul_sum]

/-- **Step 3: removing the constant**, by taking many copies. -/
private theorem corr_le [Fintype ι] [DecidableEq ι] (a : ℕ) {P : (ι → Bool) → ZMod 2}
    (hP : P ∈ lowDegree (ZMod 2) ι (2 ^ a - 1)) (j : ℤ) {δ : ℝ}
    (near : |δ| ≤ 1 / (2 * 2 ^ a)) :
    corr P (j / 2 ^ a + δ) ≤ cos (π * δ) ^ Fintype.card ι := by
  classical
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · -- A polynomial of degree `0` is constant, and the bound holds with equality.
    obtain ⟨b, hb⟩ : ∃ b : ZMod 2, ∀ x, P x = b := by
      refine ⟨(monomialBasis (ZMod 2) ι).repr P ∅, fun x => ?_⟩
      rw [congrFun (eq_sum_repr_smul_monomial P) x, Finset.sum_apply, sum_eq_single ∅]
      · simp
      · intro T _ hT
        have : (monomialBasis (ZMod 2) ι).repr P T = 0 := by
          by_contra ne
          exact hT (card_eq_zero.1 (Nat.le_zero.1 (mem_lowDegree_iff_repr.1 hP T ne)))
        simp [this]
      · simp
    have cos_nonneg : 0 ≤ cos (π * δ) := by
      obtain ⟨low, high⟩ := abs_le.1 (near.trans_eq (by norm_num : (1 : ℝ) / (2 * 2 ^ 0) = 1 / 2))
      exact cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    simp only [corr, hb, ← mul_expect, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sgn,
      one_mul, norm_mean_wave, pow_zero, div_one, mul_add, mul_comm π (j : ℝ),
      add_comm ((j : ℝ) * π), cos_add_int_mul_pi, abs_mul, abs_neg_one_zpow,
      abs_of_nonneg cos_nonneg]
    rfl
  have two_le : (2 : ℝ) ≤ 2 ^ a := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha
  have lt : (1 / (2 * 2 ^ a) : ℝ) < 1 / 2 := one_div_lt_one_div_of_lt two_pos (by linarith)
  obtain ⟨low, high⟩ := abs_lt.1 (near.trans_lt lt)
  have pos := pow_pos (cos_pos_of_mem_Ioo (x := π * δ) ⟨by nlinarith [pi_pos], by
    nlinarith [pi_pos]⟩) (Fintype.card ι)
  by_contra! larger
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (π / 2 * 2 ^ a) ((one_lt_div pos).2 larger)
  have degree : (fun x : Fin k × ι → Bool => ∑ b, P fun i => x (b, i)) ∈
      lowDegree (ZMod 2) (Fin k × ι) (2 ^ a - 1) := by
    convert sum_mem_lowDegree (univ : Finset (Fin k)) fun b _ =>
      comp_mem_lowDegree (φ := fun (x : Fin k × ι → Bool) i => x (b, i))
        (fun i => bitVal_mem_lowDegree (b, i)) hP using 1
    funext x
    simp [Finset.sum_apply]
  have copies := corr_le_const_mul a ha degree j near
  rw [corr_copies, Fintype.card_prod, Fintype.card_fin, pow_mul'] at copies
  rw [div_pow, lt_div_iff₀ (pow_pos pos k)] at hk
  exact hk.not_ge copies

/-- **Every frequency** [Theorem 3.1][AnthropicCryptoNotes2026ModThreeCorrelation]: let
`D = 2 ^ a`, and let `θ = j / D + δ` with `|δ| ≤ 1 / 2D`, so that `|δ|` is the distance from `θ`
to the nearest multiple of `1 / D`. Every polynomial `P` over `ZMod 2` of degree less than `D`
on `n` bits has correlation `|𝔼ₓ (-1)^P(x) e(θ |x|)|` at most `cosⁿ (π δ)` with the wave of
frequency `θ`, where `e(t) = exp (2 π i t)` and the mean is over the uniform cube. -/
theorem norm_expect_neg_one_pow_mul_exp_weight_le [Fintype ι] [DecidableEq ι] (a : ℕ)
    {P : (ι → Bool) → ZMod 2} (hP : P ∈ lowDegree (ZMod 2) ι (2 ^ a - 1)) (j : ℤ) {δ : ℝ}
    (hδ : |δ| ≤ 1 / (2 * 2 ^ a)) :
    ‖𝔼 x, (-1 : ℂ) ^ (P x).val *
        Complex.exp (2 * π * Complex.I * (((j / 2 ^ a + δ) * weight x : ℝ) : ℂ))‖ ≤
      cos (π * δ) ^ Fintype.card ι := by
  simpa only [corr, neg_one_pow_val, e_eq_exp] using corr_le a hP j hδ

/-- **Counting modulo 3** [Theorem 1.1][AnthropicCryptoNotes2026ModThreeCorrelation]: for
`D = 2 ^ a`, every polynomial `P` over `ZMod 2` of degree less than `D` on `n` bits has
correlation at most `cosⁿ (π / 3D)` with counting modulo `3`:
`|𝔼ₓ (-1)^P(x) ω^|x|| ≤ cosⁿ (π / 3D)`, where `ω = exp (2 π i / 3)`, `|x|` is the weight of `x` and
the mean is over the uniform cube. -/
theorem norm_expect_neg_one_pow_mul_exp_weight_div_three_le [Fintype ι] [DecidableEq ι] (a : ℕ)
    {P : (ι → Bool) → ZMod 2} (hP : P ∈ lowDegree (ZMod 2) ι (2 ^ a - 1)) :
    ‖𝔼 x, (-1 : ℂ) ^ (P x).val * Complex.exp (2 * π * Complex.I * (weight x / 3))‖ ≤
      cos (π / (3 * 2 ^ a)) ^ Fintype.card ι := by
  have h3 : ¬3 ∣ 2 ^ a := fun h => by
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
    omega
  obtain ⟨j, s, hs, eq⟩ : ∃ j s : ℤ, (s = 1 ∨ s = -1) ∧ ((2 ^ a : ℕ) : ℤ) = 3 * j + s :=
    ⟨((2 ^ a : ℕ) + 1) / 3, ((2 ^ a : ℕ) + 1) % 3 - 1, by omega, by omega⟩
  have eq : (2 : ℝ) ^ a = 3 * j + s := by exact_mod_cast eq
  have pos : (0 : ℝ) < 2 ^ a := by positivity
  have unit : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> simp
  have hθ : (j : ℝ) / 2 ^ a + s / (3 * 2 ^ a) = 1 / 3 := by
    field_simp
    linarith
  have hδ : |(s : ℝ) / (3 * 2 ^ a)| ≤ 1 / (2 * 2 ^ a) := by
    rw [abs_div, unit, abs_of_pos (by positivity)]
    gcongr
    norm_num
  have key := norm_expect_neg_one_pow_mul_exp_weight_le a hP j hδ
  rw [hθ] at key
  have cos_eq : cos (π * (s / (3 * 2 ^ a))) = cos (π / (3 * 2 ^ a)) := by
    rcases hs with rfl | rfl
    · rw [Int.cast_one, mul_one_div]
    · rw [Int.cast_neg, Int.cast_one, neg_div, mul_neg, cos_neg, mul_one_div]
  rw [cos_eq] at key
  convert key using 5 with x
  push_cast
  ring

end EveryFrequency

/-! ### Boundary witnesses -/

/-- The parity of the bits has degree `1`, less than `D = 2`, so the bound applies to it, and the
bound `cosⁿ (π / 6)` is exponentially small. -/
private example (n : ℕ) :
    ‖𝔼 x : Fin n → Bool, (-1 : ℂ) ^ (∑ i, bitVal (ZMod 2) (x i)).val *
        Complex.exp (2 * π * Complex.I * (weight x / 3))‖ ≤ cos (π / 6) ^ n ∧
      cos (π / 6) < 1 := by
  refine ⟨?_, ?_⟩
  · have degree : (fun x : Fin n → Bool => ∑ i, bitVal (ZMod 2) (x i)) ∈
        lowDegree (ZMod 2) (Fin n) (2 ^ 1 - 1) := by
      convert sum_mem_lowDegree (univ : Finset (Fin n)) fun i _ =>
        bitVal_mem_lowDegree (R := ZMod 2) i using 1
      funext x
      simp [Finset.sum_apply]
    simpa only [Fintype.card_fin, show (3 : ℝ) * 2 ^ 1 = 6 by norm_num] using
      norm_expect_neg_one_pow_mul_exp_weight_div_three_le 1 degree
  · rw [cos_pi_div_six]
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- At `D = 1` the constant polynomial `0` attains the bound `cosⁿ (π / 3) = 2⁻ⁿ`. -/
private example (n : ℕ) :
    ‖𝔼 x : Fin n → Bool, (-1 : ℂ) ^ (0 : ZMod 2).val *
        Complex.exp (2 * π * Complex.I * (weight x / 3))‖ = cos (π / (3 * 2 ^ 0)) ^ n := by
  have h := norm_mean_wave (ι := Fin n) (1 / 3)
  simp only [e_eq_exp, Fintype.card_fin, mul_one_div] at h
  rw [abs_of_pos (by rw [cos_pi_div_three]; norm_num)] at h
  convert h using 4 with x
  · simp only [ZMod.val_zero, pow_zero, one_mul]
    push_cast
    ring_nf
  · simp

end Cslib.BitString
