/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.BooleanAnalysis.BernsteinMajority
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Polynomial.Chebyshev
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sherstov's Noise-Robust Polynomials and Log-Free Approximate-Degree Composition

Formalizes Sherstov's noise-robustification theorem ([Sherstov][Sherstov2013]): every bounded
degree-`d` polynomial on the Boolean cube can be made robust to constant-magnitude coordinatewise
noise `e ∈ [-1/3, 1/3]^n` to arbitrary error `ε > 0` with total degree `O(d + log(1/ε))`,
eliminating the logarithmic overhead of naive bit-by-bit error reduction.

1. **Chebyshev extremal growth and multivariate coefficient bounds:**
   - `abs_eval_le_eval_T_of_abs_eval_le_one`: any univariate real polynomial `h` of degree at most
     `d` bounded by `1` on `[-1, 1]` satisfies `|h(x)| ≤ T_d(x)` for all `x ≥ 1` (by sign
     alternations at Chebyshev extrema and the Intermediate Value Theorem).
   - `eval_T_five_fourths_le`: `T_d(5 / 4) ≤ 2 ^ d` (via `T_d((c + c⁻¹)/2) = (c^d + c⁻ᵈ)/2`).
   - `abs_coeff_le_of_abs_eval_le_on_box`: by expanding in the tensor Chebyshev basis and applying
     discrete cosine orthogonality on `2 d + 2` angles, any `L`-variate polynomial `F` of total
     degree at most `d` bounded by `M` on the box `∏ [-R_j, R_j]` satisfies
     `|coeff a F| · ∏ R_j ^ (a j) ≤ M · 2 ^ (L + d) · 6 ^ d`.
2. **Multilinear extension and expanded-box bounds (`multilinearSignPoly`):**
   - For any `p ∈ lowDegree ℝ (Fin n) d` with `|p x| ≤ 1` on `{0, 1}^n`, its multilinear sign
     extension satisfies `|q(y)| ≤ 1` on `[-1, 1]^n`, `|q(y)| ≤ 2 ^ d` on `[-5/4, 5/4]^n`, and
     `|q(y) - p(x)| ≤ 16 · 24 ^ d · α` whenever `|y_i - signVal (x i)| ≤ α ≤ 1 / 8`.
3. **Univariate majority/sign-approximating polynomials (`majPoly`, `majSignPoly`):**
   - Degree `≤ 2 m + 1`, bounded in `[-1, 1]` on `[-1, 1]`, and within `(1 - c ^ 2) ^ m` of `±1` on
     `[-1, -c] ∪ [c, 1]`.
4. **Sherstov's Robust Polynomial Theorem (`exists_robust_mvPolynomial_sign`,
   `exists_robust_mvPolynomial`, `exists_robust_mvPolynomial_eps`, [Sherstov][Sherstov2013]):**
   - Expanding `q(Δ_0(z) + ∑_j t_j Δ_j(z))` in scale variables `t_1, …, t_L` with dyadic degrees
     `m_j = 144 · 2^j`, bounding each `t^a`-coefficient via `abs_coeff_le_of_abs_eval_le_on_box`,
     and truncating to weighted scale degree `∑ a_j · 2^j ≤ 8 d + 2 k + 24` constructs
     `P : MvPolynomial (Fin n) ℝ` of degree `≤ 289 * (9 * d + 2 * k + 24)` with
     `|MvPolynomial.eval (fun i => bitVal ℝ (x i) + e i) P - p x| ≤ (1 / 2) ^ k` for all
     `x : BitString n` and `|e i| ≤ 1 / 3`.
5. **Applications to canonical `Cslib.QueryComplexity.approxDegree`:**
   - Error reduction (`QueryComplexity.approxDegree_pow_half_le`):
     `approxDegree (2 ^ (-k)) f ≤ (36 * k + 1) * approxDegree (1 / 3) f`.
   - **Log-free composition (`QueryComplexity.approxDegree_comp_le`,
     `QueryComplexity.approxDegree_comp_pow_half_le`,
     `QueryComplexity.approxDegree_comp_pow_half_le_degree`):**
     `approxDegree (1 / 3) (f ∘ g) ≤ O(approxDegree (1 / 3) f · approxDegree (1 / 3) g)`.
   - **Optimal `O(√(m · n))` approximate degree for `AND_m ∘ OR_n` and canonical
     `Cslib.BitString.tribes w s`** (`QueryComplexity.approxDegree_andOfOr_le_sqrt`,
     `QueryComplexity.approxDegree_tribes_le_sqrt`), composing with
     `QueryComplexity.approxDegree_threshold_one_right_le_sqrt`.

The full journal text of [Sherstov2013] was not directly consulted for theorem-level locators;
the statements below are presented as self-contained formalizations in this library's exact models.

## Main definitions

* `Cslib.BitString.multilinearSignPoly`: multilinear `±1`-coordinate extension of a low-degree
  function on the Boolean cube.
* `Cslib.BitString.majPoly`, `Cslib.BitString.majSignPoly`: degree-`2 m + 1` univariate majority
  and sign-approximating polynomials.

## Main results

* `Cslib.BitString.abs_eval_le_eval_T_of_abs_eval_le_one`,
  `Cslib.BitString.abs_coeff_le_of_abs_eval_le_on_box`: Chebyshev extremal growth and multivariate
  box-to-coefficient bound.
* `Cslib.BitString.exists_robust_mvPolynomial_sign`,
  `Cslib.BitString.exists_robust_mvPolynomial`,
  `Cslib.BitString.exists_robust_mvPolynomial_eps`: Sherstov's `O(d + log(1/ε))` noise-robust
  polynomial theorem [Sherstov2013].
* `Cslib.QueryComplexity.approxDegree_pow_half_le`: error reduction for `approxDegree`.
* `Cslib.QueryComplexity.approxDegree_comp_le`,
  `Cslib.QueryComplexity.approxDegree_comp_pow_half_le`,
  `Cslib.QueryComplexity.approxDegree_comp_pow_half_le_degree`: log-free approximate-degree
  composition [Sherstov2013].
* `Cslib.QueryComplexity.approxDegree_andOfOr_le_sqrt`,
  `Cslib.QueryComplexity.approxDegree_tribes_le_sqrt`: optimal `O(√(m · n))` approximate degree
  for `AND_m ∘ OR_n` and `BitString.tribes`.

## References

* [A. A. Sherstov, *Making Polynomials Robust to Noise*][Sherstov2013]
* [N. Nisan and M. Szegedy, *On the degree of Boolean functions as real
  polynomials*][NisanSzegedy1994]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BitString

open Finset Polynomial
open scoped BigOperators NNReal

/-! ### Section 1: Chebyshev Extremal Growth and Multivariate Box-to-Coefficient Bound -/

private theorem eval_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom x) f s

/-- Exact evaluation of Chebyshev polynomials at `(c + c⁻¹) / 2`:
`T_d((c + c⁻¹) / 2) = (c^d + c⁻ᵈ) / 2` for every `c ≠ 0`. -/
private theorem eval_T_half_add_inv (d : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (Polynomial.Chebyshev.T ℝ d).eval ((c + c⁻¹) / 2) = (c ^ d + c⁻¹ ^ d) / 2 := by
  suffices h : ∀ k : ℕ,
      (Polynomial.Chebyshev.T ℝ k).eval ((c + c⁻¹) / 2) = (c ^ k + c⁻¹ ^ k) / 2 ∧
      (Polynomial.Chebyshev.T ℝ (k + 1)).eval ((c + c⁻¹) / 2) =
        (c ^ (k + 1) + c⁻¹ ^ (k + 1)) / 2 from (h d).1
  intro k
  induction k with
  | zero =>
    constructor
    · simp
    · simp [Polynomial.Chebyshev.T_one]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hrec : Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2) =
        2 * X * Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1) - Polynomial.Chebyshev.T ℝ (k : ℤ) :=
      Polynomial.Chebyshev.T_add_two (R := ℝ) (k : ℤ)
    have hcast2 : (((k + 1 : ℕ) : ℤ) + 1) = (k : ℤ) + 2 := by push_cast; ring
    rw [hcast2, hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X, ih.1, ih.2]
    simp only [inv_pow]
    field_simp [hc]
    ring

/-- Explicit bound `T_d(5 / 4) ≤ 2 ^ d` for every `d : ℕ`. -/
theorem eval_T_five_fourths_le (d : ℕ) :
    (Polynomial.Chebyshev.T ℝ d).eval (5 / 4 : ℝ) ≤ (2 : ℝ) ^ d := by
  have h54 : (5 / 4 : ℝ) = ((2 : ℝ) + (2 : ℝ)⁻¹) / 2 := by norm_num
  rw [h54, eval_T_half_add_inv d (by norm_num)]
  have hinv : ((2 : ℝ)⁻¹) ^ d ≤ (2 : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) (by norm_num) d
  linarith

/-- If a real polynomial `r` strictly alternates sign on `d + 1` strictly increasing points `pts`,
then `r` has `d` strictly increasing roots `z i ∈ (pts i.castSucc, pts i.succ)`. -/
private theorem exists_strictMono_roots_of_sign_alternation {d : ℕ} {r : ℝ[X]}
    {pts : Fin (d + 1) → ℝ} (hpts : StrictMono pts)
    (hsign : ∀ k : Fin (d + 1), 0 < (-1 : ℝ) ^ (d - k.val) * r.eval (pts k)) :
    ∃ z : Fin d → ℝ, StrictMono z ∧
      (∀ i : Fin d, z i ∈ Set.Ioo (pts i.castSucc) (pts i.succ)) ∧
      (∀ i : Fin d, r.eval (z i) = 0) := by
  have hex : ∀ i : Fin d, ∃ z ∈ Set.Ioo (pts i.castSucc) (pts i.succ), r.eval z = 0 := by
    intro i
    have hlt : pts i.castSucc < pts i.succ := hpts Fin.castSucc_lt_succ
    have hprod : r.eval (pts i.castSucc) * r.eval (pts i.succ) < 0 := by
      have hsub : d - i.castSucc.val = (d - i.succ.val) + 1 := by
        have hi := i.isLt
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      have hsq2 : ((-1 : ℝ) ^ (d - i.succ.val)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hpow : (-1 : ℝ) ^ (d - i.castSucc.val) * (-1 : ℝ) ^ (d - i.succ.val) = -1 := by
        rw [hsub, pow_succ, mul_assoc, mul_comm (-1 : ℝ), ← mul_assoc, ← sq, hsq2, one_mul]
      have hmul := mul_pos (hsign i.castSucc) (hsign i.succ)
      have hrew : ((-1 : ℝ) ^ (d - i.castSucc.val) * r.eval (pts i.castSucc)) *
          ((-1 : ℝ) ^ (d - i.succ.val) * r.eval (pts i.succ)) =
          -(r.eval (pts i.castSucc) * r.eval (pts i.succ)) := by
        calc _ = ((-1 : ℝ) ^ (d - i.castSucc.val) * (-1 : ℝ) ^ (d - i.succ.val)) *
              (r.eval (pts i.castSucc) * r.eval (pts i.succ)) := by ring
          _ = -(r.eval (pts i.castSucc) * r.eval (pts i.succ)) := by rw [hpow]; ring
      linarith
    have hcont : ContinuousOn (fun t => r.eval t) (Set.Icc (pts i.castSucc) (pts i.succ)) :=
      r.continuous.continuousOn
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod.ne) with hneg | hpos
    · have hpos' : 0 < r.eval (pts i.succ) := by nlinarith
      obtain ⟨z, hz, hzeq⟩ := intermediate_value_Icc hlt.le hcont ⟨hneg.le, hpos'.le⟩
      exact ⟨z, ⟨lt_of_le_of_ne hz.1 (fun h => by linarith [h ▸ hzeq]),
        lt_of_le_of_ne hz.2 (fun h => by linarith [h ▸ hzeq])⟩, hzeq⟩
    · have hneg' : r.eval (pts i.succ) < 0 := by nlinarith
      obtain ⟨z, hz, hzeq⟩ := intermediate_value_Icc' hlt.le hcont ⟨hneg'.le, hpos.le⟩
      exact ⟨z, ⟨lt_of_le_of_ne hz.1 (fun h => by linarith [h ▸ hzeq]),
        lt_of_le_of_ne hz.2 (fun h => by linarith [h ▸ hzeq])⟩, hzeq⟩
  choose z hzIoo hzroot using hex
  refine ⟨z, fun i j hij => ?_, hzIoo, hzroot⟩
  have hle : i.succ ≤ j.castSucc := by
    simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
    omega
  linarith [(hzIoo i).2, hpts.monotone hle, (hzIoo j).1]

/-- **Chebyshev extremal growth inequality**: if `h : ℝ[X]` has degree at most `d` and satisfies
`|h(t)| ≤ 1` on `[-1, 1]`, then `|h(x)| ≤ T_d(x)` for every `x ≥ 1`. -/
theorem abs_eval_le_eval_T_of_abs_eval_le_one {d : ℕ} {h : ℝ[X]} (hdeg : h.natDegree ≤ d)
    (hbd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |h.eval t| ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    |h.eval x| ≤ (Polynomial.Chebyshev.T ℝ d).eval x := by
  have hT_ge : 1 ≤ (Polynomial.Chebyshev.T ℝ d).eval x :=
    Polynomial.Chebyshev.one_le_eval_T_real d hx
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hconst : h = C (h.eval 0) := by
      rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)]
      simp
    rw [hconst, eval_C]
    exact (hbd 0 ⟨by norm_num, by norm_num⟩).trans hT_ge
  rcases hx.eq_or_lt with rfl | hx_gt
  · exact (hbd 1 ⟨by norm_num, le_rfl⟩).trans hT_ge
  suffices hpos : ∀ g : ℝ[X], g.natDegree ≤ d → (∀ t ∈ Set.Icc (-1 : ℝ) 1, |g.eval t| ≤ 1) →
      g.eval x ≤ (Polynomial.Chebyshev.T ℝ d).eval x by
    rw [abs_le]
    have hneg := hpos (-h) (by simpa using hdeg) (fun t ht => by simpa using hbd t ht)
    simp only [eval_neg] at hneg
    exact ⟨by linarith, hpos h hdeg hbd⟩
  intro g hg_deg hg_bd
  by_contra hgt
  push Not at hgt
  have hgx_pos : 0 < g.eval x := lt_trans (lt_of_lt_of_le zero_lt_one hT_ge) hgt
  let α : ℝ := (Polynomial.Chebyshev.T ℝ d).eval x / g.eval x
  have hα_pos : 0 < α := div_pos (lt_of_lt_of_le zero_lt_one hT_ge) hgx_pos
  have hα_lt : α < 1 := (div_lt_one hgx_pos).mpr hgt
  let r : ℝ[X] := Polynomial.Chebyshev.T ℝ d - C α * g
  have hr_deg : r.natDegree ≤ d := (natDegree_sub_le _ _).trans <| max_le
    (by rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast])
    ((natDegree_C_mul_le α g).trans hg_deg)
  let pts : Fin (d + 1) → ℝ := fun k => Real.cos (((d - k.val : ℕ) : ℝ) * Real.pi / d)
  have hpts_mono : StrictMono pts := fun i j hij => Real.strictAntiOn_cos
    ⟨by positivity, (div_le_iff₀ (Nat.cast_pos.mpr hd_pos)).mpr (by
      have hle : ((d - j.val : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d j.val
      nlinarith [Real.pi_pos])⟩
    ⟨by positivity, (div_le_iff₀ (Nat.cast_pos.mpr hd_pos)).mpr (by
      have hle : ((d - i.val : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d i.val
      nlinarith [Real.pi_pos])⟩
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by
      have hlt_nat : d - j.val < d - i.val := by
        have hi := i.isLt
        have hj := j.isLt
        have hval : i.val < j.val := hij
        omega
      exact_mod_cast hlt_nat) Real.pi_pos) (Nat.cast_pos.mpr hd_pos))
  have hr_sign (k : Fin (d + 1)) : 0 < (-1 : ℝ) ^ (d - k.val) * r.eval (pts k) := by
    have hTval : (Polynomial.Chebyshev.T ℝ d).eval (pts k) = (-1 : ℝ) ^ (d - k.val) := by
      simpa only [pts, Int.cast_negOnePow_natCast] using
        Polynomial.Chebyshev.eval_T_real_cos_int_mul_pi_div (k := d - k.val) (n := d) hd_pos.ne'
    have hαg_lt : |α * g.eval (pts k)| < 1 := by
      rw [abs_mul, abs_of_pos hα_pos]
      exact (mul_le_of_le_one_right hα_pos.le (hg_bd (pts k) (Real.cos_mem_Icc _))).trans_lt hα_lt
    have hsq1 : ((-1 : ℝ) ^ (d - k.val)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hreval : r.eval (pts k) = (-1 : ℝ) ^ (d - k.val) - α * g.eval (pts k) := by
      simp only [r, eval_sub, eval_mul, eval_C, hTval]
    rw [hreval, mul_sub, ← sq, hsq1]
    have hbd_prod : |(-1 : ℝ) ^ (d - k.val) * (α * g.eval (pts k))| < 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hαg_lt
    linarith [(abs_lt.mp hbd_prod).2]
  have hr_ne : r ≠ 0 := fun h0 => by
    have h := hr_sign ⟨0, Nat.succ_pos d⟩
    rw [h0, eval_zero, mul_zero] at h
    exact lt_irrefl 0 h
  obtain ⟨z, hz_mono, hzIoo, hzroot⟩ :=
    exists_strictMono_roots_of_sign_alternation hpts_mono hr_sign
  have hx_root : r.eval x = 0 := by
    simp only [r, α, eval_sub, eval_mul, eval_C]
    rw [div_mul_cancel₀ _ hgx_pos.ne', sub_self]
  have hx_not_mem : x ∉ Finset.univ.image z := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    intro i hzi
    linarith [(hzIoo i).2, (Real.cos_mem_Icc (((d - i.succ.val : ℕ) : ℝ) * Real.pi / d)).2]
  let R : Finset ℝ := insert x (Finset.univ.image z)
  have hR_card : #R = d + 1 := by
    rw [card_insert_of_notMem hx_not_mem, card_image_of_injective _ hz_mono.injective,
      card_univ, Fintype.card_fin]
  have hR_sub : R ⊆ r.roots.toFinset := fun t ht => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hr_ne, Polynomial.IsRoot]
    rcases mem_insert.mp ht with rfl | ht'
    · exact hx_root
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ht'
      exact hzroot i
  have hcard_le : d + 1 ≤ r.natDegree :=
    hR_card.symm.le.trans ((card_le_card hR_sub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' r)))
  omega

/-- `ℓ₁` sum of coefficients of the Chebyshev polynomial `T_r` is at most `3 ^ r`. -/
private theorem sum_abs_coeff_T_le (r : ℕ) :
    ∑ k ∈ range (r + 1), |(Polynomial.Chebyshev.T ℝ r).coeff k| ≤ (3 : ℝ) ^ r := by
  suffices h : ∀ m : ℕ,
      (∑ k ∈ range (m + 1), |(Polynomial.Chebyshev.T ℝ m).coeff k| ≤ (3 : ℝ) ^ m) ∧
      (∑ k ∈ range (m + 2), |(Polynomial.Chebyshev.T ℝ (m + 1)).coeff k| ≤ (3 : ℝ) ^ (m + 1)) from
    (h r).1
  intro m
  induction m with
  | zero =>
    constructor
    · simp
    · simp [Polynomial.Chebyshev.T_one, Finset.sum_range_succ]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hrec : Polynomial.Chebyshev.T ℝ ((m : ℤ) + 2) =
        2 * X * Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1) - Polynomial.Chebyshev.T ℝ (m : ℤ) :=
      Polynomial.Chebyshev.T_add_two (R := ℝ) (m : ℤ)
    have hpt (k : ℕ) :
        |(Polynomial.Chebyshev.T ℝ ((m : ℤ) + 2)).coeff k| ≤
          2 * (if k = 0 then 0 else |(Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).coeff (k - 1)|) +
            |(Polynomial.Chebyshev.T ℝ (m : ℤ)).coeff k| := by
      rw [hrec, coeff_sub]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [show (2 : ℝ[X]) * X * Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1) =
        C 2 * (X * Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)) by rw [map_ofNat, mul_assoc],
        coeff_C_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      cases k with
      | zero => simp
      | succ k => simp
    have hcast2 : (((m + 1 : ℕ) : ℤ) + 1) = (m : ℤ) + 2 := by
      push_cast
      ring
    rw [hcast2]
    calc ∑ k ∈ range (m + 3), |(Polynomial.Chebyshev.T ℝ ((m : ℤ) + 2)).coeff k|
        ≤ ∑ k ∈ range (m + 3),
            (2 * (if k = 0 then 0 else |(Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).coeff (k - 1)|) +
              |(Polynomial.Chebyshev.T ℝ (m : ℤ)).coeff k|) := sum_le_sum fun k _ => hpt k
      _ = 2 * (∑ k ∈ range (m + 3),
              if k = 0 then 0 else |(Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).coeff (k - 1)|) +
            ∑ k ∈ range (m + 3), |(Polynomial.Chebyshev.T ℝ (m : ℤ)).coeff k| := by
          rw [sum_add_distrib, ← mul_sum]
      _ ≤ 2 * (3 : ℝ) ^ (m + 1) + (3 : ℝ) ^ m := by
          have h1 : (∑ k ∈ range (m + 3),
              if k = 0 then 0 else |(Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).coeff (k - 1)|) =
              ∑ k ∈ range (m + 2), |(Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).coeff k| := by
            rw [Finset.sum_range_succ']
            simp
          have h2 : ∑ k ∈ range (m + 3), |(Polynomial.Chebyshev.T ℝ (m : ℤ)).coeff k| =
              ∑ k ∈ range (m + 1), |(Polynomial.Chebyshev.T ℝ (m : ℤ)).coeff k| := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            have hdeg : (Polynomial.Chebyshev.T ℝ (m : ℤ)).natDegree = m := by
              rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
            have hz1 : (Polynomial.Chebyshev.T ℝ (m : ℤ)).coeff (m + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have hz2 : (Polynomial.Chebyshev.T ℝ (m : ℤ)).coeff (m + 2) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [hz1, hz2]
          rw [h1, h2]
          linarith [ih.1, ih.2]
      _ ≤ (3 : ℝ) ^ (m + 2) := by
          have hpow : (3 : ℝ) ^ (m + 2) = 3 * (3 : ℝ) ^ (m + 1) := pow_succ' 3 (m + 1)
          have hpow1 : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (m + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
          linarith

private theorem abs_coeff_T_le (r k : ℕ) :
    |(Polynomial.Chebyshev.T ℝ r).coeff k| ≤ (3 : ℝ) ^ r := by
  by_cases hk : k < r + 1
  · exact (single_le_sum (fun j _ => abs_nonneg _) (mem_range.mpr hk)).trans
      (sum_abs_coeff_T_le r)
  · have hz : (Polynomial.Chebyshev.T ℝ r).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]; omega)
    rw [hz, abs_zero]
    positivity

/-- Every monomial `X ^ k` is a real linear combination of Chebyshev polynomials `T_0, …, T_k`. -/
private theorem exists_chebyshev_expansion_pow (k : ℕ) :
    ∃ w : ℕ → ℝ, (X : ℝ[X]) ^ k = ∑ r ∈ range (k + 1), C (w r) * Polynomial.Chebyshev.T ℝ r := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨fun _ => 1, by simp⟩
    have hTdeg : (Polynomial.Chebyshev.T ℝ k).natDegree = k := by
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    have hTne : (Polynomial.Chebyshev.T ℝ k).coeff k ≠ 0 := by
      have hne0 : (Polynomial.Chebyshev.T ℝ k : ℝ[X]) ≠ 0 := by
        intro h0
        have := hTdeg
        rw [h0, natDegree_zero] at this
        omega
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne0
      rwa [Polynomial.leadingCoeff, hTdeg] at hlc
    set c : ℝ := ((Polynomial.Chebyshev.T ℝ k).coeff k)⁻¹
    let rem : ℝ[X] := X ^ k - C c * Polynomial.Chebyshev.T ℝ k
    have hrem_deg : rem.natDegree < k := by
      refine lt_of_le_of_ne ?_ ?_
      · refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact (natDegree_C_mul_le _ _).trans hTdeg.le
      · intro heq
        have hlc : rem.coeff k = 0 := by
          simp only [rem, coeff_sub, coeff_X_pow, ↓reduceIte, coeff_C_mul, c,
            inv_mul_cancel₀ hTne, sub_self]
        have hne : rem ≠ 0 := by
          intro h0; rw [h0, natDegree_zero] at heq; omega
        exact Polynomial.leadingCoeff_ne_zero.mpr hne
          (by rw [Polynomial.leadingCoeff, heq]; exact hlc)
    have hrem_exp : rem = ∑ j ∈ range k, C (rem.coeff j) * X ^ j := by
      conv_lhs => rw [Polynomial.as_sum_range' rem k (by
        rcases eq_or_ne rem 0 with h0 | hne
        · rw [h0, natDegree_zero]; exact hk_pos
        · exact hrem_deg)]
      refine sum_congr rfl fun j _ => Polynomial.C_mul_X_pow_eq_monomial.symm
    have hsub : ∀ j ∈ range k, ∃ w : ℕ → ℝ,
        (X : ℝ[X]) ^ j = ∑ r ∈ range (j + 1), C (w r) * Polynomial.Chebyshev.T ℝ r :=
      fun j hj => ih j (mem_range.mp hj)
    choose wj hwj using hsub
    refine ⟨fun r => if r = k then c else
        ∑ j ∈ (range k).attach, if r ≤ j.val then rem.coeff j.val * wj j.val j.property r else 0,
            ?_⟩
    have hrem_cheb :
        rem = ∑ r ∈ range k, C (∑ j ∈ (range k).attach,
            if r ≤ j.val then rem.coeff j.val * wj j.val j.property r else 0) *
          Polynomial.Chebyshev.T ℝ r := by
      conv_lhs => rw [hrem_exp, ← Finset.sum_attach (range k)]
      have hterm (j : {x // x ∈ range k}) :
          C (rem.coeff j.val) * X ^ j.val =
            ∑ r ∈ range k, C (if r ≤ j.val then rem.coeff j.val * wj j.val j.property r else 0) *
              Polynomial.Chebyshev.T ℝ r := by
        rw [hwj j.val j.property, mul_sum]
        have hsub_r : range (j.val + 1) ⊆ range k := by
          intro r hr
          exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp hr) (mem_range.mp j.property))
        rw [← sum_subset hsub_r]
        · refine sum_congr rfl fun r hr => ?_
          have hle : r ≤ j.val := Nat.lt_succ_iff.mp (mem_range.mp hr)
          simp only [hle, ↓reduceIte, map_mul, mul_assoc]
        · intro r _ hr
          have hnot : ¬ r ≤ j.val := fun h => hr (mem_range.mpr (Nat.lt_succ_of_le h))
          simp [hnot]
      simp_rw [hterm]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [map_sum, sum_mul]
    rw [Finset.sum_range_succ]
    have hfirst :
        ∑ r ∈ range k, C (if r = k then c else
            ∑ j ∈ (range k).attach,
                if r ≤ j.val then rem.coeff j.val * wj j.val j.property r else 0) *
          Polynomial.Chebyshev.T ℝ r = rem := by
      conv_rhs => rw [hrem_cheb]
      refine sum_congr rfl fun r hr => ?_
      have hne : r ≠ k := (mem_range.mp hr).ne
      simp only [hne, ↓reduceIte]
    rw [hfirst]
    simp only [↓reduceIte, rem]
    ring

/-- Real telescoping discrete cosine sum: `∑ m ∈ range N, cos (q * 2 π m / N) = 0` for
`0 < |q| < N`. -/
private theorem sum_cos_int_mul_eq_zero {N : ℕ} (hN : 0 < N) {q : ℤ}
    (hq0 : q ≠ 0) (hqN : |q| < N) :
    ∑ m ∈ range N, Real.cos ((q : ℝ) * (2 * Real.pi * (m : ℝ) / N)) = 0 := by
  let α : ℝ := (q : ℝ) * (2 * Real.pi / N)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsin_ne : Real.sin (α / 2) ≠ 0 := by
    have hα2 : α / 2 = (q : ℝ) * Real.pi / N := by dsimp only [α]; ring
    rw [hα2]
    have hq_pos : (0 : ℝ) < |(q : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq0)
    have hq_lt : |(q : ℝ)| < N := by
      have : ((|q| : ℤ) : ℝ) < (N : ℝ) := by exact_mod_cast hqN
      simpa using this
    have habs_lt : |(q : ℝ) * Real.pi / N| < Real.pi := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
      nlinarith [Real.pi_pos]
    rcases lt_or_gt_of_ne (Int.cast_ne_zero.mpr hq0 : (q : ℝ) ≠ 0) with hneg | hpos
    · have h1 : 0 < -((q : ℝ) * Real.pi / N) := by
        have := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg Real.pi_pos) hN_pos
        linarith
      have h2 : -((q : ℝ) * Real.pi / N) < Real.pi := by
        rwa [abs_of_neg (by linarith)] at habs_lt
      have hs := Real.sin_pos_of_pos_of_lt_pi h1 h2
      rw [Real.sin_neg] at hs
      linarith
    · have h1 : 0 < (q : ℝ) * Real.pi / N := by positivity [Real.pi_pos]
      have h2 : (q : ℝ) * Real.pi / N < Real.pi := by rwa [abs_of_pos h1] at habs_lt
      exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
  have htele : 2 * Real.sin (α / 2) *
      ∑ m ∈ range N, Real.cos ((q : ℝ) * (2 * Real.pi * (m : ℝ) / N)) = 0 := by
    rw [mul_sum]
    have hpt (m : ℕ) :
        2 * Real.sin (α / 2) * Real.cos ((q : ℝ) * (2 * Real.pi * (m : ℝ) / N)) =
          Real.sin ((((m + 1 : ℕ) : ℝ) - 1 / 2) * α) - Real.sin (((m : ℝ) - 1 / 2) * α) := by
      have harg : (q : ℝ) * (2 * Real.pi * (m : ℝ) / N) = (m : ℝ) * α := by dsimp only [α]; ring
      rw [harg]
      have h1 : (((m + 1 : ℕ) : ℝ) - 1 / 2) * α = (m : ℝ) * α + α / 2 := by push_cast; ring
      have h2 : ((m : ℝ) - 1 / 2) * α = (m : ℝ) * α - α / 2 := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hpt]
    rw [Finset.sum_range_sub (fun m => Real.sin (((m : ℝ) - 1 / 2) * α)) N]
    have hNα : ((N : ℝ) - 1 / 2) * α = (-1 / 2) * α + (q : ℤ) * (2 * Real.pi) := by
      dsimp only [α]
      field_simp [hN_pos.ne']
      ring
    rw [hNα, Real.sin_add_int_mul_two_pi]
    have hneg : (((0 : ℕ) : ℝ) - 1 / 2) * α = (-1 / 2) * α := by push_cast; ring
    rw [hneg, sub_self]
  rcases mul_eq_zero.mp htele with h2 | hsum
  · exact absurd (mul_eq_zero.mp h2 |>.resolve_left (by norm_num)) hsin_ne
  · exact hsum

/-- Discrete Chebyshev orthogonality on `N = 2 d + 2` equally spaced angles. -/
private theorem sum_eval_T_cos_mul {d r s : ℕ} (hr : r ≤ d) (hs : s ≤ d) :
    ∑ m ∈ range (2 * d + 2),
        (Polynomial.Chebyshev.T ℝ r).eval (Real.cos (2 * Real.pi * (m : ℝ) / (2 * d + 2))) *
        (Polynomial.Chebyshev.T ℝ s).eval (Real.cos (2 * Real.pi * (m : ℝ) / (2 * d + 2))) =
      if r = s then (if r = 0 then (2 * d + 2 : ℝ) else (d + 1 : ℝ)) else 0 := by
  set N : ℕ := 2 * d + 2
  have hN : 0 < N := by omega
  have hpt (m : ℕ) :
      (Polynomial.Chebyshev.T ℝ r).eval (Real.cos (2 * Real.pi * (m : ℝ) / N)) *
      (Polynomial.Chebyshev.T ℝ s).eval (Real.cos (2 * Real.pi * (m : ℝ) / N)) =
        (1 / 2 : ℝ) * Real.cos (((r + s : ℤ) : ℝ) * (2 * Real.pi * (m : ℝ) / N)) +
        (1 / 2 : ℝ) * Real.cos ((((r : ℤ) - s : ℤ) : ℝ) * (2 * Real.pi * (m : ℝ) / N)) := by
    rw [Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos]
    push_cast
    have h1 : ((r : ℝ) + s) * (2 * Real.pi * (m : ℝ) / N) =
        (r : ℝ) * (2 * Real.pi * (m : ℝ) / N) + (s : ℝ) * (2 * Real.pi * (m : ℝ) / N) := by ring
    have h2 : ((r : ℝ) - s) * (2 * Real.pi * (m : ℝ) / N) =
        (r : ℝ) * (2 * Real.pi * (m : ℝ) / N) - (s : ℝ) * (2 * Real.pi * (m : ℝ) / N) := by ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  have hN_eq : (2 * (d : ℝ) + 2) = (N : ℝ) := by dsimp only [N]; push_cast; ring
  simp_rw [hN_eq, hpt]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hsum_plus :
      ∑ m ∈ range N, Real.cos (((r + s : ℤ) : ℝ) * (2 * Real.pi * (m : ℝ) / N)) =
        if r = 0 ∧ s = 0 then (N : ℝ) else 0 := by
    by_cases h0 : r = 0 ∧ s = 0
    · simp [h0.1, h0.2]
    · simp only [h0, ↓reduceIte]
      have hne : (r + s : ℤ) ≠ 0 := by omega
      have hlt : |(r + s : ℤ)| < N := by
        rw [abs_of_nonneg (by omega)]; omega
      exact sum_cos_int_mul_eq_zero hN hne hlt
  have hsum_minus :
      ∑ m ∈ range N, Real.cos ((((r : ℤ) - s : ℤ) : ℝ) * (2 * Real.pi * (m : ℝ) / N)) =
        if r = s then (N : ℝ) else 0 := by
    by_cases heq : r = s
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      have hne : (r : ℤ) - s ≠ 0 := by omega
      have hlt : |(r : ℤ) - s| < N := by
        rw [abs_lt]; constructor <;> omega
      exact sum_cos_int_mul_eq_zero hN hne hlt
  rw [hsum_plus, hsum_minus]
  by_cases hrs : r = s
  · subst hrs
    by_cases hr0 : r = 0
    · subst hr0; simp [N]; ring
    · simp [hr0, N]; ring
  · have hnot : ¬ (r = 0 ∧ s = 0) := fun ⟨h1, h2⟩ => hrs (h1.trans h2.symm)
    simp [hrs, hnot]

/-- Counting multi-indices `b : Fin L → ℕ` with `∑ j, b j ≤ d`: at most `2 ^ (L + d)`. -/
private theorem card_multiIndex_sum_le :
    ∀ L d : ℕ,
      #(Finset.univ.filter fun b : Fin L → Fin (d + 1) => ∑ j : Fin L, (b j).val ≤ d) ≤
        2 ^ (L + d)
  | 0, d => by
    have h1 : #(Finset.univ.filter fun b : Fin 0 → Fin (d + 1) =>
        ∑ j : Fin 0, (b j).val ≤ d) ≤ 1 := by
      calc _ ≤ Fintype.card (Fin 0 → Fin (d + 1)) := card_le_univ _
        _ = 1 := by simp
    exact h1.trans (Nat.one_le_pow _ _ (by omega))
  | L + 1, 0 => by
    have h1 : #(Finset.univ.filter fun b : Fin (L + 1) → Fin 1 =>
        ∑ j : Fin (L + 1), (b j).val ≤ 0) ≤ 1 := by
      calc _ ≤ Fintype.card (Fin (L + 1) → Fin 1) := card_le_univ _
        _ = 1 := by simp
    exact h1.trans (Nat.one_le_pow _ _ (by omega))
  | L + 1, d + 1 => by
    let S := Finset.univ.filter fun b : Fin (L + 1) → Fin (d + 2) =>
      ∑ j : Fin (L + 1), (b j).val ≤ d + 1
    let S0 := S.filter fun b => (b 0).val = 0
    let Spos := S.filter fun b => (b 0).val ≠ 0
    have hpart : #S = #S0 + #Spos := (Finset.card_filter_add_card_filter_not _).symm
    have hS0 : #S0 ≤ 2 ^ (L + (d + 1)) := by
      let f0 : (Fin (L + 1) → Fin (d + 2)) → (Fin L → Fin (d + 2)) := fun b i => b i.succ
      have hinj : Set.InjOn f0 S0 := by
        intro a ha b hb hab
        funext j
        refine Fin.cases ?_ (fun i => congrFun hab i) j
        have ha0 : (a 0).val = 0 := (mem_filter.mp ha).2
        have hb0 : (b 0).val = 0 := (mem_filter.mp hb).2
        exact Fin.ext (ha0.trans hb0.symm)
      have himg : S0.image f0 ⊆ Finset.univ.filter fun b : Fin L → Fin (d + 2) =>
          ∑ i : Fin L, (b i).val ≤ d + 1 := by
        intro c hc
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
        have hbS := (mem_filter.mp (mem_filter.mp hb).1).2
        have hb0 := (mem_filter.mp hb).2
        rw [Fin.sum_univ_succ, hb0, zero_add] at hbS
        exact mem_filter.mpr ⟨mem_univ _, hbS⟩
      calc #S0 = #(S0.image f0) := (card_image_of_injOn hinj).symm
        _ ≤ #(Finset.univ.filter fun b : Fin L → Fin (d + 2) =>
            ∑ i : Fin L, (b i).val ≤ d + 1) := card_le_card himg
        _ ≤ 2 ^ (L + (d + 1)) := card_multiIndex_sum_le L (d + 1)
    have hSpos : #Spos ≤ 2 ^ ((L + 1) + d) := by
      let f1 : (Fin (L + 1) → Fin (d + 2)) → (Fin (L + 1) → Fin (d + 1)) :=
        fun b j =>
          if h0 : j = 0 then ⟨(b 0).val - 1, by have := (b 0).isLt; omega⟩
          else ⟨min (b j).val d, by omega⟩
      have hinj : Set.InjOn f1 Spos := by
        have hle_d (c : Fin (L + 1) → Fin (d + 2)) (hcS : ∑ i, (c i).val ≤ d + 1)
            (hc0 : (c 0).val ≠ 0) {j : Fin (L + 1)} (hj : j ≠ 0) : (c j).val ≤ d := by
          obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
          have hsum : (c 0).val + (c k.succ).val ≤ ∑ i : Fin (L + 1), (c i).val := by
            rw [Fin.sum_univ_succ]
            exact Nat.add_le_add_left
              (single_le_sum (f := fun i : Fin L => (c i.succ).val) (fun _ _ => Nat.zero_le _)
                (mem_univ k)) _
          omega
        intro a ha b hb hab
        have haS := (mem_filter.mp (mem_filter.mp ha).1).2
        have hbS := (mem_filter.mp (mem_filter.mp hb).1).2
        have ha0 : (a 0).val ≠ 0 := (mem_filter.mp ha).2
        have hb0 : (b 0).val ≠ 0 := (mem_filter.mp hb).2
        funext j
        have hj := congrArg Fin.val (congrFun hab j)
        by_cases h0 : j = 0
        · subst h0
          simp only [f1, ↓reduceDIte] at hj
          exact Fin.ext (by omega)
        · simp only [f1, h0, ↓reduceDIte] at hj
          rw [Nat.min_eq_left (hle_d a haS ha0 h0), Nat.min_eq_left (hle_d b hbS hb0 h0)] at hj
          exact Fin.ext hj
      have himg : Spos.image f1 ⊆ Finset.univ.filter fun b : Fin (L + 1) → Fin (d + 1) =>
          ∑ j : Fin (L + 1), (b j).val ≤ d := by
        intro c hc
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
        have hbS := (mem_filter.mp (mem_filter.mp hb).1).2
        have hb0 : (b 0).val ≠ 0 := (mem_filter.mp hb).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [Fin.sum_univ_succ] at hbS ⊢
        have htail : ∑ i : Fin L, (f1 b i.succ).val ≤ ∑ i : Fin L, (b i.succ).val :=
          sum_le_sum fun i _ => by simp [f1]
        have hhead : (f1 b 0).val = (b 0).val - 1 := by simp [f1]
        omega
      calc #Spos = #(Spos.image f1) := (card_image_of_injOn hinj).symm
        _ ≤ #(Finset.univ.filter fun b : Fin (L + 1) → Fin (d + 1) =>
            ∑ j : Fin (L + 1), (b j).val ≤ d) := card_le_card himg
        _ ≤ 2 ^ ((L + 1) + d) := card_multiIndex_sum_le (L + 1) d
    have hexp : L + (d + 1) = (L + 1) + d := by omega
    rw [hexp] at hS0
    have hpow : 2 ^ ((L + 1) + (d + 1)) = 2 ^ ((L + 1) + d) + 2 ^ ((L + 1) + d) := by
      rw [show (L + 1) + (d + 1) = ((L + 1) + d) + 1 by omega, pow_succ, mul_two]
    change #S ≤ 2 ^ ((L + 1) + (d + 1))
    omega

/-- Evaluating a Finset sum of single-coordinate Finsupps at a coordinate `j₀`. -/
private theorem sum_single_apply {L : ℕ} (f : Fin L → ℕ) (j₀ : Fin L) :
    (∑ j : Fin L, Finsupp.single j (f j)) j₀ = f j₀ := by
  classical
  have hgen : ∀ s : Finset (Fin L),
      (∑ j ∈ s, Finsupp.single j (f j)) j₀ = if j₀ ∈ s then f j₀ else 0 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
      by_cases hja : j₀ = a
      · subst hja; simp [ha]
      · simp [hja, Ne.symm hja]
  simpa using hgen Finset.univ

/-- Product of `MvPolynomial.monomial` over a Finset. -/
private theorem prod_mvMonomial {σ ι R : Type*} [CommSemiring R] (s : Finset ι)
    (e : ι → σ →₀ ℕ) (c : ι → R) :
    ∏ i ∈ s, MvPolynomial.monomial (e i) (c i) =
      MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, MvPolynomial.monomial_mul_monomial]

/-- Total degree cannot increase under `MvPolynomial.map`. -/
private theorem totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs => ?_
  have hs' : s ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    rw [MvPolynomial.coeff_map] at hs
    intro h0; rw [h0, map_zero] at hs; exact hs rfl
  exact MvPolynomial.le_totalDegree hs'

/-- Evaluation of `MvPolynomial.aeval` composed with `MvPolynomial.eval`. -/
private theorem eval_mv_aeval {σ τ : Type*} (u : τ → ℝ) (f : σ → MvPolynomial τ ℝ)
    (F : MvPolynomial σ ℝ) :
    MvPolynomial.eval u (MvPolynomial.aeval f F) =
      MvPolynomial.eval (fun i => MvPolynomial.eval u (f i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ihp => simp [ihp]

/-- Tensor Chebyshev basis polynomial `∏ j, T_{b j}(X j)`. -/
private noncomputable def tensorChebyshev {L d : ℕ} (b : Fin L → Fin (d + 1)) :
    MvPolynomial (Fin L) ℝ :=
  ∏ j : Fin L, Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin L) ℝ)
    (Polynomial.Chebyshev.T ℝ (b j).val)

/-- Any `L`-variate polynomial `G` of total degree at most `d` expands in the tensor Chebyshev
basis over multi-indices `b` with `∑ j, b j ≤ d`. -/
private theorem exists_tensor_chebyshev_expansion {L d : ℕ} (G : MvPolynomial (Fin L) ℝ)
    (hG_deg : G.totalDegree ≤ d) :
    ∃ c : (Fin L → Fin (d + 1)) → ℝ,
      G = ∑ b ∈ Finset.univ.filter (fun b : Fin L → Fin (d + 1) => ∑ j : Fin L, (b j).val ≤ d),
        MvPolynomial.C (c b) * tensorChebyshev b := by
  classical
  let Idx := Finset.univ.filter fun b : Fin L → Fin (d + 1) => ∑ j : Fin L, (b j).val ≤ d
  have hmon_exp (s : Fin L →₀ ℕ) (hs : s.sum (fun _ k => k) ≤ d) :
      ∃ c : (Fin L → Fin (d + 1)) → ℝ,
        MvPolynomial.monomial s (1 : ℝ) = ∑ b ∈ Idx, MvPolynomial.C (c b) * tensorChebyshev b := by
    choose w hw using fun j : Fin L => exists_chebyshev_expansion_pow (s j)
    let cw (b : Fin L → Fin (d + 1)) : ℝ :=
      ∏ j : Fin L, if (b j).val ≤ s j then w j (b j).val else 0
    refine ⟨cw, ?_⟩
    have hmon_prod : MvPolynomial.monomial s (1 : ℝ) =
        ∏ j : Fin L, (MvPolynomial.X j : MvPolynomial (Fin L) ℝ) ^ s j := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      exact Finset.prod_subset (subset_univ s.support) fun j _ hj => by
        rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
    have hfac' (j : Fin L) :
        (MvPolynomial.X j : MvPolynomial (Fin L) ℝ) ^ s j =
          ∑ r : Fin (d + 1),
            MvPolynomial.C (if r.val ≤ s j then w j r.val else 0) *
              Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin L) ℝ)
                (Polynomial.Chebyshev.T ℝ r.val) := by
      have h1 := congrArg (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin L) ℝ)) (hw j)
      simp only [map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at h1
      have hsj : s j ≤ d := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hs
        exact (single_le_sum (f := fun l : Fin L => s l) (fun _ _ => Nat.zero_le _)
          (mem_univ j)).trans hs
      rw [h1, Fin.sum_univ_eq_sum_range (fun r : ℕ =>
        MvPolynomial.C (if r ≤ s j then w j r else 0) *
          Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin L) ℝ)
            (Polynomial.Chebyshev.T ℝ r)) (d + 1)]
      calc ∑ r ∈ range (s j + 1), algebraMap ℝ (MvPolynomial (Fin L) ℝ) (w j r) *
              Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin L) ℝ)
                (Polynomial.Chebyshev.T ℝ r)
          = ∑ r ∈ range (s j + 1), MvPolynomial.C (if r ≤ s j then w j r else 0) *
              Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin L) ℝ)
                (Polynomial.Chebyshev.T ℝ r) :=
            sum_congr rfl fun r hr => by
              have hle : r ≤ s j := Nat.lt_succ_iff.mp (mem_range.mp hr)
              simp [hle, MvPolynomial.algebraMap_eq]
        _ = ∑ r ∈ range (d + 1), MvPolynomial.C (if r ≤ s j then w j r else 0) *
              Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin L) ℝ)
                (Polynomial.Chebyshev.T ℝ r) :=
            Finset.sum_subset (range_mono (Nat.succ_le_succ hsj)) fun r _ hnot => by
              have hgt : ¬ r ≤ s j := fun h => hnot (mem_range.mpr (Nat.lt_succ_of_le h))
              simp [hgt]
    rw [hmon_prod]
    simp_rw [hfac']
    rw [Fintype.prod_sum]
    calc ∑ b : Fin L → Fin (d + 1),
            ∏ j : Fin L, MvPolynomial.C (if (b j).val ≤ s j then w j (b j).val else 0) *
              Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin L) ℝ)
                (Polynomial.Chebyshev.T ℝ (b j).val)
        = ∑ b : Fin L → Fin (d + 1), MvPolynomial.C (cw b) * tensorChebyshev b :=
          sum_congr rfl fun b _ => by simp only [cw, tensorChebyshev, map_prod, prod_mul_distrib]
      _ = ∑ b ∈ Idx, MvPolynomial.C (cw b) * tensorChebyshev b := by
          symm
          refine Finset.sum_subset (subset_univ Idx) fun b _ hbnot => ?_
          have hgt : d < ∑ j : Fin L, (b j).val :=
            Nat.lt_of_not_ge fun hle => hbnot (mem_filter.mpr ⟨mem_univ _, hle⟩)
          have hex : ∃ j : Fin L, ¬ (b j).val ≤ s j := by
            by_contra hall
            push Not at hall
            have hsum_le : ∑ j : Fin L, (b j).val ≤ s.sum (fun _ k => k) := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
              exact sum_le_sum fun j _ => hall j
            omega
          obtain ⟨j, hj⟩ := hex
          have h0 : cw b = 0 := prod_eq_zero (mem_univ j) (by simp [hj])
          simp only [h0, map_zero, zero_mul]
  rw [G.as_sum]
  choose cs hcs using fun s (hs : s ∈ G.support) =>
    hmon_exp s ((MvPolynomial.le_totalDegree hs).trans hG_deg)
  refine ⟨fun b => ∑ s ∈ G.support.attach, G.coeff s.val * cs s.val s.property b, ?_⟩
  rw [← Finset.sum_attach G.support]
  have hterm (s : {x // x ∈ G.support}) :
      MvPolynomial.monomial s.val (G.coeff s.val) =
        ∑ b ∈ Idx, MvPolynomial.C (G.coeff s.val * cs s.val s.property b) * tensorChebyshev b := by
    rw [show MvPolynomial.monomial s.val (G.coeff s.val) =
      MvPolynomial.C (G.coeff s.val) * MvPolynomial.monomial s.val 1 by
      rw [MvPolynomial.C_mul_monomial, mul_one], hcs s.val s.property, mul_sum]
    exact sum_congr rfl fun b _ => by rw [← mul_assoc, ← map_mul]
  simp_rw [hterm]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by simp only [map_sum, sum_mul]

/-- Evaluation of `tensorChebyshev b` factors coordinatewise into univariate Chebyshev evaluations.
-/
private theorem eval_tensorChebyshev {L d : ℕ} (b : Fin L → Fin (d + 1)) (x : Fin L → ℝ) :
    MvPolynomial.eval x (tensorChebyshev b) =
      ∏ j : Fin L, (Polynomial.Chebyshev.T ℝ (b j).val).eval (x j) := by
  simp only [tensorChebyshev, map_prod, Polynomial.aeval_def]
  exact prod_congr rfl fun j _ => by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    simp

/-- Discrete cosine orthogonality bound on tensor Chebyshev coefficients: if
`G = ∑ b ∈ Idx, C (c b) * tensorChebyshev b` satisfies `|G u| ≤ M` on `[-1, 1]^L`, then
`|c b| ≤ 2 ^ d * M` for every `b ∈ Idx`. -/
private theorem abs_tensor_chebyshev_coeff_le {L d : ℕ} {G : MvPolynomial (Fin L) ℝ}
    {c : (Fin L → Fin (d + 1)) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hG_eq : G = ∑ b ∈ Finset.univ.filter
        (fun b : Fin L → Fin (d + 1) => ∑ j : Fin L, (b j).val ≤ d),
      MvPolynomial.C (c b) * tensorChebyshev b)
    (hG_bd : ∀ u : Fin L → ℝ, (∀ j, |u j| ≤ 1) → |MvPolynomial.eval u G| ≤ M)
    {b : Fin L → Fin (d + 1)} (hb : ∑ j : Fin L, (b j).val ≤ d) :
    |c b| ≤ (2 : ℝ) ^ d * M := by
  classical
  let Idx := Finset.univ.filter fun b : Fin L → Fin (d + 1) => ∑ j : Fin L, (b j).val ≤ d
  set N : ℕ := 2 * d + 2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let θ : Fin N → ℝ := fun m => 2 * Real.pi * (m.val : ℝ) / N
  let wnorm (r : ℕ) : ℝ := if r = 0 then (N : ℝ) else (d + 1 : ℝ)
  have hwnorm_pos (r : ℕ) : 0 < wnorm r := by dsimp only [wnorm]; split_ifs <;> positivity
  have horth :
      ∑ m : Fin L → Fin N,
          MvPolynomial.eval (fun j => Real.cos (θ (m j))) G *
            ∏ j : Fin L, (Polynomial.Chebyshev.T ℝ (b j).val).eval (Real.cos (θ (m j))) =
        c b * ∏ j : Fin L, wnorm (b j).val := by
    have hsum_swap :
        ∑ m : Fin L → Fin N,
            MvPolynomial.eval (fun j => Real.cos (θ (m j))) G *
              ∏ j : Fin L, (Polynomial.Chebyshev.T ℝ (b j).val).eval (Real.cos (θ (m j))) =
          ∑ b' ∈ Idx, c b' *
            ∏ j : Fin L, ∑ m : Fin N,
              (Polynomial.Chebyshev.T ℝ (b' j).val).eval (Real.cos (θ m)) *
              (Polynomial.Chebyshev.T ℝ (b j).val).eval (Real.cos (θ m)) := by
      rw [hG_eq]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_tensorChebyshev, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun b' _ => ?_
      simp_rw [mul_assoc, ← prod_mul_distrib, ← mul_sum, Fintype.prod_sum]
    rw [hsum_swap, Finset.sum_eq_single b]
    · congr 1
      refine prod_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun m : ℕ =>
        (Polynomial.Chebyshev.T ℝ (b j).val).eval (Real.cos (2 * Real.pi * (m : ℝ) / N)) *
        (Polynomial.Chebyshev.T ℝ (b j).val).eval (Real.cos (2 * Real.pi * (m : ℝ) / N))) N]
      have hbj : (b j).val ≤ d := Nat.lt_succ_iff.mp (b j).isLt
      simpa [θ, N, wnorm] using sum_eval_T_cos_mul hbj hbj
    · intro b' _ hne
      have ⟨j, hj⟩ : ∃ j : Fin L, (b' j).val ≠ (b j).val := by
        by_contra hall
        push Not at hall
        exact hne (funext fun j => Fin.ext (hall j))
      have hzero :
          ∑ m : Fin N, (Polynomial.Chebyshev.T ℝ (b' j).val).eval (Real.cos (θ m)) *
            (Polynomial.Chebyshev.T ℝ (b j).val).eval (Real.cos (θ m)) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun m : ℕ =>
          (Polynomial.Chebyshev.T ℝ (b' j).val).eval (Real.cos (2 * Real.pi * (m : ℝ) / N)) *
          (Polynomial.Chebyshev.T ℝ (b j).val).eval (Real.cos (2 * Real.pi * (m : ℝ) / N))) N]
        simpa [θ, N, hj] using sum_eval_T_cos_mul (Nat.lt_succ_iff.mp (b' j).isLt)
          (Nat.lt_succ_iff.mp (b j).isLt)
      rw [prod_eq_zero (mem_univ j) hzero, mul_zero]
    · intro hnot
      exact absurd (mem_filter.mpr ⟨mem_univ b, hb⟩) hnot
  have hLHS_le :
      |∑ m : Fin L → Fin N,
          MvPolynomial.eval (fun j => Real.cos (θ (m j))) G *
            ∏ j : Fin L, (Polynomial.Chebyshev.T ℝ (b j).val).eval (Real.cos (θ (m j)))| ≤
        (N : ℝ) ^ L * M := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m : Fin L → Fin N,
            |MvPolynomial.eval (fun j => Real.cos (θ (m j))) G *
              ∏ j : Fin L, (Polynomial.Chebyshev.T ℝ (b j).val).eval (Real.cos (θ (m j)))|
        ≤ ∑ _m : Fin L → Fin N, M := sum_le_sum fun m _ => by
            rw [abs_mul]
            have hT_le : |∏ j : Fin L, (Polynomial.Chebyshev.T ℝ (b j).val).eval
                (Real.cos (θ (m j)))| ≤ 1 := by
              rw [Finset.abs_prod]
              exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ =>
                Polynomial.Chebyshev.abs_eval_T_real_le_one _ (Real.abs_cos_le_one _)
            exact (mul_le_of_le_one_right (abs_nonneg _) hT_le).trans
              (hG_bd _ fun j => Real.abs_cos_le_one _)
      _ = (N : ℝ) ^ L * M := by simp [Fintype.card_fin]
  rw [horth, abs_mul, abs_of_pos (prod_pos fun j _ => hwnorm_pos (b j).val)] at hLHS_le
  have hratio : (N : ℝ) ^ L / ∏ j : Fin L, wnorm (b j).val ≤ (2 : ℝ) ^ d := by
    rw [show (N : ℝ) ^ L = ∏ _j : Fin L, (N : ℝ) by simp, ← Finset.prod_div_distrib]
    have hfac (j : Fin L) : (N : ℝ) / wnorm (b j).val = if (b j).val ≠ 0 then 2 else 1 := by
      by_cases hj : (b j).val = 0
      · simp only [wnorm, N, hj, ↓reduceIte, ne_eq, not_true_eq_false]
        exact div_self hN_pos.ne'
      · simp only [wnorm, N, hj, ↓reduceIte, ne_eq, not_false_eq_true]
        have hd1 : (0 : ℝ) < (d + 1 : ℝ) := by positivity
        field_simp [hd1.ne']
        push_cast
        ring
    simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hcard_nz : #(Finset.univ.filter fun j : Fin L => (b j).val ≠ 0) ≤ d := by
      have h1 : #(Finset.univ.filter fun j : Fin L => (b j).val ≠ 0) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin L => (b j).val ≠ 0), (b j).val := by
        rw [Finset.card_eq_sum_ones]
        exact sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hj).2
      exact h1.trans ((sum_le_sum_of_subset (filter_subset _ _)).trans hb)
    exact pow_le_pow_right₀ (by norm_num) hcard_nz
  have hprod_pos : 0 < ∏ j : Fin L, wnorm (b j).val := prod_pos fun j _ => hwnorm_pos (b j).val
  calc |c b| ≤ ((N : ℝ) ^ L * M) / ∏ j : Fin L, wnorm (b j).val :=
        (le_div_iff₀ hprod_pos).mpr hLHS_le
    _ = ((N : ℝ) ^ L / ∏ j : Fin L, wnorm (b j).val) * M := by ring
    _ ≤ (2 : ℝ) ^ d * M := mul_le_mul_of_nonneg_right hratio hM

/-- Monomial coefficient bound for tensor Chebyshev polynomials: for `∑ j, b j ≤ d`,
`|(tensorChebyshev b).coeff a| ≤ 3 ^ d`. -/
private theorem abs_coeff_tensorChebyshev_le {L d : ℕ} {b : Fin L → Fin (d + 1)}
    (hb : ∑ j : Fin L, (b j).val ≤ d) (a : Fin L →₀ ℕ) :
    |(tensorChebyshev b).coeff a| ≤ (3 : ℝ) ^ d := by
  classical
  have hfactor (j : Fin L) :
      Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin L) ℝ)
          (Polynomial.Chebyshev.T ℝ (b j).val) =
        ∑ k ∈ range ((b j).val + 1),
          MvPolynomial.monomial (Finsupp.single j k)
            ((Polynomial.Chebyshev.T ℝ (b j).val).coeff k) := by
    conv_lhs =>
      rw [Polynomial.as_sum_range' (Polynomial.Chebyshev.T ℝ (b j).val) ((b j).val + 1) (by
        rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
        omega)]
    simp only [map_sum, Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, Polynomial.aeval_C,
      map_pow, Polynomial.aeval_X]
    exact sum_congr rfl fun k _ => by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index] <;> simp
  have hprod_eq :
      tensorChebyshev b = ∑ f ∈ Fintype.piFinset (fun j : Fin L => range ((b j).val + 1)),
        MvPolynomial.monomial (∑ j : Fin L, Finsupp.single j (f j))
          (∏ j : Fin L, (Polynomial.Chebyshev.T ℝ (b j).val).coeff (f j)) := by
    simp only [tensorChebyshev, hfactor]
    rw [Finset.prod_univ_sum]
    exact sum_congr rfl fun f _ => prod_mvMonomial Finset.univ
      (fun j => Finsupp.single j (f j)) (fun j => (Polynomial.Chebyshev.T ℝ (b j).val).coeff (f j))
  have hcoeff_eq :
      (tensorChebyshev b).coeff a =
        ∏ j : Fin L, (Polynomial.Chebyshev.T ℝ (b j).val).coeff (a j) := by
    rw [hprod_eq, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases ha_in : ∀ j : Fin L, a j < (b j).val + 1
    · rw [Finset.sum_eq_single (fun j : Fin L => a j)]
      · have heq : ∑ j : Fin L, Finsupp.single j (a j) = a :=
          Finsupp.ext fun j => sum_single_apply (fun l => a l) j
        simp [heq]
      · intro f _ hne
        have hne' : ∑ j : Fin L, Finsupp.single j (f j) ≠ a := fun heq => hne <| funext fun j => by
          have hj := DFunLike.congr_fun heq j
          rwa [sum_single_apply] at hj
        simp [hne']
      · intro hnot
        exact absurd (Fintype.mem_piFinset.mpr fun j => mem_range.mpr (ha_in j)) hnot
    · push Not at ha_in
      obtain ⟨j₀, hj₀⟩ := ha_in
      have hzero_rhs : (Polynomial.Chebyshev.T ℝ (b j₀).val).coeff (a j₀) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
          omega)
      rw [prod_eq_zero (mem_univ j₀) hzero_rhs]
      refine sum_eq_zero fun f hf => ?_
      have hf0 : f j₀ < (b j₀).val + 1 := mem_range.mp (Fintype.mem_piFinset.mp hf j₀)
      have hne' : ∑ j : Fin L, Finsupp.single j (f j) ≠ a := fun heq => by
        have hj := DFunLike.congr_fun heq j₀
        rw [sum_single_apply] at hj
        omega
      simp [hne']
  rw [hcoeff_eq, Finset.abs_prod]
  calc ∏ j : Fin L, |(Polynomial.Chebyshev.T ℝ (b j).val).coeff (a j)|
      ≤ ∏ j : Fin L, (3 : ℝ) ^ (b j).val :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => abs_coeff_T_le _ _
    _ = (3 : ℝ) ^ ∑ j : Fin L, (b j).val := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (3 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hb

/-- **Multivariate Chebyshev box-to-coefficient bound**: if `F : MvPolynomial (Fin L) ℝ` has total
degree at most `d` and satisfies `|F(t)| ≤ M` on the box `∏ [-R_j, R_j]` (`R_j > 0`, `M ≥ 0`), then
for every exponent `a : Fin L →₀ ℕ` with `∑ a_j ≤ d`,
`|coeff a F| * ∏ R_j ^ (a j) ≤ M * 2 ^ (L + d) * 6 ^ d`. -/
theorem abs_coeff_le_of_abs_eval_le_on_box {L d : ℕ} (F : MvPolynomial (Fin L) ℝ)
    (hdeg : F.totalDegree ≤ d) {R : Fin L → ℝ} (hR : ∀ j, 0 < R j) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ t : Fin L → ℝ, (∀ j, |t j| ≤ R j) → |MvPolynomial.eval t F| ≤ M)
    (a : Fin L →₀ ℕ) :
    |F.coeff a| * (∏ j : Fin L, R j ^ a j) ≤ M * (2 : ℝ) ^ (L + d) * (6 : ℝ) ^ d := by
  classical
  let G : MvPolynomial (Fin L) ℝ :=
    MvPolynomial.aeval (fun j : Fin L => MvPolynomial.C (R j) * MvPolynomial.X j) F
  have hG_bd (u : Fin L → ℝ) (hu : ∀ j, |u j| ≤ 1) : |MvPolynomial.eval u G| ≤ M := by
    rw [eval_mv_aeval]
    have hfun : (fun j : Fin L => MvPolynomial.eval u (MvPolynomial.C (R j) * MvPolynomial.X j)) =
        fun j => R j * u j := funext fun j => by simp
    rw [hfun]
    exact hbd (fun j => R j * u j) fun j => by
      rw [abs_mul, abs_of_pos (hR j)]
      exact mul_le_of_le_one_right (hR j).le (hu j)
  have hG_coeff (e : Fin L →₀ ℕ) : G.coeff e = F.coeff e * ∏ j : Fin L, R j ^ e j := by
    conv_lhs => rw [show G = MvPolynomial.aeval
      (fun j : Fin L => MvPolynomial.C (R j) * MvPolynomial.X j) F from rfl,
      F.as_sum, map_sum, MvPolynomial.coeff_sum]
    have hmon (s : Fin L →₀ ℕ) :
        MvPolynomial.aeval (fun j : Fin L => MvPolynomial.C (R j) * MvPolynomial.X j)
            (MvPolynomial.monomial s (F.coeff s)) =
          MvPolynomial.monomial s (F.coeff s * ∏ j : Fin L, R j ^ s j) := by
      rw [MvPolynomial.aeval_monomial, Finsupp.prod]
      have hprod : ∏ j ∈ s.support, (MvPolynomial.C (R j) * MvPolynomial.X j) ^ s j =
          MvPolynomial.C (∏ j : Fin L, R j ^ s j) * ∏ j ∈ s.support, (MvPolynomial.X j) ^ s j := by
        simp_rw [mul_pow, ← map_pow]
        rw [prod_mul_distrib, ← map_prod]
        congr 1
        exact congrArg MvPolynomial.C (Finset.prod_subset (subset_univ s.support) fun j _ hj => by
          rw [Finsupp.notMem_support_iff.mp hj, pow_zero])
      rw [hprod, ← mul_assoc, MvPolynomial.algebraMap_eq, ← map_mul, MvPolynomial.monomial_eq,
        Finsupp.prod]
    simp_rw [hmon, MvPolynomial.coeff_monomial]
    by_cases he : e ∈ F.support
    · simp [he]
    · simp [he, MvPolynomial.notMem_support_iff.mp he]
  have hG_deg : G.totalDegree ≤ d := Finset.sup_le fun e he => by
    have heF : e ∈ F.support := by
      rw [MvPolynomial.mem_support_iff] at he ⊢
      rw [hG_coeff] at he
      exact left_ne_zero_of_mul he
    exact (MvPolynomial.le_totalDegree heF).trans hdeg
  obtain ⟨c, hG_eq⟩ := exists_tensor_chebyshev_expansion G hG_deg
  let Idx := Finset.univ.filter fun b : Fin L → Fin (d + 1) => ∑ j : Fin L, (b j).val ≤ d
  have hG_abs : |G.coeff a| = |F.coeff a| * ∏ j : Fin L, R j ^ a j := by
    rw [hG_coeff, abs_mul, abs_of_pos (prod_pos fun j _ => pow_pos (hR j) _)]
  rw [← hG_abs, hG_eq, MvPolynomial.coeff_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ b ∈ Idx, |(MvPolynomial.C (c b) * tensorChebyshev b).coeff a|
      ≤ ∑ _b ∈ Idx, ((2 : ℝ) ^ d * M * (3 : ℝ) ^ d) := sum_le_sum fun b hb => by
          rw [MvPolynomial.coeff_C_mul, abs_mul]
          exact mul_le_mul (abs_tensor_chebyshev_coeff_le hM hG_eq hG_bd (mem_filter.mp hb).2)
            (abs_coeff_tensorChebyshev_le (mem_filter.mp hb).2 a) (abs_nonneg _) (by positivity)
    _ = (#Idx : ℝ) * ((2 : ℝ) ^ d * M * (3 : ℝ) ^ d) := by simp
    _ ≤ (2 : ℝ) ^ (L + d) * ((2 : ℝ) ^ d * M * (3 : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_multiIndex_sum_le L d) (by positivity)
    _ = M * (2 : ℝ) ^ (L + d) * (6 : ℝ) ^ d := by
          rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
          ring

/-! ### Section 2: Multilinear Sign Extension and Expanded-Box Bounds -/

/-- The canonical multilinear polynomial in `±1` coordinates extending `p : BitString n → ℝ`
up to degree `d`. -/
@[expose] noncomputable def multilinearSignPoly {n : ℕ} (d : ℕ) (p : BitString n → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => #S ≤ d),
    MvPolynomial.C (fourierCoeff p S) * ∏ i ∈ S, MvPolynomial.X i

theorem totalDegree_multilinearSignPoly_le {n : ℕ} (d : ℕ) (p : BitString n → ℝ) :
    (multilinearSignPoly d p).totalDegree ≤ d := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun S hS => ?_)
  have h1 : (MvPolynomial.C (fourierCoeff p S) * ∏ i ∈ S, MvPolynomial.X i).totalDegree ≤
      (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have h2 : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree ≤ #S := by
    refine (MvPolynomial.totalDegree_finsetProd S _).trans ?_
    calc ∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree
        ≤ ∑ _i ∈ S, 1 := sum_le_sum fun i _ => (MvPolynomial.totalDegree_X i).le
      _ = #S := by simp
  exact h1.trans (h2.trans (mem_filter.mp hS).2)

theorem eval_signVal_multilinearSignPoly {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (x : BitString n) :
    MvPolynomial.eval (fun i => signVal (x i)) (multilinearSignPoly d p) = p x := by
  have hexp := sum_fourierCoeff_mul_chi p x
  rw [← hexp]
  simp only [multilinearSignPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X]
  calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => #S ≤ d),
          fourierCoeff p S * ∏ i ∈ S, signVal (x i)
      = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => #S ≤ d),
          fourierCoeff p S * chi ℝ S x :=
        sum_congr rfl fun S _ => by congr 1; simp [chi, signVal_eq_neg_one_pow]
    _ = ∑ S : Finset (Fin n), fourierCoeff p S * chi ℝ S x :=
        Finset.sum_subset (filter_subset _ _) fun S _ hnot => by
          have hgt : d < #S := Nat.lt_of_not_ge fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
          have h0 : fourierCoeff p S = 0 :=
            (mem_lowDegree_iff_fourierCoeff_eq_zero.mp hp) S hgt
          simp [h0]

/-- Coordinatewise affine interpolation for the multilinear polynomial `multilinearSignPoly d p`:
evaluating at `y` is the convex combination
`θ * eval (update y i₀ r) + (1 - θ) * eval (update y i₀ (-r))` for `θ = (r + y i₀) / (2 * r)`. -/
private theorem eval_multilinearSignPoly_affine_update {n d : ℕ} (p : BitString n → ℝ)
    (y : Fin n → ℝ) (i₀ : Fin n) {r : ℝ} (hr : 0 < r) :
    let θ : ℝ := (r + y i₀) / (2 * r)
    MvPolynomial.eval y (multilinearSignPoly d p) =
      θ * MvPolynomial.eval (Function.update y i₀ r) (multilinearSignPoly d p) +
      (1 - θ) * MvPolynomial.eval (Function.update y i₀ (-r)) (multilinearSignPoly d p) := by
  classical
  intro θ
  simp only [multilinearSignPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases hmem : i₀ ∈ S
  · have hprod_split (v : Fin n → ℝ) : ∏ i ∈ S, v i = v i₀ * ∏ i ∈ S.erase i₀, v i :=
      (Finset.mul_prod_erase S v hmem).symm
    have hrest (c : ℝ) : ∏ i ∈ S.erase i₀, Function.update y i₀ c i = ∏ i ∈ S.erase i₀, y i :=
      prod_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 c y
    rw [hprod_split y, hprod_split (Function.update y i₀ r),
      hprod_split (Function.update y i₀ (-r)), hrest r, hrest (-r),
      Function.update_self, Function.update_self]
    have hy_comb : y i₀ = θ * r + (1 - θ) * (-r) := by
      dsimp only [θ]
      field_simp [hr.ne']
      ring
    rw [hy_comb]
    ring
  · have hsame (c : ℝ) : ∏ i ∈ S, Function.update y i₀ c i = ∏ i ∈ S, y i :=
      prod_congr rfl fun i hi => Function.update_of_ne (fun heq => hmem (by rwa [← heq])) c y
    rw [hsame r, hsame (-r)]
    ring

/-- Multilinear convexity on any symmetric box `[-r, r]^n`: `|multilinearSignPoly d p|` attains
its maximum over `[-r, r]^n` on the Boolean corners `{±r}^n`. -/
private theorem abs_eval_multilinearSignPoly_le_of_corners {n d : ℕ} (p : BitString n → ℝ)
    {r M : ℝ} (hr : 0 ≤ r)
    (hcorners : ∀ x : BitString n,
      |MvPolynomial.eval (fun i => r * signVal (x i)) (multilinearSignPoly d p)| ≤ M)
    {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ r) :
    |MvPolynomial.eval y (multilinearSignPoly d p)| ≤ M := by
  classical
  suffices h : ∀ k : ℕ, ∀ y : Fin n → ℝ, (∀ i, |y i| ≤ r) →
      #(Finset.univ.filter fun i : Fin n => y i ≠ r ∧ y i ≠ -r) ≤ k →
      |MvPolynomial.eval y (multilinearSignPoly d p)| ≤ M from
    h n y hy ((card_le_univ _).trans_eq (Fintype.card_fin n))
  intro k
  induction k with
  | zero =>
    intro y hy hcard
    have hcorner (i : Fin n) : y i = r ∨ y i = -r := by
      by_contra hnot
      push Not at hnot
      have hpos : 0 < #(Finset.univ.filter fun j : Fin n => y j ≠ r ∧ y j ≠ -r) :=
        card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hnot⟩⟩
      omega
    let x : BitString n := fun i => decide (y i = -r)
    have hy_eq : y = fun i => r * signVal (x i) := funext fun i => by
      rcases hcorner i with h | h
      · by_cases hr0 : r = 0
        · simp [h, hr0]
        · have hne : r ≠ -r := fun heq => hr0 (by linarith)
          simp only [x, h, hne, decide_false, signVal, Bool.false_eq_true, ↓reduceIte, mul_one]
      · simp [x, h, signVal]
    rw [hy_eq]
    exact hcorners x
  | succ k ih =>
    intro y hy hcard
    by_cases h0 : #(Finset.univ.filter fun i : Fin n => y i ≠ r ∧ y i ≠ -r) ≤ k
    · exact ih y hy h0
    obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < #(Finset.univ.filter fun i : Fin n =>
      y i ≠ r ∧ y i ≠ -r))
    have hi₀_ne : y i₀ ≠ r ∧ y i₀ ≠ -r := (mem_filter.mp hi₀).2
    have hr_pos : 0 < r := hr.lt_of_ne' fun hr0 => hi₀_ne.1 <| by
      have := abs_le.mp (hy i₀)
      linarith
    let θ : ℝ := (r + y i₀) / (2 * r)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith [(abs_le.mp (hy i₀)).1]) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [(abs_le.mp (hy i₀)).2])
    have hcard_lt (c : ℝ) (hc : c = r ∨ c = -r) :
        #(Finset.univ.filter fun i : Fin n => Function.update y i₀ c i ≠ r ∧
            Function.update y i₀ c i ≠ -r) ≤ k := by
      have hss : (Finset.univ.filter fun i : Fin n => Function.update y i₀ c i ≠ r ∧
            Function.update y i₀ c i ≠ -r) ⊆
          (Finset.univ.filter fun i : Fin n => y i ≠ r ∧ y i ≠ -r).erase i₀ := fun i hi => by
        have hne : i ≠ i₀ := by
          rintro rfl
          have h := (mem_filter.mp hi).2
          simp only [Function.update_self] at h
          rcases hc with rfl | rfl
          · exact h.1 rfl
          · exact h.2 rfl
        have hyi := (mem_filter.mp hi).2
        rw [Function.update_of_ne hne] at hyi
        exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, hyi⟩⟩
      have herase := card_erase_of_mem hi₀
      have := card_le_card hss
      omega
    have hP := ih (Function.update y i₀ r)
      (fun i => by by_cases h : i = i₀ <;> simp [h, abs_of_nonneg hr, hy i])
      (hcard_lt r (.inl rfl))
    have hM := ih (Function.update y i₀ (-r))
      (fun i => by by_cases h : i = i₀ <;> simp [h, abs_of_nonneg hr, hy i])
      (hcard_lt (-r) (.inr rfl))
    rw [eval_multilinearSignPoly_affine_update p y i₀ hr_pos]
    calc |θ * MvPolynomial.eval (Function.update y i₀ r) (multilinearSignPoly d p) +
            (1 - θ) * MvPolynomial.eval (Function.update y i₀ (-r)) (multilinearSignPoly d p)|
        ≤ θ * |MvPolynomial.eval (Function.update y i₀ r) (multilinearSignPoly d p)| +
            (1 - θ) *
              |MvPolynomial.eval (Function.update y i₀ (-r)) (multilinearSignPoly d p)| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_nonneg (sub_nonneg.mpr hθ1)]
      _ ≤ θ * M + (1 - θ) * M := add_le_add (mul_le_mul_of_nonneg_left hP hθ0)
          (mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hθ1))
      _ = M := by ring

/-- Boundedness on the unit cube `[-1, 1]^n`: if `|p x| ≤ 1` on `{0, 1}^n`, then
`|multilinearSignPoly d p (y)| ≤ 1` for all `y ∈ [-1, 1]^n`. -/
theorem abs_eval_multilinearSignPoly_le_one {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hbd : ∀ x : BitString n, |p x| ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 1) :
    |MvPolynomial.eval y (multilinearSignPoly d p)| ≤ 1 :=
  abs_eval_multilinearSignPoly_le_of_corners p zero_le_one
    (fun x => by
      have h1 : (fun i => (1 : ℝ) * signVal (x i)) = fun i => signVal (x i) := by
        funext i; exact one_mul _
      rw [h1, eval_signVal_multilinearSignPoly hp x]
      exact hbd x) hy

/-- Expanded-box growth bound: if `p ∈ lowDegree ℝ (Fin n) d` and `|p x| ≤ 1` on `{0, 1}^n`, then
`|multilinearSignPoly d p (y)| ≤ 2 ^ d` for every `y ∈ [-5/4, 5/4]^n`. -/
theorem abs_eval_multilinearSignPoly_le_two_pow {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hbd : ∀ x : BitString n, |p x| ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 5 / 4) :
    |MvPolynomial.eval y (multilinearSignPoly d p)| ≤ (2 : ℝ) ^ d := by
  refine abs_eval_multilinearSignPoly_le_of_corners p (by norm_num) (fun x => ?_) hy
  let slice : ℝ[X] :=
    MvPolynomial.aeval (fun i : Fin n => C (signVal (x i)) * X) (multilinearSignPoly d p)
  have hslice_eval (t : ℝ) :
      slice.eval t = MvPolynomial.eval (fun i => t * signVal (x i)) (multilinearSignPoly d p) := by
    simp only [slice, multilinearSignPoly, map_sum]
    rw [eval_sum_poly]
    refine sum_congr rfl fun S _ => ?_
    simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_prod,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    change (Polynomial.C (fourierCoeff p S) * _).eval t = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
  have hslice_deg : slice.natDegree ≤ d := by
    simp only [slice, multilinearSignPoly, map_sum, map_mul, MvPolynomial.aeval_C, map_prod,
      MvPolynomial.aeval_X]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun S hS => ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have hP : (∏ i ∈ S, (C (signVal (x i)) * X : ℝ[X])).natDegree ≤ #S := by
      refine (Polynomial.natDegree_prod_le S _).trans ?_
      calc ∑ i ∈ S, (C (signVal (x i)) * X : ℝ[X]).natDegree
          ≤ ∑ _i ∈ S, 1 := sum_le_sum fun i _ =>
              (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
        _ = #S := by simp
    exact hP.trans (mem_filter.mp hS).2
  have hslice_bd (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : |slice.eval t| ≤ 1 := by
    rw [hslice_eval t]
    refine abs_eval_multilinearSignPoly_le_one hp hbd fun i => ?_
    rw [abs_mul, abs_signVal, mul_one]
    exact abs_le.mpr ht
  have hT := abs_eval_le_eval_T_of_abs_eval_le_one hslice_deg hslice_bd (x := 5 / 4) (by norm_num)
  rw [hslice_eval (5 / 4)] at hT
  exact hT.trans (eval_T_five_fourths_le d)

/-- For a 1-variable polynomial `g : MvPolynomial (Fin 1) ℝ` of degree at most `d`,
`g(1) - g(0) = ∑ r ∈ Icc 1 d, g.coeff (single 0 r)`. -/
private theorem eval_one_sub_eval_zero_fin1 {d : ℕ} (g : MvPolynomial (Fin 1) ℝ)
    (hg_deg : g.totalDegree ≤ d) :
    MvPolynomial.eval (fun _ : Fin 1 => (1 : ℝ)) g -
      MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)) g =
      ∑ r ∈ Finset.Icc 1 d, g.coeff (Finsupp.single 0 r) := by
  have hsum1 : MvPolynomial.eval (fun _ : Fin 1 => (1 : ℝ)) g =
      ∑ r ∈ range (d + 1), g.coeff (Finsupp.single 0 r) := by
    rw [g.as_sum, map_sum]
    have hsub : g.support ⊆ (range (d + 1)).image (Finsupp.single (0 : Fin 1)) := fun s hs => by
      have hsd : s 0 ≤ d := by
        have h := (MvPolynomial.le_totalDegree hs).trans hg_deg
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one] at h
      exact mem_image.mpr ⟨s 0, mem_range.mpr (Nat.lt_succ_of_le hsd),
        Finsupp.ext fun j => by fin_cases j; simp⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ h => by simpa using DFunLike.congr_fun h 0]
      exact sum_congr rfl fun r _ => by simp [MvPolynomial.eval_monomial]
    · intro s _ hs
      simp [MvPolynomial.notMem_support_iff.mp hs]
  have hsum0 : MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)) g = g.coeff 0 := by
    rw [g.as_sum, map_sum, Finset.sum_eq_single (0 : Fin 1 →₀ ℕ)]
    · simp
    · intro s _ hs0
      have h0 : s 0 ≠ 0 := fun h => hs0 (Finsupp.ext fun j => by fin_cases j; exact h)
      rw [MvPolynomial.eval_monomial, Finsupp.prod,
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h0) (zero_pow h0), mul_zero]
    · intro hnot
      simp [MvPolynomial.notMem_support_iff.mp hnot]
  rw [hsum1, hsum0, Finset.sum_range_succ']
  simp only [Finsupp.single_zero, add_sub_cancel_right]
  refine Finset.sum_bij (fun r _ => r + 1)
    (fun r hr => mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt (mem_range.mp hr)⟩)
    (fun _ _ _ _ h => Nat.succ.inj h)
    (fun r hr => ⟨r - 1, mem_range.mpr (by have := mem_Icc.mp hr; omega), by
      have := mem_Icc.mp hr
      omega⟩)
    (fun _ _ => rfl)

/-- Small-noise perturbation bound: if `p ∈ lowDegree ℝ (Fin n) d` is bounded by `1` on `{0, 1}^n`,
`0 < α ≤ 1 / 8`, and `|y_i - signVal (x i)| ≤ α` for all `i`, then
`|multilinearSignPoly d p (y) - p x| ≤ 16 * 24 ^ d * α`. -/
theorem abs_eval_multilinearSignPoly_sub_le {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hbd : ∀ x : BitString n, |p x| ≤ 1)
    {x : BitString n} {y : Fin n → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 8)
    (hy : ∀ i, |y i - signVal (x i)| ≤ α) :
    |MvPolynomial.eval y (multilinearSignPoly d p) - p x| ≤ 16 * (24 : ℝ) ^ d * α := by
  let g : MvPolynomial (Fin 1) ℝ :=
    MvPolynomial.aeval (fun i : Fin n =>
      MvPolynomial.C (signVal (x i)) + MvPolynomial.C (y i - signVal (x i)) * MvPolynomial.X 0)
      (multilinearSignPoly d p)
  have hg_eval (t : ℝ) :
      MvPolynomial.eval (fun _ : Fin 1 => t) g =
        MvPolynomial.eval (fun i => signVal (x i) + (y i - signVal (x i)) * t)
          (multilinearSignPoly d p) := by
    rw [eval_mv_aeval]
    have hfun : (fun i : Fin n => MvPolynomial.eval (fun _ : Fin 1 => t)
        (MvPolynomial.C (signVal (x i)) +
          MvPolynomial.C (y i - signVal (x i)) * MvPolynomial.X 0)) =
        fun i => signVal (x i) + (y i - signVal (x i)) * t := funext fun i => by simp
    rw [hfun]
  have hg_deg : g.totalDegree ≤ d := by
    simp only [g, multilinearSignPoly, map_sum, map_mul, MvPolynomial.aeval_C, map_prod,
      MvPolynomial.aeval_X]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun S hS => ?_)
    have hdeg_i (i : Fin n) :
        (MvPolynomial.C (signVal (x i)) +
          MvPolynomial.C (y i - signVal (x i)) * MvPolynomial.X (0 : Fin 1)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_mul _ _).trans (by
          rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])))
    exact ((MvPolynomial.totalDegree_mul _ _).trans (by simp)).trans
      (((MvPolynomial.totalDegree_finsetProd S _).trans
        ((sum_le_sum fun i _ => hdeg_i i).trans (by simp))).trans (mem_filter.mp hS).2)
  have hg_bd (t : Fin 1 → ℝ) (ht : ∀ j, |t j| ≤ 1 / (4 * α)) :
      |MvPolynomial.eval t g| ≤ (2 : ℝ) ^ d := by
    have ht_eq : t = fun _ => t 0 := funext fun j => by fin_cases j; rfl
    rw [ht_eq, hg_eval (t 0)]
    refine abs_eval_multilinearSignPoly_le_two_pow hp hbd fun i => ?_
    calc |signVal (x i) + (y i - signVal (x i)) * t 0|
        ≤ 1 + |y i - signVal (x i)| * |t 0| :=
          (abs_add_le _ _).trans_eq (by rw [abs_signVal, abs_mul])
      _ ≤ 1 + α * (1 / (4 * α)) :=
          add_le_add_right (mul_le_mul (hy i) (ht 0) (abs_nonneg _) hα0.le) 1
      _ = 5 / 4 := by
          field_simp [hα0.ne']
          ring
  have hg1 : MvPolynomial.eval (fun _ : Fin 1 => (1 : ℝ)) g =
      MvPolynomial.eval y (multilinearSignPoly d p) := by
    rw [hg_eval 1]
    exact congrArg (fun v => MvPolynomial.eval v (multilinearSignPoly d p))
      (funext fun i => by ring)
  have hg0 : MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)) g = p x := by
    rw [hg_eval 0]
    simpa only [mul_zero, add_zero] using eval_signVal_multilinearSignPoly hp x
  rw [← hg1, ← hg0, eval_one_sub_eval_zero_fin1 g hg_deg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hcoeff_bd (r : ℕ) :
      |g.coeff (Finsupp.single 0 r)| ≤
        (2 : ℝ) ^ d * (2 : ℝ) ^ (1 + d) * (6 : ℝ) ^ d * (4 * α) ^ r := by
    have hbox := abs_coeff_le_of_abs_eval_le_on_box g hg_deg
      (R := fun _ => 1 / (4 * α)) (fun _ => by positivity) (by positivity) hg_bd
      (Finsupp.single 0 r)
    simp only [Fin.prod_univ_one, Finsupp.single_eq_same, one_div, inv_pow] at hbox
    have hmul := mul_le_mul_of_nonneg_right hbox (by positivity : (0 : ℝ) ≤ (4 * α) ^ r)
    rwa [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at hmul
  have hgeom : ∑ r ∈ Finset.Icc 1 d, (4 * α) ^ r ≤ 8 * α := by
    have hsum_eq : ∑ r ∈ Finset.Icc 1 d, (4 * α) ^ r = ∑ j ∈ range d, (4 * α) ^ (j + 1) := by
      symm
      refine Finset.sum_bij (fun j _ => j + 1)
        (fun j hj => mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt (mem_range.mp hj)⟩)
        (fun _ _ _ _ h => Nat.succ.inj h)
        (fun r hr => ⟨r - 1, mem_range.mpr (by have := mem_Icc.mp hr; omega), by
          have := mem_Icc.mp hr
          omega⟩)
        (fun _ _ => rfl)
    calc ∑ r ∈ Finset.Icc 1 d, (4 * α) ^ r
        ≤ (4 * α) * ∑ j ∈ range d, (1 / 2 : ℝ) ^ j := by
          rw [hsum_eq, mul_sum]
          refine sum_le_sum fun j _ => ?_
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) j) (by positivity)
      _ ≤ (4 * α) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le d) (by positivity)
      _ = 8 * α := by ring
  calc ∑ r ∈ Finset.Icc 1 d, |g.coeff (Finsupp.single 0 r)|
      ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (1 + d) * (6 : ℝ) ^ d * ∑ r ∈ Finset.Icc 1 d, (4 * α) ^ r := by
        rw [mul_sum]
        exact sum_le_sum fun r _ => hcoeff_bd r
    _ ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (1 + d) * (6 : ℝ) ^ d * (8 * α) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 16 * (24 : ℝ) ^ d * α := by
        rw [pow_add, pow_one, show (24 : ℝ) = 2 * 2 * 6 by norm_num, mul_pow, mul_pow]
        ring

/-! ### Section 3: Univariate Sign-Approximating Polynomial (`majSignPoly`) -/

/-- The odd univariate sign-approximating polynomial `S_m(z) = 2 B_m((1 + z) / 2) - 1`
of degree at most `2 m + 1`. -/
@[expose] noncomputable def majSignPoly (m : ℕ) : ℝ[X] :=
  C 2 * (majPoly m).comp (C (1 / 2 : ℝ) * (1 + X)) - 1

theorem natDegree_majSignPoly_le (m : ℕ) : (majSignPoly m).natDegree ≤ 2 * m + 1 := by
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
  have hlin : (C (1 / 2 : ℝ) * (1 + X)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le))
  nlinarith [natDegree_majPoly_le m]

theorem abs_eval_majSignPoly_le_one (m : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    |(majSignPoly m).eval z| ≤ 1 := by
  have h1 : (majSignPoly m).eval z = 2 * (majPoly m).eval ((1 + z) / 2) - 1 := by
    simp only [majSignPoly, eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_one, eval_X]
    ring_nf
  rw [h1, abs_le]
  have hz' := abs_le.mp hz
  have h0 := eval_majPoly_nonneg m (u := (1 + z) / 2) (by linarith) (by linarith)
  have hle := eval_majPoly_le_one m (u := (1 + z) / 2) (by linarith) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Exponential sign-approximation guarantee for `majSignPoly m`:
if `s ∈ {-1, 1}`, `|z| ≤ 1`, and `c ≤ s * z` (`0 ≤ c`), then
`|(majSignPoly m).eval z - s| ≤ (1 - c ^ 2) ^ m`. -/
theorem abs_eval_majSignPoly_sub_sign_le (m : ℕ) {s z c : ℝ}
    (hs : s = 1 ∨ s = -1) (hz : |z| ≤ 1) (hc : 0 ≤ c) (hcz : c ≤ s * z) :
    |(majSignPoly m).eval z - s| ≤ (1 - c ^ 2) ^ m := by
  have h1 : (majSignPoly m).eval z = 2 * (majPoly m).eval ((1 + z) / 2) - 1 := by
    simp only [majSignPoly, eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_one, eval_X]
    ring_nf
  have hz' := abs_le.mp hz
  have h4z : 4 * ((1 - z) / 2) * (1 - (1 - z) / 2) = 1 - z ^ 2 := by ring
  have h4z' : 4 * ((1 + z) / 2) * (1 - (1 + z) / 2) = 1 - z ^ 2 := by ring
  have hsq : c ^ 2 ≤ z ^ 2 := by
    rcases hs with rfl | rfl
    · nlinarith
    · nlinarith
  have hpow : (1 - z ^ 2) ^ m ≤ (1 - c ^ 2) ^ m :=
    pow_le_pow_left₀ (by nlinarith [hz'.1, hz'.2]) (by linarith) m
  rcases hs with rfl | rfl
  · rw [one_mul] at hcz
    have hsub : (majSignPoly m).eval z - 1 = -2 * (majPoly m).eval ((1 - z) / 2) := by
      have hadd := eval_majPoly_add_one_sub m ((1 + z) / 2)
      have h1m : 1 - (1 + z) / 2 = (1 - z) / 2 := by ring
      rw [h1m] at hadd
      linarith
    rw [hsub, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (eval_majPoly_nonneg m (by linarith) (by linarith))]
    have htail := eval_majPoly_le_of_le_half m (u := (1 - z) / 2) (by linarith) (by linarith)
    rw [h4z] at htail
    have hpow_nn : 0 ≤ (1 - z ^ 2) ^ m := pow_nonneg (by nlinarith [hz'.1, hz'.2]) m
    nlinarith
  · have hsub : (majSignPoly m).eval z - (-1) = 2 * (majPoly m).eval ((1 + z) / 2) := by linarith
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (eval_majPoly_nonneg m (by linarith) (by linarith))]
    have htail := eval_majPoly_le_of_le_half m (u := (1 + z) / 2) (by linarith) (by linarith)
    rw [h4z'] at htail
    have hpow_nn : 0 ≤ (1 - z ^ 2) ^ m := pow_nonneg (by nlinarith [hz'.1, hz'.2]) m
    nlinarith

/-! ### Section 4: Sherstov's Noise-Robust Polynomial Theorem -/

/-- Weighted geometric series bound over all `L`-tuples `a : Fin L → ℕ` with `∑ a_j ≤ d`:
`∑_{∑ a_j ≤ d} ∏_{j : Fin L} (2 ^ (-2 ^ (j + 1))) ^ (a j) ≤ 2`. -/
private theorem sum_weighted_dyadic_pow_le_two (L d : ℕ) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin L → Fin (d + 1) => ∑ j : Fin L, (a j).val ≤ d),
        ∏ j : Fin L, ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ (a j).val ≤ 2 := by
  have hsub :
      (Finset.univ.filter fun a : Fin L → Fin (d + 1) => ∑ j : Fin L, (a j).val ≤ d) ⊆
        Finset.univ := filter_subset _ _
  have hle_all :
      ∑ a ∈ Finset.univ.filter (fun a : Fin L → Fin (d + 1) => ∑ j : Fin L, (a j).val ≤ d),
          ∏ j : Fin L, ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ (a j).val ≤
        ∏ j : Fin L, ∑ k : Fin (d + 1), ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ k.val := by
    rw [Fintype.prod_sum]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => prod_nonneg fun _ _ => by positivity
  have hgeom (j : Fin L) :
      ∑ k : Fin (d + 1), ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ k.val ≤
        (1 - (1 / 2 : ℝ) ^ (2 ^ (j.val + 1)))⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq]
    · have hr : (1 / 2 : ℝ) ^ (2 ^ (j.val + 1)) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
      have hflip :
          (((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ (d + 1) - 1) /
              ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1)) - 1) =
            (1 - ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ (d + 1)) /
              (1 - (1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) := by
        rw [← neg_sub (1 : ℝ), ← neg_sub (1 : ℝ), neg_div_neg_eq]
      rw [hflip, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith))
        (sub_le_self 1 (by positivity))
    · exact (pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)).ne
  have hprod_ge : (1 / 2 : ℝ) ≤ ∏ j : Fin L, (1 - (1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) := by
    refine le_trans ?_ (Real.one_sub_sum_le_prod_one_sub Finset.univ
      (fun j _ => by positivity)
      (fun j _ => pow_le_one₀ (by norm_num) (by norm_num)))
    have hsum_le : ∑ j : Fin L, (1 / 2 : ℝ) ^ (2 ^ (j.val + 1)) ≤ 1 / 2 := by
      have hdom (j : Fin L) : (1 / 2 : ℝ) ^ (2 ^ (j.val + 1)) ≤ (1 / 2 : ℝ) ^ (j.val + 2) := by
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        induction j.val with
        | zero => norm_num
        | succ m ih =>
          have : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
          omega
      calc ∑ j : Fin L, (1 / 2 : ℝ) ^ (2 ^ (j.val + 1))
          ≤ ∑ j : Fin L, (1 / 2 : ℝ) ^ (j.val + 2) := sum_le_sum fun j _ => hdom j
        _ = (1 / 4 : ℝ) * ∑ m ∈ range L, (1 / 2 : ℝ) ^ m := by
            rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 2)) L, mul_sum]
            refine sum_congr rfl fun m _ => by rw [pow_add]; norm_num; ring
        _ ≤ (1 / 4 : ℝ) * 2 := by linarith [sum_geometric_two_le L]
        _ = 1 / 2 := by norm_num
    linarith
  calc _ ≤ ∏ j : Fin L, ∑ k : Fin (d + 1), ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ k.val := hle_all
    _ ≤ ∏ j : Fin L, (1 - (1 / 2 : ℝ) ^ (2 ^ (j.val + 1)))⁻¹ :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) fun j _ => hgeom j
    _ = (∏ j : Fin L, (1 - (1 / 2 : ℝ) ^ (2 ^ (j.val + 1))))⁻¹ := by rw [Finset.prod_inv_distrib]
    _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hprod_ge
    _ = 2 := by norm_num

/-- **Degree bound on `t^a`-coefficients of a multilinear scale expansion**:
if each `Δ_0 i` has degree `≤ D_0` and each `Δ_j i` has degree `≤ D j`, then the coefficient of
`t^a` in `∏_{i ∈ S} (Δ_0 i + ∑_j t_j Δ_j i)` has total degree at most
`#S * D_0 + ∑_j (a j) * D j`. -/
private theorem totalDegree_coeff_prod_scale_le {n L : ℕ}
    (Δ₀ : Fin n → MvPolynomial (Fin n) ℝ) (Δ : Fin L → Fin n → MvPolynomial (Fin n) ℝ)
    (D₀ : ℕ) (D : Fin L → ℕ)
    (hD₀ : ∀ i, (Δ₀ i).totalDegree ≤ D₀) (hD : ∀ j i, (Δ j i).totalDegree ≤ D j) :
    ∀ (S : Finset (Fin n)) (a : Fin L →₀ ℕ),
      ((∏ i ∈ S, (MvPolynomial.C (Δ₀ i) +
          ∑ j : Fin L, MvPolynomial.X j * MvPolynomial.C (Δ j i))).coeff a).totalDegree ≤
        #S * D₀ + a.sum (fun j k => k * D j) := by
  classical
  intro S
  induction S using Finset.induction with
  | empty =>
    intro a
    simp only [prod_empty, card_empty, zero_mul, zero_add]
    by_cases ha : a = 0
    · subst ha; simp
    · simp [MvPolynomial.coeff_one, Ne.symm ha]
  | @insert i₀ S hi₀ ih =>
    intro a
    rw [prod_insert hi₀, card_insert_of_notMem hi₀]
    set Q : MvPolynomial (Fin L) (MvPolynomial (Fin n) ℝ) :=
      ∏ i ∈ S, (MvPolynomial.C (Δ₀ i) + ∑ j : Fin L, MvPolynomial.X j * MvPolynomial.C (Δ j i))
    rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, sum_mul, MvPolynomial.coeff_sum]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.coeff_C_mul]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := hD₀ i₀
      have h2 := ih a
      rw [Nat.add_mul, one_mul]
      omega
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      rw [mul_assoc, MvPolynomial.coeff_X_mul']
      split_ifs with hj
      · rw [MvPolynomial.coeff_C_mul]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := hD j i₀
        have h2 := ih (a - Finsupp.single j 1)
        let b : Fin L →₀ ℕ := a - Finsupp.single j 1
        have hsum_sub :
            b.sum (fun l k => k * D l) + D j = a.sum (fun l k => k * D l) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => by simp),
            Finsupp.sum_fintype _ _ (fun _ => by simp)]
          have haj : 1 ≤ a j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
          have h1s := Finset.add_sum_erase Finset.univ (fun l : Fin L => (a l) * D l) (mem_univ j)
          have h2s := Finset.add_sum_erase Finset.univ (fun l : Fin L => (b l) * D l) (mem_univ j)
          have heq_rest :
              ∑ l ∈ Finset.univ.erase j, (b l) * D l = ∑ l ∈ Finset.univ.erase j, (a l) * D l :=
            sum_congr rfl fun l hl => by
              simp [b, Finsupp.tsub_apply, (mem_erase.mp hl).1]
          have hhead : (b j) * D j + D j = a j * D j := by
            simp only [b, Finsupp.tsub_apply, Finsupp.single_eq_same]
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left (D j) haj)]
          omega
        have hb_eq : b.sum (fun l k => k * D l) =
            (a - Finsupp.single j 1).sum (fun l k => k * D l) := rfl
        rw [Nat.add_mul, one_mul]
        omega
      · simp

/-- Univariate dyadic sign-approximating step `S_r(z_i)` at scaled coordinate `(3 / 5) * X_i`. -/
private noncomputable def robustSignStep (n r : ℕ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  Polynomial.aeval (MvPolynomial.C (3 / 5 : ℝ) * MvPolynomial.X i) (majSignPoly (144 * 2 ^ r))

private theorem totalDegree_robustSignStep_le (n r : ℕ) (i : Fin n) :
    (robustSignStep n r i).totalDegree ≤ 289 * 2 ^ r := by
  simp only [robustSignStep]
  rw [Polynomial.as_sum_range' _ (2 * (144 * 2 ^ r) + 2)
    (Nat.lt_succ_of_le (natDegree_majSignPoly_le _))]
  simp only [map_sum, Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  have hm_le : m ≤ 2 * (144 * 2 ^ r) + 1 := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have h1 : (MvPolynomial.C ((majSignPoly (144 * 2 ^ r)).coeff m) *
      (MvPolynomial.C (3 / 5 : ℝ) * MvPolynomial.X i) ^ m).totalDegree ≤ m := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    rw [mul_pow, ← map_pow]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  omega

/-- Pointwise accuracy and telescoping-increment bounds for `robustSignStep` under noise
`|e i| ≤ 2 / 3`. -/
private theorem robustSignStep_eval_bounds {n : ℕ} (x : BitString n) {e : Fin n → ℝ}
    (he : ∀ i, |e i| ≤ 2 / 3) (r : ℕ) (i : Fin n) :
    let y : Fin n → ℝ := fun j => signVal (x j) + e j
    |MvPolynomial.eval y (robustSignStep n r i)| ≤ 1 ∧
      |MvPolynomial.eval y (robustSignStep n r i) - signVal (x i)| ≤ ((1 / 2 : ℝ) ^ 8) ^ (2 ^ r) ∧
      |MvPolynomial.eval y (robustSignStep n (r + 1) i - robustSignStep n r i)| ≤
        2 * ((1 / 2 : ℝ) ^ 4) ^ (2 ^ (r + 1)) := by
  intro y
  let z : ℝ := (3 / 5 : ℝ) * y i
  have hz_le1 : |z| ≤ 1 := by
    have h1 : |y i| ≤ 5 / 3 := by
      calc |y i| ≤ |signVal (x i)| + |e i| := abs_add_le _ _
        _ ≤ 1 + 2 / 3 := by rw [abs_signVal]; linarith [he i]
        _ = 5 / 3 := by norm_num
    rw [show z = (3 / 5 : ℝ) * y i from rfl, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
    linarith
  have hsz_ge : (1 / 5 : ℝ) ≤ signVal (x i) * z := by
    have hprod : signVal (x i) * y i = 1 + signVal (x i) * e i := by
      dsimp only [y]
      rw [mul_add, signVal_mul_self]
    have habs : |signVal (x i) * e i| ≤ 2 / 3 := by
      rw [abs_mul, abs_signVal, one_mul]
      exact he i
    have hrew : signVal (x i) * z = (3 / 5 : ℝ) * (signVal (x i) * y i) := by
      dsimp only [z]
      ring
    linarith [(abs_le.mp habs).1]
  have h24_base : ((24 / 25 : ℝ) ^ 144) ≤ (1 / 2 : ℝ) ^ 8 := by
    have h18 : (24 / 25 : ℝ) ^ 18 ≤ 1 / 2 := by norm_num
    rw [show (144 : ℕ) = 18 * 8 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h18 8
  have hS_eval (m : ℕ) :
      MvPolynomial.eval y (robustSignStep n m i) = (majSignPoly (144 * 2 ^ m)).eval z := by
    simp only [robustSignStep, z, Polynomial.aeval_def, Polynomial.eval_eq_sum_range,
      Polynomial.eval₂_eq_sum_range]
    simp
  have hS_err (m : ℕ) :
      |MvPolynomial.eval y (robustSignStep n m i) - signVal (x i)| ≤
        ((1 / 2 : ℝ) ^ 8) ^ (2 ^ m) := by
    rw [hS_eval]
    have hs : signVal (x i) = 1 ∨ signVal (x i) = -1 := by cases x i <;> simp [signVal]
    have h1 := abs_eval_majSignPoly_sub_sign_le (144 * 2 ^ m) hs hz_le1 (by norm_num) hsz_ge
    rw [show (1 - (1 / 5 : ℝ) ^ 2) = 24 / 25 by norm_num, pow_mul] at h1
    exact h1.trans (pow_le_pow_left₀ (by positivity) h24_base _)
  refine ⟨by rw [hS_eval]; exact abs_eval_majSignPoly_le_one _ hz_le1, hS_err r, ?_⟩
  rw [map_sub]
  have hrew :
      MvPolynomial.eval y (robustSignStep n (r + 1) i) -
        MvPolynomial.eval y (robustSignStep n r i) =
      (MvPolynomial.eval y (robustSignStep n (r + 1) i) - signVal (x i)) -
      (MvPolynomial.eval y (robustSignStep n r i) - signVal (x i)) := by ring
  have hpow_eq : ((1 / 2 : ℝ) ^ 8) ^ (2 ^ r) = ((1 / 2 : ℝ) ^ 4) ^ (2 ^ (r + 1)) := by
    rw [← pow_mul, ← pow_mul, pow_succ]
    congr 1
    ring
  have hpow_le : ((1 / 2 : ℝ) ^ 8) ^ (2 ^ (r + 1)) ≤ ((1 / 2 : ℝ) ^ 8) ^ (2 ^ r) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num)
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  rw [hrew]
  exact (abs_sub _ _).trans (by linarith [hS_err (r + 1), hS_err r, hpow_le, hpow_eq])

/-- Degree bounds for the Sherstov scale-generating polynomial `F_poly` and its weighted-degree-`K`
truncation `∑ a ∈ Keep, F_poly.coeff (toExp a)`. -/
private theorem totalDegree_scaleGen_and_trunc {n d L K : ℕ} (p : BitString n → ℝ) :
    let Δ₀ (i : Fin n) := robustSignStep n 0 i
    let Δ (j : Fin L) (i : Fin n) := robustSignStep n (j.val + 1) i - robustSignStep n j.val i
    let F_poly : MvPolynomial (Fin L) (MvPolynomial (Fin n) ℝ) :=
      MvPolynomial.aeval
        (fun i : Fin n => MvPolynomial.C (Δ₀ i) +
          ∑ j : Fin L, MvPolynomial.X j * MvPolynomial.C (Δ j i))
        (multilinearSignPoly d p)
    let toExp (a : Fin L → Fin (d + 1)) : Fin L →₀ ℕ := ∑ j : Fin L, Finsupp.single j (a j).val
    let Keep := Finset.univ.filter fun a : Fin L → Fin (d + 1) =>
      (∑ j : Fin L, (a j).val ≤ d) ∧ (∑ j : Fin L, (a j).val * 2 ^ (j.val + 1) ≤ K)
    F_poly.totalDegree ≤ d ∧ (∑ a ∈ Keep, F_poly.coeff (toExp a)).totalDegree ≤ 289 * (d + K) := by
  classical
  intro Δ₀ Δ F_poly toExp Keep
  have hΔ₀_deg (i : Fin n) : (Δ₀ i).totalDegree ≤ 289 := by
    simpa [Δ₀] using totalDegree_robustSignStep_le n 0 i
  have hΔ_deg (j : Fin L) (i : Fin n) : (Δ j i).totalDegree ≤ 289 * 2 ^ (j.val + 1) :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (totalDegree_robustSignStep_le n (j.val + 1) i)
      ((totalDegree_robustSignStep_le n j.val i).trans
        (Nat.mul_le_mul_left 289 (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))))
  constructor
  · simp only [F_poly, multilinearSignPoly, map_sum, map_mul, MvPolynomial.aeval_C, map_prod,
      MvPolynomial.aeval_X]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun S hS => ?_)
    have hdeg_i (i : Fin n) :
        (MvPolynomial.C (Δ₀ i) +
          ∑ j : Fin L, MvPolynomial.X j * MvPolynomial.C (Δ j i)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ =>
          (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]))))
    have hC : (algebraMap ℝ (MvPolynomial (Fin L) (MvPolynomial (Fin n) ℝ)) (fourierCoeff p S) *
        ∏ i ∈ S, (MvPolynomial.C (Δ₀ i) +
          ∑ j : Fin L, MvPolynomial.X j * MvPolynomial.C (Δ j i))).totalDegree ≤
        (∏ i ∈ S, (MvPolynomial.C (Δ₀ i) +
          ∑ j : Fin L, MvPolynomial.X j * MvPolynomial.C (Δ j i))).totalDegree := by
      change (MvPolynomial.C (MvPolynomial.C (fourierCoeff p S)) * _).totalDegree ≤ _
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    exact hC.trans (((MvPolynomial.totalDegree_finsetProd S _).trans
      ((sum_le_sum fun i _ => hdeg_i i).trans (by simp))).trans (mem_filter.mp hS).2)
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    have hF_coeff :
        (F_poly.coeff (toExp a)).totalDegree ≤
          d * 289 + (toExp a).sum (fun j m => m * (289 * 2 ^ (j.val + 1))) := by
      simp only [F_poly, multilinearSignPoly, map_sum, map_mul, MvPolynomial.aeval_C, map_prod,
        MvPolynomial.aeval_X, MvPolynomial.coeff_sum]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun S hS => ?_)
      have hC_eq :
          (algebraMap ℝ (MvPolynomial (Fin L) (MvPolynomial (Fin n) ℝ)) (fourierCoeff p S) *
              ∏ i ∈ S, (MvPolynomial.C (Δ₀ i) +
                ∑ j : Fin L, MvPolynomial.X j * MvPolynomial.C (Δ j i))).coeff (toExp a) =
            MvPolynomial.C (fourierCoeff p S) *
              (∏ i ∈ S, (MvPolynomial.C (Δ₀ i) +
                ∑ j : Fin L, MvPolynomial.X j * MvPolynomial.C (Δ j i))).coeff (toExp a) := by
        change (MvPolynomial.C (MvPolynomial.C (fourierCoeff p S)) * _).coeff (toExp a) = _
        rw [MvPolynomial.coeff_C_mul]
      rw [hC_eq]
      refine ((MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add])).trans ?_
      exact (totalDegree_coeff_prod_scale_le Δ₀ Δ 289 (fun j => 289 * 2 ^ (j.val + 1))
        hΔ₀_deg hΔ_deg S (toExp a)).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right 289 (mem_filter.mp hS).2) _)
    have hsum_eq : (toExp a).sum (fun j m => m * (289 * 2 ^ (j.val + 1))) =
        289 * ∑ j : Fin L, (a j).val * 2 ^ (j.val + 1) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), mul_sum]
      exact sum_congr rfl fun j _ => by
        rw [sum_single_apply (fun l => (a l).val) j]
        ring
    have haK := (mem_filter.mp ha).2.2
    rw [hsum_eq] at hF_coeff
    nlinarith

/-- Box bound and dropped-tail bound for the specialized scale polynomial `Fy` in Sherstov's
robust polynomial theorem. -/
private theorem abs_sum_drop_scalePoly_le {d k : ℕ}
    {Fy : MvPolynomial (Fin (d + k + 10)) ℝ} (hFy_deg : Fy.totalDegree ≤ d)
    (hFy_bd : ∀ t : Fin (d + k + 10) → ℝ,
      (∀ j, |t j| ≤ (2 : ℝ) ^ (2 * 2 ^ (j.val + 1))) → |MvPolynomial.eval t Fy| ≤ (2 : ℝ) ^ d) :
    let L := d + k + 10
    let K := 8 * d + 2 * k + 24
    let toExp (a : Fin L → Fin (d + 1)) : Fin L →₀ ℕ := ∑ j : Fin L, Finsupp.single j (a j).val
    let Drop := (Finset.univ.filter fun a : Fin L → Fin (d + 1) =>
      ∑ j : Fin L, (a j).val ≤ d).filter
      fun a => ¬ (∑ j : Fin L, (a j).val * 2 ^ (j.val + 1) ≤ K)
    |∑ a ∈ Drop, Fy.coeff (toExp a)| ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
  intro L K toExp Drop
  let R : Fin L → ℝ := fun j => (2 : ℝ) ^ (2 * 2 ^ (j.val + 1))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm (a : Fin L → Fin (d + 1)) (ha : a ∈ Drop) :
      |Fy.coeff (toExp a)| ≤
        ((2 : ℝ) ^ d * (2 : ℝ) ^ (L + d) * (6 : ℝ) ^ d * (1 / 2 : ℝ) ^ K) *
          ∏ j : Fin L, ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ (a j).val := by
    have hbox := abs_coeff_le_of_abs_eval_le_on_box Fy hFy_deg (fun _ => by positivity)
      (by positivity) hFy_bd (toExp a)
    have hW_gt : K < ∑ j : Fin L, (a j).val * 2 ^ (j.val + 1) :=
      Nat.lt_of_not_ge (mem_filter.mp ha).2
    have hRprod : ∏ j : Fin L, R j ^ (toExp a j) =
        (2 : ℝ) ^ (2 * ∑ j : Fin L, (a j).val * 2 ^ (j.val + 1)) := by
      have hpt (j : Fin L) : R j ^ (toExp a j) = (2 : ℝ) ^ (2 * ((a j).val * 2 ^ (j.val + 1))) := by
        dsimp only [toExp, R]
        rw [sum_single_apply (fun l => (a l).val) j, ← pow_mul]
        congr 1
        ring
      simp_rw [hpt, Finset.prod_pow_eq_pow_sum, mul_sum]
    have hWprod : ∏ j : Fin L, ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ (a j).val =
        ((2 : ℝ) ^ (∑ j : Fin L, (a j).val * 2 ^ (j.val + 1)))⁻¹ := by
      have hpt (j : Fin L) : ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ (a j).val =
          ((2 : ℝ) ^ ((a j).val * 2 ^ (j.val + 1)))⁻¹ := by
        rw [← pow_mul, mul_comm, one_div, inv_pow]
      simp_rw [hpt]
      rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hRprod] at hbox
    rw [hWprod]
    have hdiv := (le_div_iff₀ (by positivity :
      (0 : ℝ) < (2 : ℝ) ^ (2 * ∑ j : Fin L, (a j).val * 2 ^ (j.val + 1)))).mpr hbox
    have h2K : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (∑ j : Fin L, (a j).val * 2 ^ (j.val + 1)) :=
      pow_le_pow_right₀ (by norm_num) hW_gt.le
    calc |Fy.coeff (toExp a)|
        ≤ ((2 : ℝ) ^ d * (2 : ℝ) ^ (L + d) * (6 : ℝ) ^ d) /
            (2 : ℝ) ^ (2 * ∑ j : Fin L, (a j).val * 2 ^ (j.val + 1)) := hdiv
      _ = ((2 : ℝ) ^ d * (2 : ℝ) ^ (L + d) * (6 : ℝ) ^ d) *
            ((2 : ℝ) ^ (∑ j : Fin L, (a j).val * 2 ^ (j.val + 1)))⁻¹ *
            ((2 : ℝ) ^ (∑ j : Fin L, (a j).val * 2 ^ (j.val + 1)))⁻¹ := by
          rw [div_eq_mul_inv, Nat.two_mul (∑ j : Fin L, (a j).val * 2 ^ (j.val + 1)),
            pow_add (2 : ℝ) (∑ j : Fin L, (a j).val * 2 ^ (j.val + 1)), mul_inv]
          ring
      _ ≤ ((2 : ℝ) ^ d * (2 : ℝ) ^ (L + d) * (6 : ℝ) ^ d) * ((2 : ℝ) ^ K)⁻¹ *
            ((2 : ℝ) ^ (∑ j : Fin L, (a j).val * 2 ^ (j.val + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (inv_anti₀ (by positivity) h2K) (by positivity)) (by positivity)
      _ = ((2 : ℝ) ^ d * (2 : ℝ) ^ (L + d) * (6 : ℝ) ^ d * (1 / 2 : ℝ) ^ K) *
            ((2 : ℝ) ^ (∑ j : Fin L, (a j).val * 2 ^ (j.val + 1)))⁻¹ := by
          rw [one_div, inv_pow]
  have h6 : (6 : ℝ) ^ d ≤ (2 : ℝ) ^ (3 * d) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) d
  calc ∑ a ∈ Drop, |Fy.coeff (toExp a)|
      ≤ ((2 : ℝ) ^ d * (2 : ℝ) ^ (L + d) * (6 : ℝ) ^ d * (1 / 2 : ℝ) ^ K) *
          ∑ a ∈ Drop, ∏ j : Fin L, ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ (a j).val := by
        rw [mul_sum]
        exact sum_le_sum hterm
    _ ≤ ((2 : ℝ) ^ d * (2 : ℝ) ^ (L + d) * (6 : ℝ) ^ d * (1 / 2 : ℝ) ^ K) * 2 :=
        mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => prod_nonneg fun _ _ => by positivity).trans
            (sum_weighted_dyadic_pow_le_two L d)) (by positivity)
    _ ≤ ((2 : ℝ) ^ d * (2 : ℝ) ^ (L + d) * (2 : ℝ) ^ (3 * d) * (1 / 2 : ℝ) ^ K) * 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h6 (by positivity)) (by positivity)) (by norm_num)
    _ = (1 / 2 : ℝ) ^ (2 * d + k + 13) := by
        dsimp only [L, K]
        rw [one_div, inv_pow, inv_pow]
        have hnum : (2 : ℝ) ^ d * (2 : ℝ) ^ (d + k + 10 + d) * (2 : ℝ) ^ (3 * d) * 2 =
            (2 : ℝ) ^ (6 * d + k + 11) := by
          rw [← pow_add, ← pow_add, ← pow_succ]
          congr 1
          omega
        have hden : (2 : ℝ) ^ (8 * d + 2 * k + 24) =
            (2 : ℝ) ^ (6 * d + k + 11) * (2 : ℝ) ^ (2 * d + k + 13) := by
          rw [← pow_add]
          congr 1
          omega
        calc (2 : ℝ) ^ d * (2 : ℝ) ^ (d + k + 10 + d) * (2 : ℝ) ^ (3 * d) *
                ((2 : ℝ) ^ (8 * d + 2 * k + 24))⁻¹ * 2
            = ((2 : ℝ) ^ d * (2 : ℝ) ^ (d + k + 10 + d) * (2 : ℝ) ^ (3 * d) * 2) *
                ((2 : ℝ) ^ (8 * d + 2 * k + 24))⁻¹ := by ring
          _ = ((2 : ℝ) ^ (2 * d + k + 13))⁻¹ := by
              rw [hnum, hden, mul_inv]
              field_simp [show (2 : ℝ) ^ (6 * d + k + 11) ≠ 0 by positivity]
    _ ≤ (1 / 2 : ℝ) ^ (k + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := pow_succ' _ _

/-- Box bound for the specialized scale polynomial `Fy` on `∏ j, [-2^(2*2^(j+1)), 2^(2*2^(j+1))]`.
-/
private theorem abs_eval_scalePoly_le_two_pow {n d L : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hbd : ∀ x : BitString n, |p x| ≤ 1)
    (x : BitString n) {e : Fin n → ℝ} (he : ∀ i, |e i| ≤ 2 / 3) (t : Fin L → ℝ)
    (ht : ∀ j, |t j| ≤ (2 : ℝ) ^ (2 * 2 ^ (j.val + 1))) :
    let y : Fin n → ℝ := fun i => signVal (x i) + e i
    let Δ₀ (i : Fin n) := robustSignStep n 0 i
    let Δ (j : Fin L) (i : Fin n) := robustSignStep n (j.val + 1) i - robustSignStep n j.val i
    |MvPolynomial.eval (fun i => MvPolynomial.eval y (Δ₀ i) +
        ∑ j : Fin L, t j * MvPolynomial.eval y (Δ j i)) (multilinearSignPoly d p)| ≤
      (2 : ℝ) ^ d := by
  intro y Δ₀ Δ
  refine abs_eval_multilinearSignPoly_le_two_pow hp hbd fun i => ?_
  have htail : |∑ j : Fin L, t j * MvPolynomial.eval y (Δ j i)| ≤ 1 / 4 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm (j : Fin L) :
        |t j * MvPolynomial.eval y (Δ j i)| ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ j.val := by
      have hstep := (robustSignStep_eval_bounds x he j.val i).2.2
      have h4 : ((1 / 2 : ℝ) ^ 4) ^ (2 ^ (j.val + 1)) =
          ((2 : ℝ) ^ (2 * 2 ^ (j.val + 1)))⁻¹ * ((2 : ℝ) ^ (2 * 2 ^ (j.val + 1)))⁻¹ := by
        rw [← pow_mul, one_div, inv_pow,
          show 4 * 2 ^ (j.val + 1) = 2 * 2 ^ (j.val + 1) + 2 * 2 ^ (j.val + 1) by ring,
          pow_add, mul_inv]
      have hexp : j.val + 4 ≤ 2 * 2 ^ (j.val + 1) := by
        induction j.val with
        | zero => norm_num
        | succ m ih =>
          have : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
          omega
      calc |t j * MvPolynomial.eval y (Δ j i)|
          ≤ (2 : ℝ) ^ (2 * 2 ^ (j.val + 1)) * (2 * ((1 / 2 : ℝ) ^ 4) ^ (2 ^ (j.val + 1))) := by
            rw [abs_mul]
            exact mul_le_mul (ht j) hstep (abs_nonneg _) (by positivity)
        _ = 2 * (1 / 2 : ℝ) ^ (2 * 2 ^ (j.val + 1)) := by
            rw [h4, one_div, inv_pow]
            field_simp [show (2 : ℝ) ^ (2 * 2 ^ (j.val + 1)) ≠ 0 by positivity]
        _ ≤ 2 * (1 / 2 : ℝ) ^ (j.val + 4) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp)
              (by norm_num)
        _ = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ j.val := by
            rw [pow_add]
            norm_num
            ring
    calc ∑ j : Fin L, |t j * MvPolynomial.eval y (Δ j i)|
        ≤ (1 / 8 : ℝ) * ∑ m ∈ range L, (1 / 2 : ℝ) ^ m := by
          rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ => (1 / 2 : ℝ) ^ m) L, mul_sum]
          exact sum_le_sum fun j _ => hterm j
      _ ≤ 1 / 4 := by linarith [sum_geometric_two_le L]
  exact (abs_add_le _ _).trans <| by
    linarith [(robustSignStep_eval_bounds x he 0 i).1, htail]

/-- Splitting `eval 1 Fy` into kept and dropped weighted-degree monomials. -/
private theorem eval_one_eq_keep_add_drop {L d K : ℕ} (Fy : MvPolynomial (Fin L) ℝ)
    (hFy_deg : Fy.totalDegree ≤ d) :
    let toExp (a : Fin L → Fin (d + 1)) : Fin L →₀ ℕ := ∑ j : Fin L, Finsupp.single j (a j).val
    let AllDeg := Finset.univ.filter fun a : Fin L → Fin (d + 1) => ∑ j : Fin L, (a j).val ≤ d
    let Keep := Finset.univ.filter fun a : Fin L → Fin (d + 1) =>
      (∑ j : Fin L, (a j).val ≤ d) ∧ (∑ j : Fin L, (a j).val * 2 ^ (j.val + 1) ≤ K)
    let Drop := AllDeg.filter fun a => ¬ (∑ j : Fin L, (a j).val * 2 ^ (j.val + 1) ≤ K)
    MvPolynomial.eval (fun _ : Fin L => (1 : ℝ)) Fy =
      (∑ a ∈ Keep, Fy.coeff (toExp a)) + ∑ a ∈ Drop, Fy.coeff (toExp a) := by
  classical
  intro toExp AllDeg Keep Drop
  have hinj : Set.InjOn toExp AllDeg := fun a _ b _ h =>
    funext fun j => Fin.ext (by simpa [toExp, sum_single_apply] using DFunLike.congr_fun h j)
  have hsub : Fy.support ⊆ AllDeg.image toExp := fun s hs => by
    have hsd' : ∑ j : Fin L, s j ≤ d := by
      have h := (MvPolynomial.le_totalDegree hs).trans hFy_deg
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    have hsj (j : Fin L) : s j < d + 1 :=
      Nat.lt_succ_of_le ((single_le_sum (f := fun l : Fin L => s l) (fun _ _ => Nat.zero_le _)
        (mem_univ j)).trans hsd')
    refine mem_image.mpr ⟨fun j => ⟨s j, hsj j⟩, mem_filter.mpr ⟨mem_univ _, hsd'⟩,
      Finsupp.ext fun j => by simp only [toExp, sum_single_apply]⟩
  have htotal : MvPolynomial.eval (fun _ : Fin L => (1 : ℝ)) Fy =
      ∑ a ∈ AllDeg, Fy.coeff (toExp a) := by
    rw [Fy.as_sum, map_sum, Finset.sum_subset hsub]
    · rw [Finset.sum_image hinj]
      exact sum_congr rfl fun a _ => by simp [MvPolynomial.eval_monomial]
    · intro s _ hs
      simp [MvPolynomial.notMem_support_iff.mp hs]
  have hKeep_eq : AllDeg.filter (fun a => ∑ j : Fin L, (a j).val * 2 ^ (j.val + 1) ≤ K) = Keep := by
    ext a
    simp [AllDeg, Keep]
  rw [htotal, ← Finset.sum_filter_add_sum_filter_not AllDeg
    (fun a => ∑ j : Fin L, (a j).val * 2 ^ (j.val + 1) ≤ K), hKeep_eq]

/-- **Sherstov's Robust Polynomial Theorem (`±1`-coordinate form)** [Sherstov2013]:
for any `p ∈ lowDegree ℝ (Fin n) d` bounded by `1` on `{0, 1}^n` and any `k : ℕ`, there exists
`P : MvPolynomial (Fin n) ℝ` of total degree `≤ 289 * (9 * d + 2 * k + 24)` such that for every
`x : BitString n` and every noise vector `e : Fin n → ℝ` with `∀ i, |e i| ≤ 2 / 3`,
`|MvPolynomial.eval (fun i => signVal (x i) + e i) P - p x| ≤ (1 / 2) ^ k`. -/
theorem exists_robust_mvPolynomial_sign {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hbd : ∀ x : BitString n, |p x| ≤ 1) (k : ℕ) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ 289 * (9 * d + 2 * k + 24) ∧
      ∀ (x : BitString n) (e : Fin n → ℝ), (∀ i, |e i| ≤ 2 / 3) →
        |MvPolynomial.eval (fun i => signVal (x i) + e i) P - p x| ≤ (1 / 2 : ℝ) ^ k := by
  classical
  let L : ℕ := d + k + 10
  let K : ℕ := 8 * d + 2 * k + 24
  let Δ₀ (i : Fin n) := robustSignStep n 0 i
  let Δ (j : Fin L) (i : Fin n) := robustSignStep n (j.val + 1) i - robustSignStep n j.val i
  let q := multilinearSignPoly d p
  let F_poly : MvPolynomial (Fin L) (MvPolynomial (Fin n) ℝ) :=
    MvPolynomial.aeval
      (fun i : Fin n => MvPolynomial.C (Δ₀ i) +
        ∑ j : Fin L, MvPolynomial.X j * MvPolynomial.C (Δ j i)) q
  let toExp (a : Fin L → Fin (d + 1)) : Fin L →₀ ℕ := ∑ j : Fin L, Finsupp.single j (a j).val
  let AllDeg := Finset.univ.filter fun a : Fin L → Fin (d + 1) => ∑ j : Fin L, (a j).val ≤ d
  let Keep := Finset.univ.filter fun a : Fin L → Fin (d + 1) =>
    (∑ j : Fin L, (a j).val ≤ d) ∧ (∑ j : Fin L, (a j).val * 2 ^ (j.val + 1) ≤ K)
  let P : MvPolynomial (Fin n) ℝ := ∑ a ∈ Keep, F_poly.coeff (toExp a)
  obtain ⟨hFdeg, hPdeg⟩ := totalDegree_scaleGen_and_trunc (L := L) (K := K) (d := d) p
  refine ⟨P, hPdeg.trans (by dsimp only [K]; omega), fun x e he => ?_⟩
  let y : Fin n → ℝ := fun i => signVal (x i) + e i
  let Fy : MvPolynomial (Fin L) ℝ := MvPolynomial.map (MvPolynomial.eval y) F_poly
  have hFy_deg : Fy.totalDegree ≤ d := (totalDegree_map_le _ _).trans hFdeg
  have hFy_eval (t : Fin L → ℝ) :
      MvPolynomial.eval t Fy =
        MvPolynomial.eval (fun i => MvPolynomial.eval y (Δ₀ i) +
            ∑ j : Fin L, t j * MvPolynomial.eval y (Δ j i)) q := by
    simp only [Fy, F_poly, q, multilinearSignPoly, map_sum, map_mul, map_prod,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.eval_C, MvPolynomial.eval_X, map_add]
    exact sum_congr rfl fun S _ => congrArg (· * _) <| by
      change (MvPolynomial.eval t) ((MvPolynomial.map (MvPolynomial.eval y))
        (MvPolynomial.C (MvPolynomial.C (fourierCoeff p S)))) = _
      simp
  have hFy_bd (t : Fin L → ℝ) (ht : ∀ j, |t j| ≤ (2 : ℝ) ^ (2 * 2 ^ (j.val + 1))) :
      |MvPolynomial.eval t Fy| ≤ (2 : ℝ) ^ d := by
    rw [hFy_eval]
    exact abs_eval_scalePoly_le_two_pow hp hbd x he t ht
  have hFy_one : MvPolynomial.eval (fun _ : Fin L => (1 : ℝ)) Fy =
      MvPolynomial.eval (fun i => MvPolynomial.eval y (robustSignStep n L i)) q := by
    rw [hFy_eval]
    refine congrArg (fun v => MvPolynomial.eval v q) (funext fun i => ?_)
    simp only [one_mul, Δ₀, Δ, map_sub]
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ =>
      MvPolynomial.eval y (robustSignStep n (m + 1) i) -
        MvPolynomial.eval y (robustSignStep n m i)) L]
    linarith [Finset.sum_range_sub (fun m => MvPolynomial.eval y (robustSignStep n m i)) L]
  let Drop := AllDeg.filter fun a => ¬ (∑ j : Fin L, (a j).val * 2 ^ (j.val + 1) ≤ K)
  have hFy_sum : MvPolynomial.eval (fun _ : Fin L => (1 : ℝ)) Fy =
      MvPolynomial.eval y P + ∑ a ∈ Drop, Fy.coeff (toExp a) := by
    rw [eval_one_eq_keep_add_drop (K := K) Fy hFy_deg]
    congr 1
    simp only [P, map_sum, Fy, MvPolynomial.coeff_map]
    rfl
  have herr1 : |MvPolynomial.eval (fun i => MvPolynomial.eval y (robustSignStep n L i)) q - p x| ≤
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    have hα_le : ((1 / 2 : ℝ) ^ 8) ^ (2 ^ L) ≤ 1 / 8 :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.one_le_pow L 2 (by omega))).trans
        (by norm_num)
    have hpert := abs_eval_multilinearSignPoly_sub_le hp hbd (by positivity) hα_le
      fun i => (robustSignStep_eval_bounds x he L i).2.1
    have hL_ge : d + k + 10 ≤ 2 ^ L := (Nat.lt_two_pow_self (n := L)).le
    have h1 : ((1 / 2 : ℝ) ^ 8) ^ (2 ^ L) ≤ (1 / 2 : ℝ) ^ (8 * d + 8 * k + 80) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h24 : (24 : ℝ) ^ d ≤ (2 : ℝ) ^ (5 * d) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) d
    refine hpert.trans ?_
    calc 16 * (24 : ℝ) ^ d * ((1 / 2 : ℝ) ^ 8) ^ (2 ^ L)
        ≤ (2 : ℝ) ^ 4 * (2 : ℝ) ^ (5 * d) * (1 / 2 : ℝ) ^ (8 * d + 8 * k + 80) := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h24 (by positivity)) h1
            (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ (3 * d + 8 * k + 76) := by
          have hsplit : (2 : ℝ) ^ (8 * d + 8 * k + 80) =
              (2 : ℝ) ^ (4 + 5 * d) * (2 : ℝ) ^ (3 * d + 8 * k + 76) := by
            rw [← pow_add]
            congr 1
            omega
          rw [← pow_add, one_div, inv_pow, hsplit, mul_inv, inv_pow]
          field_simp [show (2 : ℝ) ^ (4 + 5 * d) ≠ 0 by positivity]
      _ ≤ (1 / 2 : ℝ) ^ (k + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := pow_succ' _ _
  have herr2 : |∑ a ∈ Drop, Fy.coeff (toExp a)| ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
    abs_sum_drop_scalePoly_le hFy_deg hFy_bd
  have htri : MvPolynomial.eval y P - p x =
      (MvPolynomial.eval (fun i => MvPolynomial.eval y (robustSignStep n L i)) q - p x) -
        ∑ a ∈ Drop, Fy.coeff (toExp a) := by linarith [hFy_one, hFy_sum]
  rw [htri]
  linarith [abs_sub
    (MvPolynomial.eval (fun i => MvPolynomial.eval y (robustSignStep n L i)) q - p x)
    (∑ a ∈ Drop, Fy.coeff (toExp a))]

/-- **Sherstov's Robust Polynomial Theorem (`{0, 1}`-cube form)** [Sherstov2013]:
for any `p ∈ lowDegree ℝ (Fin n) d` bounded by `1` on `{0, 1}^n` and any `k : ℕ`, there exists
`P : MvPolynomial (Fin n) ℝ` of total degree `≤ 289 * (9 * d + 2 * k + 24)` such that for every
`x : BitString n` and every noise vector `e : Fin n → ℝ` with `∀ i, |e i| ≤ 1 / 3`,
`|MvPolynomial.eval (fun i => bitVal ℝ (x i) + e i) P - p x| ≤ (1 / 2) ^ k`. -/
theorem exists_robust_mvPolynomial {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hbd : ∀ x : BitString n, |p x| ≤ 1) (k : ℕ) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ 289 * (9 * d + 2 * k + 24) ∧
      ∀ (x : BitString n) (e : Fin n → ℝ), (∀ i, |e i| ≤ 1 / 3) →
        |MvPolynomial.eval (fun i => bitVal ℝ (x i) + e i) P - p x| ≤ (1 / 2 : ℝ) ^ k := by
  obtain ⟨Q, hQdeg, hQerr⟩ := exists_robust_mvPolynomial_sign hp hbd k
  let P : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.aeval (fun i : Fin n => 1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X i) Q
  refine ⟨P, ?_, ?_⟩
  · -- Degree preservation under affine coordinate change `X_i ↦ 1 - 2 X_i`.
    dsimp only [P]
    rw [Q.as_sum, map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    rw [MvPolynomial.aeval_monomial]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
    have hprod :
        (s.prod fun i e => (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X i) ^ e).totalDegree ≤
          s.sum (fun _ e => e) := by
      rw [Finsupp.prod, Finsupp.sum]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => ?_)
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have h1 : (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X i).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
          ((MvPolynomial.totalDegree_mul _ _).trans (by
            rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])))
      nlinarith
    exact hprod.trans ((MvPolynomial.le_totalDegree hs).trans hQdeg)
  · intro x e he
    have heval : MvPolynomial.eval (fun i => bitVal ℝ (x i) + e i) P =
        MvPolynomial.eval (fun i => signVal (x i) + (-2 * e i)) Q := by
      rw [eval_mv_aeval]
      have hfun : (fun i : Fin n => MvPolynomial.eval (fun j => bitVal ℝ (x j) + e j)
          (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X i)) =
          fun i => signVal (x i) + (-2 * e i) := by
        funext i
        simp only [map_sub, map_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          signVal_eq_one_sub_two_mul_bitVal]
        ring
      rw [hfun]
    rw [heval]
    refine hQerr x (fun i => -2 * e i) fun i => ?_
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [he i]

/-- Arbitrary positive error `ε > 0` form of Sherstov's Robust Polynomial Theorem [Sherstov2013]. -/
theorem exists_robust_mvPolynomial_eps {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hbd : ∀ x : BitString n, |p x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ 289 * (9 * d + 2 * Nat.clog 2 ⌈ε⁻¹⌉₊ + 24) ∧
      ∀ (x : BitString n) (e : Fin n → ℝ), (∀ i, |e i| ≤ 1 / 3) →
        |MvPolynomial.eval (fun i => bitVal ℝ (x i) + e i) P - p x| ≤ ε := by
  let k : ℕ := Nat.clog 2 ⌈ε⁻¹⌉₊
  obtain ⟨P, hdeg, herr⟩ := exists_robust_mvPolynomial hp hbd k
  refine ⟨P, hdeg, fun x e he => (herr x e he).trans ?_⟩
  have hceil : ε⁻¹ ≤ (⌈ε⁻¹⌉₊ : ℝ) := Nat.le_ceil ε⁻¹
  have hpow : (⌈ε⁻¹⌉₊ : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ⌈ε⁻¹⌉₊
  have hinv : ε⁻¹ ≤ (2 : ℝ) ^ k := hceil.trans hpow
  rw [one_div, inv_pow]
  exact (inv_le_comm₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hε).mpr hinv

end Cslib.BitString

/-! ### Section 5: Applications to Canonical `Cslib.QueryComplexity.approxDegree` -/

namespace Cslib.QueryComplexity

open Finset BitString Polynomial
open scoped BigOperators NNReal

/-- Evaluating a polynomial `P : MvPolynomial (Fin m) ℝ` of total degree `≤ D` at `m` functions
`q_j ∈ lowDegree ℝ (Fin n) d_g` produces a function in `lowDegree ℝ (Fin n) (D * d_g)`. -/
private theorem eval_mvPoly_mem_lowDegree {m n D d_g : ℕ}
    (P : MvPolynomial (Fin m) ℝ) (hP : P.totalDegree ≤ D)
    (q : Fin m → BitString n → ℝ) (hq : ∀ j, q j ∈ lowDegree ℝ (Fin n) d_g) :
    (fun x : BitString n => MvPolynomial.eval (fun j => q j x) P) ∈
      lowDegree ℝ (Fin n) (D * d_g) := by
  have hrew : (fun x : BitString n => MvPolynomial.eval (fun j => q j x) P) =
      ∑ s ∈ P.support, (P.coeff s) •
        fun x : BitString n => ∏ j ∈ s.support, (q j x) ^ s j := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [P.as_sum, map_sum]
    refine sum_congr rfl fun s _ => by rw [MvPolynomial.eval_monomial, Finsupp.prod]
  rw [hrew]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
  have hsum_le : s.sum (fun _ e => e) ≤ D := (MvPolynomial.le_totalDegree hs).trans hP
  have hprod_mem :
      (fun x : BitString n => ∏ j ∈ s.support, (q j x) ^ s j) ∈
        lowDegree ℝ (Fin n) ((∑ j ∈ s.support, s j) * d_g) := by
    classical
    induction s.support using Finset.induction with
    | empty =>
      simp only [prod_empty, sum_empty, zero_mul]
      exact one_mem_lowDegree (R := ℝ) (ι := Fin n) 0
    | @insert j t hj ih =>
      rw [sum_insert hj, add_mul]
      have hfn : (fun x : BitString n => ∏ i ∈ insert j t, q i x ^ s i) =
          (fun x => q j x ^ s j) * (fun x => ∏ i ∈ t, q i x ^ s i) := by
        funext x; simp [prod_insert hj]
      rw [hfn]
      exact mul_mem_lowDegree (pow_mem_lowDegree (hq j) (s j)) ih
  exact lowDegree_mono (Nat.mul_le_mul_right d_g hsum_le) hprod_mem

/-- **Univariate polynomial error reduction for `approxDegree`**:
boosting constant error `1 / 3` to `2 ^ (-k)` increases degree by at most `36 * k + 1`, with the
approximating polynomial taking values in `[0, 1]` everywhere on the cube. -/
private theorem exists_mem_lowDegree_zero_one_pow_half {n : ℕ} (f : BooleanFunction n) (k : ℕ) :
    ∃ p ∈ lowDegree ℝ (Fin n) ((36 * k + 1) * approxDegree (1 / 3) f),
      (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧
      ∀ x, |p x - bitVal ℝ (f x)| ≤ (1 / 2 : ℝ) ^ k := by
  obtain ⟨q, hq_deg, hq_err⟩ := exists_mem_lowDegree_approxDegree (ε := 1 / 3) (f := f)
  let m : ℕ := 18 * k
  let R : ℝ[X] := (C (1 / 2 : ℝ)) * (1 + (majSignPoly m).comp (C (3 / 5 : ℝ) * (C 2 * X - 1)))
  let p : BitString n → ℝ := fun x => R.eval (q x)
  have hR_deg : R.natDegree ≤ 36 * k + 1 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_))
    refine Polynomial.natDegree_comp_le.trans ?_
    have hlin : (C (3 / 5 : ℝ) * (C 2 * X - 1)).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp)))
    have hm := natDegree_majSignPoly_le m
    have hmul : (majSignPoly m).natDegree * (C (3 / 5 : ℝ) * (C 2 * X - 1)).natDegree ≤
        (2 * m + 1) * 1 := Nat.mul_le_mul hm hlin
    exact hmul.trans (by dsimp only [m]; omega)
  have hp_deg : p ∈ lowDegree ℝ (Fin n) ((36 * k + 1) * approxDegree (1 / 3) f) := by
    have hp_eq : p = fun x => ∑ r ∈ range (36 * k + 2), R.coeff r * (q x) ^ r := by
      funext x
      change R.eval (q x) = _
      conv_lhs => rw [Polynomial.as_sum_range' R (36 * k + 2) (Nat.lt_succ_of_le hR_deg)]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine sum_congr rfl fun r _ => by simp [Polynomial.C_mul_X_pow_eq_monomial.symm]
    rw [hp_eq]
    have hsum : (fun x : BitString n => ∑ r ∈ range (36 * k + 2), R.coeff r * q x ^ r) =
        ∑ r ∈ range (36 * k + 2), (R.coeff r) • (q ^ r) := by
      funext x; simp [Finset.sum_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ ?_
    exact lowDegree_mono (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (mem_range.mp hr)))
      (pow_mem_lowDegree hq_deg r)
  have hlin_bd (x : BitString n) :
      let z := (3 / 5 : ℝ) * (2 * q x - 1)
      let s := 2 * bitVal ℝ (f x) - 1
      (s = 1 ∨ s = -1) ∧ |z| ≤ 1 ∧ (1 / 5 : ℝ) ≤ s * z := by
    intro z s
    have hqe : |q x - bitVal ℝ (f x)| ≤ 1 / 3 := by
      simpa using hq_err x
    have hs : s = 1 ∨ s = -1 := by
      dsimp only [s]; cases f x <;> norm_num [bitVal]
    have hz1 : |z| ≤ 1 := by
      have h1 : |2 * q x - 1| ≤ 5 / 3 := by
        have hrew : 2 * q x - 1 = s + 2 * (q x - bitVal ℝ (f x)) := by dsimp only [s]; ring
        rw [hrew]
        have hs1 : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
        calc |s + 2 * (q x - bitVal ℝ (f x))|
            ≤ |s| + |2 * (q x - bitVal ℝ (f x))| := abs_add_le _ _
          _ = 1 + 2 * |q x - bitVal ℝ (f x)| := by
              rw [hs1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 5 / 3 := by linarith
      dsimp only [z]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
      linarith
    have hsz : (1 / 5 : ℝ) ≤ s * z := by
      have hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
      have hs1 : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
      have h1 : (1 / 3 : ℝ) ≤ s * (2 * q x - 1) := by
        have hrew : s * (2 * q x - 1) = 1 + 2 * (s * (q x - bitVal ℝ (f x))) := by
          have : 2 * q x - 1 = s + 2 * (q x - bitVal ℝ (f x)) := by dsimp only [s]; ring
          rw [this, mul_add, hss]; ring
        have habs : |s * (q x - bitVal ℝ (f x))| ≤ 1 / 3 := by rw [abs_mul, hs1, one_mul]; exact hqe
        linarith [(abs_le.mp habs).1]
      dsimp only [z]
      linarith
    exact ⟨hs, hz1, hsz⟩
  refine ⟨p, hp_deg, fun x => ?_, fun x => ?_⟩
  · obtain ⟨_, hz1, _⟩ := hlin_bd x
    have hS1 := abs_eval_majSignPoly_le_one m hz1
    have hp_eq : p x = (1 / 2 : ℝ) * (1 + (majSignPoly m).eval ((3 / 5 : ℝ) * (2 * q x - 1))) := by
      simp only [p, R, eval_mul, eval_C, eval_add, eval_one, eval_comp, eval_sub, eval_X]
    rw [hp_eq]
    have h' := abs_le.mp hS1
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hs, hz1, hsz⟩ := hlin_bd x
    have hSerr := abs_eval_majSignPoly_sub_sign_le m hs hz1 (by norm_num) hsz
    have h24 : (1 - (1 / 5 : ℝ) ^ 2) ^ m ≤ (1 / 2 : ℝ) ^ k := by
      have h1 : (1 - (1 / 5 : ℝ) ^ 2) = 24 / 25 := by norm_num
      have h18 : (24 / 25 : ℝ) ^ 18 ≤ 1 / 2 := by norm_num
      rw [h1, show m = 18 * k from rfl, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h18 k
    have hp_eq : p x - bitVal ℝ (f x) =
        (1 / 2 : ℝ) * ((majSignPoly m).eval ((3 / 5 : ℝ) * (2 * q x - 1)) -
          (2 * bitVal ℝ (f x) - 1)) := by
      simp only [p, R, eval_mul, eval_C, eval_add, eval_one, eval_comp, eval_sub, eval_X]; ring
    rw [hp_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hcomb := hSerr.trans h24
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    linarith

/-- Error reduction for canonical `QueryComplexity.approxDegree`:
`approxDegree (2 ^ (-k)) f ≤ (36 * k + 1) * approxDegree (1 / 3) f`. -/
theorem approxDegree_pow_half_le {n : ℕ} (f : BooleanFunction n) (k : ℕ) :
    approxDegree ⟨(1 / 2 : ℝ) ^ k, by positivity⟩ f ≤ (36 * k + 1) * approxDegree (1 / 3) f := by
  obtain ⟨p, hp_deg, _, hp_err⟩ := exists_mem_lowDegree_zero_one_pow_half f k
  exact approxDegree_le_of_mem_lowDegree hp_deg hp_err

/-- **Sherstov's Log-Free Approximate-Degree Composition Theorem (`1 / 3` error)** [Sherstov2013]:
for any outer function `f : BooleanFunction m` and inner functions `g : Fin m → BooleanFunction n`
with `∀ j, approxDegree (1 / 3) (g j) ≤ d_g`,
`approxDegree (1 / 3) (f ∘ g) ≤ 289 * (9 * (109 * approxDegree (1 / 3) f) + 30) * d_g`
(`O(approxDegree (1 / 3) f · d_g)` with zero logarithmic overhead). -/
theorem approxDegree_comp_le {m n d_g : ℕ} (f : BooleanFunction m)
    (g : Fin m → BooleanFunction n) (hg : ∀ j, approxDegree (1 / 3) (g j) ≤ d_g) :
    approxDegree (1 / 3) (fun x : BitString n => f fun j => g j x) ≤
      289 * (9 * (109 * approxDegree (1 / 3) f) + 30) * d_g := by
  -- Boost `f` once to error `1 / 8` (`k = 3`, values in `[0, 1]`, degree `≤ 109 * adeg_{1/3}(f)`).
  obtain ⟨pf, hpf_deg, hpf_01, hpf_err⟩ := exists_mem_lowDegree_zero_one_pow_half f 3
  have hpf_bd (u : BitString m) : |pf u| ≤ 1 := by
    rw [abs_of_nonneg (hpf_01 u).1]; exact (hpf_01 u).2
  -- Robustify `pf` to noise error `1 / 8` (`k = 3`, total degree `≤ 289 * (9 * d_f' + 30)`).
  obtain ⟨P, hP_deg, hP_err⟩ := exists_robust_mvPolynomial hpf_deg hpf_bd 3
  -- Pick degree-`≤ d_g` `1 / 3`-approximators `q_j` for each inner `g_j`.
  have hq_ex (j : Fin m) : ∃ q ∈ lowDegree ℝ (Fin n) d_g,
      ∀ x : BitString n, |q x - bitVal ℝ (g j x)| ≤ 1 / 3 := by
    obtain ⟨q, hq_deg, hq_err⟩ := exists_mem_lowDegree_approxDegree (ε := 1 / 3) (f := g j)
    exact ⟨q, lowDegree_mono (hg j) hq_deg, fun x => by simpa using hq_err x⟩
  choose q hq_deg hq_err using hq_ex
  have hcomp_deg :
      (fun x : BitString n => MvPolynomial.eval (fun j => q j x) P) ∈
        lowDegree ℝ (Fin n) (289 * (9 * (109 * approxDegree (1 / 3) f) + 30) * d_g) :=
    eval_mvPoly_mem_lowDegree P (by simpa using hP_deg) q hq_deg
  refine approxDegree_le_of_mem_lowDegree hcomp_deg fun x => ?_
  let u : BitString m := fun j => g j x
  let e : Fin m → ℝ := fun j => q j x - bitVal ℝ (g j x)
  have hq_eq : (fun j => q j x) = fun j => bitVal ℝ (u j) + e j := by
    funext j; dsimp only [u, e]; ring
  rw [hq_eq]
  have h1 := hP_err u e (fun j => hq_err j x)
  have h2 := hpf_err u
  have htri : |MvPolynomial.eval (fun j => bitVal ℝ (u j) + e j) P - bitVal ℝ (f u)| ≤
      |MvPolynomial.eval (fun j => bitVal ℝ (u j) + e j) P - pf u| +
      |pf u - bitVal ℝ (f u)| := by
    have hrew : MvPolynomial.eval (fun j => bitVal ℝ (u j) + e j) P - bitVal ℝ (f u) =
        (MvPolynomial.eval (fun j => bitVal ℝ (u j) + e j) P - pf u) +
        (pf u - bitVal ℝ (f u)) := by ring
    rw [hrew]; exact abs_add_le _ _
  have hnum : ((1 / 2 : ℝ) ^ 3) + ((1 / 2 : ℝ) ^ 3) ≤ ((1 / 3 : ℝ≥0) : ℝ) := by norm_num
  exact htri.trans (by linarith)

/-- **Arbitrary-error `2 ^ (-k)` log-free composition theorem** [Sherstov2013]:
`approxDegree (2 ^ (-k)) (f ∘ g) ≤`
`289 * (9 * approxDegree (2 ^ (-(k + 1))) f + 2 * k + 28) * d_g`. -/
theorem approxDegree_comp_pow_half_le {m n d_g : ℕ} (f : BooleanFunction m)
    (g : Fin m → BooleanFunction n) (hg : ∀ j, approxDegree (1 / 3) (g j) ≤ d_g) (k : ℕ) :
    approxDegree ⟨(1 / 2 : ℝ) ^ k, by positivity⟩ (fun x : BitString n => f fun j => g j x) ≤
      289 * (9 * approxDegree ⟨(1 / 2 : ℝ) ^ (k + 1), by positivity⟩ f + 2 * k + 28) * d_g := by
  obtain ⟨pf, hpf_deg, hpf_err⟩ :=
    exists_mem_lowDegree_approxDegree (ε := ⟨(1 / 2 : ℝ) ^ (k + 1), by positivity⟩) (f := f)
  -- Scale `pf / 2` so `|pf u / 2| ≤ 1` on `{0, 1}^m`, and robustify to `2 ^ (-(k + 2))`.
  have hpf2_deg : ((1 / 2 : ℝ) • pf) ∈
      lowDegree ℝ (Fin m) (approxDegree ⟨(1 / 2 : ℝ) ^ (k + 1), by positivity⟩ f) :=
    Submodule.smul_mem _ _ hpf_deg
  have hpf2_bd (u : BitString m) : |((1 / 2 : ℝ) • pf) u| ≤ 1 := by
    have hbit : |bitVal ℝ (f u)| ≤ 1 := by cases f u <;> norm_num [bitVal]
    have herr : |pf u - bitVal ℝ (f u)| ≤ 1 :=
      (hpf_err u).trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hpf_le2 : |pf u| ≤ 2 := by
      have hrew : pf u = (pf u - bitVal ℝ (f u)) + bitVal ℝ (f u) := by ring
      rw [hrew]; exact (abs_add_le _ _).trans (by linarith)
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  obtain ⟨P, hP_deg, hP_err⟩ := exists_robust_mvPolynomial hpf2_deg hpf2_bd (k + 2)
  let P2 : MvPolynomial (Fin m) ℝ := MvPolynomial.C 2 * P
  have hP2_deg : P2.totalDegree ≤
      289 * (9 * approxDegree ⟨(1 / 2 : ℝ) ^ (k + 1), by positivity⟩ f + 2 * k + 28) := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    exact hP_deg.trans (by omega)
  have hq_ex (j : Fin m) : ∃ q ∈ lowDegree ℝ (Fin n) d_g,
      ∀ x : BitString n, |q x - bitVal ℝ (g j x)| ≤ 1 / 3 := by
    obtain ⟨q, hq_deg, hq_err⟩ := exists_mem_lowDegree_approxDegree (ε := 1 / 3) (f := g j)
    exact ⟨q, lowDegree_mono (hg j) hq_deg, fun x => by simpa using hq_err x⟩
  choose q hq_deg hq_err using hq_ex
  refine approxDegree_le_of_mem_lowDegree
    (eval_mvPoly_mem_lowDegree P2 hP2_deg q hq_deg) fun x => ?_
  let u : BitString m := fun j => g j x
  let e : Fin m → ℝ := fun j => q j x - bitVal ℝ (g j x)
  have hq_eq : (fun j => q j x) = fun j => bitVal ℝ (u j) + e j := by
    funext j; dsimp only [u, e]; ring
  rw [hq_eq]
  have h1 : |MvPolynomial.eval (fun j => bitVal ℝ (u j) + e j) P2 - pf u| ≤
      (1 / 2 : ℝ) ^ (k + 1) := by
    have hrew : MvPolynomial.eval (fun j => bitVal ℝ (u j) + e j) P2 - pf u =
        2 * (MvPolynomial.eval (fun j => bitVal ℝ (u j) + e j) P - ((1 / 2 : ℝ) • pf) u) := by
      simp only [P2, map_mul, MvPolynomial.eval_C, Pi.smul_apply, smul_eq_mul]; ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 := hP_err u e (fun j => hq_err j x)
    have hpow : 2 * (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ']; ring
    linarith
  have h2 : |pf u - bitVal ℝ (f u)| ≤ (1 / 2 : ℝ) ^ (k + 1) := hpf_err u
  have htri : |MvPolynomial.eval (fun j => bitVal ℝ (u j) + e j) P2 - bitVal ℝ (f u)| ≤
      |MvPolynomial.eval (fun j => bitVal ℝ (u j) + e j) P2 - pf u| +
      |pf u - bitVal ℝ (f u)| := by
    have hrew : MvPolynomial.eval (fun j => bitVal ℝ (u j) + e j) P2 - bitVal ℝ (f u) =
        (MvPolynomial.eval (fun j => bitVal ℝ (u j) + e j) P2 - pf u) +
        (pf u - bitVal ℝ (f u)) := by ring
    rw [hrew]; exact abs_add_le _ _
  have hsum : (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by
    rw [pow_succ']; ring
  change |MvPolynomial.eval (fun j => bitVal ℝ (u j) + e j) P2 - bitVal ℝ (f u)| ≤ (1 / 2 : ℝ) ^ k
  linarith

/-- Exact-outer log-free composition: for exact degree `degree f` and inner `1/3`-approximate
degree `≤ d_g`, `approxDegree (2 ^ (-k)) (f ∘ g) ≤ 289 * (9 * degree f + 2 * k + 24) * d_g`. -/
theorem approxDegree_comp_pow_half_le_degree {m n d_g : ℕ} (f : BooleanFunction m)
    (g : Fin m → BooleanFunction n) (hg : ∀ j, approxDegree (1 / 3) (g j) ≤ d_g) (k : ℕ) :
    approxDegree ⟨(1 / 2 : ℝ) ^ k, by positivity⟩ (fun x : BitString n => f fun j => g j x) ≤
      289 * (9 * degree f + 2 * k + 24) * d_g := by
  have hpf_deg : (fun u => bitVal ℝ (f u)) ∈ lowDegree ℝ (Fin m) (degree f) :=
    degree_le_iff_mem_lowDegree.mp le_rfl
  have hpf_bd (u : BitString m) : |bitVal ℝ (f u)| ≤ 1 := by cases f u <;> norm_num [bitVal]
  obtain ⟨P, hP_deg, hP_err⟩ := exists_robust_mvPolynomial hpf_deg hpf_bd k
  have hq_ex (j : Fin m) : ∃ q ∈ lowDegree ℝ (Fin n) d_g,
      ∀ x : BitString n, |q x - bitVal ℝ (g j x)| ≤ 1 / 3 := by
    obtain ⟨q, hq_deg, hq_err⟩ := exists_mem_lowDegree_approxDegree (ε := 1 / 3) (f := g j)
    exact ⟨q, lowDegree_mono (hg j) hq_deg, fun x => by simpa using hq_err x⟩
  choose q hq_deg hq_err using hq_ex
  refine approxDegree_le_of_mem_lowDegree (eval_mvPoly_mem_lowDegree P hP_deg q hq_deg) fun x => ?_
  let u : BitString m := fun j => g j x
  let e : Fin m → ℝ := fun j => q j x - bitVal ℝ (g j x)
  have hq_eq : (fun j => q j x) = fun j => bitVal ℝ (u j) + e j := by
    funext j; dsimp only [u, e]; ring
  rw [hq_eq]
  exact hP_err u e (fun j => hq_err j x)

/-- Negating every input bit preserves `approxDegree`. -/
theorem approxDegree_comp_not {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) :
    approxDegree ε (fun x => f fun i => !x i) = approxDegree ε f := by
  have key (g : BooleanFunction n) :
      approxDegree ε (fun x => g fun i => !x i) ≤ approxDegree ε g := by
    obtain ⟨p, hp, hpg⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := g)
    exact approxDegree_le_of_mem_lowDegree (comp_not_mem_lowDegree hp) fun x => hpg (fun i => !x i)
  refine le_antisymm (key f) ?_
  simpa only [Bool.not_not] using key (fun x => f fun i => !x i)

/-- Reindexing inputs via a function `φ : Fin n → Fin N` does not increase `approxDegree`. -/
theorem approxDegree_comp_reindex {n N : ℕ} (ε : ℝ≥0) (f : BooleanFunction n)
    (φ : Fin n → Fin N) :
    approxDegree ε (fun x : BitString N => f fun i => x (φ i)) ≤ approxDegree ε f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  have hp_comp : (fun x : BitString N => p fun i => x (φ i)) ∈
      lowDegree ℝ (Fin N) (approxDegree ε f) := by
    have hle : lowDegree ℝ (Fin n) (approxDegree ε f) ≤
        (lowDegree ℝ (Fin N) (approxDegree ε f)).comap
          (LinearMap.funLeft ℝ ℝ fun (x : BitString N) i => x (φ i)) := by
      rw [lowDegree, Submodule.span_le]
      rintro _ ⟨S, hS, rfl⟩
      change (fun x : BitString N => BitString.monomial ℝ S fun i => x (φ i)) ∈
        lowDegree ℝ (Fin N) (approxDegree ε f)
      have hmon : (fun x : BitString N => BitString.monomial ℝ S fun i => x (φ i)) =
          ∏ i ∈ S, fun x : BitString N => bitVal ℝ (x (φ i)) := by
        funext x; simp [BitString.monomial]
      rw [hmon]
      exact lowDegree_mono (by simpa using hS)
        (prod_mem_lowDegree S (a := 1) fun i _ => bitVal_mem_lowDegree (φ i))
    exact hle hp
  exact approxDegree_le_of_mem_lowDegree hp_comp fun x => hpf fun i => x (φ i)

/-- Conjunction `AND_m = threshold m m` has approximate degree `≤ ⌊√(2 m)⌋ + 1`. -/
theorem approxDegree_threshold_self_le_sqrt (m : ℕ) :
    approxDegree (1 / 3) (threshold m m) ≤ Nat.sqrt (2 * m) + 1 := by
  have hdemorgan : threshold m m = fun x => !(threshold m 1 fun i => !x i) := by
    funext x
    refine Bool.eq_iff_iff.mpr ?_
    rw [threshold_apply, threshold_apply, Bool.not_eq_true', decide_eq_true_iff,
      decide_eq_false_iff_not, weight, weight]
    constructor
    · intro hm h1
      obtain ⟨i₀, hi₀⟩ := card_pos.mp h1
      have hfalse : x i₀ ≠ true := by
        have := (mem_filter.mp hi₀).2
        cases h : x i₀ <;> simp_all
      have hss : Finset.univ.filter (fun i : Fin m => x i = true) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (filter_subset _ _)]
        exact ⟨i₀, mem_univ _, by simp [hfalse]⟩
      have hlt : #{i : Fin m | x i = true} < m := by simpa using card_lt_card hss
      omega
    · intro hnot
      have h0 : #{i : Fin m | (!x i) = true} = 0 := by omega
      have hall : ∀ i : Fin m, x i = true := by
        intro i
        by_contra hne
        have hpos : 0 < #{j : Fin m | (!x j) = true} :=
          card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by cases hx : x i <;> simp_all⟩⟩
        omega
      have hcard : #{i : Fin m | x i = true} = m := by simp [hall]
      omega
  rw [hdemorgan, approxDegree_not, approxDegree_comp_not]
  exact approxDegree_threshold_one_right_le_sqrt

/-- **Optimal `O(√(m · n))` approximate degree for `AND_m ∘ OR_n`** [Sherstov2013]:
composing `approxDegree_comp_le` with `approxDegree_threshold_one_right_le_sqrt` eliminates the
logarithmic factor of naive composition. -/
theorem approxDegree_andOfOr_le_sqrt (m n : ℕ) :
    approxDegree (1 / 3)
        (fun x : BitString (m * n) =>
          threshold m m fun j : Fin m =>
            threshold n 1 fun i : Fin n => x (finProdFinEquiv (j, i))) ≤
      289 * (9 * (109 * (Nat.sqrt (2 * m) + 1)) + 30) * (Nat.sqrt (2 * n) + 1) := by
  have hcomp := approxDegree_comp_le (threshold m m)
    (fun j : Fin m => fun x : BitString (m * n) =>
      threshold n 1 fun i : Fin n => x (finProdFinEquiv (j, i)))
    (d_g := Nat.sqrt (2 * n) + 1) fun j =>
      (approxDegree_comp_reindex (1 / 3) (threshold n 1) (fun i => finProdFinEquiv (j, i))).trans
        approxDegree_threshold_one_right_le_sqrt
  exact hcomp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (approxDegree_threshold_self_le_sqrt m))) _)))

/-- **Optimal `O(√(s · w))` approximate degree for canonical `Cslib.BitString.tribes w s`**
[Sherstov2013]: `OR_s ∘ AND_w` has `1/3`-approximate degree `O(√(s · w))`. -/
theorem approxDegree_tribes_le_sqrt (w s : ℕ) :
    approxDegree (1 / 3) (tribes w s) ≤
      289 * (9 * (109 * (Nat.sqrt (2 * s) + 1)) + 30) * (Nat.sqrt (2 * w) + 1) := by
  have htribes : tribes w s = fun x : BitString (s * w) =>
      threshold s 1 fun j : Fin s =>
        threshold w w fun i : Fin w => x (finProdFinEquiv (j, i)) := by
    funext x
    refine Bool.eq_iff_iff.mpr ?_
    rw [tribes_eq_true_iff, threshold_apply, decide_eq_true_iff, weight]
    constructor
    · rintro ⟨j, hj⟩
      refine card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [threshold_apply, decide_eq_true_iff, weight]
      have hcard : #{i : Fin w | x (finProdFinEquiv (j, i)) = true} = w := by simp [hj]
      omega
    · intro hpos
      obtain ⟨j, hj⟩ := card_pos.mp hpos
      have hth := (mem_filter.mp hj).2
      rw [threshold_apply, decide_eq_true_iff, weight] at hth
      refine ⟨j, fun i => ?_⟩
      by_contra hne
      have hss : Finset.univ.filter (fun k : Fin w => x (finProdFinEquiv (j, k)) = true) ⊂
          Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (filter_subset _ _)]
        exact ⟨i, mem_univ _, by simp [hne]⟩
      have hlt : #{k : Fin w | x (finProdFinEquiv (j, k)) = true} < w := by
        simpa using card_lt_card hss
      omega
  rw [htribes]
  have hcomp := approxDegree_comp_le (threshold s 1)
    (fun j : Fin s => fun x : BitString (s * w) =>
      threshold w w fun i : Fin w => x (finProdFinEquiv (j, i)))
    (d_g := Nat.sqrt (2 * w) + 1) fun j =>
      (approxDegree_comp_reindex (1 / 3) (threshold w w) (fun i => finProdFinEquiv (j, i))).trans
        (approxDegree_threshold_self_le_sqrt w)
  exact hcomp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ approxDegree_threshold_one_right_le_sqrt)) _)))

end Cslib.QueryComplexity
