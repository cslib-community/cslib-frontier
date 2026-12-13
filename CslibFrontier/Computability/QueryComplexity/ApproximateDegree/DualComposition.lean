/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Philipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.PatternMatrix
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.DualComposition.Barycentric
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.DualComposition.Operator
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual-Polynomial Block Composition and Optimal Approximate Degree Lower Bounds for `AND_m ∘ OR_n`

This module formalizes the dual-polynomial block-composition method of
[Bun and Thaler, Section 3.2][BunThaler2015] (proving the tight `Ω(√(m · n))` lower bound of
[Sherstov, Theorems 1.1 and 3.1][Sherstov2013AndOr] and
[Bun and Thaler, Theorem 2 (lower bound)][BunThaler2015]),
together with an explicit closed-form symmetrized barycentric dual polynomial for `OR_n` and
`AND_n` on the quadratic grid of [Bun and Thaler, Section 4.6, Proposition 14][BunThaler2015]
(extending [Špalek, Section 3][Spalek2008]), directly over the canonical interfaces
`Cslib.QueryComplexity.approxDegree`, `Cslib.Communication.IsDualPoly`,
`Cslib.Communication.IsApproxByDegree`, `Cslib.BitString.lowDegree`, `Cslib.BitString.tribes`,
and `Cslib.BitString.threshold`.

Note on proof method vs. [Sherstov2013AndOr]: Sherstov (Section 3, Theorem 3.1, p. 657) derives
`deg_{1/3}(AND_m ∘ OR_n) = Ω(√(m · n))` via a primal-dual linear operator `L` built from a
one-sided dual polynomial for `OR_n` (Theorem 2.3, p. 657), whereas Bun and Thaler (Section 3.2,
pp. 5–7; Remark 6, p. 7) construct a purely dual composed witness `Ψ ★ ψ`. This module follows
Bun and Thaler's purely dual block-composition construction, yielding both explicit constructive
dual witnesses and the tight `Ω(√(m · n))` lower bounds.

1. **Canonical bridge between `QueryComplexity.approxDegree` and `Communication.IsDualPoly`**
   ([Sherstov, Fact 2.1][Sherstov2013AndOr],
   [Bun and Thaler, Section 2.1, Theorem 1][BunThaler2015],
   [Špalek, Section 2.2, Theorem 1][Spalek2008]):
   - `approxDegree_le_iff_isApproxByDegree`: `approxDegree ε f ≤ d ↔ IsApproxByDegree d (2 * ε) f`.
   - `lt_approxDegree_of_isDualPoly` and `exists_isDualPoly_of_lt_approxDegree`: weak and strong LP
     duality directly connecting `Cslib.Communication.IsDualPoly` (`PatternMatrix.lean`) to
     `Cslib.QueryComplexity.approxDegree`.
2. **Dual block-composition operator (`dualComp Ψ ψ`, denoted `Ψ ★ ψ`)**
   (re-exported from `DualComposition.Operator`):
   `sum_abs_dualComp`, `fourierCoeff_dualComp_eq_zero`, `isDualPoly_dualComp_and`, and
   `isDualPoly_dualComp_or`.
3. **Explicit closed-form symmetrized dual polynomial for `OR_n` and `AND_n`**
   (re-exported from `DualComposition.Barycentric`):
   `orDualPoly`, `andDualPoly`, `isDualPoly_orDualPoly`, `isDualPoly_andDualPoly`, together with
   explicit composed witnesses `isDualPoly_dualComp_andOfOr_explicit` and
   `isDualPoly_dualComp_tribes_explicit` for `AND_m ∘ OR_n` and `BitString.tribes w s` without
   Hahn–Banach ([Bun and Thaler, Remark 6][BunThaler2015]).
4. **Tight `Ω(√(m · n))` approximate-degree lower bounds on canonical `approxDegree`**
   ([Sherstov, Theorems 1.1 and 3.1][Sherstov2013AndOr],
   [Bun and Thaler, Section 3, Theorem 2][BunThaler2015]):
   - `mul_le_two_hundred_mul_approxDegree_andOfOr_sq`: for all `m n : ℕ`,
     `m * n ≤ 200 * approxDegree (1 / 3) (AND_m ∘ OR_n) ^ 2`.
   - `mul_le_two_hundred_mul_approxDegree_tribes_sq`: for all `w s : ℕ`,
     `s * w ≤ 200 * approxDegree (1 / 3) (BitString.tribes w s) ^ 2`.

## Main definitions

* `Cslib.QueryComplexity.signBit`, `Cslib.QueryComplexity.dualComp`,
  `Cslib.QueryComplexity.falsePosMass`, `Cslib.QueryComplexity.falseNegMass`
  (in `DualComposition.Operator`).
* `Cslib.QueryComplexity.orDualPoly`, `Cslib.QueryComplexity.andDualPoly`
  (in `DualComposition.Barycentric`).

## Main results

* `Cslib.QueryComplexity.approxDegree_le_iff_isApproxByDegree`,
  `Cslib.QueryComplexity.lt_approxDegree_of_isDualPoly`,
  `Cslib.QueryComplexity.exists_isDualPoly_of_lt_approxDegree`: canonical bridge between
  `approxDegree` and `Communication.IsDualPoly`.
* `Cslib.QueryComplexity.sum_abs_dualComp`,
  `Cslib.QueryComplexity.fourierCoeff_dualComp_eq_zero`,
  `Cslib.QueryComplexity.isDualPoly_dualComp_and`,
  `Cslib.QueryComplexity.isDualPoly_dualComp_or`: Bun–Thaler / Sherstov dual block composition
  (in `DualComposition.Operator`).
* `Cslib.QueryComplexity.isDualPoly_orDualPoly`,
  `Cslib.QueryComplexity.isDualPoly_andDualPoly` (in `DualComposition.Barycentric`),
  `Cslib.QueryComplexity.isDualPoly_dualComp_andOfOr_explicit`,
  `Cslib.QueryComplexity.isDualPoly_dualComp_tribes_explicit`: explicit closed-form dual witnesses.
* `Cslib.QueryComplexity.mul_le_two_hundred_mul_approxDegree_andOfOr_sq`,
  `Cslib.QueryComplexity.mul_le_two_hundred_mul_approxDegree_tribes_sq`: tight unconditional
  `Ω(√(m · n))` approximate-degree lower bounds for `AND_m ∘ OR_n` and canonical `BitString.tribes`.

## References

* [A. A. Sherstov, *Approximating the AND-OR Tree*][Sherstov2013AndOr]
* [M. Bun and J. Thaler, *Dual Lower Bounds for Approximate Degree and Markov–Bernstein
  Inequalities*][BunThaler2015]
* [R. Špalek, *A Dual Polynomial for OR*][Spalek2008]
* [N. Nisan and M. Szegedy, *On the degree of Boolean functions as real
  polynomials*][NisanSzegedy1994]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.QueryComplexity

open Finset BitString Communication Polynomial
open scoped BigOperators NNReal

/-! ### Section 1: Canonical Bridge Between `approxDegree` and `Communication.IsDualPoly` -/

/-- Exact equivalence between `{0, 1}`-valued `approxDegree ε f ≤ d` and `{±1}`-valued
`Communication.IsApproxByDegree d (2 * ε) f`. -/
theorem approxDegree_le_iff_isApproxByDegree {n d : ℕ} {ε : ℝ≥0} {f : BooleanFunction n} :
    approxDegree ε f ≤ d ↔ IsApproxByDegree d (2 * (ε : ℝ)) f := by
  constructor
  · intro hle
    obtain ⟨p, hp_mem, hp_err⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
    refine ⟨fun x => 1 - 2 * p x, ?_, fun x => ?_⟩
    · convert Submodule.sub_mem _ (const_mem_lowDegree d (1 : ℝ))
        (Submodule.smul_mem _ (2 : ℝ) (lowDegree_mono hle hp_mem)) using 1
    · have hdiff : signVal (f x) - (1 - 2 * p x) = 2 * (p x - bitVal ℝ (f x)) := by
        cases f x <;> simp only [signVal, bitVal, Bool.false_eq_true, ↓reduceIte] <;> ring
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hp_err x]
  · rintro ⟨q, hq_mem, hq_err⟩
    refine approxDegree_le_of_mem_lowDegree (p := fun x => (1 - q x) / 2) ?_ fun x => ?_
    · convert Submodule.smul_mem _ (1 / 2 : ℝ) (one_sub_mem_lowDegree hq_mem) using 1
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply]
      ring
    · have hdiff : (1 - q x) / 2 - bitVal ℝ (f x) = (signVal (f x) - q x) / 2 := by
        cases f x <;> simp only [signVal, bitVal, Bool.false_eq_true, ↓reduceIte] <;> ring
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hq_err x]

/-- Weak LP duality helper: if `ψ` is orthogonal to all degree-`≤ d` characters, then
`∑ x, ψ x * p x = 0` for every `p ∈ lowDegree ℝ (Fin n) d`. -/
private theorem sum_mul_eq_zero_of_orth_lowDegree {n d : ℕ} {ψ p : BitString n → ℝ}
    (horth : ∀ S : Finset (Fin n), #S ≤ d → fourierCoeff ψ S = 0)
    (hp : p ∈ lowDegree ℝ (Fin n) d) :
    ∑ x : BitString n, ψ x * p x = 0 := by
  have hp_fc := mem_lowDegree_iff_fourierCoeff_eq_zero.mp hp
  have hzero : 𝔼 x : BitString n, ψ x * p x = 0 := by
    rw [expect_mul_eq_sum_fourierCoeff_mul ψ p]
    refine sum_eq_zero fun S _ => ?_
    by_cases hS : #S ≤ d
    · rw [horth S hS, zero_mul]
    · rw [hp_fc S (Nat.lt_of_not_ge hS), mul_zero]
  rw [Fintype.expect_eq_sum_div_card] at hzero
  exact (div_eq_zero_iff.mp hzero).resolve_right (by positivity)

/-- **Weak LP duality for `approxDegree`** ([Sherstov, Fact 2.1][Sherstov2013AndOr],
[Bun and Thaler, Section 2.1, Theorem 1][BunThaler2015],
[Špalek, Section 2.2, Theorem 1][Spalek2008]): any dual polynomial `IsDualPoly d γ f ψ` with
`2 * ε < γ` certifies `d < approxDegree ε f`. -/
theorem lt_approxDegree_of_isDualPoly {n d : ℕ} {ε : ℝ≥0} {γ : ℝ} {f : BooleanFunction n}
    {ψ : BitString n → ℝ} (hdual : IsDualPoly d γ f ψ) (hγ : 2 * (ε : ℝ) < γ) :
    d < approxDegree ε f := by
  by_contra hle
  push Not at hle
  obtain ⟨q, hq_mem, hq_err⟩ := approxDegree_le_iff_isApproxByDegree.mp hle
  have hq_zero := sum_mul_eq_zero_of_orth_lowDegree hdual.orth hq_mem
  have hbound : ∑ x : BitString n, ψ x * signVal (f x) ≤ 2 * (ε : ℝ) := by
    have hrew : ∑ x : BitString n, ψ x * signVal (f x) =
        ∑ x : BitString n, ψ x * (signVal (f x) - q x) := by
      simp_rw [mul_sub, sum_sub_distrib, hq_zero, sub_zero]
    rw [hrew]
    calc ∑ x : BitString n, ψ x * (signVal (f x) - q x)
        ≤ ∑ x : BitString n, |ψ x * (signVal (f x) - q x)| :=
          sum_le_sum fun x _ => le_abs_self _
      _ ≤ ∑ x : BitString n, |ψ x| * (2 * (ε : ℝ)) :=
          sum_le_sum fun x _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hq_err x) (abs_nonneg _)
      _ = (∑ x : BitString n, |ψ x|) * (2 * (ε : ℝ)) := (sum_mul _ _ _).symm
      _ = 2 * (ε : ℝ) := by rw [hdual.l1_eq_one, one_mul]
  linarith [hdual.corr_ge]

/-- **Strong LP duality for `approxDegree`** ([Sherstov, Fact 2.1][Sherstov2013AndOr],
[Bun and Thaler, Section 2.1, Theorem 1][BunThaler2015],
[Špalek, Section 2.2, Theorem 1][Spalek2008]): whenever `d < approxDegree ε f`, there exists a dual
polynomial `ψ` with `IsDualPoly d (2 * ε) f ψ` and strictly greater correlation `2 * ε < corr`. -/
theorem exists_isDualPoly_of_lt_approxDegree {n d : ℕ} {ε : ℝ≥0} {f : BooleanFunction n}
    (hlt : d < approxDegree ε f) :
    ∃ ψ : BitString n → ℝ,
      IsDualPoly d (2 * (ε : ℝ)) f ψ ∧ 2 * (ε : ℝ) < ∑ z, ψ z * signVal (f z) :=
  exists_isDualPoly_of_not_isApproxByDegree (by positivity)
    fun h => (not_le_of_gt hlt) (approxDegree_le_iff_isApproxByDegree.mpr h)

/-! ### Section 2: Explicit Composed Dual Witnesses for `AND_m ∘ OR_n` and `tribes` -/

/-- **Explicit constructive dual witness for `AND_m ∘ OR_n`**
([Bun and Thaler, Section 3.2, Remark 6, and Section 4.6][BunThaler2015]): whenever
`max 1 (17 * D ^ 2) ≤ m` and `max 1 (37 * d ^ 2) ≤ n`,
`dualComp (andDualPoly 17 D m) (fun _ => orDualPoly 37 d n)` is an explicit
`IsDualPoly ((D + 1) * (d + 1) - 1) (17 / 25)` dual witness for `AND_m ∘ OR_n` (without using
Hahn–Banach). -/
theorem isDualPoly_dualComp_andOfOr_explicit {D d m n : ℕ}
    (hm : max 1 (17 * D ^ 2) ≤ m) (hn : max 1 (37 * d ^ 2) ≤ n) :
    IsDualPoly ((D + 1) * (d + 1) - 1) (17 / 25 : ℝ)
      (fun x : BitString (m * n) =>
        threshold m m fun j : Fin m =>
          threshold n 1 fun i : Fin n => x (finProdFinEquiv (j, i)))
      (dualComp (andDualPoly 17 D m) (fun _ => orDualPoly 37 d n)) := by
  have hΨ : IsDualPoly D (4 / 5 : ℝ) (threshold m m) (andDualPoly 17 D m) := by
    convert isDualPoly_andDualPoly (M := 17) (by omega) hm using 1
    norm_num
  have hψ : IsDualPoly d (9 / 10 : ℝ) (threshold n 1) (orDualPoly 37 d n) := by
    convert isDualPoly_orDualPoly (M := 37) (by omega) hn using 1
    norm_num
  obtain ⟨hfn, hfp⟩ := falseNegMass_eq_zero_of_isDualPoly_threshold_one_right hψ (by norm_num)
  have hcomp := isDualPoly_dualComp_and (η := (1 / 10 : ℝ)) hΨ (fun _ => hψ) (fun _ => hfn)
    (fun _ => hfp.trans_eq (by norm_num))
  convert hcomp using 1
  norm_num

/-- **Explicit constructive dual witness for canonical `Cslib.BitString.tribes w s`**
([Bun and Thaler, Section 3.2, Remark 6, and Section 4.6][BunThaler2015]): whenever
`max 1 (17 * D ^ 2) ≤ s` and `max 1 (37 * d ^ 2) ≤ w`,
`dualComp (orDualPoly 17 D s) (fun _ => andDualPoly 37 d w)` is an explicit
`IsDualPoly ((D + 1) * (d + 1) - 1) (17 / 25)` dual witness for `tribes w s`. -/
theorem isDualPoly_dualComp_tribes_explicit {D d w s : ℕ}
    (hs : max 1 (17 * D ^ 2) ≤ s) (hw : max 1 (37 * d ^ 2) ≤ w) :
    IsDualPoly ((D + 1) * (d + 1) - 1) (17 / 25 : ℝ) (tribes w s)
      (dualComp (orDualPoly 17 D s) (fun _ => andDualPoly 37 d w)) := by
  have hΨ : IsDualPoly D (4 / 5 : ℝ) (threshold s 1) (orDualPoly 17 D s) := by
    convert isDualPoly_orDualPoly (M := 17) (by omega) hs using 1
    norm_num
  have hψ : IsDualPoly d (9 / 10 : ℝ) (threshold w w) (andDualPoly 37 d w) := by
    convert isDualPoly_andDualPoly (M := 37) (by omega) hw using 1
    norm_num
  obtain ⟨hfp, hfn⟩ := falsePosMass_eq_zero_of_isDualPoly_threshold_self hψ (by norm_num)
  have hcomp := isDualPoly_dualComp_or (η := (1 / 10 : ℝ)) hΨ (fun _ => hψ) (fun _ => hfp)
    (fun _ => hfn.trans_eq (by norm_num))
  have htribes : tribes w s = fun x : BitString (s * w) =>
      threshold s 1 fun j : Fin s =>
        threshold w w fun i : Fin w => x (finProdFinEquiv (j, i)) := by
    funext x
    simp [tribes, threshold_one_right, threshold_self]
  rw [htribes]
  convert hcomp using 1
  norm_num

/-! ### Section 3: Tight `Ω(√(m · n))` Approximate-Degree Lower Bounds -/

/-- Existence of a sharp-threshold Nisan–Szegedy dual polynomial for `OR_n = threshold n 1` at any
correlation `γ ∈ [0, 1)` whenever `2 * d ^ 2 < (1 - γ) * n`
([Sherstov, Theorem 2.3][Sherstov2013AndOr], [Bun and Thaler, Section 3.2][BunThaler2015]). -/
theorem exists_isDualPoly_threshold_one_right {n d : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hnd : 2 * (d : ℝ) ^ 2 < (1 - γ) * (n : ℝ)) :
    ∃ ψ : BitString n → ℝ,
      IsDualPoly d γ (threshold n 1) ψ ∧ γ < ∑ z, ψ z * signVal (threshold n 1 z) := by
  let ε : ℝ≥0 := ⟨γ / 2, by linarith⟩
  have h2ε : 2 * (ε : ℝ) = γ := mul_div_cancel₀ γ two_ne_zero
  have hlt : d < approxDegree ε (threshold n 1) := by
    by_contra hle
    push Not at hle
    have hns := one_sub_two_mul_mul_blockSensitivity_le (ε := ε) (threshold n 1)
    rw [blockSensitivity_threshold_one_right, h2ε] at hns
    have hpow := Nat.pow_le_pow_left hle 2
    cast_linarith [hpow]
  simpa [h2ε] using exists_isDualPoly_of_lt_approxDegree hlt

/-- Square-root dual polynomial witness for `OR_n = threshold n 1` at correlation `1 - 2 / k`:
for any `n > 0` and `k ≥ 2`, there exist `d` and `ψ` with `n ≤ k * (d + 1) ^ 2` and
`IsDualPoly d (1 - 2 / k) (threshold n 1) ψ`. -/
private theorem exists_isDualPoly_threshold_one_right_of_pos {n k : ℕ}
    (hn : 0 < n) (hk : 2 ≤ k) :
    ∃ d ψ, n ≤ k * (d + 1) ^ 2 ∧
      IsDualPoly d (1 - 2 / (k : ℝ)) (threshold n 1) ψ := by
  let d : ℕ := Nat.sqrt ((n - 1) / k)
  have hsq : d ^ 2 ≤ (n - 1) / k := by simpa only [sq] using Nat.sqrt_le ((n - 1) / k)
  have hlt_sq : (n - 1) / k < (d + 1) ^ 2 := by
    simpa only [sq] using Nat.lt_succ_sqrt ((n - 1) / k)
  have hmul_lt : k * d ^ 2 < n :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k hsq)
      (Nat.lt_of_le_of_lt (Nat.mul_div_le (n - 1) k) (Nat.sub_lt hn zero_lt_one))
  have hmul_le : n ≤ k * (d + 1) ^ 2 := by
    have h1 : n - 1 < k * ((n - 1) / k + 1) := Nat.lt_mul_div_succ (n - 1) (by omega : 0 < k)
    have h2 : k * ((n - 1) / k + 1) ≤ k * (d + 1) ^ 2 := Nat.mul_le_mul_left k hlt_sq
    omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hγ0 : 0 ≤ 1 - 2 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hk_pos]
    exact_mod_cast hk
  have hnd : 2 * (d : ℝ) ^ 2 < (1 - (1 - 2 / (k : ℝ))) * (n : ℝ) := by
    rw [show 1 - (1 - 2 / (k : ℝ)) = 2 / (k : ℝ) by ring, div_mul_eq_mul_div, lt_div_iff₀ hk_pos,
      show 2 * (d : ℝ) ^ 2 * (k : ℝ) = 2 * ((k : ℝ) * (d : ℝ) ^ 2) by ring]
    cast_linarith [hmul_lt]
  obtain ⟨ψ, hψ, _⟩ := exists_isDualPoly_threshold_one_right hγ0 hnd
  exact ⟨d, ψ, hmul_le, hψ⟩

/-- **General `AND_m ∘ g` approximate-degree lower bound via one-sided dual composition**:
if every inner function `g i` admits a dual witness `ψ i` of pure high degree `> d` with
`falseNegMass = 0` and `falsePosMass ≤ 1 / 10`, then
`m * (d + 1) ^ 2 ≤ 10 * approxDegree (1 / 3) (AND_m ∘ g) ^ 2`. -/
theorem mul_le_ten_mul_approxDegree_and_comp_sq {m n d : ℕ}
    (g : Fin m → BooleanFunction n) {ψ : Fin m → BitString n → ℝ} {γ_g : Fin m → ℝ}
    (hψ : ∀ i, IsDualPoly d (γ_g i) (g i) (ψ i))
    (hfn : ∀ i, falseNegMass (ψ i) (g i) = 0)
    (hfp : ∀ i, falsePosMass (ψ i) (g i) ≤ 1 / 10) :
    m * (d + 1) ^ 2 ≤ 10 * approxDegree (1 / 3)
      (fun x : BitString (m * n) =>
        threshold m m fun j : Fin m => g j fun i : Fin n => x (finProdFinEquiv (j, i))) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨D, ψ₀, hm_le, hψ₀⟩ :=
    exists_isDualPoly_threshold_one_right_of_pos hm (k := 10) (by decide)
  have hΨ : IsDualPoly D (4 / 5 : ℝ) (threshold m m) (fun y => -ψ₀ fun i => !y i) := by
    rw [threshold_self_eq_not_threshold_one_right]
    convert isDualPoly_neg_comp_not hψ₀ using 1
    norm_num
  have hcomp := isDualPoly_dualComp_and hΨ hψ hfn hfp
  have hlt := lt_approxDegree_of_isDualPoly (ε := 1 / 3) hcomp (by norm_num)
  have hpos : 1 ≤ (D + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos D) (Nat.succ_pos d)
  have hle : (D + 1) * (d + 1) ≤ approxDegree (1 / 3)
      (fun x : BitString (m * n) =>
        threshold m m fun j : Fin m => g j fun i : Fin n => x (finProdFinEquiv (j, i))) := by
    omega
  calc m * (d + 1) ^ 2
      ≤ 10 * (D + 1) ^ 2 * (d + 1) ^ 2 := Nat.mul_le_mul_right _ hm_le
    _ = 10 * ((D + 1) * (d + 1)) ^ 2 := by ring
    _ ≤ 10 * approxDegree (1 / 3)
          (fun x : BitString (m * n) =>
            threshold m m fun j : Fin m => g j fun i : Fin n => x (finProdFinEquiv (j, i))) ^ 2 :=
        Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hle 2)

/-- **Tight `Ω(√(m · n))` approximate-degree lower bound for `AND_m ∘ OR_n`**
([Sherstov, Theorems 1.1 and 3.1][Sherstov2013AndOr],
[Bun and Thaler, Section 3, Theorem 2 (lower bound)][BunThaler2015]):
for all `m n : ℕ`, `m * n ≤ 200 * approxDegree (1 / 3) (AND_m ∘ OR_n) ^ 2`. -/
theorem mul_le_two_hundred_mul_approxDegree_andOfOr_sq (m n : ℕ) :
    m * n ≤ 200 * approxDegree (1 / 3)
      (fun x : BitString (m * n) =>
        threshold m m fun j : Fin m =>
          threshold n 1 fun i : Fin n => x (finProdFinEquiv (j, i))) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨d, ψ, hn_le, hψ0⟩ := exists_isDualPoly_threshold_one_right_of_pos hn (k := 20) (by decide)
  have hψ : IsDualPoly d (9 / 10 : ℝ) (threshold n 1) ψ := by
    convert hψ0 using 1
    norm_num
  obtain ⟨hfn, hfp⟩ := falseNegMass_eq_zero_of_isDualPoly_threshold_one_right hψ (by norm_num)
  have hmain := mul_le_ten_mul_approxDegree_and_comp_sq (m := m) (fun _ => threshold n 1)
    (fun _ => hψ) (fun _ => hfn) (fun _ => hfp.trans_eq (by norm_num))
  calc m * n
      ≤ m * (20 * (d + 1) ^ 2) := Nat.mul_le_mul_left m hn_le
    _ = 20 * (m * (d + 1) ^ 2) := by ring
    _ ≤ 20 * (10 * approxDegree (1 / 3)
          (fun x : BitString (m * n) =>
            threshold m m fun j : Fin m =>
              threshold n 1 fun i : Fin n => x (finProdFinEquiv (j, i))) ^ 2) :=
        Nat.mul_le_mul_left 20 hmain
    _ = 200 * approxDegree (1 / 3)
          (fun x : BitString (m * n) =>
            threshold m m fun j : Fin m =>
              threshold n 1 fun i : Fin n => x (finProdFinEquiv (j, i))) ^ 2 := by ring

/-- De Morgan equivalence showing `tribes w s` is `¬ (AND_s ∘ OR_w)` on negated bits. -/
private theorem tribes_eq_not_andOfOr_not (w s : ℕ) :
    tribes w s = fun x : BitString (s * w) =>
      !(threshold s s fun j : Fin s =>
        threshold w 1 fun i : Fin w => !x (finProdFinEquiv (j, i))) := by
  funext x
  rw [tribes, threshold_self, ← decide_not, decide_eq_decide]
  simp [threshold_one_right]

/-- **Tight `Ω(√(s · w))` approximate-degree lower bound for canonical `BitString.tribes w s`**
([Sherstov, Theorems 1.1 and 3.1][Sherstov2013AndOr],
[Bun and Thaler, Section 3, Theorem 2 (lower bound)][BunThaler2015]):
for all `w s : ℕ`, `s * w ≤ 200 * approxDegree (1 / 3) (BitString.tribes w s) ^ 2`. -/
theorem mul_le_two_hundred_mul_approxDegree_tribes_sq (w s : ℕ) :
    s * w ≤ 200 * approxDegree (1 / 3) (tribes w s) ^ 2 := by
  have hcomp_not :
      approxDegree (1 / 3) (tribes w s) =
        approxDegree (1 / 3)
          (fun x : BitString (s * w) =>
            threshold s s fun j : Fin s =>
              threshold w 1 fun i : Fin w => x (finProdFinEquiv (j, i))) := by
    rw [tribes_eq_not_andOfOr_not, approxDegree_not]
    let g : BooleanFunction (s * w) := fun x =>
      threshold s s fun j : Fin s =>
        threshold w 1 fun i : Fin w => x (finProdFinEquiv (j, i))
    have hkey (h : BooleanFunction (s * w)) :
        approxDegree (1 / 3) (fun x => h fun k => !x k) ≤ approxDegree (1 / 3) h := by
      obtain ⟨p, hp, hph⟩ := exists_mem_lowDegree_approxDegree (ε := 1 / 3) (f := h)
      exact approxDegree_le_of_mem_lowDegree (comp_not_mem_lowDegree hp)
        fun x => hph (fun k => !x k)
    refine le_antisymm (hkey g) ?_
    simpa only [Bool.not_not] using hkey (fun x => g fun k => !x k)
  rw [hcomp_not]
  exact mul_le_two_hundred_mul_approxDegree_andOfOr_sq s w

end Cslib.QueryComplexity
