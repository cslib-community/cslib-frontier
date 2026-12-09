/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Quantum.SpectralAdversary
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact negative-weight spectral adversary bound for threshold and majority functions

This module determines the exact values of `Cslib.Quantum.spectralAdversary` (`ADV`) and
`Cslib.Quantum.generalAdversary` (`ADV±`) for every `threshold n k` (`1 ≤ k ≤ n`) and every
`majority n`:

$$\mathrm{ADV}(\mathrm{Th}_k^n) = \mathrm{ADV}_\pm(\mathrm{Th}_k^n) = \sqrt{k(n + 1 - k)},
  \qquad \mathrm{ADV}_\pm(\mathrm{MAJ}_n)^2 = \left\lfloor \frac{(n + 1)^2}{4} \right\rfloor,$$

sharpening the trivial `ADV±(f)² ≤ n²` bound by an exact factor of `4` on `majority n`
across all multi-layer, multi-distance signed adversary matrices.

The upper bound uses the tensor-product unit embedding `ψ_s(0) = (√((1+s)/2), √((1-s)/2))`,
`ψ_s(1) = (√((1+s)/2), -√((1-s)/2))` over `j ≠ i`, AM–GM with `λ = √((n + 1 - k) / k)`, and
integration of polynomials over `[0, 1]`. The matching lower bound is witnessed by the symmetric
adjacent-layer incidence matrix on `(weightLayer n k, weightLayer n (k - 1))`.

## Main results

* `Cslib.Quantum.opNorm_le_sqrt_mul_maxDiffNorm_of_threshold`: exact multi-layer signed adversary
  matrix ceiling.
* `Cslib.Quantum.spectralAdversary_threshold_eq`, `Cslib.Quantum.generalAdversary_threshold_eq`,
  `Cslib.Quantum.generalAdversary_threshold_sq_eq`: exact adversary values for `threshold n k`.
* `Cslib.Quantum.generalAdversary_majority_sq_eq`: exact `ADV±(majority n)² = ⌊(n + 1)² / 4⌋`.

## References

* [P. Høyer, T. Lee, and R. Špalek, *Negative weights make adversaries
  stronger*][HoyerLeeSpalek2007]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Quantum

open Finset Function Matrix Cslib.BitString
open scoped RealInnerProductSpace

section Helpers

private theorem norm_uniform_indicator_le_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Finset κ) (hS : S.Nonempty) :
    ‖(WithLp.toLp 2 fun x : κ => if x ∈ S then (√(#S : ℝ))⁻¹ else 0 : EuclideanSpace ℝ κ)‖ ≤ 1 := by
  have hc : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  rw [EuclideanSpace.norm_le_one_iff_sum_sq_le_one]
  have hsum : ∑ x : κ, (if x ∈ S then (√(#S : ℝ))⁻¹ else 0) ^ 2 = 1 := by
    calc ∑ x : κ, (if x ∈ S then (√(#S : ℝ))⁻¹ else 0) ^ 2
        = ∑ x ∈ S, ((√(#S : ℝ))⁻¹) ^ 2 := by
          rw [← Finset.sum_subset (subset_univ S) (fun _ _ hx => by simp [hx])]
          exact Finset.sum_congr rfl fun _ hx => by simp [hx]
      _ = (#S : ℝ) * (#S : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt hc.le]
      _ = 1 := mul_inv_cancel₀ hc.ne'
  exact hsum.le

private noncomputable def psiFactor (s : ℝ) (b ω : Bool) : ℝ :=
  if ω then (if b then -√((1 - s) / 2) else √((1 - s) / 2)) else √((1 + s) / 2)

private theorem sum_psiFactor_mul {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (a b : Bool) :
    ∑ ω : Bool, psiFactor s a ω * psiFactor s b ω = if a = b then 1 else s := by
  have h1 : 0 ≤ (1 + s) / 2 := by linarith
  have h2 : 0 ≤ (1 - s) / 2 := by linarith
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> simp only [psiFactor, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    neg_mul, mul_neg, neg_neg, Real.mul_self_sqrt h1, Real.mul_self_sqrt h2] <;> ring

private noncomputable def phiTensor {n : ℕ} (s : ℝ) (i : Fin n) (x : BitString n)
    (ω : {j : Fin n // j ≠ i} → Bool) : ℝ :=
  ∏ j : {j : Fin n // j ≠ i}, psiFactor s (x j.val) (ω j)

private theorem sum_phiTensor_mul {n : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : Fin n)
    (x y : BitString n) :
    ∑ ω : ({j : Fin n // j ≠ i} → Bool), phiTensor s i x ω * phiTensor s i y ω =
      s ^ #{j : Fin n | j ≠ i ∧ x j ≠ y j} := by
  have hprod :
      ∑ ω : ({j : Fin n // j ≠ i} → Bool), phiTensor s i x ω * phiTensor s i y ω =
        ∏ j : {j : Fin n // j ≠ i},
          ∑ b : Bool, psiFactor s (x j.val) b * psiFactor s (y j.val) b := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun ω _ => (Finset.prod_mul_distrib).symm
  rw [hprod]
  have hterm :
      ∏ j : {j : Fin n // j ≠ i},
          ∑ b : Bool, psiFactor s (x j.val) b * psiFactor s (y j.val) b =
        ∏ j : {j : Fin n // j ≠ i}, if x j.val ≠ y j.val then s else 1 :=
    Finset.prod_congr rfl fun j _ => by
      rw [sum_psiFactor_mul hs0 hs1]; by_cases h : x j.val = y j.val <;> simp [h]
  rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  refine Finset.card_bij (fun j _ => j.val) (fun j hj => mem_filter.2 ⟨mem_univ _, j.property,
    (mem_filter.1 hj).2⟩) (fun _ _ _ _ h => Subtype.ext h) fun j hj => ?_
  obtain ⟨_, hne, hd⟩ := mem_filter.1 hj
  exact ⟨⟨j, hne⟩, mem_filter.2 ⟨mem_univ _, hd⟩, rfl⟩

/-- Shared quadratic collapse of `phiTensor` over `(i, ω)` for either bit value `bit`. -/
private theorem sum_phiTensor_bit_sq {n : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (S : Finset (BitString n)) (bit : Bool) (c : BitString n → ℝ) (e : BitString n → ℕ) :
    ∑ i : Fin n, ∑ ω : ({j : Fin n // j ≠ i} → Bool), ∑ z : BitString n,
        (if z ∈ S ∧ z i = bit then c z * s ^ e z * phiTensor s i z ω else 0) ^ 2 =
      ∑ z ∈ S, c z ^ 2 * (#{i : Fin n | z i = bit} : ℝ) * s ^ (2 * e z) := by
  have hsq : ∀ i : Fin n, ∀ z : BitString n,
      ∑ ω : ({j : Fin n // j ≠ i} → Bool), phiTensor s i z ω ^ 2 = 1 := fun i z => by
    have h := sum_phiTensor_mul hs0 hs1 i z z
    simpa [sq] using h
  have hinner : ∀ i : Fin n,
      ∑ ω : ({j : Fin n // j ≠ i} → Bool), ∑ z : BitString n,
        (if z ∈ S ∧ z i = bit then c z * s ^ e z * phiTensor s i z ω else 0) ^ 2 =
      ∑ z ∈ S, if z i = bit then c z ^ 2 * s ^ (2 * e z) else 0 := fun i => by
    rw [Finset.sum_comm, ← Finset.sum_subset (subset_univ S) (fun _ _ hz => by simp [hz])]
    refine Finset.sum_congr rfl fun z hz => ?_
    by_cases hzi : z i = bit
    · simp only [hz, hzi, and_self, ↓reduceIte]
      calc ∑ ω : ({j : Fin n // j ≠ i} → Bool), (c z * s ^ e z * phiTensor s i z ω) ^ 2
          = c z ^ 2 * s ^ (2 * e z) *
              ∑ ω : ({j : Fin n // j ≠ i} → Bool), phiTensor s i z ω ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm (e z) 2]
        _ = c z ^ 2 * s ^ (2 * e z) := by rw [hsq i z, mul_one]
    · simp [hzi]
  rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring

/-- Shared integral-and-ratio bound for both sides of the tensor-kernel AM–GM step. -/
private theorem integral_weighted_pow_le {n : ℕ} (S : Finset (BitString n))
    (v : EuclideanSpace ℝ (BitString n)) (hv : ‖v‖ ≤ 1)
    (wFn eFn : BitString n → ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hratio : ∀ z ∈ S, (wFn z : ℝ) / ((eFn z : ℝ) + 1) ≤ B) :
    (∫ s in (0 : ℝ)..1, ∑ z ∈ S, v.ofLp z ^ 2 * (wFn z : ℝ) * (2 * s ^ (2 * eFn z + 1))) ≤ B := by
  have hpow2 (r : ℕ) : ∫ s in (0 : ℝ)..1, (2 : ℝ) * s ^ (2 * r + 1) = 1 / ((r : ℝ) + 1) := by
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero]
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_finsetSum fun z _ =>
    (by fun_prop : Continuous _).intervalIntegrable 0 1]
  calc ∑ z ∈ S, ∫ s in (0 : ℝ)..1, v.ofLp z ^ 2 * (wFn z : ℝ) * (2 * s ^ (2 * eFn z + 1))
      = ∑ z ∈ S, v.ofLp z ^ 2 * ((wFn z : ℝ) / ((eFn z : ℝ) + 1)) :=
        Finset.sum_congr rfl fun z _ => by rw [intervalIntegral.integral_const_mul, hpow2]; ring
    _ ≤ ∑ z ∈ S, v.ofLp z ^ 2 * B :=
        Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hratio z hz) (sq_nonneg _)
    _ = (∑ z ∈ S, v.ofLp z ^ 2) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right
        ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
          ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).1 hv)) hB
    _ = B := one_mul B

private theorem threshold_posDiff_identities {n k : ℕ} {x y : BitString n}
    (hx : k ≤ weight x) (hy : weight y < k) :
    let d := #{i : Fin n | x i = true ∧ y i = false}
    1 ≤ d ∧ ∀ i : Fin n, x i = true → y i = false →
      #{j : Fin n | j ≠ i ∧ x j ≠ y j} + (weight x - k) + (k - 1 - weight y) = 2 * d - 2 := by
  intro d
  let c := #{i : Fin n | x i = true ∧ y i = true}
  let e := #{i : Fin n | x i = false ∧ y i = true}
  have hsplit (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q] :
      #{j : Fin n | P j} = #{j : Fin n | P j ∧ Q j} + #{j : Fin n | P j ∧ ¬Q j} := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun _ _ h1 h2 => h2.2 h1.2)]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union]
    tauto
  have hwx : weight x = d + c := by
    have := hsplit (fun j => x j = true) (fun j => y j = false)
    simpa [weight, d, c] using this
  have hwy : weight y = e + c := by
    have := hsplit (fun j => y j = true) (fun j => x j = false)
    have he1 : #{j : Fin n | y j = true ∧ x j = false} = e := by
      congr 1
      ext j
      simp [and_comm]
    have he2 : #{j : Fin n | y j = true ∧ ¬x j = false} = c := by
      congr 1
      ext j
      simp [and_comm]
    rw [weight, this, he1, he2]
  have hdiff : #{j : Fin n | x j ≠ y j} = d + e := by
    have := hsplit (fun j => x j ≠ y j) (fun j => x j = true)
    have h1 : #{j : Fin n | x j ≠ y j ∧ x j = true} = d := by
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and]
      cases x j <;> cases y j <;> decide
    have h2 : #{j : Fin n | x j ≠ y j ∧ ¬x j = true} = e := by
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and]
      cases x j <;> cases y j <;> decide
    rw [this, h1, h2]
  refine ⟨by omega, fun i hxi hyi => ?_⟩
  have hmem : i ∈ ({j : Fin n | x j ≠ y j} : Finset (Fin n)) :=
    mem_filter.2 ⟨mem_univ i, by simp [hxi, hyi]⟩
  have herase : #{j : Fin n | j ≠ i ∧ x j ≠ y j} + 1 = #{j : Fin n | x j ≠ y j} := by
    have hset : ({j : Fin n | j ≠ i ∧ x j ≠ y j} : Finset (Fin n)) =
        ({j : Fin n | x j ≠ y j} : Finset (Fin n)).erase i := by
      ext j
      simp [mem_erase, mem_filter]
    rw [hset, card_erase_add_one hmem]
  omega

/-- Weighted AM–GM inequality `√a * √b ≤ (λ a + λ⁻¹ b) / 2` for `λ > 0` and `a, b ≥ 0`. -/
private theorem sqrt_mul_le_weighted_amgm {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : √a * √b ≤ (lam * a + lam⁻¹ * b) / 2 := by
  have hsq := sq_nonneg (√lam * √a - √(lam⁻¹) * √b)
  have hmul : √lam * √(lam⁻¹) = 1 := by
    rw [← Real.sqrt_mul hlam.le, mul_inv_cancel₀ hlam.ne', Real.sqrt_one]
  have hsq1 : (√lam * √a) ^ 2 = lam * a := by
    rw [mul_pow, Real.sq_sqrt hlam.le, Real.sq_sqrt ha]
  have hsq2 : (√(lam⁻¹) * √b) ^ 2 = lam⁻¹ * b := by
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 hlam.le), Real.sq_sqrt hb]
  nlinarith

end Helpers

section TensorKernelUpperBound

/-- Tensor-kernel decomposition of the polynomial `P(s)` for a matrix `M` supported on
`(threshold n k)⁻¹(true) × (threshold n k)⁻¹(false)`. -/
private theorem threshold_tensorKernel_eq {n k : ℕ}
    (M : Matrix (BitString n) (BitString n) ℝ) (a b : EuclideanSpace ℝ (BitString n))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let U : Finset (BitString n) := univ.filter fun x => threshold n k x = true
    let V : Finset (BitString n) := univ.filter fun y => threshold n k y = false
    let dFn : BitString n → BitString n → ℕ := fun x y => #{i : Fin n | x i = true ∧ y i = false}
    let Mi (i : Fin n) : Matrix (BitString n) (BitString n) ℝ :=
      Matrix.of fun x y => if x i = true ∧ y i = false then M x y else 0
    let px (i : Fin n) (ω : {j : Fin n // j ≠ i} → Bool) (x : BitString n) : ℝ :=
      if x ∈ U ∧ x i = true then a.ofLp x * s ^ (weight x - k) * phiTensor s i x ω else 0
    let qy (i : Fin n) (ω : {j : Fin n // j ≠ i} → Bool) (y : BitString n) : ℝ :=
      if y ∈ V ∧ y i = false then b.ofLp y * s ^ (k - 1 - weight y) * phiTensor s i y ω else 0
    (∑ x ∈ U, ∑ y ∈ V,
        a.ofLp x * M x y * b.ofLp y * (2 * (dFn x y : ℝ) * s ^ (2 * dFn x y - 1))) =
      2 * s * ∑ i : Fin n, ∑ ω : ({j : Fin n // j ≠ i} → Bool),
        ∑ x : BitString n, ∑ y : BitString n, px i ω x * Mi i x y * qy i ω y := by
  intro U V dFn Mi px qy
  have hterm : ∀ x ∈ U, ∀ y ∈ V,
      a.ofLp x * M x y * b.ofLp y * (2 * (dFn x y : ℝ) * s ^ (2 * dFn x y - 1)) =
        2 * s * ∑ i : Fin n, ∑ ω : ({j : Fin n // j ≠ i} → Bool),
          px i ω x * Mi i x y * qy i ω y := by
    intro x hx y hy
    have hxU : k ≤ weight x := threshold_eq_true_iff.1 (mem_filter.1 hx).2
    have hyV : weight y < k := by
      have := (mem_filter.1 hy).2
      rw [← Bool.not_eq_true, threshold_eq_true_iff] at this
      omega
    obtain ⟨hd1, hexp⟩ := threshold_posDiff_identities hxU hyV
    have hinner : ∀ i : Fin n,
        (∑ ω : ({j : Fin n // j ≠ i} → Bool), px i ω x * Mi i x y * qy i ω y) =
        if x i = true ∧ y i = false then
          a.ofLp x * M x y * b.ofLp y * s ^ (2 * dFn x y - 2) else 0 := by
      intro i
      by_cases hxi : x i = true <;> by_cases hyi : y i = false
      · simp only [hxi, hyi, and_self, ↓reduceIte]
        have hfact : (∑ ω : ({j : Fin n // j ≠ i} → Bool), px i ω x * Mi i x y * qy i ω y) =
            a.ofLp x * M x y * b.ofLp y * s ^ (weight x - k) * s ^ (k - 1 - weight y) *
              ∑ ω : ({j : Fin n // j ≠ i} → Bool), phiTensor s i x ω * phiTensor s i y ω := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by
            simp only [px, qy, Mi, Matrix.of_apply, hx, hy, hxi, hyi, and_self, ↓reduceIte]
            ring
        rw [hfact, sum_phiTensor_mul hs0 hs1 i x y]
        have hpow : s ^ (weight x - k) * s ^ (k - 1 - weight y) *
            s ^ #{j : Fin n | j ≠ i ∧ x j ≠ y j} = s ^ (2 * dFn x y - 2) := by
          rw [← pow_add, ← pow_add]
          congr 1
          have := hexp i hxi hyi
          dsimp only [dFn]
          omega
        calc a.ofLp x * M x y * b.ofLp y * s ^ (weight x - k) * s ^ (k - 1 - weight y) *
                s ^ #{j : Fin n | j ≠ i ∧ x j ≠ y j}
            = a.ofLp x * M x y * b.ofLp y *
                (s ^ (weight x - k) * s ^ (k - 1 - weight y) *
                  s ^ #{j : Fin n | j ≠ i ∧ x j ≠ y j}) := by ring
          _ = _ := by rw [hpow]
      · simp [px, qy, Mi, hxi, hyi]
      · simp [px, qy, Mi, hxi, hyi]
      · simp [px, qy, Mi, hxi, hyi]
    rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul]
    have hpow1 : s * s ^ (2 * dFn x y - 2) = s ^ (2 * dFn x y - 1) := by
      rw [← pow_succ']
      congr 1
      dsimp only [dFn] at hd1 ⊢
      omega
    calc a.ofLp x * M x y * b.ofLp y * (2 * (dFn x y : ℝ) * s ^ (2 * dFn x y - 1))
        = 2 * (dFn x y : ℝ) * (a.ofLp x * M x y * b.ofLp y) * (s * s ^ (2 * dFn x y - 2)) := by
          rw [hpow1]
          ring
      _ = _ := by ring
  calc ∑ x ∈ U, ∑ y ∈ V,
          a.ofLp x * M x y * b.ofLp y * (2 * (dFn x y : ℝ) * s ^ (2 * dFn x y - 1))
      = ∑ x ∈ U, ∑ y ∈ V, 2 * s * ∑ i : Fin n, ∑ ω : ({j : Fin n // j ≠ i} → Bool),
          px i ω x * Mi i x y * qy i ω y :=
        Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy
    _ = 2 * s * ∑ i : Fin n, ∑ ω : ({j : Fin n // j ≠ i} → Bool),
          ∑ x ∈ U, ∑ y ∈ V, px i ω x * Mi i x y * qy i ω y := by
        simp only [← Finset.mul_sum]
        congr 1
        conv_lhs => enter [2, x]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => enter [2, x]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = 2 * s * ∑ i : Fin n, ∑ ω : ({j : Fin n // j ≠ i} → Bool),
          ∑ x : BitString n, ∑ y : BitString n, px i ω x * Mi i x y * qy i ω y := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => ?_
        rw [← Finset.sum_subset (subset_univ U) (fun _ _ hxU => by simp [px, hxU])]
        exact Finset.sum_congr rfl fun _ _ =>
          Finset.sum_subset (subset_univ V) (fun _ _ hyV => by simp [qy, hyV])

/-- Pointwise tensor-kernel AM–GM domination `P(s) ≤ Q(s)` on `[0, 1]`. -/
private theorem threshold_tensorKernel_le {n k : ℕ}
    (M : Matrix (BitString n) (BitString n) ℝ) (a b : EuclideanSpace ℝ (BitString n))
    {lam s : ℝ} (hlam : 0 < lam) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let U : Finset (BitString n) := univ.filter fun x => threshold n k x = true
    let V : Finset (BitString n) := univ.filter fun y => threshold n k y = false
    let dFn : BitString n → BitString n → ℕ := fun x y => #{i : Fin n | x i = true ∧ y i = false}
    (∑ x ∈ U, ∑ y ∈ V,
        a.ofLp x * M x y * b.ofLp y * (2 * (dFn x y : ℝ) * s ^ (2 * dFn x y - 1))) ≤
      (maxDiffNorm M / 2) *
        (lam * ∑ x ∈ U, a.ofLp x ^ 2 * (#{i : Fin n | x i = true} : ℝ) *
            (2 * s ^ (2 * (weight x - k) + 1)) +
          lam⁻¹ * ∑ y ∈ V, b.ofLp y ^ 2 * (#{i : Fin n | y i = false} : ℝ) *
            (2 * s ^ (2 * (k - 1 - weight y) + 1))) := by
  intro U V dFn
  let Mi (i : Fin n) : Matrix (BitString n) (BitString n) ℝ :=
    Matrix.of fun x y => if x i = true ∧ y i = false then M x y else 0
  let px (i : Fin n) (ω : {j : Fin n // j ≠ i} → Bool) (x : BitString n) : ℝ :=
    if x ∈ U ∧ x i = true then a.ofLp x * s ^ (weight x - k) * phiTensor s i x ω else 0
  let qy (i : Fin n) (ω : {j : Fin n // j ≠ i} → Bool) (y : BitString n) : ℝ :=
    if y ∈ V ∧ y i = false then b.ofLp y * s ^ (k - 1 - weight y) * phiTensor s i y ω else 0
  have hbil : ∀ i : Fin n, ∀ ω : ({j : Fin n // j ≠ i} → Bool),
      (∑ x, ∑ y, px i ω x * Mi i x y * qy i ω y) ≤
        (maxDiffNorm M / 2) * (lam * ∑ x, px i ω x ^ 2 + lam⁻¹ * ∑ y, qy i ω y ^ 2) := by
    intro i ω
    have h1 : ∑ x, ∑ y, px i ω x * Mi i x y * qy i ω y ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Mi i)‖ *
          √(∑ x, px i ω x ^ 2) * √(∑ y, qy i ω y ^ 2) := by
      have h := Matrix.abs_sum_mul_le_l2_opNorm (Mi i) (px i ω) (qy i ω)
      rw [← Matrix.l2_opNorm_toEuclideanCLM] at h
      exact (le_abs_self _).trans h
    have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Mi i)‖ ≤ maxDiffNorm M := by
      have heq : Mi i = Matrix.of fun x y =>
          if x i = true ∧ y i = false then (M.hadamard (diffMatrix i)) x y else 0 := by
        ext x y
        by_cases hx : x i = true <;> by_cases hy : y i = false <;>
          simp [Mi, Matrix.hadamard_apply, diffMatrix_apply, hx, hy]
      rw [heq]
      exact (Matrix.opNorm_toEuclideanCLM_mask_le _ _ _).trans
        (norm_toEuclideanCLM_hadamard_le_maxDiffNorm M i)
    have hamgm := sqrt_mul_le_weighted_amgm hlam
      (a := ∑ x, px i ω x ^ 2) (b := ∑ y, qy i ω y ^ 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc ∑ x, ∑ y, px i ω x * Mi i x y * qy i ω y
        ≤ maxDiffNorm M * (√(∑ x, px i ω x ^ 2) * √(∑ y, qy i ω y ^ 2)) :=
          h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (by positivity))
      _ ≤ maxDiffNorm M * ((lam * ∑ x, px i ω x ^ 2 + lam⁻¹ * ∑ y, qy i ω y ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hamgm (maxDiffNorm_nonneg M)
      _ = _ := by ring
  have hsum_le :
      (∑ x ∈ U, ∑ y ∈ V,
          a.ofLp x * M x y * b.ofLp y * (2 * (dFn x y : ℝ) * s ^ (2 * dFn x y - 1))) ≤
        2 * s * ∑ i : Fin n, ∑ ω : ({j : Fin n // j ≠ i} → Bool),
          (maxDiffNorm M / 2) * (lam * ∑ x, px i ω x ^ 2 + lam⁻¹ * ∑ y, qy i ω y ^ 2) := by
    rw [threshold_tensorKernel_eq M a b hs0 hs1]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ω _ => hbil i ω) (by linarith)
  have hX := sum_phiTensor_bit_sq hs0 hs1 U true a.ofLp (fun x => weight x - k)
  have hY := sum_phiTensor_bit_sq hs0 hs1 V false b.ofLp (fun y => k - 1 - weight y)
  refine hsum_le.trans_eq ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, px, qy, hX, hY]
  have hp (S : Finset (BitString n)) (c : BitString n → ℝ) (e : BitString n → ℕ) :
      2 * s * ∑ z ∈ S, c z * s ^ (2 * e z) = ∑ z ∈ S, c z * (2 * s ^ (2 * e z + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [pow_succ]
    ring
  rw [← hp U _ (fun x => weight x - k), ← hp V _ (fun y => k - 1 - weight y)]
  ring

/-- Integrating the tensor-kernel LHS over `[0, 1]` recovers `⟨a, M b⟩`. -/
private theorem integral_threshold_tensorKernel_lhs {n k : ℕ}
    (M : Matrix (BitString n) (BitString n) ℝ)
    (hsupp : ∀ x y, M x y ≠ 0 → threshold n k x = true ∧ threshold n k y = false)
    (a b : EuclideanSpace ℝ (BitString n)) :
    let U : Finset (BitString n) := univ.filter fun x => threshold n k x = true
    let V : Finset (BitString n) := univ.filter fun y => threshold n k y = false
    let dFn : BitString n → BitString n → ℕ := fun x y => #{i : Fin n | x i = true ∧ y i = false}
    (∫ s in (0 : ℝ)..1, ∑ x ∈ U, ∑ y ∈ V,
        a.ofLp x * M x y * b.ofLp y * (2 * (dFn x y : ℝ) * s ^ (2 * dFn x y - 1))) =
      inner ℝ a (Matrix.toEuclideanCLM (𝕜 := ℝ) M b) := by
  intro U V dFn
  rw [intervalIntegral.integral_finsetSum fun x _ =>
    (by fun_prop : Continuous _).intervalIntegrable 0 1]
  have hinner : ∀ x ∈ U, (∫ s in (0 : ℝ)..1, ∑ y ∈ V, a.ofLp x * M x y * b.ofLp y *
      (2 * (dFn x y : ℝ) * s ^ (2 * dFn x y - 1))) = ∑ y ∈ V, a.ofLp x * (M x y * b.ofLp y) := by
    intro x hx
    rw [intervalIntegral.integral_finsetSum fun y _ =>
      (by fun_prop : Continuous _).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hxU : k ≤ weight x := threshold_eq_true_iff.1 (mem_filter.1 hx).2
    have hyV : weight y < k := by
      have := (mem_filter.1 hy).2
      rw [← Bool.not_eq_true, threshold_eq_true_iff] at this
      omega
    have hd1 := (threshold_posDiff_identities hxU hyV).1
    have hterm : ∫ s in (0 : ℝ)..1, a.ofLp x * M x y * b.ofLp y *
        (2 * (dFn x y : ℝ) * s ^ (2 * dFn x y - 1)) =
        a.ofLp x * M x y * b.ofLp y * (2 * (dFn x y : ℝ)) *
          ∫ s in (0 : ℝ)..1, s ^ (2 * dFn x y - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext s
      ring
    rw [hterm, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have hd_cast : ((2 * dFn x y - 1 : ℕ) : ℝ) + 1 = 2 * (dFn x y : ℝ) := by
      have : 2 * dFn x y - 1 + 1 = 2 * dFn x y := by
        dsimp only [dFn] at hd1 ⊢
        omega
      exact_mod_cast this
    have hdpos : (0 : ℝ) < (dFn x y : ℝ) := by exact_mod_cast hd1
    rw [hd_cast]
    field_simp [hdpos.ne']
  rw [Finset.sum_congr rfl hinner]
  simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, mul_sum]
  rw [← Finset.sum_subset (subset_univ U)]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_subset (subset_univ V) fun y _ hyV => ?_
    have h0 : M x y = 0 := by_contra fun hne =>
      hyV (mem_filter.2 ⟨mem_univ y, (hsupp x y hne).2⟩)
    simp [h0]
  · intro x _ hxU
    exact Finset.sum_eq_zero fun y _ => by
      have h0 : M x y = 0 := by_contra fun hne =>
        hxU (mem_filter.2 ⟨mem_univ x, (hsupp x y hne).1⟩)
      simp [h0]

/-- Integrating the tensor-kernel RHS over `[0, 1]` at the optimal `λ = √((n + 1 - k) / k)` yields
`√(k * (n + 1 - k)) * maxDiffNorm M`. -/
private theorem integral_threshold_tensorKernel_rhs {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {C : ℝ} (hC : 0 ≤ C) (a b : EuclideanSpace ℝ (BitString n)) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    let U : Finset (BitString n) := univ.filter fun x => threshold n k x = true
    let V : Finset (BitString n) := univ.filter fun y => threshold n k y = false
    let lam : ℝ := √(((n + 1 - k : ℕ) : ℝ) / (k : ℝ))
    (∫ s in (0 : ℝ)..1, (C / 2) *
        (lam * ∑ x ∈ U, a.ofLp x ^ 2 * (#{i : Fin n | x i = true} : ℝ) *
            (2 * s ^ (2 * (weight x - k) + 1)) +
          lam⁻¹ * ∑ y ∈ V, b.ofLp y ^ 2 * (#{i : Fin n | y i = false} : ℝ) *
            (2 * s ^ (2 * (k - 1 - weight y) + 1)))) ≤
      √((k * (n + 1 - k) : ℕ) : ℝ) * C := by
  intro U V lam
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hnkpos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 - k by omega)
  have hlam_pos : 0 < lam := Real.sqrt_pos.2 (div_pos hnkpos hkpos)
  have hXle := integral_weighted_pow_le U a ha (fun x => #{i : Fin n | x i = true})
    (fun x => weight x - k) hkpos.le fun x hx => by
      have hxU : k ≤ weight x := threshold_eq_true_iff.1 (mem_filter.1 hx).2
      rw [div_le_iff₀ (by positivity)]
      have h1 : weight x = k + (weight x - k) := by omega
      have hnat : #{i : Fin n | x i = true} ≤ k * ((weight x - k) + 1) := by
        change weight x ≤ _
        nlinarith
      exact_mod_cast hnat
  have hYle := integral_weighted_pow_le V b hb (fun y => #{i : Fin n | y i = false})
    (fun y => k - 1 - weight y) hnkpos.le fun y hy => by
      have hyV : weight y < k := by
        have := (mem_filter.1 hy).2
        rw [← Bool.not_eq_true, threshold_eq_true_iff] at this
        omega
      have hcf : #{i : Fin n | y i = false} = n - weight y := by
        have hnot := weight_not_add y
        simp only [Fintype.card_fin] at hnot
        have heq : ({i : Fin n | y i = false} : Finset (Fin n)) =
            ({i : Fin n | (!y i) = true} : Finset (Fin n)) := by
          ext i
          cases y i <;> simp
        rw [heq]
        change weight (fun i => !y i) = n - weight y
        omega
      rw [hcf, div_le_iff₀ (by positivity)]
      have h1 : n - weight y = (n + 1 - k) + (k - 1 - weight y) := by omega
      have h2 : 1 ≤ n + 1 - k := by omega
      have hnat : n - weight y ≤ (n + 1 - k) * ((k - 1 - weight y) + 1) := by nlinarith
      exact_mod_cast hnat
  have hopt : (lam * (k : ℝ) + lam⁻¹ * ((n + 1 - k : ℕ) : ℝ)) / 2 =
      √((k * (n + 1 - k) : ℕ) : ℝ) := by
    dsimp only [lam]
    rw [Real.sqrt_div hnkpos.le, inv_div, Nat.cast_mul, Real.sqrt_mul hkpos.le]
    field_simp [(Real.sqrt_pos.2 hkpos).ne', (Real.sqrt_pos.2 hnkpos).ne']
    rw [Real.sq_sqrt hkpos.le, Real.sq_sqrt hnkpos.le]
    ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  calc (C / 2) * _ ≤ (C / 2) * (lam * (k : ℝ) + lam⁻¹ * ((n + 1 - k : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hXle hlam_pos.le)
          (mul_le_mul_of_nonneg_left hYle (inv_nonneg.2 hlam_pos.le))) (by linarith)
    _ = C * ((lam * (k : ℝ) + lam⁻¹ * ((n + 1 - k : ℕ) : ℝ)) / 2) := by ring
    _ = √((k * (n + 1 - k) : ℕ) : ℝ) * C := by rw [hopt]; ring

/-- **Exact multi-layer / multi-distance bipartite spectral adversary ceiling for `threshold n k`**:
every real matrix `M` supported on `(threshold n k)⁻¹(true) × (threshold n k)⁻¹(false)` satisfies
`‖M‖ ≤ √(k * (n + 1 - k)) * maxDiffNorm M`. -/
theorem opNorm_le_sqrt_mul_maxDiffNorm_of_threshold {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (M : Matrix (BitString n) (BitString n) ℝ)
    (hsupp : ∀ x y, M x y ≠ 0 → threshold n k x = true ∧ threshold n k y = false) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤
      √((k * (n + 1 - k) : ℕ) : ℝ) * maxDiffNorm M := by
  have hCnn : 0 ≤ maxDiffNorm M := maxDiffNorm_nonneg M
  refine Matrix.opNorm_toEuclideanCLM_le_of_inner M (by positivity) fun a b ha hb => ?_
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hnkpos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 - k by omega)
  let U : Finset (BitString n) := univ.filter fun x => threshold n k x = true
  let V : Finset (BitString n) := univ.filter fun y => threshold n k y = false
  let dFn : BitString n → BitString n → ℕ := fun x y => #{i : Fin n | x i = true ∧ y i = false}
  let lam : ℝ := √(((n + 1 - k : ℕ) : ℝ) / (k : ℝ))
  let P : ℝ → ℝ := fun s =>
    ∑ x ∈ U, ∑ y ∈ V, a.ofLp x * M x y * b.ofLp y * (2 * (dFn x y : ℝ) * s ^ (2 * dFn x y - 1))
  let Q : ℝ → ℝ := fun s =>
    (maxDiffNorm M / 2) *
      (lam * ∑ x ∈ U, a.ofLp x ^ 2 * (#{i : Fin n | x i = true} : ℝ) *
          (2 * s ^ (2 * (weight x - k) + 1)) +
        lam⁻¹ * ∑ y ∈ V, b.ofLp y ^ 2 * (#{i : Fin n | y i = false} : ℝ) *
          (2 * s ^ (2 * (k - 1 - weight y) + 1)))
  have hlam_pos : 0 < lam := Real.sqrt_pos.2 (div_pos hnkpos hkpos)
  have hint_le : ∫ s in (0 : ℝ)..1, P s ≤ ∫ s in (0 : ℝ)..1, Q s :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      fun s hs => threshold_tensorKernel_le (k := k) M a b hlam_pos hs.1 hs.2
  have hP : ∫ s in (0 : ℝ)..1, P s = inner ℝ a (Matrix.toEuclideanCLM (𝕜 := ℝ) M b) :=
    integral_threshold_tensorKernel_lhs M hsupp a b
  have hQ : ∫ s in (0 : ℝ)..1, Q s ≤ √((k * (n + 1 - k) : ℕ) : ℝ) * maxDiffNorm M :=
    integral_threshold_tensorKernel_rhs hk1 hkn hCnn a b ha hb
  linarith

/-- A symmetric Boolean-bipartite matrix has Euclidean operator norm bounded by its
`f⁻¹(true) × f⁻¹(false)` block. -/
private theorem opNorm_le_bipartite_block {n : ℕ} (f : BitString n → Bool)
    (Γ : Matrix (BitString n) (BitString n) ℝ) (hsym : Γ.IsSymm)
    (hΓ : ∀ x y, Γ x y ≠ 0 → f x ≠ f y) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.of fun x y => if f x = true ∧ f y = false then Γ x y else 0)‖ := by
  let M : Matrix (BitString n) (BitString n) ℝ :=
    Matrix.of fun x y => if f x = true ∧ f y = false then Γ x y else 0
  refine Matrix.opNorm_toEuclideanCLM_le_of_inner Γ (norm_nonneg _) fun u v hu hv => ?_
  let proj (b : Bool) (w : EuclideanSpace ℝ (BitString n)) : EuclideanSpace ℝ (BitString n) :=
    WithLp.toLp 2 fun x => if f x = b then w.ofLp x else 0
  have hns (w : EuclideanSpace ℝ (BitString n)) (hw : ‖w‖ ≤ 1) :
      ‖proj true w‖ ^ 2 + ‖proj false w‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun x _ => by cases hfx : f x <;> simp [proj, hfx]).trans_le
      ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one w).1 hw)
  have hsplit : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ v) =
      inner ℝ (proj true u) (Matrix.toEuclideanCLM (𝕜 := ℝ) M (proj false v)) +
        inner ℝ (proj true v) (Matrix.toEuclideanCLM (𝕜 := ℝ) M (proj false u)) := by
    simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, Matrix.of_apply, mul_sum,
      M, proj]
    conv_rhs => enter [2]; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h0 : Γ x y = 0
    · simp [h0, show Γ y x = 0 by rw [hsym.apply x y, h0]]
    · have hne := hΓ x y h0
      have hsy := hsym.apply x y
      cases hfx : f x <;> cases hfy : f y
      · exact absurd (hfx.trans hfy.symm) hne
      · simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, ↓reduceIte, mul_zero,
          zero_add]
        rw [hsy]
        ring
      · simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, ↓reduceIte, mul_zero,
          add_zero]
      · exact absurd (hfx.trans hfy.symm) hne
  have hnu := hns u hu
  have hnv := hns v hv
  have hb (a b : EuclideanSpace ℝ (BitString n)) :
      inner ℝ a (Matrix.toEuclideanCLM (𝕜 := ℝ) M b) ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * (‖a‖ * ‖b‖) := by
    have h1 := (le_abs_self _).trans (abs_real_inner_le_norm a (Matrix.toEuclideanCLM (𝕜 := ℝ) M b))
    have h2 := mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm b)
      (norm_nonneg a)
    linarith
  have hprod : ‖proj true u‖ * ‖proj false v‖ + ‖proj true v‖ * ‖proj false u‖ ≤ 1 := by
    have hsq : (‖proj true u‖ * ‖proj false v‖ + ‖proj true v‖ * ‖proj false u‖) ^ 2 ≤
        (‖proj true u‖ ^ 2 + ‖proj false u‖ ^ 2) * (‖proj false v‖ ^ 2 + ‖proj true v‖ ^ 2) := by
      nlinarith [sq_nonneg (‖proj true u‖ * ‖proj true v‖ - ‖proj false u‖ * ‖proj false v‖)]
    have h1 : (‖proj true u‖ * ‖proj false v‖ + ‖proj true v‖ * ‖proj false u‖) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ‖proj true u‖, sq_nonneg ‖proj false u‖,
        sq_nonneg ‖proj true v‖, sq_nonneg ‖proj false v‖]
    nlinarith [norm_nonneg (proj true u), norm_nonneg (proj false u),
      norm_nonneg (proj true v), norm_nonneg (proj false v)]
  calc inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ v)
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ *
          (‖proj true u‖ * ‖proj false v‖ + ‖proj true v‖ * ‖proj false u‖) := by
        rw [hsplit]
        linarith [hb (proj true u) (proj false v), hb (proj true v) (proj false u)]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := mul_one _

/-- Exact upper bound `ADV±(threshold n k) ≤ √(k * (n + 1 - k))` for `1 ≤ k ≤ n`. -/
private theorem generalAdversary_threshold_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    generalAdversary (fun _ => True) (threshold n k) ≤ √((k * (n + 1 - k) : ℕ) : ℝ) := by
  rw [generalAdversary_le_iff (Real.sqrt_nonneg _)]
  intro Γ hsym hΓ
  let f := threshold n k
  let M : Matrix (BitString n) (BitString n) ℝ :=
    Matrix.of fun x y => if f x = true ∧ f y = false then Γ x y else 0
  have hsupp : ∀ x y, M x y ≠ 0 → f x = true ∧ f y = false := fun x y h0 =>
    by_contra fun hn => by simp [M, hn] at h0
  have hΓ_le_M : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ :=
    opNorm_le_bipartite_block f Γ hsym fun x y h0 => (hΓ x y h0).2.2
  have hmd : maxDiffNorm M ≤ maxDiffNorm Γ := by
    rw [maxDiffNorm_le_iff (maxDiffNorm_nonneg Γ)]
    intro i
    have heq : M.hadamard (diffMatrix i) = Matrix.of fun x y =>
        if f x = true ∧ f y = false then (Γ.hadamard (diffMatrix i)) x y else 0 := by
      ext x y
      by_cases h : f x = true ∧ f y = false <;> simp [M, Matrix.hadamard_apply, h]
    rw [heq]
    exact (Matrix.opNorm_toEuclideanCLM_mask_le _ _ _).trans
      (norm_toEuclideanCLM_hadamard_le_maxDiffNorm Γ i)
  exact hΓ_le_M.trans ((opNorm_le_sqrt_mul_maxDiffNorm_of_threshold hk1 hkn M hsupp).trans
    (mul_le_mul_of_nonneg_left hmd (Real.sqrt_nonneg _)))

end TensorKernelUpperBound

section LowerBoundAndExact

/-- Directed positive Hamming-1 edge (`x` obtained from `y` by flipping one `false` bit to
`true`). -/
private def posEdge {n : ℕ} (x y : BitString n) : Prop :=
  ∃ i : Fin n, x i = true ∧ y i = false ∧ ∀ j, j ≠ i → x j = y j

private instance {n : ℕ} (x y : BitString n) : Decidable (posEdge x y) := by
  unfold posEdge
  infer_instance

/-- Symmetric adjacent-layer incidence matrix on `(weightLayer n k, weightLayer n (k - 1))`. -/
private def adjacentLayerMatrix (n k : ℕ) : Matrix (BitString n) (BitString n) ℝ :=
  Matrix.of fun x y =>
    if (x ∈ weightLayer n k ∧ y ∈ weightLayer n (k - 1) ∧ posEdge x y) ∨
        (y ∈ weightLayer n k ∧ x ∈ weightLayer n (k - 1) ∧ posEdge y x) then 1 else 0

/-- Every `x ∈ weightLayer n k` has exactly `k` downward Hamming-1 neighbors in
`weightLayer n (k - 1)`. -/
private theorem card_posEdge_weightLayer {n k : ℕ} (hk1 : 1 ≤ k) {x : BitString n}
    (hx : x ∈ weightLayer n k) :
    #{y ∈ weightLayer n (k - 1) | posEdge x y} = k := by
  have hwx : weight x = k := mem_weightLayer.1 hx
  have hcard : #{i : Fin n | x i = true} = k := hwx
  rw [← hcard]
  symm
  refine Finset.card_bij (fun i _ => Function.update x i false) ?_ ?_ ?_
  · intro i hi
    have hxi : x i = true := (mem_filter.1 hi).2
    have hwu := weight_update_false hxi
    exact mem_filter.2 ⟨mem_weightLayer.2 (by rw [hwx] at hwu; omega),
      ⟨i, hxi, by simp, fun j hj => by simp [hj]⟩⟩
  · intro i hi j _ heq
    by_contra hne
    have := congrFun heq i
    simp [hne, (mem_filter.1 hi).2] at this
  · intro y hy
    obtain ⟨_, i, hxi, hyi, hr⟩ := mem_filter.1 hy
    exact ⟨i, mem_filter.2 ⟨mem_univ i, hxi⟩, funext fun j =>
      if hj : j = i then by rw [hj, hyi]; simp else by simp [hj, (hr j hj).symm]⟩

/-- Each coordinate-difference slice `(adjacentLayerMatrix n k) ∘ D_i` has at most one `1` per row
and column, so `maxDiffNorm (adjacentLayerMatrix n k) ≤ 1`. -/
private theorem maxDiffNorm_adjacentLayerMatrix_le_one (n k : ℕ) :
    maxDiffNorm (adjacentLayerMatrix n k) ≤ 1 := by
  have hsym : (adjacentLayerMatrix n k).IsSymm := Matrix.ext fun _ _ => by
    simp only [Matrix.transpose_apply, adjacentLayerMatrix, Matrix.of_apply, or_comm]
  rw [maxDiffNorm_le_iff zero_le_one]
  intro i
  have hrow : ∀ x : BitString n,
      ∑ y : BitString n, |((adjacentLayerMatrix n k).hadamard (diffMatrix i)) x y| ≤ 1 := by
    intro x
    refine (Finset.sum_le_sum fun y _ =>
      show |((adjacentLayerMatrix n k).hadamard (diffMatrix i)) x y| ≤
        if y = Function.update x i (!x i) then 1 else 0 from ?_).trans (by simp)
    by_cases hy : y = Function.update x i (!x i)
    · simp only [hy, ↓reduceIte, Matrix.hadamard_apply, adjacentLayerMatrix, Matrix.of_apply,
        diffMatrix_apply]
      split_ifs <;> norm_num
    · simp only [hy, ↓reduceIte, Matrix.hadamard_apply, adjacentLayerMatrix, Matrix.of_apply,
        diffMatrix_apply]
      have h0 : ¬(((x ∈ weightLayer n k ∧ y ∈ weightLayer n (k - 1) ∧ posEdge x y) ∨
          (y ∈ weightLayer n k ∧ x ∈ weightLayer n (k - 1) ∧ posEdge y x)) ∧ x i ≠ y i) := by
        rintro ⟨⟨_, _, j, hxj, hyj, hr⟩ | ⟨_, _, j, hyj, hxj, hr⟩, hne⟩
        · have hji : j = i := by_contra fun h => hne (hr i (Ne.symm h))
          subst hji
          apply hy
          funext l
          exact if hl : l = j then by rw [hl, hyj, hxj]; simp else by simp [hl, (hr l hl).symm]
        · have hji : j = i := by_contra fun h => hne (hr i (Ne.symm h)).symm
          subst hji
          apply hy
          funext l
          exact if hl : l = j then by rw [hl, hyj, hxj]; simp else by simp [hl, hr l hl]
      by_cases h1 : (x ∈ weightLayer n k ∧ y ∈ weightLayer n (k - 1) ∧ posEdge x y) ∨
          (y ∈ weightLayer n k ∧ x ∈ weightLayer n (k - 1) ∧ posEdge y x)
      · rw [ite_eq_left h1, ite_eq_right (fun hc => h0 ⟨h1, hc⟩)]
        norm_num
      · rw [ite_eq_right h1]
        norm_num
  have hcol : ∀ y : BitString n,
      ∑ x : BitString n, |((adjacentLayerMatrix n k).hadamard (diffMatrix i)) x y| ≤ 1 :=
    fun y => by
      simpa only [Matrix.hadamard_apply, diffMatrix_apply, ne_comm, hsym.apply] using hrow y
  exact (Matrix.opNorm_toEuclideanCLM_le_sqrt _ zero_le_one zero_le_one hrow hcol).trans_eq
    (by norm_num)

/-- Uniform layer-indicator vectors witness `‖adjacentLayerMatrix n k‖ ≥ √(k * (n + 1 - k))`. -/
private theorem sqrt_mul_le_opNorm_adjacentLayerMatrix {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    √((k * (n + 1 - k) : ℕ) : ℝ) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (adjacentLayerMatrix n k)‖ := by
  let L₁ := weightLayer n k
  let L₀ := weightLayer n (k - 1)
  have hL1ne : L₁.Nonempty := weightLayer_nonempty (n := n) hkn
  have hL0ne : L₀.Nonempty := weightLayer_nonempty (n := n) (k := k - 1) (by omega)
  have hc1_pos : (0 : ℝ) < (#L₁ : ℝ) := by exact_mod_cast hL1ne.card_pos
  have hc0_pos : (0 : ℝ) < (#L₀ : ℝ) := by exact_mod_cast hL0ne.card_pos
  let u : EuclideanSpace ℝ (BitString n) :=
    WithLp.toLp 2 fun x => if x ∈ L₁ then (√(#L₁ : ℝ))⁻¹ else 0
  let v : EuclideanSpace ℝ (BitString n) :=
    WithLp.toLp 2 fun y => if y ∈ L₀ then (√(#L₀ : ℝ))⁻¹ else 0
  have hinner :
      inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) (adjacentLayerMatrix n k) v) =
        √((k * (n + 1 - k) : ℕ) : ℝ) := by
    simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, u, v]
    have hred : ∑ x : BitString n, (if x ∈ L₁ then (√(#L₁ : ℝ))⁻¹ else 0) *
          ∑ y : BitString n, adjacentLayerMatrix n k x y *
            (if y ∈ L₀ then (√(#L₀ : ℝ))⁻¹ else 0) =
        (√(#L₁ : ℝ))⁻¹ * (√(#L₀ : ℝ))⁻¹ * ∑ x ∈ L₁, (#{y ∈ L₀ | posEdge x y} : ℝ) := by
      rw [← Finset.sum_subset (subset_univ L₁) (fun _ _ hx => by simp [hx]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hx, ↓reduceIte]
      rw [← Finset.sum_subset (subset_univ L₀) (fun _ _ hy => by simp [hy])]
      have hin : ∀ y ∈ L₀, adjacentLayerMatrix n k x y * (√(#L₀ : ℝ))⁻¹ =
          if posEdge x y then (√(#L₀ : ℝ))⁻¹ else 0 := fun y hy => by
        have hnot_rev : ¬(y ∈ L₁ ∧ x ∈ L₀ ∧ posEdge y x) := fun h => by
          have := mem_weightLayer.1 hx
          have := mem_weightLayer.1 h.2.1
          omega
        simp only [adjacentLayerMatrix, Matrix.of_apply, L₁, L₀] at hx hy hnot_rev ⊢
        simp only [hx, hy, true_and, hnot_rev, or_false]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun y hy => by simp only [hy, ↓reduceIte]; exact hin y hy,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hred, Finset.sum_congr rfl fun x hx => by rw [card_posEdge_weightLayer hk1 hx],
      Finset.sum_const, nsmul_eq_mul]
    have hchoose : n.choose k * k = n.choose (k - 1) * (n + 1 - k) := by
      cases k with
      | zero => omega
      | succ k' =>
        simpa [Nat.add_sub_cancel, show n + 1 - (k' + 1) = n - k' by omega] using
          Nat.choose_succ_right_eq n k'
    have hratio : (#L₁ : ℝ) * (k : ℝ) = (#L₀ : ℝ) * ((n + 1 - k : ℕ) : ℝ) := by
      rw [show (#L₁ : ℝ) = (n.choose k : ℝ) by exact_mod_cast card_weightLayer n k,
        show (#L₀ : ℝ) = (n.choose (k - 1) : ℝ) by exact_mod_cast card_weightLayer n (k - 1)]
      exact_mod_cast hchoose
    have hsq : ((√(#L₁ : ℝ))⁻¹ * (√(#L₀ : ℝ))⁻¹ * ((#L₁ : ℝ) * (k : ℝ))) ^ 2 =
        ((k * (n + 1 - k) : ℕ) : ℝ) := by
      rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hc1_pos.le, Real.sq_sqrt hc0_pos.le,
        Nat.cast_mul]
      field_simp [hc1_pos.ne', hc0_pos.ne']
      nlinarith
    rw [← Real.sqrt_sq
      (by positivity : 0 ≤ (√(#L₁ : ℝ))⁻¹ * (√(#L₀ : ℝ))⁻¹ * ((#L₁ : ℝ) * (k : ℝ))), hsq]
  rw [← hinner]
  exact (le_abs_self _).trans (Matrix.abs_inner_toEuclideanCLM_le_opNorm (adjacentLayerMatrix n k)
    (norm_uniform_indicator_le_one L₁ hL1ne) (norm_uniform_indicator_le_one L₀ hL0ne))

/-- Matching lower bound `√(k * (n + 1 - k)) ≤ ADV(threshold n k)` via the symmetric
adjacent-layer incidence matrix on `(weightLayer n k, weightLayer n (k - 1))`. -/
private theorem sqrt_mul_le_spectralAdversary_threshold {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    √((k * (n + 1 - k) : ℕ) : ℝ) ≤ spectralAdversary (fun _ => True) (threshold n k) := by
  let Γ := adjacentLayerMatrix n k
  have hsym : Γ.IsSymm := Matrix.ext fun _ _ => by
    simp only [Matrix.transpose_apply, Γ, adjacentLayerMatrix, Matrix.of_apply, or_comm]
  have hnn : ∀ x y, 0 ≤ Γ x y := fun _ _ => by
    dsimp only [Γ, adjacentLayerMatrix, Matrix.of_apply]
    split_ifs <;> norm_num
  have hΓ : IsAdversaryMatrix (fun _ => True) (threshold n k) Γ := fun x y hne => by
    have hcond : (x ∈ weightLayer n k ∧ y ∈ weightLayer n (k - 1) ∧ posEdge x y) ∨
        (y ∈ weightLayer n k ∧ x ∈ weightLayer n (k - 1) ∧ posEdge y x) := by
      by_contra h
      apply hne
      dsimp only [Γ, adjacentLayerMatrix, Matrix.of_apply]
      rw [ite_eq_right h]
    refine ⟨trivial, trivial, ?_⟩
    rcases hcond with ⟨hx, hy, _⟩ | ⟨hy, hx, _⟩
    · have h1 : threshold n k x = true := threshold_eq_true_iff.2 (mem_weightLayer.1 hx).ge
      have h0 : threshold n k y = false := by
        rw [← Bool.not_eq_true, threshold_eq_true_iff, mem_weightLayer.1 hy]
        omega
      simp [h1, h0]
    · have h1 : threshold n k y = true := threshold_eq_true_iff.2 (mem_weightLayer.1 hy).ge
      have h0 : threshold n k x = false := by
        rw [← Bool.not_eq_true, threshold_eq_true_iff, mem_weightLayer.1 hx]
        omega
      simp [h1, h0]
  have hnorm_ge := sqrt_mul_le_opNorm_adjacentLayerMatrix hk1 hkn
  have hmd_le := maxDiffNorm_adjacentLayerMatrix_le_one n k
  have hmd_pos : 0 < maxDiffNorm Γ := by
    rcases (maxDiffNorm_nonneg Γ).eq_or_lt with h0 | hpos
    · exfalso
      have h0' : Γ = 0 := eq_zero_of_maxDiffNorm_eq_zero hΓ h0.symm
      have : 0 < √((k * (n + 1 - k) : ℕ) : ℝ) :=
        Real.sqrt_pos.2 (by exact_mod_cast Nat.mul_pos (by omega) (by omega))
      linarith [hnorm_ge.trans (by simp [Γ, h0'] : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ 0)]
    · exact hpos
  calc √((k * (n + 1 - k) : ℕ) : ℝ)
      = √((k * (n + 1 - k) : ℕ) : ℝ) / 1 := (div_one _).symm
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ :=
        div_le_div₀ (norm_nonneg _) hnorm_ge hmd_pos hmd_le
    _ ≤ spectralAdversary (fun _ => True) (threshold n k) := le_spectralAdversary hsym hnn hΓ

/-- **Exact nonnegative spectral adversary bound**: `ADV(threshold n k) = √(k * (n + 1 - k))`. -/
theorem spectralAdversary_threshold_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    spectralAdversary (fun _ => True) (threshold n k) = √((k * (n + 1 - k) : ℕ) : ℝ) :=
  le_antisymm
    ((spectralAdversary_le_generalAdversary _ _).trans (generalAdversary_threshold_le hk1 hkn))
    (sqrt_mul_le_spectralAdversary_threshold hk1 hkn)

/-- **Exact negative-weight adversary bound**: `ADV±(threshold n k) = √(k * (n + 1 - k))`. -/
theorem generalAdversary_threshold_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    generalAdversary (fun _ => True) (threshold n k) = √((k * (n + 1 - k) : ℕ) : ℝ) :=
  le_antisymm (generalAdversary_threshold_le hk1 hkn)
    ((sqrt_mul_le_spectralAdversary_threshold hk1 hkn).trans
      (spectralAdversary_le_generalAdversary _ _))

/-- Exact squared negative-weight adversary bound `ADV±(threshold n k)² = k * (n + 1 - k)`. -/
theorem generalAdversary_threshold_sq_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    generalAdversary (fun _ => True) (threshold n k) ^ 2 = ((k * (n + 1 - k) : ℕ) : ℝ) := by
  rw [generalAdversary_threshold_eq hk1 hkn, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **Exact squared negative-weight adversary ceiling for majority**:
`ADV±(majority n)² = ⌊(n + 1)² / 4⌋` for all `n : ℕ`. -/
theorem generalAdversary_majority_sq_eq (n : ℕ) :
    generalAdversary (fun _ => True) (majority n) ^ 2 = (((n + 1) ^ 2 / 4 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : generalAdversary (fun _ : BitString 0 => True) (majority 0) ≤ 0 := by
      rw [generalAdversary_le_iff le_rfl]
      intro Γ _ hΓ
      have hΓ0 : Γ = 0 := Matrix.ext fun x y => by_contra fun hne =>
        (hΓ x y hne).2.2 (congrArg (majority 0) (Subsingleton.elim x y))
      simp [hΓ0]
    simp [le_antisymm h0 (generalAdversary_nonneg _ _)]
  · rw [majority, generalAdversary_threshold_sq_eq (by omega) (by omega)]
    congr 1
    rcases (show 2 * ((n + 1) / 2) = n ∨ 2 * ((n + 1) / 2) = n + 1 by omega) with h | h
    · rw [show n + 1 - (n + 1) / 2 = (n + 1) / 2 + 1 by omega]
      have : (n + 1) ^ 2 = 4 * ((n + 1) / 2 * ((n + 1) / 2 + 1)) + 1 := by nlinarith
      omega
    · rw [show n + 1 - (n + 1) / 2 = (n + 1) / 2 by omega]
      have : (n + 1) ^ 2 = 4 * ((n + 1) / 2 * ((n + 1) / 2)) := by nlinarith
      omega

end LowerBoundAndExact

end Cslib.Quantum
