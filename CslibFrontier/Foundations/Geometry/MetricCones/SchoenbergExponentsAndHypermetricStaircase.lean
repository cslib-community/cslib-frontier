/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.MetricCones.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Three-Cone Schoenberg Exponents, Hypermetric Staircase, and `K_7 - C_5` Stratification

This module formalizes exact Schoenberg negative-type exponents, hypermetric cone thresholds,
and cut-cone thresholds for `{0, 1, 2}` graph kernels (including diameter-`2` shortest-path
metrics), complete bipartite graphs `K_{s,t}`, the `7`-point graph `K_7 - C_5`, and odd cycles
`C_{2m+1}` (following Schoenberg 1938, Avis 1980, and Deza–Laurent 1997):

1. **Master `{0, 1, 2}` / diameter-`2` Schoenberg exponent equivalence**
   (`isNegTypeKernel_diamTwo_rpow_iff`):
   for any finite irreflexive symmetric relation `adj` whose adjacency quadratic form on zero-sum
   vectors has attained minimum `-τ` (`τ > 1`), the powered `{0, 1, 2}` kernel `d^p` (`p > 0`,
   giving the powered shortest-path metric when `adj` has diameter `2`) has negative type if and
   only if `p ≤ log₂(τ / (τ - 1))`.
2. **Complete bipartite three-cone stratification** (`kBipDist_negType_iff`,
   `kBipDist_balanced_three_cone_iff`, `kBipDist_nearBalanced_cut_vs_neg`):
   exact negative-type exponent `2^p ≤ 2st / (2st - s - t)` for `K_{s,t}`, coinciding with both
   the cut-cone and hypermetric thresholds `t / (t - 1)` on balanced `K_{t,t}` (`t ≥ 3`), while
   strictly separating `CUT = HYP` (`(s + 1) / s`) from `NEG` (`2s(s + 1) / (2s² - 1)`) on
   near-balanced `K_{s, s+1}` (`s ≥ 2`).
3. **Infinite hypermetric staircase** (`kBipCritDist_mem_neg_and_hypPrev_not_hypNext`):
   for every `s ≥ 2`, the critical near-balanced metric `kBipCritDist s` lies in
   `(MET ∩ NEG ∩ HYP_{2s-1}) \ HYP_{2s+1}`.
4. **Four-regime `K_7 - C_5` stratification** (`k7MinusC5Dist_three_cone_iff`):
   exact separation `p_cut = log₂(9/5) < p_HYP = 1 < p* = log₂((3 + √5)/2)` on `K_7 - C_5`,
   witnessed by a symmetric `4`-orbit rational cut decomposition, an `E_7` sum-of-squares
   hypermetric certificate, and a `C_5` golden-ratio negative-type certificate.
5. **Odd cycles `C_{2m+1}`** (`oddCycleDist_negType_iff_fourier`,
   `oddCycleDist_cut_and_schoenberg_gap`):
   exact real Fourier criterion for negative type of `d_{C_{2m+1}}^p`, exact cut-cone threshold
   `p ≤ 1`, explicit strict Schoenberg gap above `1` at `1 + log_m(1 + 1/(8m²))`, failure at
   `p = 2`, and exact `C_5` threshold `2^p ≤ (3 + √5)/2`.

## REFEREE WATCH

AI-agent assisted formalization, NOT human peer review. This module carries a mandatory
`REFEREE WATCH` flag for human mathematician referee review of the literature attribution
(Schoenberg 1938, Avis 1980, Deza–Laurent 1997), cone definitions (`IsNegTypeKernel`,
`IsGraphHypermetricAt`, `IsGraphHypermetric`, `MemFinsetCutCone`), and exact four-regime
`K_7 - C_5` / odd-cycle exponent statements.

## Main definitions

* `Cslib.Geometry.MetricCones.distRpow`: pointwise `p`-th power of a distance kernel keeping
  zeros fixed.
* `Cslib.Geometry.MetricCones.IsNegTypeKernel`: Schoenberg negative-type kernel predicate.
* `Cslib.Geometry.MetricCones.IsGraphHypermetricAt`: `k`-bounded hypermetric cone `HYP_k`.
* `Cslib.Geometry.MetricCones.IsGraphHypermetric`: full hypermetric cone `HYP`.
* `Cslib.Geometry.MetricCones.MemFinsetCutCone`: finite positive cut-cone membership `CUT`.
* `Cslib.Geometry.MetricCones.kBipDist`: graph metric of the complete bipartite graph `K_{s,t}`.
* `Cslib.Geometry.MetricCones.kBipCritDist`: critical `NEG`-boundary metric on `K_{s,s+1}`.
* `Cslib.Geometry.MetricCones.k7MinusC5Dist`: graph metric of `K_7 - C_5`.
* `Cslib.Geometry.MetricCones.oddCycleDist`: shortest-path metric of the odd cycle `C_{2m+1}`.

## Main results

* `Cslib.Geometry.MetricCones.isNegTypeKernel_diamTwo_rpow_iff`
* `Cslib.Geometry.MetricCones.kBipDist_negType_iff`
* `Cslib.Geometry.MetricCones.kBipDist_balanced_three_cone_iff`
* `Cslib.Geometry.MetricCones.kBipDist_nearBalanced_cut_vs_neg`
* `Cslib.Geometry.MetricCones.kBipCritDist_mem_neg_and_hypPrev_not_hypNext`
* `Cslib.Geometry.MetricCones.k7MinusC5Dist_three_cone_iff`
* `Cslib.Geometry.MetricCones.oddCycleDist_negType_iff_fourier`
* `Cslib.Geometry.MetricCones.oddCycleDist_cut_and_schoenberg_gap`
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.Geometry.MetricCones

open scoped Classical in
/-- Pointwise `p`-th power of a real-valued distance kernel, preserving zeros identically. -/
@[expose] noncomputable def distRpow {V : Type*} (d : V → V → ℝ) (p : ℝ) (x y : V) : ℝ :=
  if d x y = 0 then 0 else d x y ^ p

/-- A finite symmetric zero-diagonal kernel `d` has Schoenberg negative type (`NEG`). -/
@[expose] def IsNegTypeKernel {V : Type*} [Fintype V] (d : V → V → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧ HasNegativeType d

/-- A finite symmetric zero-diagonal kernel `d` lies in the `k`-hypermetric cone `HYP_k`. -/
@[expose] def IsGraphHypermetricAt {V : Type*} [Fintype V] (k : ℕ) (d : V → V → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
    ∀ b : V → ℤ, (∑ x, b x) = 1 → (∑ x, |b x|) ≤ (k : ℤ) →
      (∑ x, ∑ y, (b x : ℝ) * (b y : ℝ) * d x y) ≤ 0

/-- A finite symmetric zero-diagonal kernel `d` lies in the full hypermetric cone `HYP`. -/
@[expose] def IsGraphHypermetric {V : Type*} [Fintype V] (d : V → V → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
    ∀ b : V → ℤ, (∑ x, b x) = 1 → (∑ x, ∑ y, (b x : ℝ) * (b y : ℝ) * d x y) ≤ 0

/-! ### Private Cone & Cut-Metric Helpers -/

private lemma distRpow_of_eq_zero {V : Type*} (d : V → V → ℝ) (p : ℝ) {x y : V}
    (h : d x y = 0) : distRpow d p x y = 0 := by
  simp only [distRpow, h, ↓reduceIte]

private lemma distRpow_of_ne_zero {V : Type*} (d : V → V → ℝ) (p : ℝ) {x y : V}
    (h : d x y ≠ 0) : distRpow d p x y = d x y ^ p := by
  simp only [distRpow, h, ↓reduceIte]

private lemma distRpow_of_eq_one {V : Type*} (d : V → V → ℝ) (p : ℝ) {x y : V}
    (h : d x y = 1) : distRpow d p x y = 1 := by
  rw [distRpow_of_ne_zero d p (by rw [h]; norm_num), h, Real.one_rpow]

private lemma distRpow_of_eq_two {V : Type*} (d : V → V → ℝ) (p : ℝ) {x y : V}
    (h : d x y = 2) : distRpow d p x y = (2 : ℝ) ^ p := by
  rw [distRpow_of_ne_zero d p (by rw [h]; norm_num), h]

private lemma memFinsetCutCone_add_smul {V : Type*} [Fintype V] [DecidableEq V]
    {d₁ d₂ : V → V → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : MemFinsetCutCone d₁) (h₂ : MemFinsetCutCone d₂) :
    MemFinsetCutCone (fun x y => a * d₁ x y + b * d₂ x y) := by
  rcases h₁ with ⟨w₁, hw₁, hd₁⟩
  rcases h₂ with ⟨w₂, hw₂, hd₂⟩
  refine ⟨fun S => a * w₁ S + b * w₂ S, fun S => by nlinarith [hw₁ S, hw₂ S], fun x y => ?_⟩
  dsimp only
  rw [hd₁ x y, hd₂ x y, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

private lemma memFinsetCutCone_discrete {V : Type*} [Fintype V] [DecidableEq V] :
    MemFinsetCutCone (fun x y : V => if x = y then (0 : ℝ) else 1) := by
  refine memFinsetCutCone_of_family _ (fun v : V => ({v} : Finset V)) (fun _ => (1 / 2 : ℝ))
    (fun _ => by norm_num) (fun x y => ?_)
  by_cases hxy : x = y
  · subst hxy
    simp [subsetCutMetric]
  · simp only [hxy, ↓reduceIte]
    have hsplit : ∀ v : V, (1 / 2 : ℝ) * subsetCutMetric {v} x y =
        (if v = x then (1 / 2 : ℝ) else 0) + (if v = y then (1 / 2 : ℝ) else 0) := by
      intro v
      by_cases hvx : v = x
      · subst hvx
        have hyne : y ≠ v := Ne.symm hxy
        simp [subsetCutMetric, hxy, hyne]
      · by_cases hvy : v = y
        · subst hvy
          simp [subsetCutMetric, hvx, hxy]
        · have hxne : x ≠ v := Ne.symm hvx
          have hyne : y ≠ v := Ne.symm hvy
          simp [subsetCutMetric, hvx, hvy, hxne, hyne]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    norm_num

private lemma isGraphHypermetric_of_memFinsetCutCone {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → V → ℝ} (h : MemFinsetCutCone d) : IsGraphHypermetric d := by
  rcases h with ⟨w, hw, hd⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [hd x x]
    exact Finset.sum_eq_zero fun S _ => by simp
  · intro x y
    rw [hd x y, hd y x]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [subsetCutMetric_comm]
  · intro b hb
    have hrew : ∑ x, ∑ y, (b x : ℝ) * (b y : ℝ) * d x y =
        ∑ S : Finset V, w S * (∑ x, ∑ y, (b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y) := by
      calc ∑ x, ∑ y, (b x : ℝ) * (b y : ℝ) * d x y
          = ∑ x, ∑ y, ∑ S : Finset V, w S * ((b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [hd x y, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => by ring
        _ = ∑ x, ∑ S : Finset V, ∑ y, w S * ((b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ S : Finset V, ∑ x, ∑ y, w S * ((b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y) :=
            Finset.sum_comm
        _ = ∑ S : Finset V, w S * (∑ x, ∑ y, (b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
    rw [hrew]
    refine Finset.sum_nonpos fun S _ => mul_nonpos_of_nonneg_of_nonpos (hw S) ?_
    let m : ℤ := ∑ x ∈ S, b x
    have hcomp : ∑ x ∈ Sᶜ, b x = 1 - m := by
      have htot := Finset.sum_add_sum_compl S b
      linarith
    have hq : ∑ x, ∑ y, (b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y =
        2 * (m : ℝ) * (1 - (m : ℝ)) := by
      have h1 : ∀ x, ∑ y, (b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y =
          (∑ y ∈ S, (b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y) +
          (∑ y ∈ Sᶜ, (b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y) := fun x =>
        (Finset.sum_add_sum_compl S (fun y => (b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y)).symm
      simp_rw [h1]
      rw [← Finset.sum_add_sum_compl S (fun x => _)]
      have hSS : ∑ x ∈ S, ∑ y ∈ S, (b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y = 0 :=
        Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by
          simp [subsetCutMetric, hx, hy]
      have hCC : ∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ, (b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y = 0 :=
        Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by
          have hx' : x ∉ S := Finset.mem_compl.mp hx
          have hy' : y ∉ S := Finset.mem_compl.mp hy
          simp [subsetCutMetric, hx', hy']
      have hSC : ∑ x ∈ S, ∑ y ∈ Sᶜ, (b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y =
          (m : ℝ) * (1 - (m : ℝ)) := by
        calc ∑ x ∈ S, ∑ y ∈ Sᶜ, (b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y
            = ∑ x ∈ S, ∑ y ∈ Sᶜ, (b x : ℝ) * (b y : ℝ) := by
              refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
              have hy' : y ∉ S := Finset.mem_compl.mp hy
              simp [subsetCutMetric, hx, hy']
          _ = (∑ x ∈ S, (b x : ℝ)) * (∑ y ∈ Sᶜ, (b y : ℝ)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
          _ = (m : ℝ) * (1 - (m : ℝ)) := by
              have hS' : (∑ x ∈ S, (b x : ℝ)) = (m : ℝ) := by simp [m]
              have hC' : (∑ y ∈ Sᶜ, (b y : ℝ)) = ((1 - m : ℤ) : ℝ) := by
                rw [← hcomp]; simp
              rw [hS', hC']; push_cast; ring
      have hCS : ∑ x ∈ Sᶜ, ∑ y ∈ S, (b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y =
          (1 - (m : ℝ)) * (m : ℝ) := by
        calc ∑ x ∈ Sᶜ, ∑ y ∈ S, (b x : ℝ) * (b y : ℝ) * subsetCutMetric S x y
            = ∑ x ∈ Sᶜ, ∑ y ∈ S, (b x : ℝ) * (b y : ℝ) := by
              refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
              have hx' : x ∉ S := Finset.mem_compl.mp hx
              simp [subsetCutMetric, hx', hy]
          _ = (∑ x ∈ Sᶜ, (b x : ℝ)) * (∑ y ∈ S, (b y : ℝ)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
          _ = (1 - (m : ℝ)) * (m : ℝ) := by
              have hS' : (∑ y ∈ S, (b y : ℝ)) = (m : ℝ) := by simp [m]
              have hC' : (∑ x ∈ Sᶜ, (b x : ℝ)) = ((1 - m : ℤ) : ℝ) := by
                rw [← hcomp]; simp
              rw [hS', hC']; push_cast; ring
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hSS, hCC, hSC, hCS]
      ring
    rw [hq]
    have hm : (0 : ℤ) ≤ m * (m - 1) := by
      rcases le_or_gt m 0 with hle | hgt <;> nlinarith
    have hmR : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by exact_mod_cast hm
    nlinarith

private lemma isGraphHypermetric_add_smul {V : Type*} [Fintype V]
    {d₁ d₂ : V → V → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : IsGraphHypermetric d₁) (h₂ : IsGraphHypermetric d₂) :
    IsGraphHypermetric (fun x y => a * d₁ x y + b * d₂ x y) := by
  refine ⟨fun x => by dsimp only; rw [h₁.left x, h₂.left x]; ring,
    fun x y => by dsimp only; rw [h₁.right.left x y, h₂.right.left x y], fun c hc => ?_⟩
  have hsplit : ∑ x, ∑ y, (c x : ℝ) * (c y : ℝ) * (a * d₁ x y + b * d₂ x y) =
      a * (∑ x, ∑ y, (c x : ℝ) * (c y : ℝ) * d₁ x y) +
      b * (∑ x, ∑ y, (c x : ℝ) * (c y : ℝ) * d₂ x y) := by
    simp_rw [show ∀ x y, (c x : ℝ) * (c y : ℝ) * (a * d₁ x y + b * d₂ x y) =
      a * ((c x : ℝ) * (c y : ℝ) * d₁ x y) + b * ((c x : ℝ) * (c y : ℝ) * d₂ x y)
      by intro x y; ring]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit]
  nlinarith [h₁.right.right c hc, h₂.right.right c hc]

private lemma diamTwo_interp {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (α₀ α : ℝ) (hα₀ : 1 < α₀)
    (hd : ∀ x y, d x y = 0 ∨ d x y = 1 ∨ d x y = 2)
    (hdiag : ∀ x y, d x y = 0 ↔ x = y) :
    ∀ x y, (if d x y = 0 then (0 : ℝ) else if d x y = 1 then 1 else α) =
      ((α₀ - α) / (α₀ - 1)) * (if x = y then 0 else 1) +
      ((α - 1) / (α₀ - 1)) * (if d x y = 0 then 0 else if d x y = 1 then 1 else α₀) := by
  intro x y
  have hden : α₀ - 1 ≠ 0 := by linarith
  rcases hd x y with h0 | h1 | h2
  · have hxy : x = y := (hdiag x y).mp h0
    rw [h0]
    simp only [hxy, ↓reduceIte, mul_zero, add_zero]
  · have hxy : x ≠ y := fun h => by have := (hdiag x y).mpr h; linarith
    simp only [h1, hxy, ↓reduceIte, one_ne_zero]
    field_simp [hden]
    ring
  · have hxy : x ≠ y := fun h => by have := (hdiag x y).mpr h; linarith
    simp only [h2, hxy, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    field_simp [hden]
    ring

/-! ### Section 1: Master Diameter-2 Schoenberg Exponent Equivalence -/

/-- Master zero-subordination Schoenberg exponent equivalence for `{0, 1, 2}` kernels of
irreflexive symmetric relations (in particular, shortest-path metrics of diameter-`2` graphs). -/
theorem isNegTypeKernel_diamTwo_rpow_iff {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hirr : ∀ x, ¬ adj x x)
    (hsym : ∀ ⦃x y⦄, adj x y → adj y x)
    {τ p : ℝ} (hτ : 1 < τ) (hp : 0 < p)
    (hmin : ∀ c : V → ℝ, (∑ x, c x) = 0 →
      -τ * (∑ x, c x ^ 2) ≤ ∑ x, ∑ y, if adj x y then c x * c y else 0)
    (hatt : ∃ c : V → ℝ, (∑ x, c x) = 0 ∧ (∃ x, c x ≠ 0) ∧
      (∑ x, ∑ y, if adj x y then c x * c y else 0) = -τ * (∑ x, c x ^ 2)) :
    IsNegTypeKernel (distRpow (fun x y => if x = y then 0 else if adj x y then 1 else 2) p) ↔
      p ≤ Real.logb 2 (τ / (τ - 1)) := by
  let d : V → V → ℝ := fun x y => if x = y then 0 else if adj x y then 1 else 2
  let α : ℝ := (2 : ℝ) ^ p
  have hα_gt : 1 < α := Real.one_lt_rpow (by norm_num) hp
  have hdp : ∀ x y, distRpow d p x y =
      α - (if x = y then α else 0) - (α - 1) * (if adj x y then 1 else 0) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      have h0 : d x x = 0 := by simp [d]
      rw [distRpow_of_eq_zero d p h0]
      simp [hirr x]
    · by_cases hadj : adj x y
      · have h1 : d x y = 1 := by simp [d, hxy, hadj]
        rw [distRpow_of_eq_one d p h1]
        simp [hxy, hadj]
      · have h2 : d x y = 2 := by simp [d, hxy, hadj]
        rw [distRpow_of_eq_two d p h2]
        simp [hxy, hadj, α]
  have hdiag : ∀ x, distRpow d p x x = 0 := fun x => distRpow_of_eq_zero d p (by simp [d])
  have hsym_dp : ∀ x y, distRpow d p x y = distRpow d p y x := by
    intro x y
    have hsym_d : d x y = d y x := by
      by_cases hxy : x = y
      · subst hxy; rfl
      · have hyx : y ≠ x := Ne.symm hxy
        by_cases hadj : adj x y
        · simp [d, hxy, hyx, hadj, hsym hadj]
        · have hna : ¬ adj y x := fun h => hadj (hsym h)
          simp [d, hxy, hyx, hadj, hna]
    simp only [distRpow, hsym_d]
  have hquad : ∀ c : V → ℝ, (∑ x, c x) = 0 →
      ∑ x, ∑ y, c x * c y * distRpow d p x y =
        -α * (∑ x, c x ^ 2) - (α - 1) * (∑ x, ∑ y, if adj x y then c x * c y else 0) := by
    intro c hc
    have hterm : ∀ x y, c x * c y * distRpow d p x y =
        α * (c x * c y) - (if x = y then α * c x ^ 2 else 0) -
          (α - 1) * (if adj x y then c x * c y else 0) := by
      intro x y
      rw [hdp x y]
      by_cases hxy : x = y
      · subst hxy
        simp only [hirr x, ↓reduceIte]
        ring
      · by_cases hadj : adj x y <;> simp only [hxy, hadj, ↓reduceIte] <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have h1 : ∑ x, ∑ y, α * (c x * c y) = 0 := by
      have : ∀ x, ∑ y, α * (c x * c y) = α * c x * ∑ y, c y := by
        intro x
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [this, hc, mul_zero, Finset.sum_const_zero]
    have h2 : ∑ x, ∑ y, (if x = y then α * c x ^ 2 else 0) = α * ∑ x, c x ^ 2 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    have h3 : ∑ x, ∑ y, (α - 1) * (if adj x y then c x * c y else 0) =
        (α - 1) * ∑ x, ∑ y, if adj x y then c x * c y else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [h1, h2, h3]
    ring
  have hτ_pos : 0 < τ - 1 := by linarith
  have hratio_pos : 0 < τ / (τ - 1) := div_pos (by linarith) hτ_pos
  rw [Real.le_logb_iff_rpow_le (by norm_num) hratio_pos]
  constructor
  · intro hneg
    rcases hatt with ⟨c, hc0, ⟨x₀, hx₀⟩, hceq⟩
    have hle := hneg.right.right c hc0
    rw [hquad c hc0, hceq] at hle
    have hsq_pos : 0 < ∑ x, c x ^ 2 :=
      Finset.sum_pos' (fun x _ => sq_nonneg (c x)) ⟨x₀, Finset.mem_univ _, sq_pos_of_ne_zero hx₀⟩
    have hcoeff : (α - 1) * τ - α ≤ 0 := by nlinarith
    rw [le_div_iff₀ hτ_pos]
    linarith
  · intro hα_le
    refine ⟨hdiag, hsym_dp, fun c hc0 => ?_⟩
    rw [hquad c hc0]
    have hα_mul : α * (τ - 1) ≤ τ := (le_div_iff₀ hτ_pos).mp hα_le
    have hmin_c := hmin c hc0
    have hsq_nn : 0 ≤ ∑ x, c x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg (c x)
    nlinarith

/-! ### Section 2: Complete Bipartite Graphs `K_{s, t}` -/

/-- Shortest-path graph metric on the complete bipartite graph `K_{s, t}`. -/
@[expose] def kBipDist (s t : ℕ) : Fin s ⊕ Fin t → Fin s ⊕ Fin t → ℝ
  | .inl i, .inl j => if i = j then 0 else 2
  | .inr i, .inr j => if i = j then 0 else 2
  | .inl _, .inr _ | .inr _, .inl _ => 1

private def kBipAdj (s t : ℕ) : Fin s ⊕ Fin t → Fin s ⊕ Fin t → Prop
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

private instance (s t : ℕ) : DecidableRel (kBipAdj s t) := fun x y => by
  cases x <;> cases y <;> unfold kBipAdj <;> infer_instance

private lemma kBipDist_eq_diamTwo (s t : ℕ) (x y : Fin s ⊕ Fin t) :
    kBipDist s t x y = if x = y then 0 else if kBipAdj s t x y then 1 else 2 := by
  cases x <;> cases y <;> simp [kBipDist, kBipAdj]

/-- Exact Schoenberg negative-type exponent threshold for `K_{s, t}` (`s, t ≥ 2`, `s + t ≥ 5`). -/
theorem kBipDist_negType_iff {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (hst : 5 ≤ s + t)
    {p : ℝ} (hp : 0 < p) :
    IsNegTypeKernel (distRpow (kBipDist s t) p) ↔
      (2 : ℝ) ^ p ≤ (2 * s * t : ℝ) / (2 * s * t - s - t) := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hstR : (5 : ℝ) ≤ (s : ℝ) + t := by exact_mod_cast hst
  let τ : ℝ := (2 * (s : ℝ) * t) / ((s : ℝ) + t)
  have hst_pos : (0 : ℝ) < (s : ℝ) + t := by linarith
  have hden_pos : (0 : ℝ) < 2 * (s : ℝ) * t - s - t := by nlinarith
  have hτ_gt : 1 < τ := by
    rw [one_lt_div hst_pos]
    linarith
  have hratio : τ / (τ - 1) = (2 * (s : ℝ) * t) / (2 * (s : ℝ) * t - s - t) := by
    have hτ1 : τ - 1 = (2 * (s : ℝ) * t - s - t) / ((s : ℝ) + t) := by
      dsimp only [τ]; field_simp [hst_pos.ne']; ring
    rw [hτ1]
    dsimp only [τ]
    field_simp [hst_pos.ne', hden_pos.ne']
  have hquad_bip : ∀ c : Fin s ⊕ Fin t → ℝ,
      (∑ x, ∑ y, if kBipAdj s t x y then c x * c y else 0) =
        2 * (∑ i : Fin s, c (.inl i)) * (∑ j : Fin t, c (.inr j)) := by
    intro c
    simp_rw [Fintype.sum_sum_type, kBipAdj]
    simp only [↓reduceIte, Finset.sum_const_zero, add_zero, zero_add]
    have h1 : ∑ i : Fin s, ∑ j : Fin t, c (.inl i) * c (.inr j) =
        (∑ i : Fin s, c (.inl i)) * (∑ j : Fin t, c (.inr j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have h2 : ∑ j : Fin t, ∑ i : Fin s, c (.inr j) * c (.inl i) =
        (∑ j : Fin t, c (.inr j)) * (∑ i : Fin s, c (.inl i)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    rw [h1, h2]
    ring
  have hmin : ∀ c : Fin s ⊕ Fin t → ℝ, (∑ x, c x) = 0 →
      -τ * (∑ x, c x ^ 2) ≤ ∑ x, ∑ y, if kBipAdj s t x y then c x * c y else 0 := by
    intro c hc
    rw [hquad_bip c, Fintype.sum_sum_type] at *
    set A : ℝ := ∑ i : Fin s, c (.inl i)
    set B : ℝ := ∑ j : Fin t, c (.inr j)
    have hB : B = -A := by linarith
    have hcs1 : A ^ 2 ≤ (s : ℝ) * ∑ i : Fin s, c (.inl i) ^ 2 := by
      simpa [A] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin s => c (.inl i)))
    have hcs2 : B ^ 2 ≤ (t : ℝ) * ∑ j : Fin t, c (.inr j) ^ 2 := by
      simpa [B] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin t => c (.inr j)))
    rw [hB] at hcs2 ⊢
    have hs_pos : (0 : ℝ) < s := by linarith
    have ht_pos : (0 : ℝ) < t := by linarith
    have hcomb : ((s : ℝ) + t) * A ^ 2 ≤
        (s : ℝ) * t * ((∑ i : Fin s, c (.inl i) ^ 2) + ∑ j : Fin t, c (.inr j) ^ 2) := by
      have h1 : (t : ℝ) * A ^ 2 ≤ (s : ℝ) * t * ∑ i : Fin s, c (.inl i) ^ 2 := by nlinarith
      have h2 : (s : ℝ) * A ^ 2 ≤ (s : ℝ) * t * ∑ j : Fin t, c (.inr j) ^ 2 := by nlinarith
      linarith
    have hle : A ^ 2 ≤ ((s : ℝ) * t / ((s : ℝ) + t)) *
        ((∑ i : Fin s, c (.inl i) ^ 2) + ∑ j : Fin t, c (.inr j) ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hst_pos]
      linarith
    have hτ_eq : τ = 2 * ((s : ℝ) * t / ((s : ℝ) + t)) := by dsimp only [τ]; ring
    rw [hτ_eq]
    nlinarith
  have hatt : ∃ c : Fin s ⊕ Fin t → ℝ, (∑ x, c x) = 0 ∧ (∃ x, c x ≠ 0) ∧
      (∑ x, ∑ y, if kBipAdj s t x y then c x * c y else 0) = -τ * (∑ x, c x ^ 2) := by
    let c : Fin s ⊕ Fin t → ℝ := Sum.elim (fun _ => (t : ℝ)) (fun _ => -(s : ℝ))
    refine ⟨c, ?_, ?_, ?_⟩
    · simp [c, Fintype.sum_sum_type, mul_comm]
    · refine ⟨Sum.inl ⟨0, by omega⟩, ?_⟩
      simp only [c, Sum.elim_inl]
      linarith
    · rw [hquad_bip c, Fintype.sum_sum_type]
      simp only [c, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp only [τ]
      field_simp [hst_pos.ne']
      ring
  have hfun : kBipDist s t = fun x y => if x = y then 0 else if kBipAdj s t x y then 1 else 2 :=
    funext fun x => funext fun y => kBipDist_eq_diamTwo s t x y
  rw [hfun, isNegTypeKernel_diamTwo_rpow_iff (kBipAdj s t) (fun x => by cases x <;> simp [kBipAdj])
    (fun x y h => by cases x <;> cases y <;> simp [kBipAdj] at h ⊢) hτ_gt hp hmin hatt,
    hratio, Real.le_logb_iff_rpow_le (by norm_num) (div_pos (by nlinarith) hden_pos)]

private lemma kBipDist_rpow_eq (s t : ℕ) {p : ℝ} (x y : Fin s ⊕ Fin t) :
    distRpow (kBipDist s t) p x y =
      if kBipDist s t x y = 0 then 0 else if kBipDist s t x y = 1 then 1 else (2 : ℝ) ^ p := by
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      by_cases hij : i = j
      · subst hij
        rw [distRpow_of_eq_zero _ p (by simp [kBipDist])]
        simp [kBipDist]
      · have h2 : kBipDist s t (.inl i) (.inl j) = 2 := by simp [kBipDist, hij]
        rw [distRpow_of_eq_two _ p h2]
        simp [h2]
    | inr j =>
      have h1 : kBipDist s t (.inl i) (.inr j) = 1 := rfl
      rw [distRpow_of_eq_one _ p h1]
      simp [h1]
  | inr i =>
    cases y with
    | inl j =>
      have h1 : kBipDist s t (.inr i) (.inl j) = 1 := rfl
      rw [distRpow_of_eq_one _ p h1]
      simp [h1]
    | inr j =>
      by_cases hij : i = j
      · subst hij
        rw [distRpow_of_eq_zero _ p (by simp [kBipDist])]
        simp [kBipDist]
      · have h2 : kBipDist s t (.inr i) (.inr j) = 2 := by simp [kBipDist, hij]
        rw [distRpow_of_eq_two _ p h2]
        simp [h2]

private lemma kBipDist_vals (s t : ℕ) (x y : Fin s ⊕ Fin t) :
    kBipDist s t x y = 0 ∨ kBipDist s t x y = 1 ∨ kBipDist s t x y = 2 := by
  cases x <;> cases y <;> simp only [kBipDist] <;> first | tauto | (split_ifs <;> tauto)

private lemma kBipDist_eq_zero_iff (s t : ℕ) (x y : Fin s ⊕ Fin t) :
    kBipDist s t x y = 0 ↔ x = y := by
  cases x <;> cases y <;> simp [kBipDist]

private lemma sum_subsetCutMetric_bipEdge {s t : ℕ} (x y : Fin s ⊕ Fin t) :
    (∑ i : Fin s, ∑ j : Fin t,
      subsetCutMetric ({Sum.inl i, Sum.inr j} : Finset (Fin s ⊕ Fin t)) x y) =
    match x, y with
    | .inl a, .inl b => if a = b then 0 else 2 * (t : ℝ)
    | .inr a, .inr b => if a = b then 0 else 2 * (s : ℝ)
    | .inl _, .inr _ | .inr _, .inl _ => (s : ℝ) + (t : ℝ) - 2 := by
  have hcross : ∀ (a : Fin s) (b : Fin t),
      (∑ i : Fin s, ∑ j : Fin t,
        subsetCutMetric ({Sum.inl i, Sum.inr j} : Finset (Fin s ⊕ Fin t)) (.inl a) (.inr b)) =
      (s : ℝ) + (t : ℝ) - 2 := by
    intro a b
    have hinner : ∀ i : Fin s, ∑ j : Fin t,
        subsetCutMetric ({Sum.inl i, Sum.inr j} : Finset (Fin s ⊕ Fin t)) (.inl a) (.inr b) =
        if i = a then (t : ℝ) - 1 else 1 := by
      intro i
      by_cases hia : i = a
      · subst hia
        simp only [↓reduceIte]
        have hterm : ∀ j : Fin t,
            subsetCutMetric ({Sum.inl i, Sum.inr j} : Finset (Fin s ⊕ Fin t)) (.inl i) (.inr b) =
            1 - (if j = b then (1 : ℝ) else 0) := by
          intro j
          by_cases hjb : j = b
          · subst hjb; simp [subsetCutMetric]
          · simp [subsetCutMetric, hjb, Ne.symm hjb]
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, Finset.mem_univ, ↓reduceIte]
      · simp only [hia, ↓reduceIte]
        have hterm : ∀ j : Fin t,
            subsetCutMetric ({Sum.inl i, Sum.inr j} : Finset (Fin s ⊕ Fin t)) (.inl a) (.inr b) =
            if j = b then (1 : ℝ) else 0 := by
          intro j
          by_cases hjb : j = b
          · subst hjb; simp [subsetCutMetric, Ne.symm hia]
          · simp [subsetCutMetric, hjb, Ne.symm hia, Ne.symm hjb]
        simp_rw [hterm, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner]
    have hsep : ∀ i : Fin s, (if i = a then (t : ℝ) - 1 else 1) =
        1 + (if i = a then (t : ℝ) - 2 else 0) := by
      intro i; split_ifs <;> ring
    simp_rw [hsep, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Finset.mem_univ, ↓reduceIte]
    ring
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      by_cases hab : a = b
      · subst hab; simp
      · simp only [hab, ↓reduceIte]
        have hinner : ∀ i : Fin s, ∑ j : Fin t,
            subsetCutMetric ({Sum.inl i, Sum.inr j} : Finset (Fin s ⊕ Fin t)) (.inl a) (.inl b) =
            if i = a ∨ i = b then (t : ℝ) else 0 := by
          intro i
          by_cases hi : i = a ∨ i = b
          · simp only [hi, ↓reduceIte]
            have hconst : ∀ j : Fin t,
                subsetCutMetric ({Sum.inl i, Sum.inr j} : Finset (Fin s ⊕ Fin t))
                  (.inl a) (.inl b) = 1 := by
              intro j
              rcases hi with rfl | rfl
              · simp [subsetCutMetric, Ne.symm hab]
              · simp [subsetCutMetric, hab]
            simp [hconst]
          · simp only [hi, ↓reduceIte]
            push Not at hi
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [subsetCutMetric, Ne.symm hi.left, Ne.symm hi.right]
        simp_rw [hinner]
        have hsep : ∀ i : Fin s, (if i = a ∨ i = b then (t : ℝ) else 0) =
            (if i = a then (t : ℝ) else 0) + (if i = b then (t : ℝ) else 0) := by
          intro i
          by_cases ha : i = a
          · subst ha; simp [hab]
          · by_cases hb : i = b
            · subst hb; simp [ha]
            · simp [ha, hb]
        simp_rw [hsep, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]; ring
    | inr b => exact hcross a b
  | inr a =>
    cases y with
    | inl b =>
      simp_rw [subsetCutMetric_comm _ (Sum.inr a) (Sum.inl b)]
      exact hcross b a
    | inr b =>
      by_cases hab : a = b
      · subst hab; simp
      · simp only [hab, ↓reduceIte]
        have hinner : ∀ i : Fin s, ∑ j : Fin t,
            subsetCutMetric ({Sum.inl i, Sum.inr j} : Finset (Fin s ⊕ Fin t))
              (.inr a) (.inr b) = 2 := by
          intro i
          have hsep : ∀ j : Fin t,
              subsetCutMetric ({Sum.inl i, Sum.inr j} : Finset (Fin s ⊕ Fin t)) (.inr a) (.inr b) =
              (if j = a then (1 : ℝ) else 0) + (if j = b then (1 : ℝ) else 0) := by
            intro j
            by_cases hja : j = a
            · subst hja; simp [subsetCutMetric, hab, Ne.symm hab]
            · by_cases hjb : j = b
              · subst hjb; simp [subsetCutMetric, hja, hab]
              · simp [subsetCutMetric, hja, hjb, Ne.symm hja, Ne.symm hjb]
          simp_rw [hsep, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]; norm_num
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma memFinsetCutCone_kBipBalanced_crit {t : ℕ} (ht : 3 ≤ t) :
    MemFinsetCutCone (fun x y : Fin t ⊕ Fin t =>
      if kBipDist t t x y = 0 then 0 else if kBipDist t t x y = 1 then 1
      else (t : ℝ) / ((t : ℝ) - 1)) := by
  have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hden : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  refine memFinsetCutCone_of_family _
    (fun p : Fin t × Fin t => ({Sum.inl p.fst, Sum.inr p.snd} : Finset (Fin t ⊕ Fin t)))
    (fun _ => 1 / (2 * ((t : ℝ) - 1))) (fun _ => by positivity) (fun x y => ?_)
  rw [← Finset.mul_sum, Fintype.sum_prod_type, sum_subsetCutMetric_bipEdge x y]
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      by_cases hab : a = b
      · subst hab; simp [kBipDist]
      · simp only [kBipDist, hab, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
        field_simp [hden.ne']
    | inr b =>
      simp only [kBipDist, one_ne_zero, ↓reduceIte]
      field_simp [hden.ne']; ring
  | inr a =>
    cases y with
    | inl b =>
      simp only [kBipDist, one_ne_zero, ↓reduceIte]
      field_simp [hden.ne']; ring
    | inr b =>
      by_cases hab : a = b
      · subst hab; simp [kBipDist]
      · simp only [kBipDist, hab, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
        field_simp [hden.ne']

/-- Exact coincidence of `CUT`, `HYP`, and `NEG` thresholds on balanced `K_{t, t}` (`t ≥ 3`). -/
theorem kBipDist_balanced_three_cone_iff {t : ℕ} (ht : 3 ≤ t) {p : ℝ} (hp : 0 < p) :
    (MemFinsetCutCone (distRpow (kBipDist t t) p) ↔ (2 : ℝ) ^ p ≤ (t : ℝ) / (t - 1)) ∧
    (IsGraphHypermetric (distRpow (kBipDist t t) p) ↔ (2 : ℝ) ^ p ≤ (t : ℝ) / (t - 1)) ∧
    (IsNegTypeKernel (distRpow (kBipDist t t) p) ↔ (2 : ℝ) ^ p ≤ (t : ℝ) / (t - 1)) := by
  have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hden : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  have hα_gt1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  have hα₀_gt1 : 1 < (t : ℝ) / ((t : ℝ) - 1) := by rw [one_lt_div hden]; linarith
  have hcut_of_le : (2 : ℝ) ^ p ≤ (t : ℝ) / ((t : ℝ) - 1) →
      MemFinsetCutCone (distRpow (kBipDist t t) p) := by
    intro hle
    have hcomb := memFinsetCutCone_add_smul
      (a := ((t : ℝ) / ((t : ℝ) - 1) - (2 : ℝ) ^ p) / ((t : ℝ) / ((t : ℝ) - 1) - 1))
      (b := ((2 : ℝ) ^ p - 1) / ((t : ℝ) / ((t : ℝ) - 1) - 1))
      (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith))
      (memFinsetCutCone_discrete (V := Fin t ⊕ Fin t))
      (memFinsetCutCone_kBipBalanced_crit ht)
    have hfun : distRpow (kBipDist t t) p = fun x y =>
        (((t : ℝ) / ((t : ℝ) - 1) - (2 : ℝ) ^ p) / ((t : ℝ) / ((t : ℝ) - 1) - 1)) *
          (if x = y then 0 else 1) +
        (((2 : ℝ) ^ p - 1) / ((t : ℝ) / ((t : ℝ) - 1) - 1)) *
          (if kBipDist t t x y = 0 then 0 else if kBipDist t t x y = 1 then 1
            else (t : ℝ) / ((t : ℝ) - 1)) := by
      funext x y
      rw [kBipDist_rpow_eq]
      exact diamTwo_interp (kBipDist t t) ((t : ℝ) / ((t : ℝ) - 1)) ((2 : ℝ) ^ p)
        hα₀_gt1 (kBipDist_vals t t) (kBipDist_eq_zero_iff t t) x y
    rw [hfun]
    exact hcomb
  have hle_of_hyp : IsGraphHypermetric (distRpow (kBipDist t t) p) →
      (2 : ℝ) ^ p ≤ (t : ℝ) / ((t : ℝ) - 1) := by
    intro hhyp
    let b : Fin t ⊕ Fin t → ℤ :=
      Sum.elim (fun _ => 1) (fun j => if j.val = 0 then 0 else -1)
    have hb1 : ∑ x, b x = 1 := by
      rw [Fintype.sum_sum_type]
      simp only [b, Sum.elim_inl, Sum.elim_inr]
      have hR : ∑ j : Fin t, (if j.val = 0 then (0 : ℤ) else -1) = -((t : ℤ) - 1) := by
        have hsep : ∀ j : Fin t, (if j.val = 0 then (0 : ℤ) else -1) =
            -1 + (if j = ⟨0, by omega⟩ then (1 : ℤ) else 0) := by
          intro j
          by_cases hj : j.val = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj
            simp [hjeq]
          · have hjne : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
            simp [hj, hjne]
        simp_rw [hsep, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.mem_univ, ↓reduceIte]
        ring
      rw [hR]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    have hq := hhyp.right.right b hb1
    set α : ℝ := (2 : ℝ) ^ p
    have hval : ∑ x, ∑ y, (b x : ℝ) * (b y : ℝ) * distRpow (kBipDist t t) p x y =
        2 * ((t : ℝ) - 1) * (((t : ℝ) - 1) * α - (t : ℝ)) := by
      have hterm_LL : ∀ i j : Fin t,
          (b (.inl i) : ℝ) * (b (.inl j) : ℝ) * distRpow (kBipDist t t) p (.inl i) (.inl j) =
            if i = j then 0 else α := by
        intro i j
        rw [kBipDist_rpow_eq]
        by_cases hij : i = j
        · subst hij; simp [b, kBipDist]
        · simp [b, kBipDist, hij, α]
      have hterm_LR : ∀ i j : Fin t,
          (b (.inl i) : ℝ) * (b (.inr j) : ℝ) * distRpow (kBipDist t t) p (.inl i) (.inr j) =
            (b (.inr j) : ℝ) := by
        intro i j
        rw [kBipDist_rpow_eq]
        simp [b, kBipDist]
      have hterm_RL : ∀ i j : Fin t,
          (b (.inr i) : ℝ) * (b (.inl j) : ℝ) * distRpow (kBipDist t t) p (.inr i) (.inl j) =
            (b (.inr i) : ℝ) := by
        intro i j
        rw [kBipDist_rpow_eq]
        simp [b, kBipDist]
      have hterm_RR : ∀ i j : Fin t,
          (b (.inr i) : ℝ) * (b (.inr j) : ℝ) * distRpow (kBipDist t t) p (.inr i) (.inr j) =
            α * ((b (.inr i) : ℝ) * (b (.inr j) : ℝ) -
              if i = j then (b (.inr i) : ℝ) ^ 2 else 0) := by
        intro i j
        rw [kBipDist_rpow_eq]
        by_cases hij : i = j
        · subst hij
          simp only [kBipDist, ↓reduceIte, mul_zero]
          ring
        · simp only [kBipDist, hij, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
          dsimp only [α]
          ring
      have hsumR : ∑ j : Fin t, (b (.inr j) : ℝ) = -((t : ℝ) - 1) := by
        have hsep : ∀ j : Fin t, (b (.inr j) : ℝ) =
            -1 + (if j = ⟨0, by omega⟩ then (1 : ℝ) else 0) := by
          intro j
          by_cases hj : j.val = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj
            simp [b, hjeq]
          · have hjne : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
            simp [b, hj, hjne]
        simp_rw [hsep, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.mem_univ, ↓reduceIte]
        ring
      have hsumR2 : ∑ j : Fin t, (b (.inr j) : ℝ) ^ 2 = (t : ℝ) - 1 := by
        have hsep : ∀ j : Fin t, (b (.inr j) : ℝ) ^ 2 =
            1 - (if j = ⟨0, by omega⟩ then (1 : ℝ) else 0) := by
          intro j
          by_cases hj : j.val = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj
            simp [b, hjeq]
          · have hjne : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
            simp [b, hj, hjne]
        simp_rw [hsep, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, Finset.mem_univ, ↓reduceIte]
      simp_rw [Fintype.sum_sum_type, hterm_LL, hterm_LR, hterm_RL, hterm_RR,
        Finset.sum_add_distrib]
      have hLL : ∑ i : Fin t, ∑ j : Fin t, (if i = j then (0 : ℝ) else α) =
          (t : ℝ) * ((t : ℝ) - 1) * α := by
        have h1 : ∀ i : Fin t, ∑ j : Fin t, (if i = j then (0 : ℝ) else α) =
            ((t : ℝ) - 1) * α := by
          intro i
          have : ∀ j : Fin t, (if i = j then (0 : ℝ) else α) =
              α - (if j = i then α else 0) := by
            intro j; by_cases h : i = j <;> simp [h, eq_comm]
          simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Finset.mem_univ, ↓reduceIte]
          ring
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hRR : ∑ i : Fin t, ∑ j : Fin t,
          α * ((b (.inr i) : ℝ) * (b (.inr j) : ℝ) -
            if i = j then (b (.inr i) : ℝ) ^ 2 else 0) =
          α * (((t : ℝ) - 1) ^ 2 - ((t : ℝ) - 1)) := by
        simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        have hmul : ∑ i : Fin t, ∑ j : Fin t, (b (.inr i) : ℝ) * (b (.inr j) : ℝ) =
            (∑ i : Fin t, (b (.inr i) : ℝ)) * (∑ j : Fin t, (b (.inr j) : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        have hdg : ∑ i : Fin t, ∑ j : Fin t,
            (if i = j then (b (.inr i) : ℝ) ^ 2 else 0) = (t : ℝ) - 1 := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          exact hsumR2
        rw [hmul, hsumR, hdg]
        ring
      rw [hLL, hRR]
      simp_rw [hsumR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, hsumR]
      ring
    rw [hval] at hq
    rw [le_div_iff₀ hden]
    nlinarith
  have hneg_iff : IsNegTypeKernel (distRpow (kBipDist t t) p) ↔
      (2 : ℝ) ^ p ≤ (t : ℝ) / ((t : ℝ) - 1) := by
    rw [kBipDist_negType_iff (by omega) (by omega) (by omega) hp]
    have heq : (2 * (t : ℝ) * t) / (2 * (t : ℝ) * t - t - t) = (t : ℝ) / ((t : ℝ) - 1) := by
      have h1 : (2 : ℝ) * t * t - t - t ≠ 0 := by nlinarith
      rw [div_eq_div_iff h1 hden.ne']
      ring
    rw [heq]
  exact ⟨⟨fun hc => hle_of_hyp (isGraphHypermetric_of_memFinsetCutCone hc), hcut_of_le⟩,
    ⟨hle_of_hyp, fun hle => isGraphHypermetric_of_memFinsetCutCone (hcut_of_le hle)⟩,
    hneg_iff⟩

private lemma memFinsetCutCone_kBipNearBalanced_crit {s : ℕ} (hs : 2 ≤ s) :
    MemFinsetCutCone (fun x y : Fin s ⊕ Fin (s + 1) =>
      if kBipDist s (s + 1) x y = 0 then 0 else if kBipDist s (s + 1) x y = 1 then 1
      else ((s : ℝ) + 1) / (s : ℝ)) := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < s := by linarith
  let f : (Fin s × Fin (s + 1)) ⊕ Fin (s + 1) → Finset (Fin s ⊕ Fin (s + 1)) :=
    Sum.elim (fun p => {Sum.inl p.fst, Sum.inr p.snd}) (fun j => {Sum.inr j})
  refine memFinsetCutCone_of_family _ f (fun _ => 1 / (2 * (s : ℝ))) (fun _ => by positivity)
    (fun x y => ?_)
  rw [← Finset.mul_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  dsimp only [f, Sum.elim_inl, Sum.elim_inr]
  rw [sum_subsetCutMetric_bipEdge x y]
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      by_cases hab : a = b
      · subst hab; simp [kBipDist]
      · have hsing : ∑ j : Fin (s + 1),
            subsetCutMetric ({Sum.inr j} : Finset (Fin s ⊕ Fin (s + 1))) (.inl a) (.inl b) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [subsetCutMetric]
        rw [hsing]
        simp only [kBipDist, hab, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
          Nat.cast_add, Nat.cast_one, add_zero]
        field_simp [hs_pos.ne']
    | inr b =>
      have hsing : ∑ j : Fin (s + 1),
          subsetCutMetric ({Sum.inr j} : Finset (Fin s ⊕ Fin (s + 1))) (.inl a) (.inr b) = 1 := by
        have hterm : ∀ j : Fin (s + 1),
            subsetCutMetric ({Sum.inr j} : Finset (Fin s ⊕ Fin (s + 1))) (.inl a) (.inr b) =
            if j = b then (1 : ℝ) else 0 := by
          intro j
          by_cases hjb : j = b
          · subst hjb; simp [subsetCutMetric]
          · simp [subsetCutMetric, hjb, Ne.symm hjb]
        simp_rw [hterm, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hsing]
      simp only [kBipDist, one_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      field_simp [hs_pos.ne']; ring
  | inr a =>
    cases y with
    | inl b =>
      have hsing : ∑ j : Fin (s + 1),
          subsetCutMetric ({Sum.inr j} : Finset (Fin s ⊕ Fin (s + 1))) (.inr a) (.inl b) = 1 := by
        have hterm : ∀ j : Fin (s + 1),
            subsetCutMetric ({Sum.inr j} : Finset (Fin s ⊕ Fin (s + 1))) (.inr a) (.inl b) =
            if j = a then (1 : ℝ) else 0 := by
          intro j
          by_cases hja : j = a
          · subst hja; simp [subsetCutMetric]
          · simp [subsetCutMetric, hja, Ne.symm hja]
        simp_rw [hterm, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hsing]
      simp only [kBipDist, one_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      field_simp [hs_pos.ne']; ring
    | inr b =>
      by_cases hab : a = b
      · subst hab; simp [kBipDist]
      · have hsing : ∑ j : Fin (s + 1),
            subsetCutMetric ({Sum.inr j} : Finset (Fin s ⊕ Fin (s + 1))) (.inr a) (.inr b) = 2 := by
          have hsep : ∀ j : Fin (s + 1),
              subsetCutMetric ({Sum.inr j} : Finset (Fin s ⊕ Fin (s + 1))) (.inr a) (.inr b) =
              (if j = a then (1 : ℝ) else 0) + (if j = b then (1 : ℝ) else 0) := by
            intro j
            by_cases hja : j = a
            · subst hja; simp [subsetCutMetric, hab, Ne.symm hab]
            · by_cases hjb : j = b
              · subst hjb; simp [subsetCutMetric, hja, hab]
              · simp [subsetCutMetric, hja, hjb, Ne.symm hja, Ne.symm hjb]
          simp_rw [hsep, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]; norm_num
        rw [hsing]
        simp only [kBipDist, hab, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
        field_simp [hs_pos.ne']

private lemma kBipNearBalanced_quad_eq (s : ℕ) (α : ℝ)
    (d : Fin s ⊕ Fin (s + 1) → Fin s ⊕ Fin (s + 1) → ℝ)
    (hdLL : ∀ i j, d (.inl i) (.inl j) = if i = j then 0 else α)
    (hdRR : ∀ i j, d (.inr i) (.inr j) = if i = j then 0 else α)
    (hdLR : ∀ i j, d (.inl i) (.inr j) = 1)
    (hdRL : ∀ i j, d (.inr i) (.inl j) = 1)
    (b : Fin s ⊕ Fin (s + 1) → ℤ) (hb : ∑ x, b x = 1) :
    ∑ x, ∑ y, (b x : ℝ) * (b y : ℝ) * d x y =
      2 * (α - 1) * ((∑ i : Fin s, b (.inl i) : ℤ) : ℝ) *
        (((∑ i : Fin s, b (.inl i) : ℤ) : ℝ) - 1) -
      α * ((∑ x, (b x : ℝ) ^ 2) - 1) := by
  set L : ℝ := ∑ i : Fin s, (b (.inl i) : ℝ)
  set R : ℝ := ∑ j : Fin (s + 1), (b (.inr j) : ℝ)
  have hLR : L + R = 1 := by
    have : ∑ x, (b x : ℝ) = 1 := by exact_mod_cast hb
    rw [Fintype.sum_sum_type] at this
    exact this
  have hLcast : ((∑ i : Fin s, b (.inl i) : ℤ) : ℝ) = L := by simp [L]
  rw [hLcast]
  simp_rw [Fintype.sum_sum_type, hdLL, hdRR, hdLR, hdRL, mul_one, Finset.sum_add_distrib]
  have hLL : ∑ i : Fin s, ∑ j : Fin s,
      (b (.inl i) : ℝ) * (b (.inl j) : ℝ) * (if i = j then 0 else α) =
      α * (L ^ 2 - ∑ i : Fin s, (b (.inl i) : ℝ) ^ 2) := by
    have hterm : ∀ i j : Fin s, (b (.inl i) : ℝ) * (b (.inl j) : ℝ) * (if i = j then 0 else α) =
        α * ((b (.inl i) : ℝ) * (b (.inl j) : ℝ) -
          if i = j then (b (.inl i) : ℝ) ^ 2 else 0) := by
      intro i j
      by_cases h : i = j
      · subst h; simp only [↓reduceIte, mul_zero]; ring
      · simp only [h, ↓reduceIte]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hdg : ∑ i : Fin s, ∑ j : Fin s,
        (if i = j then (b (.inl i) : ℝ) ^ 2 else 0) = ∑ i : Fin s, (b (.inl i) : ℝ) ^ 2 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hmul : ∑ i : Fin s, ∑ j : Fin s, (b (.inl i) : ℝ) * (b (.inl j) : ℝ) = L ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hmul, hdg]
  have hRR : ∑ i : Fin (s + 1), ∑ j : Fin (s + 1),
      (b (.inr i) : ℝ) * (b (.inr j) : ℝ) * (if i = j then 0 else α) =
      α * (R ^ 2 - ∑ i : Fin (s + 1), (b (.inr i) : ℝ) ^ 2) := by
    have hterm : ∀ i j : Fin (s + 1),
        (b (.inr i) : ℝ) * (b (.inr j) : ℝ) * (if i = j then 0 else α) =
        α * ((b (.inr i) : ℝ) * (b (.inr j) : ℝ) -
          if i = j then (b (.inr i) : ℝ) ^ 2 else 0) := by
      intro i j
      by_cases h : i = j
      · subst h; simp only [↓reduceIte, mul_zero]; ring
      · simp only [h, ↓reduceIte]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hdg : ∑ i : Fin (s + 1), ∑ j : Fin (s + 1),
        (if i = j then (b (.inr i) : ℝ) ^ 2 else 0) = ∑ i : Fin (s + 1), (b (.inr i) : ℝ) ^ 2 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hmul : ∑ i : Fin (s + 1), ∑ j : Fin (s + 1),
        (b (.inr i) : ℝ) * (b (.inr j) : ℝ) = R ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hmul, hdg]
  have hLR' : ∑ i : Fin s, ∑ j : Fin (s + 1), (b (.inl i) : ℝ) * (b (.inr j) : ℝ) = L * R := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hRL' : ∑ i : Fin (s + 1), ∑ j : Fin s, (b (.inr i) : ℝ) * (b (.inl j) : ℝ) = R * L := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hLL, hRR, hLR', hRL']
  have hR : R = 1 - L := by linarith
  rw [hR]
  ring

/-- Exact `CUT = HYP` vs `NEG` separation on near-balanced `K_{s, s+1}` (`s ≥ 2`). -/
theorem kBipDist_nearBalanced_cut_vs_neg {s : ℕ} (hs : 2 ≤ s) {p : ℝ} (hp : 0 < p) :
    (MemFinsetCutCone (distRpow (kBipDist s (s + 1)) p) ↔ (2 : ℝ) ^ p ≤ (s + 1 : ℝ) / s) ∧
    (IsGraphHypermetric (distRpow (kBipDist s (s + 1)) p) ↔ (2 : ℝ) ^ p ≤ (s + 1 : ℝ) / s) ∧
    (IsNegTypeKernel (distRpow (kBipDist s (s + 1)) p) ↔
      (2 : ℝ) ^ p ≤ (2 * s * (s + 1) : ℝ) / (2 * s ^ 2 - 1)) := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < s := by linarith
  have hα_gt1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  have hα₀_gt1 : 1 < ((s : ℝ) + 1) / (s : ℝ) := by rw [one_lt_div hs_pos]; linarith
  have hcut_of_le : (2 : ℝ) ^ p ≤ ((s : ℝ) + 1) / (s : ℝ) →
      MemFinsetCutCone (distRpow (kBipDist s (s + 1)) p) := by
    intro hle
    have hcomb := memFinsetCutCone_add_smul
      (a := (((s : ℝ) + 1) / (s : ℝ) - (2 : ℝ) ^ p) / (((s : ℝ) + 1) / (s : ℝ) - 1))
      (b := ((2 : ℝ) ^ p - 1) / (((s : ℝ) + 1) / (s : ℝ) - 1))
      (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith))
      (memFinsetCutCone_discrete (V := Fin s ⊕ Fin (s + 1)))
      (memFinsetCutCone_kBipNearBalanced_crit hs)
    have hfun : distRpow (kBipDist s (s + 1)) p = fun x y =>
        ((((s : ℝ) + 1) / (s : ℝ) - (2 : ℝ) ^ p) / (((s : ℝ) + 1) / (s : ℝ) - 1)) *
          (if x = y then 0 else 1) +
        (((2 : ℝ) ^ p - 1) / (((s : ℝ) + 1) / (s : ℝ) - 1)) *
          (if kBipDist s (s + 1) x y = 0 then 0 else if kBipDist s (s + 1) x y = 1 then 1
            else ((s : ℝ) + 1) / (s : ℝ)) := by
      funext x y
      rw [kBipDist_rpow_eq]
      exact diamTwo_interp (kBipDist s (s + 1)) (((s : ℝ) + 1) / (s : ℝ)) ((2 : ℝ) ^ p)
        hα₀_gt1 (kBipDist_vals s (s + 1)) (kBipDist_eq_zero_iff s (s + 1)) x y
    rw [hfun]
    exact hcomb
  have hle_of_hyp : IsGraphHypermetric (distRpow (kBipDist s (s + 1)) p) →
      (2 : ℝ) ^ p ≤ ((s : ℝ) + 1) / (s : ℝ) := by
    intro hhyp
    let b : Fin s ⊕ Fin (s + 1) → ℤ := Sum.elim (fun _ => -1) (fun _ => 1)
    have hb1 : ∑ x, b x = 1 := by
      simp [b, Fintype.sum_sum_type]
    have hq := hhyp.right.right b hb1
    rw [kBipNearBalanced_quad_eq s ((2 : ℝ) ^ p) _
      (fun i j => by
        rw [kBipDist_rpow_eq]; by_cases h : i = j <;> simp [kBipDist, h])
      (fun i j => by
        rw [kBipDist_rpow_eq]; by_cases h : i = j <;> simp [kBipDist, h])
      (fun i j => by rw [kBipDist_rpow_eq]; simp [kBipDist])
      (fun i j => by rw [kBipDist_rpow_eq]; simp [kBipDist]) b hb1] at hq
    simp only [b, Sum.elim_inl, Fintype.sum_sum_type, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Int.cast_neg, Int.cast_one] at hq
    push_cast at hq
    rw [le_div_iff₀ hs_pos]
    nlinarith
  have hneg_iff : IsNegTypeKernel (distRpow (kBipDist s (s + 1)) p) ↔
      (2 : ℝ) ^ p ≤ (2 * (s : ℝ) * ((s : ℝ) + 1)) / (2 * (s : ℝ) ^ 2 - 1) := by
    rw [kBipDist_negType_iff hs (by omega) (by omega) hp]
    push_cast
    ring_nf
  exact ⟨⟨fun hc => hle_of_hyp (isGraphHypermetric_of_memFinsetCutCone hc), hcut_of_le⟩,
    ⟨hle_of_hyp, fun hle => isGraphHypermetric_of_memFinsetCutCone (hcut_of_le hle)⟩,
    hneg_iff⟩

/-! ### Section 3: Infinite Hypermetric Staircase -/

/-- Critical `NEG`-boundary distance kernel on `K_{s, s+1}` with within-part weight
`2s(s + 1) / (2s² - 1)`. -/
@[expose] noncomputable def kBipCritDist (s : ℕ) :
    Fin s ⊕ Fin (s + 1) → Fin s ⊕ Fin (s + 1) → ℝ
  | .inl i, .inl j => if i = j then 0 else (2 * s * (s + 1) : ℝ) / (2 * s ^ 2 - 1)
  | .inr i, .inr j => if i = j then 0 else (2 * s * (s + 1) : ℝ) / (2 * s ^ 2 - 1)
  | .inl _, .inr _ | .inr _, .inl _ => 1

/-- Infinite Avis–Deza–Laurent staircase in `(MET ∩ NEG ∩ HYP_{2s-1}) \ HYP_{2s+1}` (`s ≥ 2`). -/
theorem kBipCritDist_mem_neg_and_hypPrev_not_hypNext {s : ℕ} (hs : 2 ≤ s) :
    (∀ x y z, kBipCritDist s x z ≤ kBipCritDist s x y + kBipCritDist s y z) ∧
    IsNegTypeKernel (kBipCritDist s) ∧
    IsGraphHypermetricAt (2 * s - 1) (kBipCritDist s) ∧
    ¬ IsGraphHypermetricAt (2 * s + 1) (kBipCritDist s) := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  set α : ℝ := (2 * (s : ℝ) * ((s : ℝ) + 1)) / (2 * (s : ℝ) ^ 2 - 1)
  have hden : (0 : ℝ) < 2 * (s : ℝ) ^ 2 - 1 := by nlinarith
  have hα_gt1 : 1 < α := by
    dsimp only [α]
    rw [one_lt_div hden]
    nlinarith
  have hα_le2 : α ≤ 2 := by
    dsimp only [α]
    rw [div_le_iff₀ hden]
    nlinarith
  have hα_pos : 0 < α := by linarith
  have hdiag : ∀ x, kBipCritDist s x x = 0 := fun x => by cases x <;> simp [kBipCritDist]
  have hsym : ∀ x y, kBipCritDist s x y = kBipCritDist s y x := fun x y => by
    cases x <;> cases y <;> simp [kBipCritDist, eq_comm]
  have htri : ∀ x y z, kBipCritDist s x z ≤ kBipCritDist s x y + kBipCritDist s y z := by
    intro x y z
    have hnn : ∀ u v, 0 ≤ kBipCritDist s u v := fun u v => by
      cases u <;> cases v <;> simp only [kBipCritDist]
      · split_ifs <;> linarith
      · norm_num
      · norm_num
      · split_ifs <;> linarith
    have hge1 : ∀ u v, u ≠ v → 1 ≤ kBipCritDist s u v := fun u v huv => by
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          have hne : i ≠ j := fun h => huv (congrArg Sum.inl h)
          simp only [kBipCritDist, hne, ↓reduceIte]; linarith
        | inr j => simp only [kBipCritDist]; norm_num
      | inr i =>
        cases v with
        | inl j => simp only [kBipCritDist]; norm_num
        | inr j =>
          have hne : i ≠ j := fun h => huv (congrArg Sum.inr h)
          simp only [kBipCritDist, hne, ↓reduceIte]; linarith
    have hle2 : ∀ u v, kBipCritDist s u v ≤ 2 := fun u v => by
      cases u <;> cases v <;> simp only [kBipCritDist]
      · split_ifs <;> linarith
      · norm_num
      · norm_num
      · split_ifs <;> linarith
    by_cases hxz : x = z
    · subst hxz; rw [hdiag]; linarith [hnn x y, hnn y x]
    · by_cases hxy : x = y
      · subst hxy; rw [hdiag, zero_add]
      · by_cases hyz : y = z
        · subst hyz; rw [hdiag, add_zero]
        · linarith [hge1 x y hxy, hge1 y z hyz, hle2 x z]
  have hneg : IsNegTypeKernel (kBipCritDist s) := by
    let p₀ : ℝ := Real.logb 2 α
    have hp₀ : 0 < p₀ := Real.logb_pos (by norm_num) hα_gt1
    have h2p₀ : (2 : ℝ) ^ p₀ = α := Real.rpow_logb (by norm_num) (by norm_num) hα_pos
    have hfun : kBipCritDist s = distRpow (kBipDist s (s + 1)) p₀ := by
      funext x y
      rw [kBipDist_rpow_eq, h2p₀]
      cases x with
      | inl i =>
        cases y with
        | inl j => by_cases hij : i = j <;> simp [kBipCritDist, kBipDist, hij, α]
        | inr j => simp [kBipCritDist, kBipDist]
      | inr i =>
        cases y with
        | inl j => simp [kBipCritDist, kBipDist]
        | inr j => by_cases hij : i = j <;> simp [kBipCritDist, kBipDist, hij, α]
    rw [hfun]
    exact (kBipDist_nearBalanced_cut_vs_neg hs hp₀).right.right.mpr (by rw [h2p₀])
  have hhyp_prev : IsGraphHypermetricAt (2 * s - 1) (kBipCritDist s) := by
    refine ⟨hdiag, hsym, fun b hb1 habs => ?_⟩
    rw [kBipNearBalanced_quad_eq s α (kBipCritDist s)
      (fun i j => rfl) (fun i j => rfl) (fun i j => rfl) (fun i j => rfl) b hb1]
    set L : ℤ := ∑ i : Fin s, b (.inl i)
    set R : ℤ := ∑ j : Fin (s + 1), b (.inr j)
    have hLR : L + R = 1 := by
      have := hb1
      rw [Fintype.sum_sum_type] at this
      exact this
    have hsq_ge_abs : ∀ z : ℤ, |z| ≤ z ^ 2 := fun z => by
      rcases le_or_gt 0 z with hz | hz
      · rw [abs_of_nonneg hz]; nlinarith
      · rw [abs_of_neg hz]; nlinarith
    have hQ_ge_abs : (∑ x, |b x|) ≤ ∑ x, b x ^ 2 :=
      Finset.sum_le_sum fun x _ => hsq_ge_abs (b x)
    have habs_ge_LR : |L| + |R| ≤ ∑ x, |b x| := by
      rw [Fintype.sum_sum_type]
      exact add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    have hQ_ge_LR : (|L| + |R| : ℤ) ≤ ∑ x, b x ^ 2 := le_trans habs_ge_LR hQ_ge_abs
    have hQ_cast : ((∑ x, b x ^ 2 : ℤ) : ℝ) = ∑ x, (b x : ℝ) ^ 2 := by simp
    by_cases hL0 : L = 0 ∨ L = 1
    · have hQ1 : (1 : ℝ) ≤ ∑ x, (b x : ℝ) ^ 2 := by
        have hLR1 : (1 : ℤ) ≤ |L| + |R| := by
          rcases hL0 with hL | hL
          · have hR : R = 1 := by omega
            rw [hL, hR]; norm_num
          · have hR : R = 0 := by omega
            rw [hL, hR]; norm_num
        have h1 : (1 : ℤ) ≤ ∑ x, b x ^ 2 := le_trans hLR1 hQ_ge_LR
        rw [← hQ_cast]
        exact_mod_cast h1
      rcases hL0 with hL | hL <;> simp only [hL, Int.cast_zero, Int.cast_one] <;> nlinarith
    · push Not at hL0
      let r : ℤ := if L < 0 then -L else L - 1
      have hr_ge1 : 1 ≤ r := by dsimp only [r]; split_ifs <;> omega
      have hLprod : L * (L - 1) = r * (r + 1) := by
        dsimp only [r]; split_ifs <;> ring
      have hLRabs : |L| + |R| = 2 * r + 1 := by
        dsimp only [r]
        split_ifs with hlt
        · have hRpos : 0 ≤ R := by omega
          rw [abs_of_neg hlt, abs_of_nonneg hRpos]; omega
        · have hLpos : 0 ≤ L := by omega
          have hRneg : R < 0 := by omega
          rw [abs_of_nonneg hLpos, abs_of_neg hRneg]; omega
      have hr_le : r ≤ (s : ℤ) - 1 := by
        have h2 : 2 * r + 1 ≤ (2 * s - 1 : ℕ) := by omega
        omega
      have hQ_ge : 2 * (r : ℝ) ≤ (∑ x, (b x : ℝ) ^ 2) - 1 := by
        have h1 : 2 * r + 1 ≤ ∑ x, b x ^ 2 := by omega
        have h1R : (2 * (r : ℝ) + 1) ≤ ∑ x, (b x : ℝ) ^ 2 := by
          rw [← hQ_cast]; exact_mod_cast h1
        linarith
      have hLprodR : (L : ℝ) * ((L : ℝ) - 1) = (r : ℝ) * ((r : ℝ) + 1) := by
        exact_mod_cast hLprod
      have hrR_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
      have hrR_le : (r : ℝ) ≤ (s : ℝ) - 1 := by exact_mod_cast hr_le
      have hstep : 2 * (α - 1) * (L : ℝ) * ((L : ℝ) - 1) - α * ((∑ x, (b x : ℝ) ^ 2) - 1) ≤
          2 * (r : ℝ) * ((r : ℝ) * α - ((r : ℝ) + 1)) := by
        have hmul_assoc : 2 * (α - 1) * (L : ℝ) * ((L : ℝ) - 1) =
            2 * (α - 1) * ((L : ℝ) * ((L : ℝ) - 1)) := by ring
        rw [hmul_assoc, hLprodR]
        nlinarith
      have hkey : (r : ℝ) * α ≤ (r : ℝ) + 1 := by
        dsimp only [α]
        rw [mul_div_assoc', div_le_iff₀ hden]
        have hdiff : ((r : ℝ) + 1) * (2 * (s : ℝ) ^ 2 - 1) -
            (r : ℝ) * (2 * (s : ℝ) * ((s : ℝ) + 1)) =
            (2 * (s : ℝ) ^ 2 - 1) - (r : ℝ) * (2 * (s : ℝ) + 1) := by ring
        nlinarith
      nlinarith
  have hnot_next : ¬ IsGraphHypermetricAt (2 * s + 1) (kBipCritDist s) := by
    intro hhyp
    let b : Fin s ⊕ Fin (s + 1) → ℤ := Sum.elim (fun _ => -1) (fun _ => 1)
    have hb1 : ∑ x, b x = 1 := by simp [b, Fintype.sum_sum_type]
    have habs : ∑ x, |b x| ≤ ((2 * s + 1 : ℕ) : ℤ) := by
      simp only [b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, abs_neg, abs_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      omega
    have hq := hhyp.right.right b hb1 habs
    rw [kBipNearBalanced_quad_eq s α (kBipCritDist s)
      (fun i j => rfl) (fun i j => rfl) (fun i j => rfl) (fun i j => rfl) b hb1] at hq
    simp only [b, Sum.elim_inl, Fintype.sum_sum_type, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Int.cast_neg, Int.cast_one] at hq
    push_cast at hq
    have hpos : (0 : ℝ) < (s : ℝ) * α - ((s : ℝ) + 1) := by
      have hα_mul : α * (2 * (s : ℝ) ^ 2 - 1) = 2 * (s : ℝ) * ((s : ℝ) + 1) :=
        div_mul_cancel₀ _ hden.ne'
      have hprod : ((s : ℝ) * α - ((s : ℝ) + 1)) * (2 * (s : ℝ) ^ 2 - 1) = (s : ℝ) + 1 := by
        nlinarith
      nlinarith
    nlinarith
  exact ⟨htri, hneg, hhyp_prev, hnot_next⟩

/-! ### Section 4: Four-Regime `K_7 - C_5` Stratification -/

/-- Shortest-path graph metric of `K_7 - C_5` on `Fin 7` (cycle on `{0, 1, 2, 3, 4}`). -/
@[expose] noncomputable def k7MinusC5Dist (i j : Fin 7) : ℝ :=
  if i = j then 0
  else if i.val < 5 ∧ j.val < 5 ∧ ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val) then 2
  else 1

private def k7Cyc (i j : Fin 7) : Prop :=
  i.val < 5 ∧ j.val < 5 ∧ ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val)

private instance : DecidableRel k7Cyc := fun i j => by unfold k7Cyc; infer_instance

private lemma k7MinusC5Dist_vals (i j : Fin 7) :
    k7MinusC5Dist i j = 0 ∨ k7MinusC5Dist i j = 1 ∨ k7MinusC5Dist i j = 2 := by
  unfold k7MinusC5Dist; split_ifs <;> tauto

private lemma k7MinusC5Dist_eq_zero_iff (i j : Fin 7) :
    k7MinusC5Dist i j = 0 ↔ i = j := by
  unfold k7MinusC5Dist; split_ifs <;> simp_all

private lemma k7MinusC5Dist_rpow_eq {p : ℝ} (i j : Fin 7) :
    distRpow k7MinusC5Dist p i j =
      if k7MinusC5Dist i j = 0 then 0 else if k7MinusC5Dist i j = 1 then 1 else (2 : ℝ) ^ p := by
  rcases k7MinusC5Dist_vals i j with h0 | h1 | h2
  · rw [distRpow_of_eq_zero _ p h0, h0]; simp
  · rw [distRpow_of_eq_one _ p h1, h1]; simp
  · rw [distRpow_of_eq_two _ p h2, h2]; simp

private def k7CutSet (r : Fin 4) (k : Fin 5) : Finset (Fin 7) :=
  let u : Fin 7 := ⟨k.val, by omega⟩
  let v : Fin 7 := ⟨(k.val + 2) % 5, by omega⟩
  match r.val with
  | 0 => {u}
  | 1 => {u, v}
  | 2 => {u, v, 5}
  | _ => {u, v, 6}

private def k7CutWeightNat (r : Fin 4) : ℕ :=
  if r.val = 1 then 2 else 1

private lemma k7CutSum_nat :
    ∀ i j : Fin 7,
      (∑ p : Fin 4 × Fin 5, k7CutWeightNat p.fst * subsetCutNat (k7CutSet p.fst p.snd) i j) =
        if i = j then 0 else if k7Cyc i j then 18 else 10 := by
  decide

private lemma memFinsetCutCone_k7_crit :
    MemFinsetCutCone (fun i j : Fin 7 =>
      if k7MinusC5Dist i j = 0 then 0 else if k7MinusC5Dist i j = 1 then 1 else (9 / 5 : ℝ)) := by
  refine memFinsetCutCone_of_family _
    (fun p : Fin 4 × Fin 5 => k7CutSet p.fst p.snd)
    (fun p : Fin 4 × Fin 5 => (k7CutWeightNat p.fst : ℝ) / 10)
    (fun p => by positivity) (fun i j => ?_)
  have hcast : ∑ p : Fin 4 × Fin 5, ((k7CutWeightNat p.fst : ℝ) / 10) *
      subsetCutMetric (k7CutSet p.fst p.snd) i j =
      ((∑ p : Fin 4 × Fin 5,
        k7CutWeightNat p.fst * subsetCutNat (k7CutSet p.fst p.snd) i j : ℕ) : ℝ) / 10 := by
    rw [div_eq_mul_inv, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← cast_subsetCutNat, Nat.cast_mul]; ring
  rw [hcast, k7CutSum_nat i j]
  unfold k7MinusC5Dist
  by_cases hij : i = j
  · simp [hij]
  · by_cases hcyc : k7Cyc i j
    · have hcyc' : i.val < 5 ∧ j.val < 5 ∧
          ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val) := hcyc
      simp only [hij, hcyc, hcyc', ↓reduceIte]
      norm_num
    · have hcyc' : ¬ (i.val < 5 ∧ j.val < 5 ∧
          ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val)) := hcyc
      simp only [hij, hcyc, hcyc', ↓reduceIte, one_ne_zero]
      norm_num

private def cutBoolNat (a b : Bool) : ℕ := if a = b then 0 else 1

private lemma k7_cut_facet_bool :
    ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      cutBoolNat b0 b1 + cutBoolNat b1 b2 + cutBoolNat b2 b3 + cutBoolNat b3 b4 +
        cutBoolNat b4 b0 + cutBoolNat b5 b6 ≤
      cutBoolNat b0 b5 + cutBoolNat b1 b5 + cutBoolNat b2 b5 + cutBoolNat b3 b5 +
        cutBoolNat b4 b5 + cutBoolNat b0 b6 + cutBoolNat b1 b6 + cutBoolNat b2 b6 +
        cutBoolNat b3 b6 + cutBoolNat b4 b6 := by
  decide

private lemma k7_cut_facet (S : Finset (Fin 7)) :
    subsetCutMetric S 0 1 + subsetCutMetric S 1 2 + subsetCutMetric S 2 3 +
        subsetCutMetric S 3 4 + subsetCutMetric S 4 0 + subsetCutMetric S 5 6 ≤
      subsetCutMetric S 0 5 + subsetCutMetric S 1 5 + subsetCutMetric S 2 5 +
        subsetCutMetric S 3 5 + subsetCutMetric S 4 5 + subsetCutMetric S 0 6 +
        subsetCutMetric S 1 6 + subsetCutMetric S 2 6 + subsetCutMetric S 3 6 +
        subsetCutMetric S 4 6 := by
  have h := k7_cut_facet_bool (decide ((0 : Fin 7) ∈ S)) (decide ((1 : Fin 7) ∈ S))
    (decide ((2 : Fin 7) ∈ S)) (decide ((3 : Fin 7) ∈ S)) (decide ((4 : Fin 7) ∈ S))
    (decide ((5 : Fin 7) ∈ S)) (decide ((6 : Fin 7) ∈ S))
  have hR : ((cutBoolNat (decide ((0 : Fin 7) ∈ S)) (decide ((1 : Fin 7) ∈ S)) +
      cutBoolNat (decide ((1 : Fin 7) ∈ S)) (decide ((2 : Fin 7) ∈ S)) +
      cutBoolNat (decide ((2 : Fin 7) ∈ S)) (decide ((3 : Fin 7) ∈ S)) +
      cutBoolNat (decide ((3 : Fin 7) ∈ S)) (decide ((4 : Fin 7) ∈ S)) +
      cutBoolNat (decide ((4 : Fin 7) ∈ S)) (decide ((0 : Fin 7) ∈ S)) +
      cutBoolNat (decide ((5 : Fin 7) ∈ S)) (decide ((6 : Fin 7) ∈ S)) : ℕ) : ℝ) ≤
      ((cutBoolNat (decide ((0 : Fin 7) ∈ S)) (decide ((5 : Fin 7) ∈ S)) +
      cutBoolNat (decide ((1 : Fin 7) ∈ S)) (decide ((5 : Fin 7) ∈ S)) +
      cutBoolNat (decide ((2 : Fin 7) ∈ S)) (decide ((5 : Fin 7) ∈ S)) +
      cutBoolNat (decide ((3 : Fin 7) ∈ S)) (decide ((5 : Fin 7) ∈ S)) +
      cutBoolNat (decide ((4 : Fin 7) ∈ S)) (decide ((5 : Fin 7) ∈ S)) +
      cutBoolNat (decide ((0 : Fin 7) ∈ S)) (decide ((6 : Fin 7) ∈ S)) +
      cutBoolNat (decide ((1 : Fin 7) ∈ S)) (decide ((6 : Fin 7) ∈ S)) +
      cutBoolNat (decide ((2 : Fin 7) ∈ S)) (decide ((6 : Fin 7) ∈ S)) +
      cutBoolNat (decide ((3 : Fin 7) ∈ S)) (decide ((6 : Fin 7) ∈ S)) +
      cutBoolNat (decide ((4 : Fin 7) ∈ S)) (decide ((6 : Fin 7) ∈ S)) : ℕ) : ℝ) := by
    exact_mod_cast h
  have hcb : ∀ i j : Fin 7,
      (cutBoolNat (decide (i ∈ S)) (decide (j ∈ S)) : ℝ) = subsetCutMetric S i j := by
    intro i j; simp only [cutBoolNat, subsetCutMetric]; split_ifs <;> norm_num
  push_cast at hR
  simp_rw [hcb] at hR
  exact hR

private lemma isGraphHypermetric_k7MinusC5Dist : IsGraphHypermetric k7MinusC5Dist := by
  refine ⟨fun i => by simp [k7MinusC5Dist], fun i j => ?_, fun b hb => ?_⟩
  · unfold k7MinusC5Dist
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      have hcyc : k7Cyc i j ↔ k7Cyc j i := by unfold k7Cyc; tauto
      simp only [hij, hji, ↓reduceIte]
      by_cases h : k7Cyc i j
      · have h' : k7Cyc j i := hcyc.mp h
        simp only [k7Cyc] at h h'
        simp only [h, h']
      · have h' : ¬ k7Cyc j i := fun hc => h (hcyc.mpr hc)
        simp only [k7Cyc] at h h'
        simp only [h, h']
  · set b0 : ℤ := b 0
    set b1 : ℤ := b 1
    set b2 : ℤ := b 2
    set b3 : ℤ := b 3
    set b4 : ℤ := b 4
    set b5 : ℤ := b 5
    set b6 : ℤ := b 6
    have hsum : b0 + b1 + b2 + b3 + b4 + b5 + b6 = 1 := by
      have := hb
      rw [Fin.sum_univ_seven] at this
      exact this
    have hq_eval : ∑ i : Fin 7, ∑ j : Fin 7, (b i : ℝ) * (b j : ℝ) * k7MinusC5Dist i j =
        ((2 * (b0 * b1 + b1 * b2 + b2 * b3 + b3 * b4 + b4 * b0) +
          (1 - (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2 + b6 ^ 2)) : ℤ) : ℝ) := by
      have hsumR : (b0 : ℝ) + b1 + b2 + b3 + b4 + b5 + b6 = 1 := by exact_mod_cast hsum
      simp only [Fin.sum_univ_seven, k7MinusC5Dist]
      norm_num [Fin.ext_iff]
      have hb0R : (b0 : ℝ) = 1 - (b1 + b2 + b3 + b4 + b5 + b6) := by linarith
      rw [hb0R]
      ring
    rw [hq_eval]
    have hint : 2 * (b0 * b1 + b1 * b2 + b2 * b3 + b3 * b4 + b4 * b0) +
        (1 - (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2 + b6 ^ 2)) ≤ 0 := by
      set s : ℤ := b5 + b6
      have hsos : 8 - 4 * (2 * (b0 * b1 + b1 * b2 + b2 * b3 + b3 * b4 + b4 * b0) +
            (1 - (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2 + b6 ^ 2))) =
          (2 * (b0 + b3) + s) ^ 2 + (2 * (b1 + b4) + s) ^ 2 + (2 * (b2 + b0) + s) ^ 2 +
            (2 * (b3 + b1) + s) ^ 2 + (2 * (b4 + b2) + s) ^ 2 + s ^ 2 + 2 * (b5 - b6) ^ 2 := by
        have hb0 : b0 = 1 - (b1 + b2 + b3 + b4 + b5 + b6) := by omega
        dsimp only [s]
        rw [hb0]
        ring
      have hge8 : 8 ≤ (2 * (b0 + b3) + s) ^ 2 + (2 * (b1 + b4) + s) ^ 2 +
          (2 * (b2 + b0) + s) ^ 2 + (2 * (b3 + b1) + s) ^ 2 + (2 * (b4 + b2) + s) ^ 2 +
          s ^ 2 + 2 * (b5 - b6) ^ 2 := by
        rcases Int.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hsq_ge : ∀ z : ℤ, z ≤ z ^ 2 ∧ -z ≤ z ^ 2 := fun z => by
            constructor <;> rcases le_or_gt 0 z <;> nlinarith
          have h0 := (hsq_ge (b0 + b3 + m)).left
          have h1 := (hsq_ge (b1 + b4 + m)).left
          have h2 := (hsq_ge (b2 + b0 + m)).left
          have h3 := (hsq_ge (b3 + b1 + m)).left
          have h4 := (hsq_ge (b4 + b2 + m)).left
          have h5 := (hsq_ge m).right
          have hlin : (b0 + b3 + m) + (b1 + b4 + m) + (b2 + b0 + m) +
              (b3 + b1 + m) + (b4 + b2 + m) + (-m) = 2 := by omega
          have hsq2 : 2 ≤ (b0 + b3 + m) ^ 2 + (b1 + b4 + m) ^ 2 + (b2 + b0 + m) ^ 2 +
              (b3 + b1 + m) ^ 2 + (b4 + b2 + m) ^ 2 + m ^ 2 := by linarith
          have hnonneg : 0 ≤ 2 * (b5 - b6) ^ 2 := by nlinarith
          rw [hm]
          nlinarith
        · have hodd_sq : ∀ k : ℤ, 1 ≤ (2 * k + 1) ^ 2 := fun k => by
            rcases le_or_gt 0 k with hk | hk <;> nlinarith
          have h0 := hodd_sq (b0 + b3 + m)
          have h1 := hodd_sq (b1 + b4 + m)
          have h2 := hodd_sq (b2 + b0 + m)
          have h3 := hodd_sq (b3 + b1 + m)
          have h4 := hodd_sq (b4 + b2 + m)
          have h5 := hodd_sq m
          have h6 : 1 ≤ (b5 - b6) ^ 2 := by
            have hdiff : b5 - b6 = 2 * (m - b6) + 1 := by omega
            rw [hdiff]
            exact hodd_sq (m - b6)
          rw [hm]
          nlinarith
      linarith
    exact_mod_cast hint

private lemma c5_golden_sos (c0 c1 c2 c3 c4 : ℝ) :
    let r := Real.sqrt 5
    let u := c0 + c1 + c2 + c3 + c4
    0 ≤ r * ((r - 1) / 2 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2) -
          2 * (c0 * c1 + c1 * c2 + c2 * c3 + c3 * c4 + c4 * c0)) +
        (r - 1) / 2 * u ^ 2 := by
  intro r u
  have hr2 : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpoly : ∀ x : ℝ,
      x * ((x - 1) / 2 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2) -
          2 * (c0 * c1 + c1 * c2 + c2 * c3 + c3 * c4 + c4 * c0)) +
        (x - 1) / 2 * u ^ 2 -
      ((c4 + c1 - (x - 1) / 2 * c0 - (5 - x) / 10 * u) ^ 2 +
        (c0 + c2 - (x - 1) / 2 * c1 - (5 - x) / 10 * u) ^ 2 +
        (c1 + c3 - (x - 1) / 2 * c2 - (5 - x) / 10 * u) ^ 2 +
        (c2 + c4 - (x - 1) / 2 * c3 - (5 - x) / 10 * u) ^ 2 +
        (c3 + c0 - (x - 1) / 2 * c4 - (5 - x) / 10 * u) ^ 2) =
      (x ^ 2 - 5) * ((c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2) / 4 + u ^ 2 / 20) := by
    intro x; dsimp only [u]; ring
  have hid := hpoly r
  rw [hr2] at hid
  nlinarith [sq_nonneg (c4 + c1 - (r - 1) / 2 * c0 - (5 - r) / 10 * u),
    sq_nonneg (c0 + c2 - (r - 1) / 2 * c1 - (5 - r) / 10 * u),
    sq_nonneg (c1 + c3 - (r - 1) / 2 * c2 - (5 - r) / 10 * u),
    sq_nonneg (c2 + c4 - (r - 1) / 2 * c3 - (5 - r) / 10 * u),
    sq_nonneg (c3 + c0 - (r - 1) / 2 * c4 - (5 - r) / 10 * u)]

private lemma k7MinusC5Dist_cut_iff {p : ℝ} (hp : 0 < p) :
    MemFinsetCutCone (distRpow k7MinusC5Dist p) ↔ (2 : ℝ) ^ p ≤ 9 / 5 := by
  have hα_gt1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  constructor
  · rintro ⟨w, hw, hd⟩
    have hsum_le : ∑ S : Finset (Fin 7), w S *
        (subsetCutMetric S 0 1 + subsetCutMetric S 1 2 + subsetCutMetric S 2 3 +
          subsetCutMetric S 3 4 + subsetCutMetric S 4 0 + subsetCutMetric S 5 6) ≤
        ∑ S : Finset (Fin 7), w S *
        (subsetCutMetric S 0 5 + subsetCutMetric S 1 5 + subsetCutMetric S 2 5 +
          subsetCutMetric S 3 5 + subsetCutMetric S 4 5 + subsetCutMetric S 0 6 +
          subsetCutMetric S 1 6 + subsetCutMetric S 2 6 + subsetCutMetric S 3 6 +
          subsetCutMetric S 4 6) :=
      Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (k7_cut_facet S) (hw S)
    have hterm_eq : ∀ i j : Fin 7,
        ∑ S : Finset (Fin 7), w S * subsetCutMetric S i j = distRpow k7MinusC5Dist p i j :=
      fun i j => (hd i j).symm
    have hL : ∑ S : Finset (Fin 7), w S *
        (subsetCutMetric S 0 1 + subsetCutMetric S 1 2 + subsetCutMetric S 2 3 +
          subsetCutMetric S 3 4 + subsetCutMetric S 4 0 + subsetCutMetric S 5 6) =
        5 * (2 : ℝ) ^ p + 1 := by
      simp_rw [mul_add, Finset.sum_add_distrib, hterm_eq, k7MinusC5Dist_rpow_eq]
      simp only [k7MinusC5Dist]
      norm_num [Fin.ext_iff]
      ring
    have hR : ∑ S : Finset (Fin 7), w S *
        (subsetCutMetric S 0 5 + subsetCutMetric S 1 5 + subsetCutMetric S 2 5 +
          subsetCutMetric S 3 5 + subsetCutMetric S 4 5 + subsetCutMetric S 0 6 +
          subsetCutMetric S 1 6 + subsetCutMetric S 2 6 + subsetCutMetric S 3 6 +
          subsetCutMetric S 4 6) = 10 := by
      simp_rw [mul_add, Finset.sum_add_distrib, hterm_eq, k7MinusC5Dist_rpow_eq]
      simp only [k7MinusC5Dist]
      norm_num [Fin.ext_iff]
    linarith
  · intro hle
    have hcomb := memFinsetCutCone_add_smul
      (a := ((9 / 5 : ℝ) - (2 : ℝ) ^ p) / ((9 / 5 : ℝ) - 1))
      (b := ((2 : ℝ) ^ p - 1) / ((9 / 5 : ℝ) - 1))
      (div_nonneg (by linarith) (by norm_num))
      (div_nonneg (by linarith) (by norm_num))
      (memFinsetCutCone_discrete (V := Fin 7))
      memFinsetCutCone_k7_crit
    have hfun : distRpow k7MinusC5Dist p = fun i j =>
        (((9 / 5 : ℝ) - (2 : ℝ) ^ p) / ((9 / 5 : ℝ) - 1)) * (if i = j then 0 else 1) +
        (((2 : ℝ) ^ p - 1) / ((9 / 5 : ℝ) - 1)) *
          (if k7MinusC5Dist i j = 0 then 0 else if k7MinusC5Dist i j = 1 then 1 else 9 / 5) := by
      funext i j
      rw [k7MinusC5Dist_rpow_eq]
      exact diamTwo_interp k7MinusC5Dist (9 / 5) ((2 : ℝ) ^ p) (by norm_num)
        k7MinusC5Dist_vals k7MinusC5Dist_eq_zero_iff i j
    rw [hfun]
    exact hcomb

private lemma k7MinusC5Dist_hyp_iff {p : ℝ} (hp : 0 < p) :
    IsGraphHypermetric (distRpow k7MinusC5Dist p) ↔ p ≤ 1 := by
  have hα_gt1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  constructor
  · intro hhyp
    let b : Fin 7 → ℤ := fun i =>
      if i = 0 ∨ i = 1 then 1 else if i = 5 then -1 else 0
    have hb1 : ∑ i : Fin 7, b i = 1 := by
      simp [b, Fin.sum_univ_seven]
    have hq := hhyp.right.right b hb1
    have hval : ∑ i : Fin 7, ∑ j : Fin 7,
        (b i : ℝ) * (b j : ℝ) * distRpow k7MinusC5Dist p i j = 2 * (2 : ℝ) ^ p - 4 := by
      simp only [Fin.sum_univ_seven, b, k7MinusC5Dist_rpow_eq, k7MinusC5Dist]
      norm_num [Fin.ext_iff]
      ring
    rw [hval] at hq
    have h2le : (2 : ℝ) ^ p ≤ 2 := by linarith
    have hlog := (Real.le_logb_iff_rpow_le (by norm_num) (by norm_num : (0 : ℝ) < 2)).mpr h2le
    rw [Real.logb_self_eq_one (by norm_num)] at hlog
    exact hlog
  · intro hp1
    have h2le : (2 : ℝ) ^ p ≤ 2 := by
      calc (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
        _ = 2 := Real.rpow_one 2
    have hcomb := isGraphHypermetric_add_smul
      (a := (2 - (2 : ℝ) ^ p) / (2 - 1))
      (b := ((2 : ℝ) ^ p - 1) / (2 - 1))
      (div_nonneg (by linarith) (by norm_num))
      (div_nonneg (by linarith) (by norm_num))
      (isGraphHypermetric_of_memFinsetCutCone (memFinsetCutCone_discrete (V := Fin 7)))
      isGraphHypermetric_k7MinusC5Dist
    have hfun : distRpow k7MinusC5Dist p = fun i j =>
        ((2 - (2 : ℝ) ^ p) / (2 - 1)) * (if i = j then 0 else 1) +
        (((2 : ℝ) ^ p - 1) / (2 - 1)) * k7MinusC5Dist i j := by
      funext i j
      rw [k7MinusC5Dist_rpow_eq]
      have hk : k7MinusC5Dist i j =
          if k7MinusC5Dist i j = 0 then 0 else if k7MinusC5Dist i j = 1 then 1 else 2 := by
        rcases k7MinusC5Dist_vals i j with h | h | h <;> simp [h]
      conv_rhs => rw [hk]
      exact diamTwo_interp k7MinusC5Dist 2 ((2 : ℝ) ^ p) (by norm_num)
        k7MinusC5Dist_vals k7MinusC5Dist_eq_zero_iff i j
    rw [hfun]
    exact hcomb

private def k7Adj (i j : Fin 7) : Prop := i ≠ j ∧ ¬ k7Cyc i j

private instance : DecidableRel k7Adj := fun i j => by unfold k7Adj; infer_instance

private lemma k7MinusC5Dist_neg_iff {p : ℝ} (hp : 0 < p) :
    IsNegTypeKernel (distRpow k7MinusC5Dist p) ↔ (2 : ℝ) ^ p ≤ (3 + Real.sqrt 5) / 2 := by
  let adj := k7Adj
  set r : ℝ := Real.sqrt 5
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg 5
  have hr2 : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr_gt2 : 2 < r := by nlinarith
  set τ : ℝ := (1 + r) / 2
  have hτ_gt1 : 1 < τ := by dsimp only [τ]; linarith
  have hratio : τ / (τ - 1) = (3 + r) / 2 := by
    have hden : τ - 1 ≠ 0 := by linarith
    rw [div_eq_iff hden]
    dsimp only [τ]
    nlinarith [hr2]
  have hfun : k7MinusC5Dist = fun i j => if i = j then 0 else if adj i j then 1 else 2 := by
    funext i j
    unfold k7MinusC5Dist
    dsimp only [adj, k7Adj, k7Cyc]
    by_cases hij : i = j
    · simp [hij]
    · by_cases hc : i.val < 5 ∧ j.val < 5 ∧
          ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val) <;> simp [hij, hc]
  have hquad_adj : ∀ c : Fin 7 → ℝ, (∑ i, c i) = 0 →
      (∑ i : Fin 7, ∑ j : Fin 7, if adj i j then c i * c j else 0) =
        -(c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2 + c 5 ^ 2 + c 6 ^ 2) -
        2 * (c 0 * c 1 + c 1 * c 2 + c 2 * c 3 + c 3 * c 4 + c 4 * c 0) := by
    intro c hc
    have hsum : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 = 0 := by
      have := hc; rw [Fin.sum_univ_seven] at this; exact this
    simp only [Fin.sum_univ_seven, adj, k7Adj, k7Cyc]
    norm_num [Fin.ext_iff]
    have hsq : (c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6) ^ 2 = 0 := by rw [hsum]; ring
    linarith
  have hmin : ∀ c : Fin 7 → ℝ, (∑ i, c i) = 0 →
      -τ * (∑ i, c i ^ 2) ≤ ∑ i, ∑ j, if adj i j then c i * c j else 0 := by
    intro c hc
    rw [hquad_adj c hc, Fin.sum_univ_seven]
    have hsum : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 = 0 := by
      have := hc; rw [Fin.sum_univ_seven] at this; exact this
    have hu : c 0 + c 1 + c 2 + c 3 + c 4 = -(c 5 + c 6) := by linarith
    have hc5 := c5_golden_sos (c 0) (c 1) (c 2) (c 3) (c 4)
    dsimp only at hc5
    rw [hu] at hc5
    have htop : r * ((r - 1) / 2 * (c 5 ^ 2 + c 6 ^ 2)) - (r - 1) / 2 * (-(c 5 + c 6)) ^ 2 =
        ((r - 1) * r / 4) * (c 5 - c 6) ^ 2 + ((r - 1) * (r - 2) / 4) * (c 5 + c 6) ^ 2 := by
      ring
    have htop_nn : 0 ≤ ((r - 1) * r / 4) * (c 5 - c 6) ^ 2 +
        ((r - 1) * (r - 2) / 4) * (c 5 + c 6) ^ 2 := by
      have h1 : 0 ≤ (r - 1) * r / 4 := by nlinarith
      have h2 : 0 ≤ (r - 1) * (r - 2) / 4 := by nlinarith
      nlinarith [sq_nonneg (c 5 - c 6), sq_nonneg (c 5 + c 6)]
    have htot : r * (-(c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2 + c 5 ^ 2 + c 6 ^ 2) -
        2 * (c 0 * c 1 + c 1 * c 2 + c 2 * c 3 + c 3 * c 4 + c 4 * c 0) +
        τ * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2 + c 5 ^ 2 + c 6 ^ 2)) =
        (r * ((r - 1) / 2 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2) -
          2 * (c 0 * c 1 + c 1 * c 2 + c 2 * c 3 + c 3 * c 4 + c 4 * c 0)) +
          (r - 1) / 2 * (-(c 5 + c 6)) ^ 2) +
        (r * ((r - 1) / 2 * (c 5 ^ 2 + c 6 ^ 2)) - (r - 1) / 2 * (-(c 5 + c 6)) ^ 2) := by
      dsimp only [τ]; ring
    have hr_pos : 0 < r := by linarith
    nlinarith
  have hatt : ∃ c : Fin 7 → ℝ, (∑ i, c i) = 0 ∧ (∃ i, c i ≠ 0) ∧
      (∑ i, ∑ j, if adj i j then c i * c j else 0) = -τ * (∑ i, c i ^ 2) := by
    let c : Fin 7 → ℝ := fun i =>
      if i = 0 then 2
      else if i = 1 ∨ i = 4 then (r - 1) / 2
      else if i = 2 ∨ i = 3 then -(1 + r) / 2
      else 0
    have hc0 : c 0 = 2 := by simp [c]
    have hc1 : c 1 = (r - 1) / 2 := by simp [c]
    have hc2 : c 2 = -(1 + r) / 2 := by simp [c]
    have hc3 : c 3 = -(1 + r) / 2 := by simp [c]
    have hc4 : c 4 = (r - 1) / 2 := by simp [c]
    have hc5 : c 5 = 0 := by simp [c]
    have hc6 : c 6 = 0 := by simp [c]
    have hsum0 : ∑ i : Fin 7, c i = 0 := by
      rw [Fin.sum_univ_seven, hc0, hc1, hc2, hc3, hc4, hc5, hc6]
      ring
    refine ⟨c, hsum0, ⟨0, by rw [hc0]; norm_num⟩, ?_⟩
    rw [hquad_adj c hsum0, Fin.sum_univ_seven, hc0, hc1, hc2, hc3, hc4, hc5, hc6]
    dsimp only [τ]
    nlinarith [hr2]
  rw [hfun, isNegTypeKernel_diamTwo_rpow_iff adj (fun i => by simp [adj, k7Adj])
    (fun i j h => by
      refine ⟨Ne.symm h.left, fun hc => h.right ?_⟩
      unfold k7Cyc at hc ⊢; tauto)
    hτ_gt1 hp hmin hatt, hratio, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]

/-- Four-regime triple-exponent stratification on `K_7 - C_5`:
`p_cut = log₂(9/5) < p_HYP = 1 < p* = log₂((3 + √5)/2)`. -/
theorem k7MinusC5Dist_three_cone_iff {p : ℝ} (hp : 0 < p) :
    (MemFinsetCutCone (distRpow k7MinusC5Dist p) ↔ (2 : ℝ) ^ p ≤ 9 / 5) ∧
    (IsGraphHypermetric (distRpow k7MinusC5Dist p) ↔ p ≤ 1) ∧
    (IsNegTypeKernel (distRpow k7MinusC5Dist p) ↔ (2 : ℝ) ^ p ≤ (3 + Real.sqrt 5) / 2) :=
  ⟨k7MinusC5Dist_cut_iff hp, k7MinusC5Dist_hyp_iff hp, k7MinusC5Dist_neg_iff hp⟩

/-! ### Section 5: Odd Cycles `C_{2m+1}` -/

/-- Shortest-path graph metric on the odd cycle `C_{2m+1}`. -/
@[expose] noncomputable def oddCycleDist (m : ℕ) (i j : Fin (2 * m + 1)) : ℝ :=
  let diff := if i.val ≤ j.val then j.val - i.val else i.val - j.val
  (min diff (2 * m + 1 - diff) : ℝ)

private def oddCycleDistNat (m : ℕ) (i j : Fin (2 * m + 1)) : ℕ :=
  let diff := if i.val ≤ j.val then j.val - i.val else i.val - j.val
  min diff (2 * m + 1 - diff)

private lemma oddCycleDist_eq_cast (m : ℕ) (i j : Fin (2 * m + 1)) :
    oddCycleDist m i j = (oddCycleDistNat m i j : ℝ) := by
  unfold oddCycleDist oddCycleDistNat
  dsimp only
  set diff := if i.val ≤ j.val then j.val - i.val else i.val - j.val
  have hle : diff ≤ 2 * m + 1 := by dsimp only [diff]; split_ifs <;> omega
  rw [Nat.cast_min, Nat.cast_sub hle]
  push_cast
  rfl

private lemma oddCycleDistNat_le (m : ℕ) (i j : Fin (2 * m + 1)) :
    oddCycleDistNat m i j ≤ m := by
  dsimp only [oddCycleDistNat]
  split_ifs <;> omega

private lemma oddCycleDistNat_eq_zero_iff (m : ℕ) (i j : Fin (2 * m + 1)) :
    oddCycleDistNat m i j = 0 ↔ i = j := by
  dsimp only [oddCycleDistNat]
  constructor
  · intro h
    apply Fin.ext
    split_ifs at h <;> omega
  · intro h
    subst h
    simp

private lemma oddCycleDistNat_symm (m : ℕ) (i j : Fin (2 * m + 1)) :
    oddCycleDistNat m i j = oddCycleDistNat m j i := by
  dsimp only [oddCycleDistNat]
  split_ifs <;> omega

private lemma two_mul_cos_mul_cos (a b : ℝ) :
    2 * Real.cos a * Real.cos b = Real.cos (a + b) + Real.cos (a - b) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

private lemma two_mul_cos_mul_sin (a b : ℝ) :
    2 * Real.cos a * Real.sin b = Real.sin (a + b) - Real.sin (a - b) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

private lemma four_sq_sin_mul_cos (θ a : ℝ) :
    4 * Real.sin θ ^ 2 * Real.cos a =
      2 * Real.cos a - Real.cos (a + 2 * θ) - Real.cos (a - 2 * θ) := by
  rw [Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_sq]
  ring

private lemma sum_sin_telescope (φ : ℝ) : ∀ n : ℕ,
    Real.sin φ + ∑ k ∈ Finset.Icc 1 n,
      (Real.sin ((2 * (k : ℝ) + 1) * φ) - Real.sin ((2 * (k : ℝ) - 1) * φ)) =
      Real.sin ((2 * (n : ℝ) + 1) * φ)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have ih := sum_sin_telescope φ n
    push_cast
    have heq : (2 * ((n : ℝ) + 1) - 1) * φ = (2 * (n : ℝ) + 1) * φ := by ring
    rw [heq]
    linarith

private lemma one_add_two_sum_cos_eq (m : ℕ) (r : ℤ) :
    1 + 2 * ∑ k ∈ Finset.Icc 1 m,
        Real.cos (2 * Real.pi * (k : ℝ) * (r : ℝ) / (2 * (m : ℝ) + 1)) =
      if ((2 * (m : ℤ) + 1) ∣ r) then (2 * (m : ℝ) + 1) else 0 := by
  have hNpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  by_cases hdvd : (2 * (m : ℤ) + 1) ∣ r
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨q, rfl⟩
    have hterm : ∀ k ∈ Finset.Icc 1 m,
        Real.cos (2 * Real.pi * (k : ℝ) * (((2 * (m : ℤ) + 1) * q : ℤ) : ℝ) /
          (2 * (m : ℝ) + 1)) = 1 := by
      intro k _
      have harg : 2 * Real.pi * (k : ℝ) * (((2 * (m : ℤ) + 1) * q : ℤ) : ℝ) /
          (2 * (m : ℝ) + 1) = (((k : ℤ) * q : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        field_simp [hNpos.ne']
      rw [harg, Real.cos_int_mul_two_pi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    ring
  · simp only [hdvd, ↓reduceIte]
    let φ : ℝ := Real.pi * (r : ℝ) / (2 * (m : ℝ) + 1)
    have hsin_ne : Real.sin φ ≠ 0 := by
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      rcases h0 with ⟨n, hn⟩
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hmul : (n : ℝ) * (2 * (m : ℝ) + 1) = (r : ℝ) := by
        have h1 : (n : ℝ) * Real.pi * (2 * (m : ℝ) + 1) = Real.pi * (r : ℝ) := by
          have := congrArg (· * (2 * (m : ℝ) + 1)) hn
          dsimp only [φ] at this
          rwa [div_mul_cancel₀ _ hNpos.ne'] at this
        have h2 : Real.pi * ((n : ℝ) * (2 * (m : ℝ) + 1)) = Real.pi * (r : ℝ) := by linarith
        exact mul_left_cancel₀ hpi h2
      have hmulZ : n * (2 * (m : ℤ) + 1) = r := by exact_mod_cast hmul
      exact hdvd ⟨n, by linarith⟩
    have hprod : (1 + 2 * ∑ k ∈ Finset.Icc 1 m,
          Real.cos (2 * Real.pi * (k : ℝ) * (r : ℝ) / (2 * (m : ℝ) + 1))) * Real.sin φ = 0 := by
      rw [add_mul, one_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.Icc 1 m,
          2 * (Real.cos (2 * Real.pi * (k : ℝ) * (r : ℝ) / (2 * (m : ℝ) + 1)) * Real.sin φ) =
            Real.sin ((2 * (k : ℝ) + 1) * φ) - Real.sin ((2 * (k : ℝ) - 1) * φ) := by
        intro k _
        have harg : 2 * Real.pi * (k : ℝ) * (r : ℝ) / (2 * (m : ℝ) + 1) = 2 * (k : ℝ) * φ := by
          dsimp only [φ]; ring
        rw [harg, ← mul_assoc, two_mul_cos_mul_sin]
        congr 2 <;> ring
      rw [Finset.sum_congr rfl hterm, sum_sin_telescope φ m]
      have htop : (2 * (m : ℝ) + 1) * φ = (r : ℝ) * Real.pi := by
        dsimp only [φ]; field_simp [hNpos.ne']
      rw [htop, Real.sin_int_mul_pi]
    exact (mul_eq_zero.mp hprod).resolve_right hsin_ne

private lemma sum_Icc_eq_sum_range_succ (g : ℕ → ℝ) : ∀ m : ℕ,
    ∑ j ∈ Finset.Icc 1 m, g j = ∑ x ∈ Finset.range m, g (x + 1)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Finset.sum_range_succ,
      sum_Icc_eq_sum_range_succ g m]

private lemma sum_fin_odd_split (m : ℕ) (f : ℕ → ℝ) :
    ∑ x : Fin (2 * m + 1), f x.val =
      f 0 + ∑ j ∈ Finset.Icc 1 m, (f j + f (2 * m + 1 - j)) := by
  rw [Fin.sum_univ_eq_sum_range, Finset.sum_range_succ', add_comm]
  congr 1
  have h2m : 2 * m = m + m := by omega
  rw [h2m, Finset.sum_range_add, Finset.sum_add_distrib, sum_Icc_eq_sum_range_succ,
    sum_Icc_eq_sum_range_succ]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxm : x < m := Finset.mem_range.mp hx
  congr 1
  omega

private lemma sum_fin_cos_eq (m : ℕ) (r : ℤ) :
    ∑ x : Fin (2 * m + 1),
        Real.cos (2 * Real.pi * (r : ℝ) * (x.val : ℝ) / (2 * (m : ℝ) + 1)) =
      if ((2 * (m : ℤ) + 1) ∣ r) then (2 * (m : ℝ) + 1) else 0 := by
  have hNpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  rw [sum_fin_odd_split m
    (fun t => Real.cos (2 * Real.pi * (r : ℝ) * (t : ℝ) / (2 * (m : ℝ) + 1)))]
  have h0 : Real.cos (2 * Real.pi * (r : ℝ) * ((0 : ℕ) : ℝ) / (2 * (m : ℝ) + 1)) = 1 := by
    simp
  rw [h0]
  have hpair : ∀ j ∈ Finset.Icc 1 m,
      Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / (2 * (m : ℝ) + 1)) +
        Real.cos (2 * Real.pi * (r : ℝ) * ((2 * m + 1 - j : ℕ) : ℝ) / (2 * (m : ℝ) + 1)) =
      2 * Real.cos (2 * Real.pi * (j : ℝ) * (r : ℝ) / (2 * (m : ℝ) + 1)) := by
    intro j hj
    have hjm : j ≤ 2 * m + 1 := by have := (Finset.mem_Icc.mp hj).right; omega
    have harg : 2 * Real.pi * (r : ℝ) * ((2 * m + 1 - j : ℕ) : ℝ) / (2 * (m : ℝ) + 1) =
        (r : ℝ) * (2 * Real.pi) - 2 * Real.pi * (r : ℝ) * (j : ℝ) / (2 * (m : ℝ) + 1) := by
      rw [Nat.cast_sub hjm]
      push_cast
      field_simp [hNpos.ne']
    rw [harg, Real.cos_int_mul_two_pi_sub]
    have hcomm : 2 * Real.pi * (r : ℝ) * (j : ℝ) / (2 * (m : ℝ) + 1) =
        2 * Real.pi * (j : ℝ) * (r : ℝ) / (2 * (m : ℝ) + 1) := by ring
    rw [hcomm]
    ring
  rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum]
  exact one_add_two_sum_cos_eq m r

private lemma sum_fin_sin_eq_zero (m : ℕ) (r : ℤ) :
    ∑ x : Fin (2 * m + 1),
        Real.sin (2 * Real.pi * (r : ℝ) * (x.val : ℝ) / (2 * (m : ℝ) + 1)) = 0 := by
  have hNpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  rw [sum_fin_odd_split m
    (fun t => Real.sin (2 * Real.pi * (r : ℝ) * (t : ℝ) / (2 * (m : ℝ) + 1)))]
  have h0 : Real.sin (2 * Real.pi * (r : ℝ) * ((0 : ℕ) : ℝ) / (2 * (m : ℝ) + 1)) = 0 := by
    simp
  rw [h0, zero_add]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjm : j ≤ 2 * m + 1 := by have := (Finset.mem_Icc.mp hj).right; omega
  have harg : 2 * Real.pi * (r : ℝ) * ((2 * m + 1 - j : ℕ) : ℝ) / (2 * (m : ℝ) + 1) =
      ((2 * r : ℤ) : ℝ) * Real.pi - 2 * Real.pi * (r : ℝ) * (j : ℝ) / (2 * (m : ℝ) + 1) := by
    rw [Nat.cast_sub hjm]
    push_cast
    field_simp [hNpos.ne']
  rw [harg, Real.sin_int_mul_pi_sub]
  have heven : (-1 : ℝ) ^ (2 * r) = 1 := by
    rw [zpow_mul]; norm_num
  rw [heven]
  ring

private lemma dvd_iff_of_abs_lt_two_mul {N z : ℤ} (hN : 0 < N) (hlo : -2 * N < z)
    (hhi : z < 2 * N) : N ∣ z ↔ z = 0 ∨ z = N ∨ z = -N := by
  constructor
  · rintro ⟨q, rfl⟩
    have hq : q = -1 ∨ q = 0 ∨ q = 1 := by
      have h1 : -2 < q := by nlinarith
      have h2 : q < 2 := by nlinarith
      omega
    rcases hq with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact dvd_zero _
    · exact dvd_refl _
    · exact dvd_neg.mpr (dvd_refl _)

private lemma oddCycle_dvd_indicator (m : ℕ) (x y : Fin (2 * m + 1)) {j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ((if ((2 * (m : ℤ) + 1) ∣ ((j : ℤ) + ((x.val : ℤ) - (y.val : ℤ)))) then (1 : ℝ) else 0) +
     (if ((2 * (m : ℤ) + 1) ∣ ((j : ℤ) - ((x.val : ℤ) - (y.val : ℤ)))) then (1 : ℝ) else 0)) =
      if j = oddCycleDistNat m x y then 1 else 0 := by
  have hx : x.val < 2 * m + 1 := x.isLt
  have hy : y.val < 2 * m + 1 := y.isLt
  have hN : (0 : ℤ) < 2 * (m : ℤ) + 1 := by omega
  have h1 := dvd_iff_of_abs_lt_two_mul hN (z := (j : ℤ) + ((x.val : ℤ) - (y.val : ℤ)))
    (by omega) (by omega)
  have h2 := dvd_iff_of_abs_lt_two_mul hN (z := (j : ℤ) - ((x.val : ℤ) - (y.val : ℤ)))
    (by omega) (by omega)
  by_cases hp : (2 * (m : ℤ) + 1) ∣ ((j : ℤ) + ((x.val : ℤ) - (y.val : ℤ)))
  · have hnp : ¬ ((2 * (m : ℤ) + 1) ∣ ((j : ℤ) - ((x.val : ℤ) - (y.val : ℤ)))) := by
      rw [h1] at hp
      rw [h2]
      omega
    have heq : j = oddCycleDistNat m x y := by
      rw [h1] at hp
      dsimp only [oddCycleDistNat]
      split_ifs <;> omega
    simp only [hp, hnp, ↓reduceIte, add_zero]
    simp only [heq, ↓reduceIte]
  · by_cases hm' : (2 * (m : ℤ) + 1) ∣ ((j : ℤ) - ((x.val : ℤ) - (y.val : ℤ)))
    · have heq : j = oddCycleDistNat m x y := by
        rw [h2] at hm'
        dsimp only [oddCycleDistNat]
        split_ifs <;> omega
      simp only [hp, hm', ↓reduceIte, zero_add]
      simp only [heq, ↓reduceIte]
    · have hne : j ≠ oddCycleDistNat m x y := by
        rw [h1] at hp
        rw [h2] at hm'
        dsimp only [oddCycleDistNat]
        split_ifs <;> omega
      simp only [hp, hm', hne, ↓reduceIte, add_zero]

private lemma oddCycle_parseval {m : ℕ} {p : ℝ} (c : Fin (2 * m + 1) → ℝ)
    (hc : ∑ x : Fin (2 * m + 1), c x = 0) :
    ∑ x : Fin (2 * m + 1), ∑ y : Fin (2 * m + 1),
        c x * c y * distRpow (oddCycleDist m) p x y =
      (4 / (2 * (m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 m,
        (∑ j ∈ Finset.Icc 1 m,
          (j : ℝ) ^ p * Real.cos (2 * Real.pi * k * j / (2 * m + 1))) *
        ((∑ x : Fin (2 * m + 1), c x * Real.cos (2 * Real.pi * k * x.val / (2 * m + 1))) ^ 2 +
         (∑ x : Fin (2 * m + 1), c x * Real.sin (2 * Real.pi * k * x.val / (2 * m + 1))) ^ 2) := by
  have hNpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  let C : ℝ := (2 / (2 * (m : ℝ) + 1)) * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ p
  have hker : ∀ x y : Fin (2 * m + 1),
      (4 / (2 * (m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 m,
        (∑ j ∈ Finset.Icc 1 m,
          (j : ℝ) ^ p * Real.cos (2 * Real.pi * k * j / (2 * m + 1))) *
        Real.cos (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1)) =
      distRpow (oddCycleDist m) p x y - C := by
    intro x y
    have hswap : ∑ k ∈ Finset.Icc 1 m,
        (∑ j ∈ Finset.Icc 1 m,
          (j : ℝ) ^ p * Real.cos (2 * Real.pi * k * j / (2 * m + 1))) *
        Real.cos (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1)) =
        ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ p * ∑ k ∈ Finset.Icc 1 m,
          Real.cos (2 * Real.pi * k * j / (2 * m + 1)) *
          Real.cos (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1)) := by
      calc ∑ k ∈ Finset.Icc 1 m,
            (∑ j ∈ Finset.Icc 1 m,
              (j : ℝ) ^ p * Real.cos (2 * Real.pi * k * j / (2 * m + 1))) *
            Real.cos (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1))
          = ∑ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ p *
              (Real.cos (2 * Real.pi * k * j / (2 * m + 1)) *
               Real.cos (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1))) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 m, (j : ℝ) ^ p *
              (Real.cos (2 * Real.pi * k * j / (2 * m + 1)) *
               Real.cos (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1))) :=
            Finset.sum_comm
        _ = ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ p * ∑ k ∈ Finset.Icc 1 m,
              Real.cos (2 * Real.pi * k * j / (2 * m + 1)) *
              Real.cos (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1)) :=
            Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, Finset.mul_sum]
    have hinner : ∀ j ∈ Finset.Icc 1 m,
        (4 / (2 * (m : ℝ) + 1)) * ((j : ℝ) ^ p * ∑ k ∈ Finset.Icc 1 m,
          Real.cos (2 * Real.pi * k * j / (2 * m + 1)) *
          Real.cos (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1))) =
        (j : ℝ) ^ p * (if j = oddCycleDistNat m x y then 1 else 0) -
          (2 / (2 * (m : ℝ) + 1)) * (j : ℝ) ^ p := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).left
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).right
      let r₁ : ℤ := (j : ℤ) + ((x.val : ℤ) - (y.val : ℤ))
      let r₂ : ℤ := (j : ℤ) - ((x.val : ℤ) - (y.val : ℤ))
      have hsum4 : 4 * ∑ k ∈ Finset.Icc 1 m,
            Real.cos (2 * Real.pi * k * j / (2 * m + 1)) *
            Real.cos (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1)) =
          (2 * (m : ℝ) + 1) * (if j = oddCycleDistNat m x y then 1 else 0) - 2 := by
        have hpair : ∀ k ∈ Finset.Icc 1 m,
            4 * (Real.cos (2 * Real.pi * k * j / (2 * m + 1)) *
              Real.cos (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1))) =
            2 * Real.cos (2 * Real.pi * (k : ℝ) * (r₁ : ℝ) / (2 * (m : ℝ) + 1)) +
            2 * Real.cos (2 * Real.pi * (k : ℝ) * (r₂ : ℝ) / (2 * (m : ℝ) + 1)) := by
          intro k _
          have hcos := two_mul_cos_mul_cos
            (2 * Real.pi * k * j / (2 * m + 1))
            (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1))
          have ha1 : 2 * Real.pi * k * j / (2 * m + 1) +
              2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1) =
              2 * Real.pi * (k : ℝ) * (r₁ : ℝ) / (2 * (m : ℝ) + 1) := by
            dsimp only [r₁]; push_cast; ring
          have ha2 : 2 * Real.pi * k * j / (2 * m + 1) -
              2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1) =
              2 * Real.pi * (k : ℝ) * (r₂ : ℝ) / (2 * (m : ℝ) + 1) := by
            dsimp only [r₂]; push_cast; ring
          rw [ha1, ha2] at hcos
          linarith
        rw [Finset.mul_sum, Finset.sum_congr rfl hpair, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
        have hs1 := one_add_two_sum_cos_eq m r₁
        have hs2 := one_add_two_sum_cos_eq m r₂
        have hind := oddCycle_dvd_indicator m x y hj1 hjm
        have hite : ∀ P : Prop, [Decidable P] →
            (if P then (2 * (m : ℝ) + 1) else 0) = (2 * (m : ℝ) + 1) * (if P then 1 else 0) := by
          intro P _; split_ifs <;> ring
        rw [hite _] at hs1 hs2
        dsimp only [r₁, r₂] at hs1 hs2
        nlinarith
      calc (4 / (2 * (m : ℝ) + 1)) * ((j : ℝ) ^ p * ∑ k ∈ Finset.Icc 1 m,
              Real.cos (2 * Real.pi * k * j / (2 * m + 1)) *
              Real.cos (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1)))
          = ((j : ℝ) ^ p / (2 * (m : ℝ) + 1)) * (4 * ∑ k ∈ Finset.Icc 1 m,
              Real.cos (2 * Real.pi * k * j / (2 * m + 1)) *
              Real.cos (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1))) := by ring
        _ = ((j : ℝ) ^ p / (2 * (m : ℝ) + 1)) *
              ((2 * (m : ℝ) + 1) * (if j = oddCycleDistNat m x y then 1 else 0) - 2) := by
            rw [hsum4]
        _ = (j : ℝ) ^ p * (if j = oddCycleDistNat m x y then 1 else 0) -
              (2 / (2 * (m : ℝ) + 1)) * (j : ℝ) ^ p := by
            field_simp [hNpos.ne']
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    by_cases hxy : oddCycleDistNat m x y = 0
    · have h0 : oddCycleDist m x y = 0 := by rw [oddCycleDist_eq_cast, hxy]; simp
      rw [distRpow_of_eq_zero _ p h0]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).left
      have hne : j ≠ oddCycleDistNat m x y := by omega
      simp [hne]
    · have hmem : oddCycleDistNat m x y ∈ Finset.Icc 1 m :=
        Finset.mem_Icc.mpr ⟨by omega, oddCycleDistNat_le m x y⟩
      have hne : oddCycleDist m x y ≠ 0 := by
        rw [oddCycleDist_eq_cast]; exact Nat.cast_ne_zero.mpr hxy
      rw [distRpow_of_ne_zero _ p hne, oddCycleDist_eq_cast]
      have hite : ∀ j ∈ Finset.Icc 1 m,
          (j : ℝ) ^ p * (if j = oddCycleDistNat m x y then 1 else 0) =
            if j = oddCycleDistNat m x y then (j : ℝ) ^ p else 0 := by
        intro j _; split_ifs <;> ring
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
      simp only [hmem, ↓reduceIte]
  have hsq : ∀ k ∈ Finset.Icc 1 m,
      (∑ x : Fin (2 * m + 1), c x * Real.cos (2 * Real.pi * k * x.val / (2 * m + 1))) ^ 2 +
      (∑ x : Fin (2 * m + 1), c x * Real.sin (2 * Real.pi * k * x.val / (2 * m + 1))) ^ 2 =
      ∑ x : Fin (2 * m + 1), ∑ y : Fin (2 * m + 1),
        c x * c y * Real.cos (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1)) := by
    intro k _
    have hmul : ∀ g : Fin (2 * m + 1) → ℝ,
        (∑ x : Fin (2 * m + 1), c x * g x) ^ 2 =
          ∑ x : Fin (2 * m + 1), ∑ y : Fin (2 * m + 1), c x * c y * (g x * g y) := by
      intro g
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hmul, hmul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have harg : 2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1) =
        2 * Real.pi * k * x.val / (2 * m + 1) - 2 * Real.pi * k * y.val / (2 * m + 1) := by ring
    rw [harg, Real.cos_sub]
    ring
  symm
  calc (4 / (2 * (m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 m,
        (∑ j ∈ Finset.Icc 1 m,
          (j : ℝ) ^ p * Real.cos (2 * Real.pi * k * j / (2 * m + 1))) *
        ((∑ x : Fin (2 * m + 1), c x * Real.cos (2 * Real.pi * k * x.val / (2 * m + 1))) ^ 2 +
         (∑ x : Fin (2 * m + 1), c x * Real.sin (2 * Real.pi * k * x.val / (2 * m + 1))) ^ 2)
      = (4 / (2 * (m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 m,
          ∑ x : Fin (2 * m + 1), ∑ y : Fin (2 * m + 1), c x * c y *
            ((∑ j ∈ Finset.Icc 1 m,
              (j : ℝ) ^ p * Real.cos (2 * Real.pi * k * j / (2 * m + 1))) *
            Real.cos (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1))) := by
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hsq k hk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x : Fin (2 * m + 1), ∑ y : Fin (2 * m + 1), c x * c y *
          ((4 / (2 * (m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 m,
            (∑ j ∈ Finset.Icc 1 m,
              (j : ℝ) ^ p * Real.cos (2 * Real.pi * k * j / (2 * m + 1))) *
            Real.cos (2 * Real.pi * k * ((x.val : ℝ) - (y.val : ℝ)) / (2 * m + 1))) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.Icc 1 m)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ x : Fin (2 * m + 1), ∑ y : Fin (2 * m + 1),
          c x * c y * (distRpow (oddCycleDist m) p x y - C) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [hker x y]
    _ = ∑ x : Fin (2 * m + 1), ∑ y : Fin (2 * m + 1),
          c x * c y * distRpow (oddCycleDist m) p x y := by
        have hsub : ∀ x y : Fin (2 * m + 1),
            c x * c y * (distRpow (oddCycleDist m) p x y - C) =
              c x * c y * distRpow (oddCycleDist m) p x y - C * (c x * c y) := by
          intro x y; ring
        simp_rw [hsub, Finset.sum_sub_distrib]
        have hzero : ∑ x : Fin (2 * m + 1), ∑ y : Fin (2 * m + 1), C * (c x * c y) = 0 := by
          have : ∀ x : Fin (2 * m + 1),
              ∑ y : Fin (2 * m + 1), C * (c x * c y) = C * c x * ∑ y : Fin (2 * m + 1), c y := by
            intro x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          simp_rw [this, hc, mul_zero, Finset.sum_const_zero]
        rw [hzero, sub_zero]

/-- Exact real Fourier criterion for Schoenberg negative type of `d_{C_{2m+1}}^p`. -/
theorem oddCycleDist_negType_iff_fourier {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) :
    IsNegTypeKernel (distRpow (oddCycleDist m) p) ↔
      ∀ k ∈ Finset.Icc 1 m,
        (∑ j ∈ Finset.Icc 1 m,
          (j : ℝ) ^ p * Real.cos (2 * Real.pi * k * j / (2 * m + 1))) ≤ 0 := by
  have hm_pos : 0 < m := by omega
  have hp_ne : p ≠ 0 := hp.ne'
  have hNpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  constructor
  · intro hneg k₀ hk₀
    have hk1 : 1 ≤ k₀ := (Finset.mem_Icc.mp hk₀).left
    have hkm : k₀ ≤ m := (Finset.mem_Icc.mp hk₀).right
    let c : Fin (2 * m + 1) → ℝ :=
      fun x => Real.cos (2 * Real.pi * (k₀ : ℝ) * (x.val : ℝ) / (2 * (m : ℝ) + 1))
    have hc0 : ∑ x : Fin (2 * m + 1), c x = 0 := by
      have hndvd : ¬ ((2 * (m : ℤ) + 1) ∣ (k₀ : ℤ)) := by
        rw [dvd_iff_of_abs_lt_two_mul (by omega : (0 : ℤ) < 2 * (m : ℤ) + 1)
          (by omega) (by omega)]
        omega
      have hs := sum_fin_cos_eq m (k₀ : ℤ)
      simp only [hndvd, ↓reduceIte, Int.cast_natCast] at hs
      exact hs
    have hq := hneg.right.right c hc0
    rw [oddCycle_parseval c hc0] at hq
    have hAk : ∀ k ∈ Finset.Icc 1 m,
        ∑ x : Fin (2 * m + 1), c x * Real.cos (2 * Real.pi * k * x.val / (2 * m + 1)) =
          if k = k₀ then (2 * (m : ℝ) + 1) / 2 else 0 := by
      intro k hk
      have hk'1 : 1 ≤ k := (Finset.mem_Icc.mp hk).left
      have hk'm : k ≤ m := (Finset.mem_Icc.mp hk).right
      have h2 : 2 * ∑ x : Fin (2 * m + 1),
            c x * Real.cos (2 * Real.pi * k * x.val / (2 * m + 1)) =
          if k = k₀ then (2 * (m : ℝ) + 1) else 0 := by
        rw [Finset.mul_sum]
        have hterm : ∀ x : Fin (2 * m + 1),
            2 * (c x * Real.cos (2 * Real.pi * k * x.val / (2 * m + 1))) =
            Real.cos (2 * Real.pi * (((k₀ : ℤ) + (k : ℤ) : ℤ) : ℝ) * (x.val : ℝ) /
              (2 * (m : ℝ) + 1)) +
            Real.cos (2 * Real.pi * (((k₀ : ℤ) - (k : ℤ) : ℤ) : ℝ) * (x.val : ℝ) /
              (2 * (m : ℝ) + 1)) := by
          intro x
          dsimp only [c]
          rw [← mul_assoc, two_mul_cos_mul_cos]
          congr 2 <;> (push_cast; ring)
        rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib,
          sum_fin_cos_eq m ((k₀ : ℤ) + (k : ℤ)), sum_fin_cos_eq m ((k₀ : ℤ) - (k : ℤ))]
        have hndvd_add : ¬ ((2 * (m : ℤ) + 1) ∣ ((k₀ : ℤ) + (k : ℤ))) := by
          rw [dvd_iff_of_abs_lt_two_mul (by omega : (0 : ℤ) < 2 * (m : ℤ) + 1)
            (by omega) (by omega)]
          omega
        have hdvd_sub : ((2 * (m : ℤ) + 1) ∣ ((k₀ : ℤ) - (k : ℤ))) ↔ k = k₀ := by
          rw [dvd_iff_of_abs_lt_two_mul (by omega : (0 : ℤ) < 2 * (m : ℤ) + 1)
            (by omega) (by omega)]
          omega
        simp only [hndvd_add, hdvd_sub, ↓reduceIte, zero_add]
      split_ifs at h2 ⊢ <;> linarith
    have hBk : ∀ k ∈ Finset.Icc 1 m,
        ∑ x : Fin (2 * m + 1), c x * Real.sin (2 * Real.pi * k * x.val / (2 * m + 1)) = 0 := by
      intro k _
      have h2 : 2 * ∑ x : Fin (2 * m + 1),
            c x * Real.sin (2 * Real.pi * k * x.val / (2 * m + 1)) = 0 := by
        rw [Finset.mul_sum]
        have hterm : ∀ x : Fin (2 * m + 1),
            2 * (c x * Real.sin (2 * Real.pi * k * x.val / (2 * m + 1))) =
            Real.sin (2 * Real.pi * (((k₀ : ℤ) + (k : ℤ) : ℤ) : ℝ) * (x.val : ℝ) /
              (2 * (m : ℝ) + 1)) -
            Real.sin (2 * Real.pi * (((k₀ : ℤ) - (k : ℤ) : ℤ) : ℝ) * (x.val : ℝ) /
              (2 * (m : ℝ) + 1)) := by
          intro x
          dsimp only [c]
          rw [← mul_assoc, two_mul_cos_mul_sin]
          congr 2 <;> (push_cast; ring)
        rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_sub_distrib,
          sum_fin_sin_eq_zero m ((k₀ : ℤ) + (k : ℤ)),
          sum_fin_sin_eq_zero m ((k₀ : ℤ) - (k : ℤ)), sub_zero]
      linarith
    have hsum_eval : ∑ k ∈ Finset.Icc 1 m,
        (∑ j ∈ Finset.Icc 1 m,
          (j : ℝ) ^ p * Real.cos (2 * Real.pi * k * j / (2 * m + 1))) *
        ((∑ x : Fin (2 * m + 1), c x * Real.cos (2 * Real.pi * k * x.val / (2 * m + 1))) ^ 2 +
         (∑ x : Fin (2 * m + 1), c x * Real.sin (2 * Real.pi * k * x.val / (2 * m + 1))) ^ 2) =
        (∑ j ∈ Finset.Icc 1 m,
          (j : ℝ) ^ p * Real.cos (2 * Real.pi * k₀ * j / (2 * m + 1))) *
        ((2 * (m : ℝ) + 1) / 2) ^ 2 := by
      have hterm : ∀ k ∈ Finset.Icc 1 m,
          (∑ j ∈ Finset.Icc 1 m,
            (j : ℝ) ^ p * Real.cos (2 * Real.pi * k * j / (2 * m + 1))) *
          ((∑ x : Fin (2 * m + 1), c x * Real.cos (2 * Real.pi * k * x.val / (2 * m + 1))) ^ 2 +
           (∑ x : Fin (2 * m + 1), c x * Real.sin (2 * Real.pi * k * x.val / (2 * m + 1))) ^ 2) =
          if k = k₀ then
            (∑ j ∈ Finset.Icc 1 m,
              (j : ℝ) ^ p * Real.cos (2 * Real.pi * k * j / (2 * m + 1))) *
            ((2 * (m : ℝ) + 1) / 2) ^ 2
          else 0 := by
        intro k hk
        rw [hAk k hk, hBk k hk]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [hk₀, ↓reduceIte]
    rw [hsum_eval] at hq
    have hcoeff : 0 < (4 / (2 * (m : ℝ) + 1)) * ((2 * (m : ℝ) + 1) / 2) ^ 2 := by positivity
    have hmul : (4 / (2 * (m : ℝ) + 1)) *
        ((∑ j ∈ Finset.Icc 1 m,
          (j : ℝ) ^ p * Real.cos (2 * Real.pi * k₀ * j / (2 * m + 1))) *
        ((2 * (m : ℝ) + 1) / 2) ^ 2) =
        ((4 / (2 * (m : ℝ) + 1)) * ((2 * (m : ℝ) + 1) / 2) ^ 2) *
        (∑ j ∈ Finset.Icc 1 m,
          (j : ℝ) ^ p * Real.cos (2 * Real.pi * k₀ * j / (2 * m + 1))) := by ring
    rw [hmul] at hq
    nlinarith
  · intro hfour
    refine ⟨fun x => distRpow_of_eq_zero _ p (by
        rw [oddCycleDist_eq_cast, (oddCycleDistNat_eq_zero_iff m x x).mpr rfl]; simp),
      fun x y => by
        simp only [distRpow, oddCycleDist_eq_cast, oddCycleDistNat_symm m x y],
      fun c hc => ?_⟩
    rw [oddCycle_parseval c hc]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    refine Finset.sum_nonpos fun k hk => ?_
    exact mul_nonpos_of_nonpos_of_nonneg (hfour k hk) (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma rpow_concave_nat {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (s : ℕ) (hs : 1 ≤ s) :
    ((s - 1 : ℕ) : ℝ) ^ p + ((s + 1 : ℕ) : ℝ) ^ p ≤ 2 * (s : ℝ) ^ p := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have h1 := rpow_one_add_le_one_add_mul_self (s := -(1 / (s : ℝ)))
    (by rw [neg_le_neg_iff, div_le_one hs_pos]; exact hs1) hp0.le hp1
  have h2 := rpow_one_add_le_one_add_mul_self (s := 1 / (s : ℝ))
    (by linarith [div_nonneg zero_le_one hs_pos.le]) hp0.le hp1
  have eq1 : 1 + -(1 / (s : ℝ)) = ((s - 1 : ℕ) : ℝ) / (s : ℝ) := by
    rw [Nat.cast_sub hs]; field_simp [hs_pos.ne']; ring
  have eq2 : 1 + 1 / (s : ℝ) = ((s + 1 : ℕ) : ℝ) / (s : ℝ) := by
    push_cast; field_simp [hs_pos.ne']
  rw [eq1, Real.div_rpow (by positivity) hs_pos.le] at h1
  rw [eq2, Real.div_rpow (by positivity) hs_pos.le] at h2
  have hadd : (((s - 1 : ℕ) : ℝ) ^ p + ((s + 1 : ℕ) : ℝ) ^ p) / (s : ℝ) ^ p ≤ 2 := by
    rw [add_div]; linarith
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hs_pos p)).mp hadd

private def oddCycleArc (m s : ℕ) (a : Fin (2 * m + 1)) : Finset (Fin (2 * m + 1)) :=
  Finset.univ.filter fun v => (v.val + (2 * m + 1) - a.val) % (2 * m + 1) < s

private lemma oddCycleArc_card_symmDiff {m s d : ℕ} (hsm : s ≤ m) (hdm : d ≤ m) :
    ∑ r : Fin (2 * m + 1),
      (if decide (r.val < s) = decide ((d + r.val) % (2 * m + 1) < s) then (0 : ℝ) else 1) =
    2 * (min s d : ℝ) := by
  let N := 2 * m + 1
  let A : Finset (Fin N) := Finset.univ.filter fun r => r.val < s
  let B : Finset (Fin N) := Finset.univ.filter fun r => (d + r.val) % N < s
  have hAcard : #A = s := by
    have hbij : #A = #(Finset.range s) := by
      refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).right
      · intro r₁ _ r₂ _ h
        exact Fin.ext h
      · intro k hk
        have hks : k < s := Finset.mem_range.mp hk
        refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hks⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hBcard : #B = s := by
    have hbij : #B = #A := by
      refine Finset.card_bij (fun r _ => (⟨(d + r.val) % N, Nat.mod_lt _ (by omega)⟩ : Fin N))
        ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).right⟩
      · intro r₁ _ r₂ _ h
        have hmod : (d + r₁.val) % N = (d + r₂.val) % N := congrArg Fin.val h
        apply Fin.ext
        have hr1 : r₁.val < N := r₁.isLt
        have hr2 : r₂.val < N := r₂.isLt
        have hred : ∀ v : ℕ, v < N → (d + v) % N = if d + v < N then d + v else d + v - N := by
          intro v hv
          by_cases hlt : d + v < N
          · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]
          · simp only [hlt, ↓reduceIte]
            have hsub : d + v = (d + v - N) + N := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hred r₁.val hr1, hred r₂.val hr2] at hmod
        split_ifs at hmod <;> omega
      · intro y hy
        have hys : y.val < s := (Finset.mem_filter.mp hy).right
        let r : Fin N := ⟨(y.val + N - d) % N, Nat.mod_lt _ (by omega)⟩
        have hcalc : (d + r.val) % N = y.val := by
          dsimp only [r]
          have hyN : y.val < N := y.isLt
          have : (d + (y.val + N - d) % N) % N = (d + (y.val + N - d)) % N :=
            Nat.add_mod_mod d (y.val + N - d) N
          rw [this]
          have h1 : d + (y.val + N - d) = y.val + N := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hyN]
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcalc]; exact hys⟩,
          Fin.ext hcalc⟩
    rw [hbij, hAcard]
  have hIcard : #(A ∩ B) = s - d := by
    have hbij : #(A ∩ B) = #(Finset.range (s - d)) := by
      refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
      · intro r hr
        have hmem := Finset.mem_inter.mp hr
        have h1 : r.val < s := (Finset.mem_filter.mp hmem.left).right
        have h2 : (d + r.val) % N < s := (Finset.mem_filter.mp hmem.right).right
        have hlt : d + r.val < N := by omega
        rw [Nat.mod_eq_of_lt hlt] at h2
        exact Finset.mem_range.mpr (by omega)
      · intro r₁ _ r₂ _ h
        exact Fin.ext h
      · intro k hk
        have hksd : k < s - d := Finset.mem_range.mp hk
        let r : Fin N := ⟨k, by omega⟩
        have hlt : d + k < N := by omega
        refine ⟨r, Finset.mem_inter.mpr ⟨
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [r]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only [r]; rw [Nat.mod_eq_of_lt hlt]; omega⟩⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hsum_eq : ∑ r : Fin N,
      (if decide (r.val < s) = decide ((d + r.val) % N < s) then (0 : ℝ) else 1) =
      ((#A + #B - 2 * #(A ∩ B) : ℕ) : ℝ) := by
    have hterm : ∀ r : Fin N,
        (if decide (r.val < s) = decide ((d + r.val) % N < s) then (0 : ℝ) else 1) =
        (if r ∈ A then (1 : ℝ) else 0) + (if r ∈ B then (1 : ℝ) else 0) -
          2 * (if r ∈ A ∩ B then (1 : ℝ) else 0) := by
      intro r
      simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : r.val < s <;> by_cases h2 : (d + r.val) % N < s <;> simp [h1, h2]
      norm_num
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc : ∀ S : Finset (Fin N), ∑ r : Fin N, (if r ∈ S then (1 : ℝ) else 0) = (#S : ℝ) := by
      intro S
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hc A, hc B, hc (A ∩ B)]
    have hle : 2 * #(A ∩ B) ≤ #A + #B := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [hsum_eq, hAcard, hBcard, hIcard]
  have hnat : s + s - 2 * (s - d) = 2 * min s d := by omega
  rw [hnat]
  push_cast
  ring

private lemma sum_subsetCutMetric_oddCycleArc {m s : ℕ} (hsm : s ≤ m) (x y : Fin (2 * m + 1)) :
    ∑ a : Fin (2 * m + 1), subsetCutMetric (oddCycleArc m s a) x y =
      2 * (min s (oddCycleDistNat m x y) : ℝ) := by
  let N := 2 * m + 1
  let δ : ℕ := (y.val + N - x.val) % N
  have hδ_lt : δ < N := Nat.mod_lt _ (by omega)
  let σ : Fin N ≃ Fin N :=
    { toFun := fun a => ⟨(x.val + N - a.val) % N, Nat.mod_lt _ (by omega)⟩
      invFun := fun r => ⟨(x.val + N - r.val) % N, Nat.mod_lt _ (by omega)⟩
      left_inv := fun a => by
        apply Fin.ext
        have ha : a.val < N := a.isLt
        have hx : x.val < N := x.isLt
        dsimp only
        by_cases hxa : a.val ≤ x.val
        · have h1 : (x.val + N - a.val) % N = x.val - a.val := by
            have : x.val + N - a.val = (x.val - a.val) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have h2 : x.val + N - (x.val - a.val) = a.val + N := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
        · have h1 : (x.val + N - a.val) % N = x.val + N - a.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have h2 : x.val + N - (x.val + N - a.val) = a.val := by omega
          rw [h2, Nat.mod_eq_of_lt ha]
      right_inv := fun r => by
        apply Fin.ext
        have hr : r.val < N := r.isLt
        have hx : x.val < N := x.isLt
        dsimp only
        by_cases hxr : r.val ≤ x.val
        · have h1 : (x.val + N - r.val) % N = x.val - r.val := by
            have : x.val + N - r.val = (x.val - r.val) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have h2 : x.val + N - (x.val - r.val) = r.val + N := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have h1 : (x.val + N - r.val) % N = x.val + N - r.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have h2 : x.val + N - (x.val + N - r.val) = r.val := by omega
          rw [h2, Nat.mod_eq_of_lt hr] }
  have hshift : ∀ a : Fin N,
      subsetCutMetric (oddCycleArc m s a) x y =
        if decide ((σ a).val < s) = decide ((δ + (σ a).val) % N < s) then 0 else 1 := by
    intro a
    have ha : a.val < N := a.isLt
    have hx : x.val < N := x.isLt
    have hy : y.val < N := y.isLt
    have hσval : (σ a).val = (x.val + N - a.val) % N := rfl
    have hy_mod : (y.val + N - a.val) % N = (δ + (σ a).val) % N := by
      rw [hσval]
      dsimp only [δ]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : y.val + N - x.val + (x.val + N - a.val) = (y.val + N - a.val) + N := by omega
      rw [h1, Nat.add_mod_right]
    simp only [subsetCutMetric, oddCycleArc, Finset.mem_filter, Finset.mem_univ, true_and]
    change (if decide ((x.val + N - a.val) % N < s) = decide ((y.val + N - a.val) % N < s)
      then 0 else 1) = _
    rw [← hσval, hy_mod]
  simp_rw [hshift]
  rw [Equiv.sum_comp σ
    (fun r : Fin N => if decide (r.val < s) = decide ((δ + r.val) % N < s) then (0 : ℝ) else 1)]
  have hδ_val : δ = if x.val ≤ y.val then y.val - x.val else y.val + N - x.val := by
    have hx : x.val < N := x.isLt
    have hy : y.val < N := y.isLt
    dsimp only [δ]
    by_cases hxy : x.val ≤ y.val
    · simp only [hxy, ↓reduceIte]
      have h1 : y.val + N - x.val = (y.val - x.val) + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [hxy, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
  by_cases hδm : δ ≤ m
  · have hd : oddCycleDistNat m x y = δ := by
      dsimp only [oddCycleDistNat]
      have hx : x.val < N := x.isLt
      have hy : y.val < N := y.isLt
      split_ifs at hδ_val ⊢ <;> omega
    rw [hd]
    exact oddCycleArc_card_symmDiff hsm hδm
  · let d : ℕ := N - δ
    have hdm : d ≤ m := by omega
    have hd : oddCycleDistNat m x y = d := by
      dsimp only [oddCycleDistNat, d]
      have hx : x.val < N := x.isLt
      have hy : y.val < N := y.isLt
      split_ifs at hδ_val ⊢ <;> omega
    let τ : Fin N ≃ Fin N :=
      { toFun := fun r => ⟨(δ + r.val) % N, Nat.mod_lt _ (by omega)⟩
        invFun := fun r => ⟨(d + r.val) % N, Nat.mod_lt _ (by omega)⟩
        left_inv := fun r => by
          apply Fin.ext
          have hr : r.val < N := r.isLt
          dsimp only [d]
          rw [Nat.add_mod_mod]
          have h1 : N - δ + (δ + r.val) = r.val + N := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        right_inv := fun r => by
          apply Fin.ext
          have hr : r.val < N := r.isLt
          dsimp only [d]
          rw [Nat.add_mod_mod]
          have h1 : δ + (N - δ + r.val) = r.val + N := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr] }
    have hrew : ∀ r : Fin N,
        (if decide (r.val < s) = decide ((δ + r.val) % N < s) then (0 : ℝ) else 1) =
        (if decide ((τ r).val < s) = decide ((d + (τ r).val) % N < s) then (0 : ℝ) else 1) := by
      intro r
      have hback : (d + (τ r).val) % N = r.val := congrArg Fin.val (τ.left_inv r)
      have hτv : (τ r).val = (δ + r.val) % N := rfl
      rw [hback, hτv]
      congr 1
      exact propext eq_comm
    simp_rw [hrew]
    rw [Equiv.sum_comp τ
      (fun r : Fin N => if decide (r.val < s) = decide ((d + r.val) % N < s) then (0 : ℝ) else 1),
      hd]
    exact oddCycleArc_card_symmDiff hsm hdm

private lemma oddCycleDist_cut_iff {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) :
    MemFinsetCutCone (distRpow (oddCycleDist m) p) ↔ p ≤ 1 := by
  constructor
  · rintro ⟨w, hw, hd⟩
    let v0 : Fin (2 * m + 1) := ⟨0, by omega⟩
    let v1 : Fin (2 * m + 1) := ⟨1, by omega⟩
    let v2 : Fin (2 * m + 1) := ⟨2, by omega⟩
    have htri : distRpow (oddCycleDist m) p v0 v2 ≤
        distRpow (oddCycleDist m) p v0 v1 + distRpow (oddCycleDist m) p v1 v2 := by
      rw [hd v0 v2, hd v0 v1, hd v1 v2, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (subsetCutMetric_triangle S v0 v1 v2) (hw S)
    have hd01 : oddCycleDist m v0 v1 = 1 := by
      rw [oddCycleDist_eq_cast]; norm_cast; dsimp only [oddCycleDistNat, v0, v1]
      split_ifs <;> omega
    have hd12 : oddCycleDist m v1 v2 = 1 := by
      rw [oddCycleDist_eq_cast]; norm_cast; dsimp only [oddCycleDistNat, v1, v2]
      split_ifs <;> omega
    have hd02 : oddCycleDist m v0 v2 = 2 := by
      rw [oddCycleDist_eq_cast]; norm_cast; dsimp only [oddCycleDistNat, v0, v2]
      split_ifs <;> omega
    rw [distRpow_of_eq_one _ p hd01, distRpow_of_eq_one _ p hd12,
      distRpow_of_eq_two _ p hd02] at htri
    have h2le : (2 : ℝ) ^ p ≤ 2 := by linarith
    have hlog := (Real.le_logb_iff_rpow_le (by norm_num) (by norm_num : (0 : ℝ) < 2)).mpr h2le
    rw [Real.logb_self_eq_one (by norm_num)] at hlog
    exact hlog
  · intro hp1
    let g : ℕ → ℝ := fun k => if k = 0 then 0 else (k : ℝ) ^ p
    let Δ : ℕ → ℝ := fun s => if s ≤ m then g s - g (s - 1) else 0
    have hΔ_anti : ∀ s : ℕ, 1 ≤ s → s ≤ m → 0 ≤ Δ s - Δ (s + 1) := by
      intro s hs1 hsm
      by_cases hlt : s < m
      · have hs1m : s + 1 ≤ m := by omega
        simp only [Δ, hsm, hs1m, ↓reduceIte, g]
        have hs0 : s ≠ 0 := by omega
        have hs10 : s + 1 ≠ 0 := by omega
        have hsub : s + 1 - 1 = s := by omega
        rw [hsub]
        simp only [hs0, hs10, ↓reduceIte]
        by_cases hs1eq : s = 1
        · subst hs1eq
          have hconc := rpow_concave_nat hp hp1 1 le_rfl
          simp only [Nat.sub_self, Nat.cast_zero, Real.zero_rpow hp.ne', zero_add, Nat.cast_one,
            Real.one_rpow] at hconc
          simp only [Nat.sub_self, ↓reduceIte, Nat.cast_one, Real.one_rpow, Nat.cast_add] at hconc ⊢
          linarith
        · have hs1ne : s - 1 ≠ 0 := by omega
          simp only [hs1ne, ↓reduceIte]
          have hconc := rpow_concave_nat hp hp1 s hs1
          linarith
      · have hs_eq : s = m := by omega
        have hs1m : ¬ s + 1 ≤ m := by omega
        simp only [Δ, hsm, hs1m, ↓reduceIte, sub_zero, g]
        have hs0 : s ≠ 0 := by omega
        have hprev : s - 1 ≠ 0 := by omega
        simp only [hs0, hprev, ↓reduceIte]
        have hle : ((s - 1 : ℕ) : ℝ) ^ p ≤ (s : ℝ) ^ p :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sub_le s 1) hp.le
        linarith
    refine memFinsetCutCone_of_family _
      (fun q : Fin m × Fin (2 * m + 1) => oddCycleArc m (q.fst.val + 1) q.snd)
      (fun q : Fin m × Fin (2 * m + 1) => (Δ (q.fst.val + 1) - Δ (q.fst.val + 2)) / 2)
      (fun q => div_nonneg (hΔ_anti (q.fst.val + 1) (by omega) (by omega)) (by norm_num))
      (fun x y => ?_)
    rw [Fintype.sum_prod_type]
    have hinner : ∀ sIdx : Fin m,
        ∑ a : Fin (2 * m + 1),
          (Δ (sIdx.val + 1) - Δ (sIdx.val + 2)) / 2 *
            subsetCutMetric (oddCycleArc m (sIdx.val + 1) a) x y =
        (Δ (sIdx.val + 1) - Δ (sIdx.val + 2)) *
          ((min (sIdx.val + 1) (oddCycleDistNat m x y) : ℕ) : ℝ) := by
      intro sIdx
      rw [← Finset.mul_sum, sum_subsetCutMetric_oddCycleArc (by omega), Nat.cast_min]
      ring
    simp_rw [hinner]
    set d : ℕ := oddCycleDistNat m x y with hd_def
    have hdm : d ≤ m := oddCycleDistNat_le m x y
    have hsum_Icc : ∑ sIdx : Fin m,
        (Δ (sIdx.val + 1) - Δ (sIdx.val + 2)) * ((min (sIdx.val + 1) d : ℕ) : ℝ) =
        ∑ s ∈ Finset.Icc 1 m, (Δ s - Δ (s + 1)) * ((min s d : ℕ) : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        (Δ (k + 1) - Δ (k + 2)) * ((min (k + 1) d : ℕ) : ℝ)), sum_Icc_eq_sum_range_succ]
    rw [hsum_Icc]
    have hmin_sum : ∀ s : ℕ, ((min s d : ℕ) : ℝ) =
        ∑ r ∈ Finset.Icc 1 d, if r ≤ s then (1 : ℝ) else 0 := by
      intro s
      rw [Finset.sum_boole]
      have hcard : #(Finset.filter (fun r => r ≤ s) (Finset.Icc 1 d)) = min s d := by
        have hfilt : Finset.filter (fun r => r ≤ s) (Finset.Icc 1 d) = Finset.Icc 1 (min s d) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; tauto
        rw [hfilt, Nat.card_Icc]
        omega
      rw [hcard]
    simp_rw [hmin_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hteles : ∀ r ∈ Finset.Icc 1 d,
        ∑ s ∈ Finset.Icc 1 m, (Δ s - Δ (s + 1)) * (if r ≤ s then (1 : ℝ) else 0) = Δ r := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).left
      have hrm : r ≤ m := le_trans (Finset.mem_Icc.mp hr).right hdm
      have hfilt : ∑ s ∈ Finset.Icc 1 m, (Δ s - Δ (s + 1)) * (if r ≤ s then (1 : ℝ) else 0) =
          ∑ s ∈ Finset.Icc r m, (Δ s - Δ (s + 1)) := by
        have hterm : ∀ s ∈ Finset.Icc 1 m,
            (Δ s - Δ (s + 1)) * (if r ≤ s then (1 : ℝ) else 0) =
              if r ≤ s then Δ s - Δ (s + 1) else 0 := by
          intro s _; split_ifs <;> ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        congr 1
        ext s; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt]
      have htel : ∀ k : ℕ, r ≤ k → ∑ s ∈ Finset.Icc r k, (Δ s - Δ (s + 1)) = Δ r - Δ (k + 1) := by
        intro k
        induction k with
        | zero => intro h; omega
        | succ k ih =>
          intro hrk
          by_cases hreq : r = k + 1
          · subst hreq; simp
          · rw [Finset.sum_Icc_succ_top hrk, ih (by omega)]
            ring
      rw [htel m hrm]
      have hm1 : Δ (m + 1) = 0 := by simp [Δ]
      rw [hm1, sub_zero]
    rw [Finset.sum_congr rfl hteles]
    have hgd : ∑ r ∈ Finset.Icc 1 d, Δ r = g d := by
      have htel : ∀ k : ℕ, k ≤ m → ∑ r ∈ Finset.Icc 1 k, Δ r = g k := by
        intro k
        induction k with
        | zero => intro _; simp [g]
        | succ k ih =>
          intro hkm
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih (by omega)]
          have hΔk : Δ (k + 1) = g (k + 1) - g k := by simp [Δ, hkm]
          rw [hΔk]
          ring
      exact htel d hdm
    rw [hgd]
    by_cases hd0 : d = 0
    · have h0 : oddCycleDist m x y = 0 := by rw [oddCycleDist_eq_cast, ← hd_def, hd0]; simp
      rw [distRpow_of_eq_zero _ p h0]
      simp [g, hd0]
    · have hne : oddCycleDist m x y ≠ 0 := by
        rw [oddCycleDist_eq_cast, ← hd_def]; exact Nat.cast_ne_zero.mpr hd0
      rw [distRpow_of_ne_zero _ p hne, oddCycleDist_eq_cast, ← hd_def]
      simp [g, hd0]

private lemma sum_Icc_linear_second_diff (c : ℕ → ℝ) : ∀ m : ℕ,
    ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * (2 * c j - c (j + 1) - c (j - 1)) =
      ((m : ℝ) + 1) * c m - (m : ℝ) * c (m + 1) - c 0
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), sum_Icc_linear_second_diff c m]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    push_cast
    ring

private lemma sum_Icc_sq_second_diff (c : ℕ → ℝ) : ∀ m : ℕ,
    ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 * (2 * c j - c (j + 1) - c (j - 1)) =
      (m : ℝ) ^ 2 * (c m - c (m + 1)) + (2 * (m : ℝ) + 1) * c m - c 0 -
        2 * ∑ j ∈ Finset.Icc 1 m, c j
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), sum_Icc_sq_second_diff c m]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    push_cast
    ring

private lemma oddCycle_fourier_one_le {m k : ℕ} (hm : 2 ≤ m) (hk : k ∈ Finset.Icc 1 m) :
    ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * Real.cos (2 * Real.pi * k * j / (2 * m + 1)) ≤ -(1 / 8) := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).left
  have hkm : k ≤ m := (Finset.mem_Icc.mp hk).right
  have hNpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  let θ : ℝ := Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt_half : θ < Real.pi / 2 := by
    dsimp only [θ]
    rw [div_lt_div_iff₀ hNpos (by norm_num)]
    have hkR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt_half⟩
  let c : ℕ → ℝ := fun j => Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * (m : ℝ) + 1))
  have hc0 : c 0 = 1 := by simp [c]
  have hcm1 : c (m + 1) = c m := by
    dsimp only [c]
    have harg : 2 * Real.pi * (k : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ) + 1) =
        (k : ℝ) * (2 * Real.pi) - 2 * Real.pi * (k : ℝ) * (m : ℝ) / (2 * (m : ℝ) + 1) := by
      push_cast; field_simp [hNpos.ne']; ring
    rw [harg, Real.cos_nat_mul_two_pi_sub]
  have hdiff : ∀ j ∈ Finset.Icc 1 m,
      4 * Real.sin θ ^ 2 * ((j : ℝ) * c j) = (j : ℝ) * (2 * c j - c (j + 1) - c (j - 1)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).left
    have h4 := four_sq_sin_mul_cos θ (2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * (m : ℝ) + 1))
    have ha1 : 2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * (m : ℝ) + 1) + 2 * θ =
        2 * Real.pi * (k : ℝ) * ((j + 1 : ℕ) : ℝ) / (2 * (m : ℝ) + 1) := by
      dsimp only [θ]; push_cast; ring
    have ha2 : 2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * (m : ℝ) + 1) - 2 * θ =
        2 * Real.pi * (k : ℝ) * ((j - 1 : ℕ) : ℝ) / (2 * (m : ℝ) + 1) := by
      dsimp only [θ]; rw [Nat.cast_sub hj1]; push_cast; ring
    rw [ha1, ha2] at h4
    dsimp only [c]
    nlinarith
  have hmul : 4 * Real.sin θ ^ 2 * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * c j = c m - 1 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hdiff, sum_Icc_linear_second_diff c m, hcm1, hc0]
    ring
  have hcm_le : c m ≤ Real.cos θ := by
    dsimp only [c]
    have harg : 2 * Real.pi * (k : ℝ) * (m : ℝ) / (2 * (m : ℝ) + 1) = (k : ℝ) * Real.pi - θ := by
      dsimp only [θ]; field_simp [hNpos.ne']; ring
    rw [harg, Real.cos_nat_mul_pi_sub]
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have : (-1 : ℝ) ^ (r + r) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [this, one_mul]
    · have : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [this]
      linarith
  have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsin_sq : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
    rw [Real.sin_sq]; ring
  have hineq : 4 * Real.sin θ ^ 2 * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * c j ≤
      4 * Real.sin θ ^ 2 * (-(1 / 8)) := by
    rw [hmul, hsin_sq]
    nlinarith
  have hpos4 : 0 < 4 * Real.sin θ ^ 2 := by positivity
  nlinarith

private lemma oddCycleDist_schoenberg_gap_pos {m : ℕ} (hm : 2 ≤ m) :
    IsNegTypeKernel (distRpow (oddCycleDist m) (1 + Real.logb m (1 + 1 / (8 * (m : ℝ) ^ 2)))) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by linarith
  have harg_gt1 : (1 : ℝ) < 1 + 1 / (8 * (m : ℝ) ^ 2) := by
    have : (0 : ℝ) < 1 / (8 * (m : ℝ) ^ 2) := by positivity
    linarith
  set δ : ℝ := Real.logb m (1 + 1 / (8 * (m : ℝ) ^ 2))
  have hδ_pos : 0 < δ := Real.logb_pos hm_gt1 harg_gt1
  have hp_pos : 0 < 1 + δ := by linarith
  rw [oddCycleDist_negType_iff_fourier hm hp_pos]
  intro k hk
  have h1 := oddCycle_fourier_one_le hm hk
  have hm_rpow : (m : ℝ) ^ δ = 1 + 1 / (8 * (m : ℝ) ^ 2) :=
    Real.rpow_logb (by linarith) (by linarith) (by linarith)
  have hdiff : ∑ j ∈ Finset.Icc 1 m,
      ((j : ℝ) ^ (1 + δ) - (j : ℝ)) * Real.cos (2 * Real.pi * k * j / (2 * m + 1)) ≤ 1 / 8 := by
    have hterm : ∀ j ∈ Finset.Icc 1 m,
        ((j : ℝ) ^ (1 + δ) - (j : ℝ)) * Real.cos (2 * Real.pi * k * j / (2 * m + 1)) ≤
        (j : ℝ) / (8 * (m : ℝ) ^ 2) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).left
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).right
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hj_le : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
      have hpow : (j : ℝ) ^ (1 + δ) = (j : ℝ) * (j : ℝ) ^ δ := by
        rw [Real.rpow_add hj_pos, Real.rpow_one]
      have hge1 : 1 ≤ (j : ℝ) ^ δ := Real.one_le_rpow hj_ge1 hδ_pos.le
      have hlem : (j : ℝ) ^ δ ≤ (m : ℝ) ^ δ := Real.rpow_le_rpow hj_pos.le hj_le hδ_pos.le
      have hnn : 0 ≤ (j : ℝ) ^ (1 + δ) - (j : ℝ) := by rw [hpow]; nlinarith
      have hbd : (j : ℝ) ^ (1 + δ) - (j : ℝ) ≤ (j : ℝ) / (8 * (m : ℝ) ^ 2) := by
        calc (j : ℝ) ^ (1 + δ) - (j : ℝ)
            = (j : ℝ) * ((j : ℝ) ^ δ - 1) := by rw [hpow]; ring
          _ ≤ (j : ℝ) * (1 / (8 * (m : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (by linarith) hj_pos.le
          _ = (j : ℝ) / (8 * (m : ℝ) ^ 2) := by ring
      have hcos : Real.cos (2 * Real.pi * k * j / (2 * m + 1)) ≤ 1 := Real.cos_le_one _
      nlinarith
    have hsum_le := Finset.sum_le_sum hterm
    have hsum_nat : ∑ j ∈ Finset.Icc 1 m, (j : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      have hnat : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, (j : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
          push_cast; ring
      exact hnat m
    have hsum_rhs : ∑ j ∈ Finset.Icc 1 m, (j : ℝ) / (8 * (m : ℝ) ^ 2) ≤ 1 / 8 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hsum_nat, ← div_eq_mul_inv]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hsplit : ∑ j ∈ Finset.Icc 1 m,
      (j : ℝ) ^ (1 + δ) * Real.cos (2 * Real.pi * k * j / (2 * m + 1)) =
      (∑ j ∈ Finset.Icc 1 m, (j : ℝ) * Real.cos (2 * Real.pi * k * j / (2 * m + 1))) +
      ∑ j ∈ Finset.Icc 1 m,
        ((j : ℝ) ^ (1 + δ) - (j : ℝ)) * Real.cos (2 * Real.pi * k * j / (2 * m + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  linarith

private lemma oddCycleDist_not_negType_two {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsNegTypeKernel (distRpow (oddCycleDist m) 2) := by
  rw [oddCycleDist_negType_iff_fourier hm (by norm_num : (0 : ℝ) < 2)]
  intro hall
  have h2 := hall 2 (Finset.mem_Icc.mpr ⟨by omega, hm⟩)
  have hNpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  let θ : ℝ := 2 * Real.pi / (2 * (m : ℝ) + 1)
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt_half : θ < Real.pi / 2 := by
    dsimp only [θ]
    rw [div_lt_div_iff₀ hNpos (by norm_num)]
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt_half⟩
  let c : ℕ → ℝ := fun j => Real.cos (2 * Real.pi * (2 : ℝ) * (j : ℝ) / (2 * (m : ℝ) + 1))
  have hc0 : c 0 = 1 := by simp [c]
  have hcm1 : c (m + 1) = c m := by
    dsimp only [c]
    have harg : 2 * Real.pi * (2 : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ) + 1) =
        ((2 : ℕ) : ℝ) * (2 * Real.pi) - 2 * Real.pi * (2 : ℝ) * (m : ℝ) / (2 * (m : ℝ) + 1) := by
      push_cast; field_simp [hNpos.ne']; ring
    rw [harg, Real.cos_nat_mul_two_pi_sub]
  have hsum_c : 1 + 2 * ∑ j ∈ Finset.Icc 1 m, c j = 0 := by
    have hs := one_add_two_sum_cos_eq m 2
    have hndvd : ¬ ((2 * (m : ℤ) + 1) ∣ (2 : ℤ)) := by
      rw [dvd_iff_of_abs_lt_two_mul (by omega : (0 : ℤ) < 2 * (m : ℤ) + 1) (by omega) (by omega)]
      omega
    simp only [hndvd, ↓reduceIte] at hs
    have hrew : ∀ j ∈ Finset.Icc 1 m,
        c j = Real.cos (2 * Real.pi * (j : ℝ) * ((2 : ℤ) : ℝ) / (2 * (m : ℝ) + 1)) := by
      intro j _; dsimp only [c]; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hrew]
    exact hs
  have hdiff : ∀ j ∈ Finset.Icc 1 m,
      4 * Real.sin θ ^ 2 * ((j : ℝ) ^ 2 * c j) =
        (j : ℝ) ^ 2 * (2 * c j - c (j + 1) - c (j - 1)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).left
    have h4 := four_sq_sin_mul_cos θ (2 * Real.pi * (2 : ℝ) * (j : ℝ) / (2 * (m : ℝ) + 1))
    have ha1 : 2 * Real.pi * (2 : ℝ) * (j : ℝ) / (2 * (m : ℝ) + 1) + 2 * θ =
        2 * Real.pi * (2 : ℝ) * ((j + 1 : ℕ) : ℝ) / (2 * (m : ℝ) + 1) := by
      dsimp only [θ]; push_cast; ring
    have ha2 : 2 * Real.pi * (2 : ℝ) * (j : ℝ) / (2 * (m : ℝ) + 1) - 2 * θ =
        2 * Real.pi * (2 : ℝ) * ((j - 1 : ℕ) : ℝ) / (2 * (m : ℝ) + 1) := by
      dsimp only [θ]; rw [Nat.cast_sub hj1]; push_cast; ring
    rw [ha1, ha2] at h4
    dsimp only [c]
    nlinarith
  have hmul : 4 * Real.sin θ ^ 2 * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 * c j =
      (2 * (m : ℝ) + 1) * c m := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hdiff, sum_Icc_sq_second_diff c m, hcm1, hc0]
    linarith
  have hcm_eq : c m = Real.cos θ := by
    dsimp only [c, θ]
    have harg : 2 * Real.pi * (2 : ℝ) * (m : ℝ) / (2 * (m : ℝ) + 1) =
        ((1 : ℕ) : ℝ) * (2 * Real.pi) - 2 * Real.pi / (2 * (m : ℝ) + 1) := by
      push_cast; field_simp [hNpos.ne']; ring
    rw [harg, Real.cos_nat_mul_two_pi_sub]
  rw [hcm_eq] at hmul
  have hle0 : ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 * c j ≤ 0 := by
    have hcast : ∀ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (2 : ℝ) * c j = (j : ℝ) ^ 2 * c j := by
      intro j _; rw [Real.rpow_two]
    have h2' : ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (2 : ℝ) * c j ≤ 0 := by
      simpa only [Nat.cast_ofNat, c] using h2
    rwa [Finset.sum_congr rfl hcast] at h2'
  have hpos_rhs : 0 < (2 * (m : ℝ) + 1) * Real.cos θ := mul_pos hNpos hcos_pos
  have hpos4 : 0 < 4 * Real.sin θ ^ 2 := by positivity
  nlinarith

private lemma oddCycleDist_two_negType_iff {p : ℝ} (hp : 0 < p) :
    IsNegTypeKernel (distRpow (oddCycleDist 2) p) ↔ (2 : ℝ) ^ p ≤ (3 + Real.sqrt 5) / 2 := by
  rw [oddCycleDist_negType_iff_fourier (le_refl 2) hp]
  have hr2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr_gt2 : (2 : ℝ) < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hcos1 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    have h2 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
    rw [h2, Real.cos_two_mul, Real.cos_pi_div_five]
    nlinarith [hr2]
  have hcos2 : Real.cos (4 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
    have h4 : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
    rw [h4, Real.cos_pi_sub, Real.cos_pi_div_five]
    ring
  have hcos4 : Real.cos (8 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    have h8 : 8 * Real.pi / 5 = ((1 : ℕ) : ℝ) * (2 * Real.pi) - 2 * Real.pi / 5 := by
      push_cast; ring
    rw [h8, Real.cos_nat_mul_two_pi_sub, hcos1]
  have hIcc2 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hk1 : ∑ j ∈ Finset.Icc (1 : ℕ) 2,
      (j : ℝ) ^ p * Real.cos (2 * Real.pi * (1 : ℕ) * j / (2 * (2 : ℕ) + 1)) =
      (Real.sqrt 5 - 1) / 4 + (2 : ℝ) ^ p * (-(1 + Real.sqrt 5) / 4) := by
    rw [hIcc2, Finset.sum_pair (by norm_num)]
    simp only [Nat.cast_one, Nat.cast_ofNat, Real.one_rpow, one_mul]
    have ha1 : 2 * Real.pi * 1 * 1 / (2 * 2 + 1) = 2 * Real.pi / 5 := by ring
    have ha2 : 2 * Real.pi * 1 * 2 / (2 * 2 + 1) = 4 * Real.pi / 5 := by ring
    rw [ha1, ha2, hcos1, hcos2]
  have hk2 : ∑ j ∈ Finset.Icc (1 : ℕ) 2,
      (j : ℝ) ^ p * Real.cos (2 * Real.pi * (2 : ℕ) * j / (2 * (2 : ℕ) + 1)) =
      -(1 + Real.sqrt 5) / 4 + (2 : ℝ) ^ p * ((Real.sqrt 5 - 1) / 4) := by
    rw [hIcc2, Finset.sum_pair (by norm_num)]
    simp only [Nat.cast_one, Nat.cast_ofNat, Real.one_rpow, one_mul]
    have ha1 : 2 * Real.pi * 2 * 1 / (2 * 2 + 1) = 4 * Real.pi / 5 := by ring
    have ha2 : 2 * Real.pi * 2 * 2 / (2 * 2 + 1) = 8 * Real.pi / 5 := by ring
    rw [ha1, ha2, hcos2, hcos4]
  have h2p_gt1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  constructor
  · intro hall
    have h2 := hall 2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have h2' : ∑ j ∈ Finset.Icc (1 : ℕ) 2,
        (j : ℝ) ^ p * Real.cos (2 * Real.pi * (2 : ℕ) * j / (2 * (2 : ℕ) + 1)) ≤ 0 := by
      simpa only [Nat.cast_ofNat] using h2
    rw [hk2] at h2'
    have hmul : (2 : ℝ) ^ p * (Real.sqrt 5 - 1) ≤ 1 + Real.sqrt 5 := by linarith
    have hpos : 0 < Real.sqrt 5 - 1 := by linarith
    have heq : (1 + Real.sqrt 5) / (Real.sqrt 5 - 1) = (3 + Real.sqrt 5) / 2 := by
      rw [div_eq_iff hpos.ne']; nlinarith [hr2]
    rw [← heq, le_div_iff₀ hpos]
    exact hmul
  · intro hle k hk
    rw [hIcc2, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · have h1' : ∑ j ∈ Finset.Icc (1 : ℕ) 2,
          (j : ℝ) ^ p * Real.cos (2 * Real.pi * (1 : ℕ) * j / (2 * (2 : ℕ) + 1)) ≤ 0 := by
        rw [hk1]
        nlinarith
      simpa only [Nat.cast_one, Nat.cast_ofNat] using h1'
    · have h2' : ∑ j ∈ Finset.Icc (1 : ℕ) 2,
          (j : ℝ) ^ p * Real.cos (2 * Real.pi * (2 : ℕ) * j / (2 * (2 : ℕ) + 1)) ≤ 0 := by
        rw [hk2]
        have hpos : 0 < Real.sqrt 5 - 1 := by linarith
        have heq : (1 + Real.sqrt 5) / (Real.sqrt 5 - 1) = (3 + Real.sqrt 5) / 2 := by
          rw [div_eq_iff hpos.ne']; nlinarith [hr2]
        rw [← heq, le_div_iff₀ hpos] at hle
        linarith
      simpa only [Nat.cast_ofNat] using h2'

/-- Cut-cone threshold `p ≤ 1`, strict Schoenberg gap above `1`, failure at `p = 2`, and exact
`C_5` Schoenberg exponent `(3 + √5)/2` for odd cycles `C_{2m+1}` (`m ≥ 2`). -/
theorem oddCycleDist_cut_and_schoenberg_gap {m : ℕ} (hm : 2 ≤ m) :
    (∀ p > 0, MemFinsetCutCone (distRpow (oddCycleDist m) p) ↔ p ≤ 1) ∧
    IsNegTypeKernel (distRpow (oddCycleDist m) (1 + Real.logb m (1 + 1 / (8 * (m : ℝ) ^ 2)))) ∧
    ¬ IsNegTypeKernel (distRpow (oddCycleDist m) 2) ∧
    (∀ p > 0, IsNegTypeKernel (distRpow (oddCycleDist 2) p) ↔
      (2 : ℝ) ^ p ≤ (3 + Real.sqrt 5) / 2) :=
  ⟨fun _ hp => oddCycleDist_cut_iff hm hp, oddCycleDist_schoenberg_gap_pos hm,
    oddCycleDist_not_negType_two hm, fun _ hp => oddCycleDist_two_negType_iff hp⟩

end Cslib.Geometry.MetricCones
end
