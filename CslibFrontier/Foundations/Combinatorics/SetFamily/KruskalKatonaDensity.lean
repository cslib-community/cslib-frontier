/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card

import CslibFrontier.Foundations.Data.Fin.Counting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kruskal–Katona Slice-Density Inequalities on Hypercube Layers

This module formalizes uniform slice measures, one-step upper and lower shadows on layers
`Cslib.BitString.weightLayer n k` of the Boolean hypercube `Cslib.BitString n`, and the
real-exponent and additive-logarithmic slice-density corollaries of the Kruskal–Katona theorem
[ODonnellWimmer2013; Katona1968; Kruskal1963].

## Relation to exact Kruskal–Katona and Mathlib

The classical Kruskal–Katona theorem [Kruskal1963; Katona1968] (§2, Theorem 1, p. 189 of
[Katona1968]) characterizes the exact minimum shadow cardinality via cascade representations;
Mathlib already formalizes both that exact colexicographic form (`Finset.kruskal_katona`) and
Lovász's binomial form (`Finset.kruskal_katona_lovasz_form`) on `Finset (Finset (Fin n))` in
`Mathlib.Combinatorics.SetFamily.KruskalKatona`.

The slice-density inequalities proved here are strictly weaker consequences of exact
Kruskal–Katona, stated on hypercube layers in [ODonnellWimmer2013] (§1.2, p. 3, "Kruskal-Katona
Corollary", credited there to Bollobás and Thomason, *Combinatorica* 7(1):35–38, 1987):
`μ_{k + 1}(∂^u A) ≥ μ_k(A)^{1 - 1 / (n - k)} ≥ μ_k(A) + μ_k(A) ln(1 / μ_k(A)) / (n - k)`,
together with the dual lower-shadow inequality in footnote 5 (p. 3):
`μ_{k - 1}(∂^d A) ≥ μ_k(A)^{1 - 1 / k}`.
Here `kruskalKatona_upper_sharp` (`k + 2 ≤ n`) and `kruskalKatona_lower_sharp` (`2 ≤ k ≤ n`)
prove the two real-exponent inequalities; their hypotheses exclude the exponent-0 endpoints
`k = n - 1` and `k = 1`, where `0 ^ 0 = 1` in Lean fails when `A ∩ BitString.weightLayer n k = ∅`.
`kruskalKatona_upper_add_log` (`k < n`) proves the additive-logarithmic upper-shadow bound
`μ_k(A) + μ_k(A) ln(1 / μ_k(A)) / (n - k) ≤ μ_{k + 1}(∂^u A)` across all `k < n`, including the
endpoint `k = n - 1` and empty families.

## Representation choice (`Cslib.BitString n` vs `Finset (Finset (Fin n))`)

Mathlib's `Mathlib.Combinatorics.SetFamily.Shadow` defines `Finset.shadow` (`∂`) and
`Finset.upShadow` (`∂⁺`) on `Finset (Finset α)` over arbitrary subset sizes without restricting to
a single layer. Here we define `sliceMeasure`, `upperShadow`, and `lowerShadow` directly on
`Finset (BitString n)` and `Cslib.BitString.weightLayer n k` because Boolean-function analysis,
hypercube isoperimetry, and circuit/communication lower bounds in CSLib (e.g.,
`BitString.weightLayer` in `Khrapchenko` and `TopDown/Majority`, and the O'Donnell–Wimmer
slice-density framework [ODonnellWimmer2013]) operate natively on `BitString n` with its pointwise
Boolean order. Restricting inputs to `BitString.weightLayer n k` inside each operation avoids
`BitString.supportEquiv` conversions, keeps the shadow operators computable, and lets every density
inequality hold unconditionally for arbitrary `A : Finset (BitString n)` without requiring
`A ⊆ weightLayer n k`.

## Main definitions

* `Cslib.Combinatorics.SetFamily.sliceMeasure`: uniform slice density
  `|A ∩ BitString.weightLayer n k| / C(n, k)`.
* `Cslib.Combinatorics.SetFamily.upperShadow`, `Cslib.Combinatorics.SetFamily.lowerShadow`:
  computable one-step upper and lower shadows of `A ∩ BitString.weightLayer n k`.

## Main results

* `Cslib.Combinatorics.SetFamily.kruskalKatona_lower_sharp`:
  `μ_k(A) ^ (1 - 1 / k) ≤ μ_{k - 1}(∂^d A)` for `2 ≤ k ≤ n`.
* `Cslib.Combinatorics.SetFamily.kruskalKatona_upper_sharp`:
  `μ_k(A) ^ (1 - 1 / (n - k)) ≤ μ_{k + 1}(∂^u A)` for `k + 2 ≤ n`.
* `Cslib.Combinatorics.SetFamily.kruskalKatona_upper_add_log`:
  `μ_k(A) + μ_k(A) * ln(1 / μ_k(A)) / (n - k) ≤ μ_{k + 1}(∂^u A)` for `k < n`.

## References

* [R. O'Donnell, K. Wimmer, *KKL, Kruskal–Katona, and Monotone Nets*][ODonnellWimmer2013]
* [G. O. H. Katona, *A Theorem of Finite Sets*][Katona1968]
* [J. B. Kruskal, *The Number of Simplices in a Complex*][Kruskal1963]
-/

public section

namespace Cslib.Combinatorics.SetFamily

open Finset Cslib

/-- The uniform measure `μ_k(A) = |A ∩ weightLayer n k| / binom(n, k)` of a family `A` on
layer `k` of the `n`-dimensional Boolean hypercube. -/
noncomputable def sliceMeasure (n k : ℕ) (A : Finset (BitString n)) : ℝ :=
  ((A ∩ BitString.weightLayer n k).card : ℝ) / (n.choose k : ℝ)

theorem sliceMeasure_eq (n k : ℕ) (A : Finset (BitString n)) :
    sliceMeasure n k A = ((A ∩ BitString.weightLayer n k).card : ℝ) / (n.choose k : ℝ) := by
  unfold sliceMeasure; rfl

/-- The one-step upper shadow
`∂^u A = {y ∈ weightLayer n (k + 1) | ∃ x ∈ A ∩ weightLayer n k, x < y}`.
Elements of `A` outside `BitString.weightLayer n k` are ignored. -/
@[expose] def upperShadow (n k : ℕ) (A : Finset (BitString n)) : Finset (BitString n) :=
  (BitString.weightLayer n (k + 1)).filter fun y ↦
    ∃ x ∈ A ∩ BitString.weightLayer n k, (∀ i, x i ≤ y i) ∧ x ≠ y

theorem mem_upperShadow {n k : ℕ} {A : Finset (BitString n)} {y : BitString n} :
    y ∈ upperShadow n k A ↔
      y ∈ BitString.weightLayer n (k + 1) ∧ ∃ x ∈ A, x ∈ BitString.weightLayer n k ∧ x < y := by
  simp only [upperShadow, Finset.mem_filter, Finset.mem_inter, and_assoc, ← Pi.le_def,
    ← lt_iff_le_and_ne]

/-- The one-step lower shadow
`∂^d A = {y ∈ weightLayer n (k - 1) | ∃ x ∈ A ∩ weightLayer n k, y < x}`.
Elements of `A` outside `BitString.weightLayer n k` are ignored. -/
@[expose] def lowerShadow (n k : ℕ) (A : Finset (BitString n)) : Finset (BitString n) :=
  (BitString.weightLayer n (k - 1)).filter fun y ↦
    ∃ x ∈ A ∩ BitString.weightLayer n k, (∀ i, y i ≤ x i) ∧ y ≠ x

theorem mem_lowerShadow {n k : ℕ} {A : Finset (BitString n)} {y : BitString n} :
    y ∈ lowerShadow n k A ↔
      y ∈ BitString.weightLayer n (k - 1) ∧ ∃ x ∈ A, x ∈ BitString.weightLayer n k ∧ y < x := by
  simp only [lowerShadow, Finset.mem_filter, Finset.mem_inter, and_assoc, ← Pi.le_def,
    ← lt_iff_le_and_ne]

/-! ### Basic slice-measure and shadow interface -/

theorem sliceMeasure_nonneg (n k : ℕ) (A : Finset (BitString n)) :
    0 ≤ sliceMeasure n k A := by
  rw [sliceMeasure_eq]
  positivity

theorem sliceMeasure_le_one {n k : ℕ} (hk : k ≤ n) (A : Finset (BitString n)) :
    sliceMeasure n k A ≤ 1 := by
  rw [sliceMeasure_eq, div_le_one (Nat.cast_pos.2 (Nat.choose_pos hk))]
  have hcard : (A ∩ BitString.weightLayer n k).card ≤ n.choose k := by
    rw [← BitString.card_weightLayer]
    exact Finset.card_le_card Finset.inter_subset_right
  exact_mod_cast hcard

theorem sliceMeasure_mono {n k : ℕ} {A B : Finset (BitString n)} (h : A ⊆ B) :
    sliceMeasure n k A ≤ sliceMeasure n k B := by
  rw [sliceMeasure_eq, sliceMeasure_eq]
  gcongr

theorem sliceMeasure_of_subset {n k : ℕ} {A : Finset (BitString n)}
    (hA : A ⊆ BitString.weightLayer n k) :
    sliceMeasure n k A = (A.card : ℝ) / (n.choose k : ℝ) := by
  rw [sliceMeasure_eq, Finset.inter_eq_left.2 hA]

theorem sliceMeasure_inter_weightLayer (n k : ℕ) (A : Finset (BitString n)) :
    sliceMeasure n k (A ∩ BitString.weightLayer n k) = sliceMeasure n k A := by
  rw [sliceMeasure_eq, sliceMeasure_eq, Finset.inter_assoc, Finset.inter_self]

theorem sliceMeasure_empty (n k : ℕ) : sliceMeasure n k ∅ = 0 := by
  simp [sliceMeasure_eq]

theorem lowerShadow_inter_weightLayer (n k : ℕ) (A : Finset (BitString n)) :
    lowerShadow n k (A ∩ BitString.weightLayer n k) = lowerShadow n k A := by
  ext y
  simp only [mem_lowerShadow, Finset.mem_inter]
  tauto

theorem upperShadow_inter_weightLayer (n k : ℕ) (A : Finset (BitString n)) :
    upperShadow n k (A ∩ BitString.weightLayer n k) = upperShadow n k A := by
  ext y
  simp only [mem_upperShadow, Finset.mem_inter]
  tauto

/-! ### Private bitwise complementation duality helpers -/

private theorem compl_mem_weightLayer {n k : ℕ} (hk : k ≤ n) {x : BitString n} :
    xᶜ ∈ BitString.weightLayer n (n - k) ↔ x ∈ BitString.weightLayer n k := by
  rw [BitString.mem_weightLayer, BitString.mem_weightLayer]
  have hw : BitString.weight xᶜ = n - BitString.weight x := by
    change BitString.weight (fun i ↦ !(x i)) = n - BitString.weight x
    simpa [Fintype.card_fin] using BitString.weight_not x
  have hx := BitString.weight_le_length x
  omega

private theorem sliceMeasure_image_compl {n k : ℕ} (hk : k ≤ n)
    (A : Finset (BitString n)) :
    sliceMeasure n (n - k) (A.image compl) = sliceMeasure n k A := by
  rw [sliceMeasure_eq, sliceMeasure_eq, Nat.choose_symm hk]
  congr 1
  have heq : (A.image compl) ∩ BitString.weightLayer n (n - k) =
      (A ∩ BitString.weightLayer n k).image compl := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hxA, rfl⟩, hys⟩
      exact ⟨x, ⟨hxA, (compl_mem_weightLayer hk).1 hys⟩, rfl⟩
    · rintro ⟨x, ⟨hxA, hxs⟩, rfl⟩
      exact ⟨⟨x, hxA, rfl⟩, (compl_mem_weightLayer hk).2 hxs⟩
  rw [heq, Finset.card_image_of_injective _ compl_injective]

private theorem upperShadow_image_compl {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (A : Finset (BitString n)) :
    upperShadow n (n - k) (A.image compl) = (lowerShadow n k A).image compl := by
  have hnk : n - k + 1 = n - (k - 1) := by omega
  ext y
  rw [mem_upperShadow, Finset.mem_image]
  constructor
  · rintro ⟨hys, ⟨z, hzA, hzs, hzy⟩⟩
    rcases Finset.mem_image.1 hzA with ⟨x, hxA, rfl⟩
    refine ⟨yᶜ, ?_, compl_compl y⟩
    rw [mem_lowerShadow]
    refine ⟨?_, ⟨x, hxA, (compl_mem_weightLayer hkn).1 hzs, ?_⟩⟩
    · rw [hnk] at hys
      have hys' : yᶜᶜ ∈ BitString.weightLayer n (n - (k - 1)) := by
        rwa [compl_compl y]
      exact (compl_mem_weightLayer (k := k - 1) (by omega)).1 hys'
    · rwa [← compl_lt_compl_iff_lt, compl_compl]
  · rintro ⟨z, hz, rfl⟩
    rw [mem_lowerShadow] at hz
    rcases hz with ⟨hzs, ⟨x, hxA, hxs, hzx⟩⟩
    refine ⟨?_, ⟨xᶜ, Finset.mem_image_of_mem _ hxA,
      (compl_mem_weightLayer hkn).2 hxs, compl_lt_compl_iff_lt.2 hzx⟩⟩
    rw [hnk]
    exact (compl_mem_weightLayer (k := k - 1) (by omega)).2 hzs

private theorem lowerShadow_image_compl {n k : ℕ} (hkn : k < n)
    (A : Finset (BitString n)) :
    lowerShadow n (n - k) (A.image compl) = (upperShadow n k A).image compl := by
  have h := upperShadow_image_compl (n := n) (k := n - k) (by omega) (Nat.sub_le n k)
    (A.image compl)
  rw [Nat.sub_sub_self hkn.le, Finset.image_image] at h
  simp only [Function.comp_def, compl_compl, Finset.image_id'] at h
  have h' := congrArg (Finset.image compl) h
  rw [Finset.image_image] at h'
  simp only [Function.comp_def, compl_compl, Finset.image_id'] at h'
  exact h'.symm

/-! ### Density form of the Kruskal–Katona theorem -/

/-- Elementary weighted AM-GM inequality `u · v^{k - 1} ≤ ((u + (k - 1) · v) / k)^k` for
`u, v ≥ 0` and `k ≥ 1`, derived from Mathlib's `Real.geom_mean_le_arith_mean2_weighted`. -/
private theorem weighted_am_gm_nat {k : ℕ} (hk : 1 ≤ k) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * v ^ (k - 1) ≤ ((u + ((k - 1 : ℕ) : ℝ) * v) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  set w₁ : ℝ := (k : ℝ)⁻¹
  set w₂ : ℝ := ((k - 1 : ℕ) : ℝ) / (k : ℝ)
  have hw : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]
    rw [Nat.cast_sub hk, Nat.cast_one]
    field_simp [hkpos.ne']
    ring
  have ham := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ w₁)
    (by positivity : 0 ≤ w₂) hu hv hw
  have hpow := pow_le_pow_left₀ (by positivity) ham k
  have hlhs : (u ^ w₁ * v ^ w₂) ^ k = u * v ^ (k - 1) := by
    rw [mul_pow, ← Real.rpow_natCast (u ^ w₁), ← Real.rpow_mul hu,
      ← Real.rpow_natCast (v ^ w₂), ← Real.rpow_mul hv]
    dsimp only [w₁, w₂]
    rw [inv_mul_cancel₀ hkpos.ne', Real.rpow_one, div_mul_cancel₀ _ hkpos.ne', Real.rpow_natCast]
  have hrhs : w₁ * u + w₂ * v = (u + ((k - 1 : ℕ) : ℝ) * v) / (k : ℝ) := by
    dsimp only [w₁, w₂]; field_simp [hkpos.ne']
  rwa [hlhs, hrhs] at hpow

/-- Key algebraic step for the Kruskal–Katona induction:
for `2 ≤ k < N` and `x, y ≥ 0`,
`N · ((N - k) x^k + k y^{k - 1})^{k - 1} ≤ ((N - k + 1) (max x y)^{k - 1} + (k - 1) y^{k - 2})^k`,
and when `y = 0` the same holds even without the `(k - 1) y^{k - 2}` term. -/
private theorem kk_induction_alg {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k < N)
    {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    (N : ℝ) * (((N - k : ℕ) : ℝ) * x ^ k + (k : ℝ) * y ^ (k - 1)) ^ (k - 1) ≤
      (((N - k + 1 : ℕ) : ℝ) * (max x y) ^ (k - 1) +
        (if y = 0 then 0 else ((k - 1 : ℕ) : ℝ) * y ^ (k - 2))) ^ k := by
  set M : ℝ := max x y
  have hxM : x ≤ M := le_max_left x y
  have hyM : y ≤ M := le_max_right x y
  have hM0 : 0 ≤ M := le_trans hx0 hxM
  rcases eq_or_lt_of_le hM0 with hMeq | hMpos
  · have hxzero : x = 0 := le_antisymm (hxM.trans hMeq.symm.le) hx0
    have hyzero : y = 0 := le_antisymm (hyM.trans hMeq.symm.le) hy0
    subst hxzero; subst hyzero
    simp only [zero_pow (by omega : k ≠ 0), zero_pow (by omega : k - 1 ≠ 0), mul_zero, add_zero,
      ↓reduceIte]
    positivity
  · set A : ℝ := ((N - k : ℕ) : ℝ) * x ^ k + (k : ℝ) * y ^ (k - 1)
    set U : ℝ := (N : ℝ) * M ^ (k - 1)
    set V : ℝ := A / M
    have hA0 : 0 ≤ A := by dsimp only [A]; positivity
    have hU0 : 0 ≤ U := by dsimp only [U]; positivity
    have hV0 : 0 ≤ V := div_nonneg hA0 hMpos.le
    have ham := weighted_am_gm_nat (k := k) (by omega) hU0 hV0
    have hUV : U * V ^ (k - 1) = (N : ℝ) * A ^ (k - 1) := by
      dsimp only [U, V]; rw [div_pow]; field_simp [hMpos.ne']
    have hxpow : x ^ k / M ≤ M ^ (k - 1) := by
      rw [div_le_iff₀ hMpos]
      calc x ^ k ≤ M ^ k := pow_le_pow_left₀ hx0 hxM k
        _ = M ^ (k - 1) * M := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hypow : y ^ (k - 1) / M ≤ if y = 0 then 0 else y ^ (k - 2) := by
      by_cases hyz : y = 0
      · subst hyz; simp [zero_pow (by omega : k - 1 ≠ 0)]
      · simp only [hyz, ↓reduceIte]
        rw [div_le_iff₀ hMpos]
        calc y ^ (k - 1) = y ^ (k - 2) * y := by
              conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
          _ ≤ y ^ (k - 2) * M := mul_le_mul_of_nonneg_left hyM (pow_nonneg hy0 _)
    have havg_le :
        (U + ((k - 1 : ℕ) : ℝ) * V) / (k : ℝ) ≤
          ((N - k + 1 : ℕ) : ℝ) * M ^ (k - 1) +
            (if y = 0 then 0 else ((k - 1 : ℕ) : ℝ) * y ^ (k - 2)) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
      rw [div_le_iff₀ hkpos]
      have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hcast2 : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hkN.le
      have hcast3 : ((N - k + 1 : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hkN.le, Nat.cast_one]
      have hV_split : V = ((N - k : ℕ) : ℝ) * (x ^ k / M) + (k : ℝ) * (y ^ (k - 1) / M) := by
        dsimp only [V, A]; rw [add_div, mul_div_assoc, mul_div_assoc]
      have hterm1 : ((k - 1 : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) * (x ^ k / M)) ≤
          ((k - 1 : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) * M ^ (k - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxpow (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      have hterm2 : ((k - 1 : ℕ) : ℝ) * ((k : ℝ) * (y ^ (k - 1) / M)) ≤
          (if y = 0 then 0 else ((k - 1 : ℕ) : ℝ) * y ^ (k - 2)) * (k : ℝ) := by
        by_cases hyz : y = 0
        · simp only [hyz, ↓reduceIte, zero_mul] at hypow ⊢
          simp [zero_pow (by omega : k - 1 ≠ 0)]
        · simp only [hyz, ↓reduceIte] at hypow ⊢
          have hmul := mul_le_mul_of_nonneg_left hypow
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) (k - 1)) hkpos.le)
          linarith
      have hid : (N : ℝ) * M ^ (k - 1) + ((k - 1 : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) * M ^ (k - 1)) =
          ((N - k + 1 : ℕ) : ℝ) * M ^ (k - 1) * (k : ℝ) := by
        rw [hcast1, hcast2, hcast3]; ring
      dsimp only [U]; rw [hV_split, mul_add]; linarith
    calc (N : ℝ) * A ^ (k - 1) = U * V ^ (k - 1) := hUV.symm
      _ ≤ ((U + ((k - 1 : ℕ) : ℝ) * V) / (k : ℝ)) ^ k := ham
      _ ≤ _ := pow_le_pow_left₀ (by positivity) havg_le k

private theorem card_eq_card_cons_false_add_true {n : ℕ} (S : Finset (BitString (n + 1))) :
    S.card =
      (Finset.univ.filter fun u : BitString n ↦ Fin.cons false u ∈ S).card +
      (Finset.univ.filter fun u : BitString n ↦ Fin.cons true u ∈ S).card := by
  have h := Fin.card_filter_zero_tail (fun a u ↦ Fin.cons a u ∈ S)
  simpa [Fintype.sum_bool, Finset.filter_mem_eq_inter, add_comm] using h

private theorem cons_false_subset_weightLayer {n j : ℕ} {S : Finset (BitString (n + 1))}
    (hS : S ⊆ BitString.weightLayer (n + 1) j) :
    (Finset.univ.filter fun u : BitString n ↦ Fin.cons false u ∈ S) ⊆ BitString.weightLayer n j :=
  fun _ hu ↦ by
    have hw := BitString.mem_weightLayer.1 (hS (Finset.mem_filter.1 hu).2)
    rw [BitString.weight_cons_succ] at hw
    exact BitString.mem_weightLayer.2 (by simpa using hw)

private theorem cons_true_subset_weightLayer {n j : ℕ} {S : Finset (BitString (n + 1))}
    (hS : S ⊆ BitString.weightLayer (n + 1) j) :
    (Finset.univ.filter fun u : BitString n ↦ Fin.cons true u ∈ S) ⊆
      BitString.weightLayer n (j - 1) :=
  fun u hu ↦ by
    have hw := BitString.mem_weightLayer.1 (hS (Finset.mem_filter.1 hu).2)
    rw [BitString.weight_cons_succ] at hw
    have hw' : 1 + BitString.weight u = j := by simpa using hw
    exact BitString.mem_weightLayer.2 (by omega)

private theorem sliceMeasure_succ_eq {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {S : Finset (BitString (n + 1))} (hS : S ⊆ BitString.weightLayer (n + 1) j) :
    ((n + 1 : ℕ) : ℝ) * sliceMeasure (n + 1) j S =
      ((n + 1 - j : ℕ) : ℝ) *
          sliceMeasure n j (Finset.univ.filter fun u : BitString n ↦ Fin.cons false u ∈ S) +
        (j : ℝ) *
          sliceMeasure n (j - 1)
            (Finset.univ.filter fun u : BitString n ↦ Fin.cons true u ∈ S) := by
  set S0 : Finset (BitString n) := Finset.univ.filter fun u ↦ Fin.cons false u ∈ S
  set S1 : Finset (BitString n) := Finset.univ.filter fun u ↦ Fin.cons true u ∈ S
  have hS0 : S0 ⊆ BitString.weightLayer n j := cons_false_subset_weightLayer hS
  have hS1 : S1 ⊆ BitString.weightLayer n (j - 1) := cons_true_subset_weightLayer hS
  have hbin0 : ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) =
      ((n + 1 - j : ℕ) : ℝ) * ((n + 1).choose j : ℝ) := by
    exact_mod_cast (by simpa [mul_comm] using Nat.choose_mul_succ_eq n j :
      (n + 1) * n.choose j = (n + 1 - j) * (n + 1).choose j)
  have hbin1 : ((n + 1 : ℕ) : ℝ) * (n.choose (j - 1) : ℝ) = (j : ℝ) * ((n + 1).choose j : ℝ) := by
    have hnat := Nat.add_one_mul_choose_eq n (j - 1)
    rw [Nat.sub_add_cancel hj1, mul_comm ((n + 1).choose j) j] at hnat
    exact_mod_cast hnat
  have hposN : (0 : ℝ) < ((n + 1).choose j : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hpos0 : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hjn)
  have hpos1 : (0 : ℝ) < (n.choose (j - 1) : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  rw [sliceMeasure_of_subset hS, sliceMeasure_of_subset hS0, sliceMeasure_of_subset hS1,
    card_eq_card_cons_false_add_true S, Nat.cast_add S0.card S1.card]
  have hden : ((n + 1).choose j : ℝ) * (n.choose j : ℝ) * (n.choose (j - 1) : ℝ) ≠ 0 := by
    positivity
  apply mul_right_cancel₀ hden
  have hlhs :
      ((n + 1 : ℕ) : ℝ) * (((S0.card : ℝ) + (S1.card : ℝ)) / ((n + 1).choose j : ℝ)) *
        (((n + 1).choose j : ℝ) * (n.choose j : ℝ) * (n.choose (j - 1) : ℝ)) =
      (S0.card : ℝ) * (n.choose (j - 1) : ℝ) * (((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ)) +
        (S1.card : ℝ) * (n.choose j : ℝ) * (((n + 1 : ℕ) : ℝ) * (n.choose (j - 1) : ℝ)) := by
    field_simp [hposN.ne']
  have hrhs :
      (((n + 1 - j : ℕ) : ℝ) * ((S0.card : ℝ) / (n.choose j : ℝ)) +
        (j : ℝ) * ((S1.card : ℝ) / (n.choose (j - 1) : ℝ))) *
        (((n + 1).choose j : ℝ) * (n.choose j : ℝ) * (n.choose (j - 1) : ℝ)) =
      (S0.card : ℝ) * (n.choose (j - 1) : ℝ) * (((n + 1 - j : ℕ) : ℝ) * ((n + 1).choose j : ℝ)) +
        (S1.card : ℝ) * (n.choose j : ℝ) * ((j : ℝ) * ((n + 1).choose j : ℝ)) := by
    field_simp [hpos0.ne', hpos1.ne']
  rw [hlhs, hrhs, hbin0, hbin1]

private theorem pow_sub_one_le_of_pow_le {m : ℕ} (hm : m ≠ 0) {r a b : ℝ} (hb : 0 ≤ b)
    (hrm : r ^ m = a) (hle : a ^ (m - 1) ≤ b ^ m) : r ^ (m - 1) ≤ b := by
  refine le_of_pow_le_pow_left₀ hm hb ?_
  calc (r ^ (m - 1)) ^ m = (r ^ m) ^ (m - 1) := by rw [← pow_mul, mul_comm, pow_mul]
    _ = a ^ (m - 1) := by rw [hrm]
    _ ≤ b ^ m := hle

/-- Integer-power Kruskal–Katona induction: for `1 ≤ k ≤ n` and nonempty `A ⊆ weightLayer n k`,
`μ_k(A)^{k - 1} ≤ μ_{k - 1}(∂^d A)^k`. -/
private theorem lowerShadow_pow_le :
    ∀ (n k : ℕ), 1 ≤ k → k ≤ n → ∀ (A : Finset (BitString n)),
      A ⊆ BitString.weightLayer n k → A.Nonempty →
      sliceMeasure n k A ^ (k - 1) ≤ sliceMeasure n (k - 1) (lowerShadow n k A) ^ k := by
  intro n
  induction n with
  | zero => intro k hk1 hk0; omega
  | succ n ih =>
    intro k hk1 hkn A hA hAne
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      simp only [Nat.sub_self, pow_zero, pow_one]
      rcases hAne with ⟨x, hxA⟩
      have hwx : BitString.weight x = 1 := BitString.mem_weightLayer.1 (hA hxA)
      let allFalse : BitString (n + 1) := fun _ ↦ false
      have hwf : BitString.weight allFalse = 0 := by
        simp [BitString.weight, allFalse]
      have hlt : allFalse < x := lt_of_le_of_ne (fun i ↦ by simp [allFalse]) (fun h ↦ by
        rw [← h, hwf] at hwx; omega)
      have hmem : allFalse ∈ lowerShadow (n + 1) 1 A :=
        mem_lowerShadow.2 ⟨BitString.mem_weightLayer.2 hwf, x, hxA, hA hxA, hlt⟩
      have hge1 : 1 ≤ (lowerShadow (n + 1) 1 A ∩ BitString.weightLayer (n + 1) 0).card :=
        Finset.card_pos.2 ⟨allFalse, Finset.mem_inter.2 ⟨hmem, BitString.mem_weightLayer.2 hwf⟩⟩
      rw [sliceMeasure_eq, Nat.choose_zero_right, Nat.cast_one, div_one]
      exact_mod_cast hge1
    · by_cases hk_top : k = n + 1
      · subst hk_top
        have hsub_all : BitString.weightLayer (n + 1) n ⊆ lowerShadow (n + 1) (n + 1) A := by
          rcases hAne with ⟨x, hxA⟩
          have hx1 : ∀ i : Fin (n + 1), x i = true := by
            have h0 : (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = false) = ∅ := by
              rw [← Finset.card_eq_zero, BitString.card_filter_eq_false_eq_card_sub_weight,
                Fintype.card_fin, BitString.mem_weightLayer.1 (hA hxA), Nat.sub_self]
            intro i
            cases hxi : x i with
            | true => rfl
            | false =>
              exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, hxi⟩)
                (h0 ▸ Finset.notMem_empty i)
          intro y hy
          rw [mem_lowerShadow]
          refine ⟨hy, x, hxA, hA hxA, lt_of_le_of_ne (fun i ↦ by simp [hx1 i]) (fun h ↦ ?_)⟩
          have hwy := BitString.mem_weightLayer.1 hy
          rw [h, BitString.mem_weightLayer.1 (hA hxA)] at hwy
          omega
        have hμB : sliceMeasure (n + 1) n (lowerShadow (n + 1) (n + 1) A) = 1 := by
          rw [sliceMeasure_eq, Finset.inter_eq_right.2 hsub_all, BitString.card_weightLayer,
            div_self (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne')]
        simp only [Nat.add_sub_cancel]
        rw [hμB, one_pow]
        exact pow_le_one₀ (sliceMeasure_nonneg _ _ _) (sliceMeasure_le_one le_rfl A)
      · -- Main inductive step: `2 ≤ k ≤ n`.
        have hk2 : 2 ≤ k := by omega
        have hkle : k ≤ n := by omega
        let A0 : Finset (BitString n) := Finset.univ.filter fun u ↦ Fin.cons false u ∈ A
        let A1 : Finset (BitString n) := Finset.univ.filter fun u ↦ Fin.cons true u ∈ A
        have hA0_sub : A0 ⊆ BitString.weightLayer n k := cons_false_subset_weightLayer hA
        have hA1_sub : A1 ⊆ BitString.weightLayer n (k - 1) := cons_true_subset_weightLayer hA
        let B := lowerShadow (n + 1) k A
        have hB_sub : B ⊆ BitString.weightLayer (n + 1) (k - 1) := fun y hy ↦
          (mem_lowerShadow.1 hy).1
        let B0 : Finset (BitString n) := Finset.univ.filter fun u ↦ Fin.cons false u ∈ B
        let B1 : Finset (BitString n) := Finset.univ.filter fun u ↦ Fin.cons true u ∈ B
        have hcons_lt : ∀ {u v : BitString n} {b : Bool},
            u < v → (Fin.cons b u : BitString (n + 1)) < (Fin.cons b v : BitString (n + 1)) := by
          intro u v b huv
          refine lt_of_le_of_ne (fun i ↦ ?_) (fun h ↦ huv.ne ?_)
          · exact Fin.cases (by simp) (fun j ↦ by simpa using huv.le j) i
          · funext j; simpa using congr_fun h j.succ
        have hB_sh : ∀ {b : Bool} {j : ℕ} (_hj1 : 1 ≤ j) (_hj : j + b.toNat = k),
            lowerShadow n j (Finset.univ.filter fun u : BitString n ↦ Fin.cons b u ∈ A) ⊆
              Finset.univ.filter fun u : BitString n ↦ Fin.cons b u ∈ B := by
          intro b j hj1 hj u hu
          rcases mem_lowerShadow.1 hu with ⟨hus, v, hvAb, _, huv⟩
          have hvA := (Finset.mem_filter.1 hvAb).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
            mem_lowerShadow.2 ⟨?_, Fin.cons b v, hvA, hA hvA, hcons_lt huv⟩⟩
          rw [BitString.mem_weightLayer, BitString.weight_cons_succ]
          have hwu : BitString.weight (fun i : Fin n ↦ (Fin.cons b u : BitString (n + 1)) i.succ) =
              j - 1 := by simpa using BitString.mem_weightLayer.1 hus
          simp only [Fin.cons_zero, hwu]
          omega
        have hB0_sh : lowerShadow n k A0 ⊆ B0 := hB_sh (b := false) hk1 (by simp)
        have hB1_sh : lowerShadow n (k - 1) A1 ⊆ B1 :=
          hB_sh (b := true) (by omega) (by simp; omega)
        have hB0_A1 : A1 ⊆ B0 := by
          intro u hu
          have huA := (Finset.mem_filter.1 hu).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
            mem_lowerShadow.2 ⟨?_, Fin.cons true u, huA, hA huA, ?_⟩⟩
          · rw [BitString.mem_weightLayer, BitString.weight_cons_succ]
            simpa using BitString.mem_weightLayer.1 (hA1_sub hu)
          · refine lt_of_le_of_ne (fun i ↦ ?_) (fun h ↦ ?_)
            · exact Fin.cases (by simp) (fun j ↦ by simp) i
            · simpa using congr_fun h 0
        set α := sliceMeasure n k A0
        set β := sliceMeasure n (k - 1) A1
        have hα0 : 0 ≤ α := sliceMeasure_nonneg _ _ _
        have hβ0 : 0 ≤ β := sliceMeasure_nonneg _ _ _
        let N : ℕ := n + 1
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
        have hμA_eq : (N : ℝ) * sliceMeasure N k A = ((N - k : ℕ) : ℝ) * α + (k : ℝ) * β :=
          sliceMeasure_succ_eq hk1 hkle hA
        have hμB_eq : (N : ℝ) * sliceMeasure N (k - 1) B =
            ((N - k + 1 : ℕ) : ℝ) * sliceMeasure n (k - 1) B0 +
              ((k - 1 : ℕ) : ℝ) * sliceMeasure n (k - 2) B1 := by
          have h := sliceMeasure_succ_eq (n := n) (j := k - 1) (by omega) (by omega) hB_sub
          have hsub1 : n + 1 - (k - 1) = N - k + 1 := by omega
          have hsub2 : k - 1 - 1 = k - 2 := by omega
          simpa only [hsub1, hsub2] using h
        set x : ℝ := α ^ ((k : ℝ)⁻¹)
        set y : ℝ := β ^ (((k - 1 : ℕ) : ℝ)⁻¹)
        have hx0 : 0 ≤ x := Real.rpow_nonneg hα0 _
        have hy0 : 0 ≤ y := Real.rpow_nonneg hβ0 _
        have hxk : x ^ k = α := by
          dsimp only [x]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hα0, inv_mul_cancel₀ (by positivity),
            Real.rpow_one]
        have hyk1 : y ^ (k - 1) = β := by
          dsimp only [y]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0,
            inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), Real.rpow_one]
        have hB0_ge_x : x ^ (k - 1) ≤ sliceMeasure n (k - 1) B0 := by
          by_cases hA0ne : A0.Nonempty
          · have hih0 := ih k (by omega) hkle A0 hA0_sub hA0ne
            exact pow_sub_one_le_of_pow_le (by omega) (sliceMeasure_nonneg _ _ _) hxk
              (hih0.trans (pow_le_pow_left₀ (sliceMeasure_nonneg _ _ _)
                (sliceMeasure_mono hB0_sh) k))
          · have hαz : α = 0 := by
              dsimp only [α]
              rw [Finset.not_nonempty_iff_eq_empty.1 hA0ne, sliceMeasure_empty]
            have hxz : x = 0 := by
              dsimp only [x]; rw [hαz, Real.zero_rpow (inv_ne_zero (by positivity))]
            rw [hxz, zero_pow (by omega : k - 1 ≠ 0)]
            exact sliceMeasure_nonneg _ _ _
        have hB0_ge_y : y ^ (k - 1) ≤ sliceMeasure n (k - 1) B0 :=
          hyk1 ▸ sliceMeasure_mono hB0_A1
        have hB0_ge : (max x y) ^ (k - 1) ≤ sliceMeasure n (k - 1) B0 := by
          rcases le_total x y with hxy | hyx
          · rw [max_eq_right hxy]; exact hB0_ge_y
          · rw [max_eq_left hyx]; exact hB0_ge_x
        have hB1_ge :
            (if y = 0 then 0 else ((k - 1 : ℕ) : ℝ) * y ^ (k - 2)) ≤
              ((k - 1 : ℕ) : ℝ) * sliceMeasure n (k - 2) B1 := by
          by_cases hyz : y = 0
          · simp only [hyz, ↓reduceIte]
            exact mul_nonneg (Nat.cast_nonneg _) (sliceMeasure_nonneg _ _ _)
          · simp only [hyz, ↓reduceIte]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hA1ne : A1.Nonempty := by
              by_contra h
              have hβz : β = 0 := by
                dsimp only [β]
                rw [Finset.not_nonempty_iff_eq_empty.1 h, sliceMeasure_empty]
              apply hyz
              dsimp only [y]
              rw [hβz, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 (by omega)))]
            have hih1 := ih (k - 1) (by omega) (by omega) A1 hA1_sub hA1ne
            have hsub2 : k - 1 - 1 = k - 2 := by omega
            rw [hsub2] at hih1
            exact hsub2 ▸ pow_sub_one_le_of_pow_le (m := k - 1) (by omega)
              (sliceMeasure_nonneg _ _ _) hyk1
              (hsub2.symm ▸ hih1.trans (pow_le_pow_left₀ (sliceMeasure_nonneg _ _ _)
                (sliceMeasure_mono hB1_sh) (k - 1)))
        have halg := kk_induction_alg (N := N) hk2 (by omega) hx0 hy0
        rw [hxk, hyk1, ← hμA_eq] at halg
        have hB_lower :
            (((N - k + 1 : ℕ) : ℝ) * (max x y) ^ (k - 1) +
              (if y = 0 then 0 else ((k - 1 : ℕ) : ℝ) * y ^ (k - 2))) ≤
            (N : ℝ) * sliceMeasure N (k - 1) B := by
          rw [hμB_eq]
          exact add_le_add (mul_le_mul_of_nonneg_left hB0_ge (Nat.cast_nonneg _)) hB1_ge
        have hLHS_nonneg :
            0 ≤ ((N - k + 1 : ℕ) : ℝ) * (max x y) ^ (k - 1) +
              (if y = 0 then 0 else ((k - 1 : ℕ) : ℝ) * y ^ (k - 2)) := by
          split_ifs <;> positivity
        have hNpow :
            (N : ℝ) ^ k * sliceMeasure N k A ^ (k - 1) ≤
              (N : ℝ) ^ k * sliceMeasure N (k - 1) B ^ k := by
          calc (N : ℝ) ^ k * sliceMeasure N k A ^ (k - 1)
              = (N : ℝ) * ((N : ℝ) * sliceMeasure N k A) ^ (k - 1) := by
                rw [mul_pow, ← mul_assoc]
                congr 1
                conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
            _ ≤ (((N - k + 1 : ℕ) : ℝ) * (max x y) ^ (k - 1) +
                  (if y = 0 then 0 else ((k - 1 : ℕ) : ℝ) * y ^ (k - 2))) ^ k := halg
            _ ≤ ((N : ℝ) * sliceMeasure N (k - 1) B) ^ k :=
                  pow_le_pow_left₀ hLHS_nonneg hB_lower k
            _ = (N : ℝ) ^ k * sliceMeasure N (k - 1) B ^ k := mul_pow _ _ _
        exact le_of_mul_le_mul_left hNpow (pow_pos hN_pos k)

private theorem one_sub_inv_pos {m : ℕ} (hm : 2 ≤ m) : 0 < 1 - (m : ℝ)⁻¹ := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have : (m : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
  linarith

/-- Sharp lower-shadow Kruskal–Katona density corollary ([ODonnellWimmer2013], §1.2, p. 3,
footnote 5; strictly weaker consequence of [Kruskal1963; Katona1968]): for `2 ≤ k ≤ n` and any
family `A : Finset (BitString n)`, `μ_k(A)^{1 - 1/k} ≤ μ_{k - 1}(∂^d A)`.

The hypothesis `2 ≤ k` excludes the exponent-0 endpoint `k = 1`, where `0 ^ 0 = 1` in Lean fails
when `A ∩ BitString.weightLayer n 1 = ∅`. -/
theorem kruskalKatona_lower_sharp {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (A : Finset (BitString n)) :
    sliceMeasure n k A ^ (1 - (k : ℝ)⁻¹) ≤ sliceMeasure n (k - 1) (lowerShadow n k A) := by
  rw [← sliceMeasure_inter_weightLayer n k A, ← lowerShadow_inter_weightLayer n k A]
  set A' := A ∩ BitString.weightLayer n k
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hexp_pos : 0 < 1 - (k : ℝ)⁻¹ := one_sub_inv_pos hk2
  by_cases hAne : A'.Nonempty
  · have hpow := lowerShadow_pow_le n k (by omega) hkn A' Finset.inter_subset_right hAne
    have hcast : 1 - (k : ℝ)⁻¹ = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      field_simp [hkpos.ne']
    rw [hcast]
    have hrpow_le :
        (sliceMeasure n k A' ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ))) ^ k ≤
          sliceMeasure n (k - 1) (lowerShadow n k A') ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sliceMeasure_nonneg _ _ _),
        div_mul_cancel₀ _ hkpos.ne', Real.rpow_natCast]
      exact hpow
    exact le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (sliceMeasure_nonneg _ _ _) hrpow_le
  · rw [Finset.not_nonempty_iff_eq_empty.1 hAne, sliceMeasure_empty, Real.zero_rpow hexp_pos.ne']
    exact sliceMeasure_nonneg _ _ _

/-- Sharp upper-shadow Kruskal–Katona density corollary ([ODonnellWimmer2013], §1.2, p. 3,
first inequality of the "Kruskal-Katona Corollary"; strictly weaker consequence of
[Kruskal1963; Katona1968]): for `k + 2 ≤ n` and any family `A : Finset (BitString n)`,
`μ_k(A)^{1 - 1/(n - k)} ≤ μ_{k + 1}(∂^u A)`.

The hypothesis `k + 2 ≤ n` excludes the exponent-0 endpoint `k = n - 1`, where `0 ^ 0 = 1` in Lean
fails when `A ∩ BitString.weightLayer n (n - 1) = ∅`. -/
theorem kruskalKatona_upper_sharp {n k : ℕ} (hkn : k + 2 ≤ n) (A : Finset (BitString n)) :
    sliceMeasure n k A ^ (1 - ((n - k : ℕ) : ℝ)⁻¹) ≤
      sliceMeasure n (k + 1) (upperShadow n k A) := by
  have hlow := kruskalKatona_lower_sharp (n := n) (k := n - k) (by omega) (Nat.sub_le n k)
    (A.image compl)
  rw [sliceMeasure_image_compl (by omega), lowerShadow_image_compl (by omega),
    show n - k - 1 = n - (k + 1) by omega, sliceMeasure_image_compl (by omega)] at hlow
  exact hlow

private theorem add_mul_log_div_le_rpow {μ d : ℝ} (hμ : 0 ≤ μ) :
    μ + μ * Real.log (1 / μ) / d ≤ μ ^ (1 - d⁻¹) := by
  rcases eq_or_lt_of_le hμ with rfl | hμpos
  · simp only [zero_mul, zero_div, add_zero]
    exact Real.rpow_nonneg le_rfl _
  · have hlin := Real.add_one_le_exp (Real.log (1 / μ) / d)
    have hmul := mul_le_mul_of_nonneg_left hlin hμpos.le
    have hlhs : μ * (Real.log (1 / μ) / d + 1) = μ + μ * Real.log (1 / μ) / d := by ring
    have hrhs : μ * Real.exp (Real.log (1 / μ) / d) = μ ^ (1 - d⁻¹) := by
      conv_lhs => arg 1; rw [← Real.exp_log hμpos]
      rw [← Real.exp_add, one_div, Real.log_inv, Real.rpow_def_of_pos hμpos]
      congr 1
      ring
    linarith [hlhs ▸ hrhs ▸ hmul]

/-- Additive-logarithmic upper-shadow Kruskal–Katona density corollary ([ODonnellWimmer2013],
§1.2, p. 3, second inequality of the "Kruskal-Katona Corollary"): for `k < n` and any family
`A : Finset (BitString n)`,
`μ_k(A) + μ_k(A) * ln(1 / μ_k(A)) / (n - k) ≤ μ_{k + 1}(∂^u A)`.

Unlike `kruskalKatona_upper_sharp`, this bound also covers the endpoint `k = n - 1` (including
when `A ∩ BitString.weightLayer n k = ∅`, since `0 * Real.log (1 / 0) = 0`). -/
theorem kruskalKatona_upper_add_log {n k : ℕ} (hkn : k < n) (A : Finset (BitString n)) :
    sliceMeasure n k A +
        sliceMeasure n k A * Real.log (1 / sliceMeasure n k A) / ((n - k : ℕ) : ℝ) ≤
      sliceMeasure n (k + 1) (upperShadow n k A) := by
  by_cases hk2 : k + 2 ≤ n
  · exact (add_mul_log_div_le_rpow (sliceMeasure_nonneg n k A)).trans
      (kruskalKatona_upper_sharp hk2 A)
  · have hnk : n - k = 1 := by omega
    rw [← sliceMeasure_inter_weightLayer n k A, ← upperShadow_inter_weightLayer n k A]
    set A' := A ∩ BitString.weightLayer n k
    by_cases hAne : A'.Nonempty
    · have hlow := lowerShadow_pow_le n 1 le_rfl (by omega) (A'.image compl)
        (fun y hy ↦ by
          rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
          exact hnk ▸ (compl_mem_weightLayer hkn.le).2 (Finset.inter_subset_right hx))
        (hAne.image compl)
      simp only [Nat.sub_self, pow_zero, pow_one] at hlow
      have hsh : lowerShadow n 1 (A'.image compl) = (upperShadow n k A').image compl := by
        simpa [hnk] using lowerShadow_image_compl hkn A'
      rw [hsh, show (0 : ℕ) = n - (k + 1) by omega, sliceMeasure_image_compl (by omega)] at hlow
      have hstep :
          sliceMeasure n k A' +
              sliceMeasure n k A' * Real.log (1 / sliceMeasure n k A') / ((n - k : ℕ) : ℝ) ≤ 1 := by
        have h := add_mul_log_div_le_rpow (d := ((n - k : ℕ) : ℝ)) (sliceMeasure_nonneg n k A')
        simpa [hnk] using h
      exact hstep.trans hlow
    · rw [Finset.not_nonempty_iff_eq_empty.1 hAne, sliceMeasure_empty]
      simp only [zero_mul, zero_div, add_zero]
      exact sliceMeasure_nonneg _ _ _

end Cslib.Combinatorics.SetFamily
