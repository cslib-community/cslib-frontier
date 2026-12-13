/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.SignRank
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Computability.Communication.SignRankMarginSeparation.Isotropic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Sided Sparse Forster Sign-Rank Bound

Formalizes the one-sided sparse Forster lower bound on `Cslib.Communication.signRank`:
given `f : X → Y → Bool`, let `E = {(x, y) | f x y = true}` be the sparse `-1` set of
`signMatrix ℝ f`, and let `M : Matrix X Y ℝ` satisfy the bilinear spectral bound `lam` and the
one-sided margin `μ ≤ M x y` on all dense `+1` entries `f x y = false` (with no sign condition
on `E`). Then for every `ε > 0`, with `d = signRank f` and `m₀ = ⌈2 √d / ε⌉ + 1`:

```
μ * |X| * |Y| ≤
  d * (lam * √(|X| * |Y|) +
       ε * ∑_{(x, y) ∈ E} max 0 (M x y) +
       lam * √(m₀ ^ d * |E|) +
       μ * |E|).
```

## Main results

* `Cslib.Communication.oneSided_sparse_forster_bound`: bilinear form of the one-sided sparse
  Forster bound.
* `Cslib.Communication.oneSided_sparse_forster_l2_opNorm`: `L2Operator` spectral-norm form.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Matrix
open scoped BigOperators RealInnerProductSpace

public section

namespace Cslib.Communication

/-- Limiting step `δ → 0` for the approximate-isotropy Forster inequality. -/
private theorem mul_card_mul_card_le_of_forall_pos {X Y : Type*} [Fintype X] [Fintype Y]
    {μ K : ℝ} {d : ℕ} (hK : 0 ≤ K)
    (key : ∀ δ > 0, (Fintype.card Y : ℝ) * μ ≤ ((d : ℝ) / Fintype.card X + δ) * K) :
    μ * (Fintype.card X : ℝ) * Fintype.card Y ≤ (d : ℝ) * K := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_mul]
    positivity
  have hm : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x₀⟩
  have hlim : (Fintype.card Y : ℝ) * μ ≤ (d : ℝ) / Fintype.card X * K := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h0 := key (ε / (K + 1)) (by positivity)
    rw [add_mul] at h0
    have h1 : ε / (K + 1) * K ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hm] at hlim
  linarith

/-- Sum of squared coordinates of unit vectors restricted to a finset equals its cardinality. -/
private theorem sum_unit_sq_indicator {Z : Type*} [Fintype Z] [DecidableEq Z] {r : ℕ}
    (u : Z → EuclideanSpace ℝ (Fin r)) (hu : ∀ z, ‖u z‖ = 1) (U : Finset Z) :
    ∑ k : Fin r, ∑ z : Z, (if z ∈ U then u z k else 0) ^ 2 = (U.card : ℝ) := by
  rw [sum_comm]
  have hz_eq : ∀ z : Z, (∑ k : Fin r, (if z ∈ U then u z k else 0) ^ 2) =
      if z ∈ U then (1 : ℝ) else 0 := by
    intro z
    by_cases hzU : z ∈ U
    · simp only [hzU, ↓reduceIte]
      have h1 : ‖u z‖ ^ 2 = 1 := by rw [hu z, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa only [Real.norm_eq_abs, sq_abs] using h1
    · simp only [hzU, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), sum_const_zero]
  simp_rw [hz_eq]
  rw [sum_boole, Finset.filter_mem_eq_inter, univ_inter]

/-- Spectral bound for the sum of `M x y * ⟪a x, b y⟫` restricted to a rectangle `S × T`. -/
private theorem abs_sum_rect_inner_le {X Y : Type*} [Fintype X] [Fintype Y] {r : ℕ}
    (M : Matrix X Y ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hspec : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x, ∑ y, p x * M x y * q y| ≤ lam * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2))
    (a : X → EuclideanSpace ℝ (Fin r)) (b : Y → EuclideanSpace ℝ (Fin r))
    (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ y, ‖b y‖ = 1)
    (S : Finset X) (T : Finset Y) :
    |∑ x ∈ S, ∑ y ∈ T, M x y * ⟪a x, b y⟫| ≤ lam * √(S.card : ℝ) * √(T.card : ℝ) := by
  classical
  have hrewrite : (∑ x ∈ S, ∑ y ∈ T, M x y * ⟪a x, b y⟫) =
      ∑ k : Fin r, ∑ x : X, ∑ y : Y,
        (if x ∈ S then a x k else 0) * M x y * (if y ∈ T then b y k else 0) := by
    have hinner : ∀ x y, M x y * ⟪a x, b y⟫ = ∑ k : Fin r, a x k * M x y * b y k := by
      intro x y
      rw [PiLp.inner_apply, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    simp_rw [hinner]
    trans ∑ k : Fin r, ∑ x ∈ S, ∑ y ∈ T, a x k * M x y * b y k
    · exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm
    · refine sum_congr rfl fun k _ => ?_
      rw [← sum_subset (subset_univ S)]
      · refine sum_congr rfl fun x hxS => ?_
        rw [← sum_subset (subset_univ T)]
        · refine sum_congr rfl fun y hyT => ?_
          simp only [hxS, hyT, ↓reduceIte]
        · intro y _ hyT
          simp only [hyT, ↓reduceIte, mul_zero]
      · intro x _ hxS
        refine sum_eq_zero fun y _ => ?_
        simp only [hxS, ↓reduceIte, zero_mul]
  rw [hrewrite]
  have hstep1 : |∑ k : Fin r, ∑ x : X, ∑ y : Y,
        (if x ∈ S then a x k else 0) * M x y * (if y ∈ T then b y k else 0)| ≤
      lam * ∑ k : Fin r,
        √(∑ x : X, (if x ∈ S then a x k else 0) ^ 2) *
          √(∑ y : Y, (if y ∈ T then b y k else 0) ^ 2) := by
    calc |∑ k : Fin r, ∑ x : X, ∑ y : Y,
            (if x ∈ S then a x k else 0) * M x y * (if y ∈ T then b y k else 0)|
        ≤ ∑ k : Fin r, |∑ x : X, ∑ y : Y,
            (if x ∈ S then a x k else 0) * M x y * (if y ∈ T then b y k else 0)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin r, lam * √(∑ x : X, (if x ∈ S then a x k else 0) ^ 2) *
            √(∑ y : Y, (if y ∈ T then b y k else 0) ^ 2) :=
          sum_le_sum fun k _ => hspec _ _
      _ = lam * ∑ k : Fin r, √(∑ x : X, (if x ∈ S then a x k else 0) ^ 2) *
            √(∑ y : Y, (if y ∈ T then b y k else 0) ^ 2) := by
          rw [mul_sum]
          exact sum_congr rfl fun k _ => by ring
  have hsumS : ∑ k : Fin r, ∑ x : X, (if x ∈ S then a x k else 0) ^ 2 = (S.card : ℝ) :=
    sum_unit_sq_indicator a ha S
  have hsumT : ∑ k : Fin r, ∑ y : Y, (if y ∈ T then b y k else 0) ^ 2 = (T.card : ℝ) :=
    sum_unit_sq_indicator b hb T
  calc |∑ k : Fin r, ∑ x : X, ∑ y : Y,
          (if x ∈ S then a x k else 0) * M x y * (if y ∈ T then b y k else 0)|
      ≤ lam * ∑ k : Fin r,
          √(∑ x : X, (if x ∈ S then a x k else 0) ^ 2) *
            √(∑ y : Y, (if y ∈ T then b y k else 0) ^ 2) := hstep1
    _ ≤ lam * (√(∑ k : Fin r, ∑ x : X, (if x ∈ S then a x k else 0) ^ 2) *
          √(∑ k : Fin r, ∑ y : Y, (if y ∈ T then b y k else 0) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (Real.sum_sqrt_mul_sqrt_le _ (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
            (fun _ => sum_nonneg fun _ _ => sq_nonneg _)) hlam
    _ = lam * √(S.card : ℝ) * √(T.card : ℝ) := by rw [hsumS, hsumT, mul_assoc]

/-- On a non-bad `f x y = true` pair, `a x` shares a grid cell with some `a x'` where
`f x' y = false`, forcing `-ε ≤ ⟪a x, b y⟫`. -/
private theorem nonbad_true_inner_lower {X Y : Type*}
    (f : X → Y → Bool) {r m₀ : ℕ} (hm₀ : 0 < m₀) {ε : ℝ} (hε : 0 < ε)
    (hm₀_ge : 2 * √(r : ℝ) ≤ ε * (m₀ : ℝ))
    (a : X → EuclideanSpace ℝ (Fin r)) (b : Y → EuclideanSpace ℝ (Fin r))
    (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ y, ‖b y‖ = 1)
    (hpos : ∀ x y, f x y = false → 0 < ⟪a x, b y⟫)
    (cellX : (Fin r → Fin m₀) → Finset X) (badY : (Fin r → Fin m₀) → Finset Y)
    (hcellX : ∀ j x, x ∈ cellX j ↔ gridColor hm₀ (a x) = j)
    (hbadY : ∀ j y, y ∈ badY j ↔ ∀ x ∈ cellX j, f x y = true)
    {x : X} {y : Y} (hnbad : y ∉ badY (gridColor hm₀ (a x))) :
    -ε ≤ ⟪a x, b y⟫ := by
  have hnotall : ¬ ∀ x' ∈ cellX (gridColor hm₀ (a x)), f x' y = true := by
    simpa only [hbadY] using hnbad
  push Not at hnotall
  obtain ⟨x', hx'cell, hx'f⟩ := hnotall
  have hx'f_false : f x' y = false := Bool.eq_false_iff.2 hx'f
  have hcol : gridColor hm₀ (a x) = gridColor hm₀ (a x') := ((hcellX _ _).1 hx'cell).symm
  have hdist : ‖a x - a x'‖ ≤ ε :=
    norm_sub_le_of_gridColor_eq hm₀ hε hm₀_ge (ha x) (ha x') hcol
  have hdiff : |⟪a x - a x', b y⟫| ≤ ε := by
    calc |⟪a x - a x', b y⟫| ≤ ‖a x - a x'‖ * ‖b y‖ := abs_real_inner_le_norm _ _
      _ = ‖a x - a x'‖ := by rw [hb y, mul_one]
      _ ≤ ε := hdist
  have hpos' : 0 < ⟪a x', b y⟫ := hpos x' y hx'f_false
  have hsub : ⟪a x, b y⟫ - ⟪a x', b y⟫ = ⟪a x - a x', b y⟫ := (inner_sub_left _ _ _).symm
  linarith [(abs_le.1 hdiff).1]

/-- Lower bound on the sum of `μ * ⟪a x, b y⟫ ^ 2` over all `f x y = false` entries. -/
private theorem false_entry_sq_lower {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) {r : ℕ} (a : X → EuclideanSpace ℝ (Fin r))
    (b : Y → EuclideanSpace ℝ (Fin r)) (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ y, ‖b y‖ = 1)
    {μ R : ℝ} (hμ : 0 ≤ μ) (hspread : ∀ y, 1 / R ≤ ∑ x : X, ⟪a x, b y⟫ ^ 2) :
    (Fintype.card Y : ℝ) * (μ / R) - μ * (#{p : X × Y | f p.1 p.2 = true} : ℝ) ≤
      ∑ x : X, ∑ y : Y, if f x y = false then μ * ⟪a x, b y⟫ ^ 2 else 0 := by
  classical
  have hEcard_eq : (∑ x : X, ∑ y : Y, if f x y = true then (1 : ℝ) else 0) =
      (#{p : X × Y | f p.1 p.2 = true} : ℝ) := by
    rw [← Fintype.sum_prod_type', sum_boole]
  have htotal : (Fintype.card Y : ℝ) * (μ / R) ≤ ∑ x : X, ∑ y : Y, μ * ⟪a x, b y⟫ ^ 2 := by
    rw [sum_comm]
    calc (Fintype.card Y : ℝ) * (μ / R)
        = ∑ _y : Y, μ * (1 / R) := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ y : Y, μ * ∑ x : X, ⟪a x, b y⟫ ^ 2 :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hspread y) hμ
      _ = ∑ y : Y, ∑ x : X, μ * ⟪a x, b y⟫ ^ 2 := sum_congr rfl fun y _ => mul_sum _ _ _
  have htrue_ub : (∑ x : X, ∑ y : Y, if f x y = true then μ * ⟪a x, b y⟫ ^ 2 else 0) ≤
      μ * (#{p : X × Y | f p.1 p.2 = true} : ℝ) := by
    calc (∑ x : X, ∑ y : Y, if f x y = true then μ * ⟪a x, b y⟫ ^ 2 else 0)
        ≤ ∑ x : X, ∑ y : Y, if f x y = true then μ * 1 else 0 := by
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
          split_ifs
          · have hab : |⟪a x, b y⟫| ≤ 1 := by
              calc |⟪a x, b y⟫| ≤ ‖a x‖ * ‖b y‖ := abs_real_inner_le_norm (a x) (b y)
                _ = 1 := by rw [ha x, hb y, mul_one]
            exact mul_le_mul_of_nonneg_left ((sq_le_one_iff_abs_le_one _).2 hab) hμ
          · exact le_rfl
      _ = μ * ∑ x : X, ∑ y : Y, if f x y = true then (1 : ℝ) else 0 := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
      _ = μ * (#{p : X × Y | f p.1 p.2 = true} : ℝ) := by rw [hEcard_eq]
  have hsplit : (∑ x : X, ∑ y : Y, μ * ⟪a x, b y⟫ ^ 2) =
      (∑ x : X, ∑ y : Y, if f x y = false then μ * ⟪a x, b y⟫ ^ 2 else 0) +
        (∑ x : X, ∑ y : Y, if f x y = true then μ * ⟪a x, b y⟫ ^ 2 else 0) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    cases f x y <;> simp
  linarith

/-- Lower bound on the sum of `M x y * ⟪a x, b y⟫` over non-bad pairs. -/
private theorem nonbad_sum_lower {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y → Bool) (M : Matrix X Y ℝ) {r m₀ : ℕ} (hm₀ : 0 < m₀) {μ ε R : ℝ}
    (hμ : 0 ≤ μ) (hε : 0 < ε) (hm₀_ge : 2 * √(r : ℝ) ≤ ε * (m₀ : ℝ))
    (hfalse : ∀ x y, f x y = false → μ ≤ M x y)
    (a : X → EuclideanSpace ℝ (Fin r)) (b : Y → EuclideanSpace ℝ (Fin r))
    (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ y, ‖b y‖ = 1)
    (hsign : ∀ x y, 0 < signMatrix ℝ f x y * ⟪a x, b y⟫)
    (hspread : ∀ y, 1 / R ≤ ∑ x : X, ⟪a x, b y⟫ ^ 2)
    (cellX : (Fin r → Fin m₀) → Finset X) (badY : (Fin r → Fin m₀) → Finset Y)
    (hcellX : ∀ j x, x ∈ cellX j ↔ gridColor hm₀ (a x) = j)
    (hbadY : ∀ j y, y ∈ badY j ↔ ∀ x ∈ cellX j, f x y = true) :
    (Fintype.card Y : ℝ) * (μ / R) - μ * (#{p : X × Y | f p.1 p.2 = true} : ℝ) -
        ε * (∑ x : X, ∑ y : Y, if f x y = true then max 0 (M x y) else 0) ≤
      ∑ x : X, ∑ y : Y,
        if y ∈ badY (gridColor hm₀ (a x)) then (0 : ℝ) else M x y * ⟪a x, b y⟫ := by
  classical
  have hw_pos : ∀ x y, f x y = false → 0 < ⟪a x, b y⟫ := by
    intro x y hf
    have h := hsign x y
    simp only [signMatrix_apply, hf, Bool.false_eq_true, ↓reduceIte, one_mul] at h
    exact h
  have hw_neg : ∀ x y, f x y = true → ⟪a x, b y⟫ < 0 := by
    intro x y hf
    have h := hsign x y
    simp only [signMatrix_apply, hf, ↓reduceIte, neg_mul, one_mul, neg_pos] at h
    exact h
  have hpt : ∀ x y,
      (if y ∈ badY (gridColor hm₀ (a x)) then (0 : ℝ) else M x y * ⟪a x, b y⟫) ≥
        (if f x y = false then μ * ⟪a x, b y⟫ ^ 2 else 0) -
          (if f x y = true then ε * max 0 (M x y) else 0) := by
    intro x y
    by_cases hbad : y ∈ badY (gridColor hm₀ (a x))
    · have hft : f x y = true := (hbadY _ _).1 hbad x ((hcellX _ _).2 rfl)
      simp only [hbad, ↓reduceIte, hft, Bool.true_eq_false, zero_sub]
      have : 0 ≤ ε * max 0 (M x y) := mul_nonneg hε.le (le_max_left _ _)
      linarith
    · cases hf : f x y
      · simp only [hbad, ↓reduceIte, Bool.false_eq_true, sub_zero]
        have hw0 : 0 < ⟪a x, b y⟫ := hw_pos x y hf
        have hw1 : ⟪a x, b y⟫ ≤ 1 := (abs_le.1 (by
          calc |⟪a x, b y⟫| ≤ ‖a x‖ * ‖b y‖ := abs_real_inner_le_norm (a x) (b y)
            _ = 1 := by rw [ha x, hb y, mul_one])).2
        have hsq_le : ⟪a x, b y⟫ ^ 2 ≤ ⟪a x, b y⟫ := by
          simpa only [sq] using mul_le_of_le_one_right hw0.le hw1
        exact (mul_le_mul_of_nonneg_left hsq_le hμ).trans
          (mul_le_mul_of_nonneg_right (hfalse x y hf) hw0.le)
      · simp only [hbad, ↓reduceIte, Bool.true_eq_false, zero_sub]
        have hw_ge : -ε ≤ ⟪a x, b y⟫ :=
          nonbad_true_inner_lower f hm₀ hε hm₀_ge a b ha hb hw_pos cellX badY hcellX hbadY hbad
        by_cases hM : 0 ≤ M x y
        · rw [max_eq_right hM]
          calc -(ε * M x y) = M x y * (-ε) := by ring
            _ ≤ M x y * ⟪a x, b y⟫ := mul_le_mul_of_nonneg_left hw_ge hM
        · rw [max_eq_left (le_of_not_ge hM), mul_zero, neg_zero]
          exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hM) (hw_neg x y hf).le
  have hsum_pt := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) => hpt x y
  simp only [sum_sub_distrib] at hsum_pt
  have hSpos_eq : (∑ x : X, ∑ y : Y, if f x y = true then ε * max 0 (M x y) else 0) =
      ε * (∑ x : X, ∑ y : Y, if f x y = true then max 0 (M x y) else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  rw [hSpos_eq] at hsum_pt
  have hfalse_sq := false_entry_sq_lower f a b ha hb hμ hspread
  linarith

/-- Fiberwise decomposition of sums over monochromatic bad cells `cellX j × badY j`. -/
private theorem bad_fiber_sum_eq {X Y C : Type*} [Fintype X] [Fintype Y] [Fintype C]
    [DecidableEq C] [DecidableEq Y] (color : X → C) (badY : C → Finset Y) (F : X → Y → ℝ) :
    (∑ j : C, ∑ x ∈ univ.filter fun x => color x = j, ∑ y ∈ badY j, F x y) =
      ∑ x : X, ∑ y : Y, if y ∈ badY (color x) then F x y else 0 := by
  have hfib : ∀ j : C,
      (∑ x ∈ univ.filter fun x => color x = j, ∑ y ∈ badY j, F x y) =
        ∑ x ∈ univ.filter fun x => color x = j,
          ∑ y : Y, if y ∈ badY (color x) then F x y else 0 := by
    intro j
    refine sum_congr rfl fun x hx => ?_
    have hcj : color x = j := (mem_filter.1 hx).2
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [hcj, mem_filter, mem_univ, true_and]
  simp_rw [hfib]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

/-- Spectral bound on the negative of the bad-rectangle sum via Cauchy–Schwarz across grid cells. -/
private theorem bad_rect_sum_lower_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (M : Matrix X Y ℝ) {d r m₀ : ℕ} (hm₀ : 0 < m₀) (hr_le : r ≤ d)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hspec : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x, ∑ y, p x * M x y * q y| ≤ lam * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2))
    (a : X → EuclideanSpace ℝ (Fin r)) (b : Y → EuclideanSpace ℝ (Fin r))
    (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ y, ‖b y‖ = 1)
    (cellX : (Fin r → Fin m₀) → Finset X) (badY : (Fin r → Fin m₀) → Finset Y)
    (hcellX_eq : ∀ j, cellX j = univ.filter fun x => gridColor hm₀ (a x) = j)
    (hbadY : ∀ j y, y ∈ badY j ↔ ∀ x ∈ cellX j, f x y = true) :
    -(∑ j : Fin r → Fin m₀, ∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫) ≤
      lam * √((m₀ : ℝ) ^ d * (#{p : X × Y | f p.1 p.2 = true} : ℝ)) := by
  classical
  have hEcard_eq : (∑ x : X, ∑ y : Y, if f x y = true then (1 : ℝ) else 0) =
      (#{p : X × Y | f p.1 p.2 = true} : ℝ) := by
    rw [← Fintype.sum_prod_type', sum_boole]
  have hbad_card_sum : (∑ j : Fin r → Fin m₀, ((cellX j).card : ℝ) * (badY j).card) ≤
      (#{p : X × Y | f p.1 p.2 = true} : ℝ) := by
    have hbad_le : ∑ j : Fin r → Fin m₀, ∑ x ∈ cellX j, ∑ y ∈ badY j, (1 : ℝ) ≤
        ∑ x : X, ∑ y : Y, if f x y = true then (1 : ℝ) else 0 := by
      simp_rw [hcellX_eq]
      rw [bad_fiber_sum_eq (fun x => gridColor hm₀ (a x)) badY (fun _ _ => (1 : ℝ))]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases hbad : y ∈ badY (gridColor hm₀ (a x))
      · have hft : f x y = true := by
          refine (hbadY _ _).1 hbad x ?_
          rw [hcellX_eq]
          exact mem_filter.2 ⟨mem_univ _, rfl⟩
        simp only [hbad, hft, ↓reduceIte, le_rfl]
      · simp only [hbad, ↓reduceIte]
        split_ifs <;> norm_num
    have hlhs : (∑ j : Fin r → Fin m₀, ((cellX j).card : ℝ) * (badY j).card) =
        ∑ j : Fin r → Fin m₀, ∑ x ∈ cellX j, ∑ y ∈ badY j, (1 : ℝ) :=
      sum_congr rfl fun j _ => by simp only [sum_const, nsmul_eq_mul, mul_one]
    rw [hlhs, ← hEcard_eq]
    exact hbad_le
  have h1 : -(∑ j : Fin r → Fin m₀, ∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫) ≤
      ∑ j : Fin r → Fin m₀, |∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫| :=
    (neg_le_abs _).trans (abs_sum_le_sum_abs _ _)
  have h2 : (∑ j : Fin r → Fin m₀, |∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫|) ≤
      lam * ∑ j : Fin r → Fin m₀, √(((cellX j).card : ℝ) * (badY j).card) := by
    calc (∑ j : Fin r → Fin m₀, |∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫|)
        ≤ ∑ j, lam * √((cellX j).card : ℝ) * √((badY j).card : ℝ) :=
          sum_le_sum fun j _ => abs_sum_rect_inner_le M hlam hspec a b ha hb _ _
      _ = lam * ∑ j, √(((cellX j).card : ℝ) * (badY j).card) := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc]
  have hcs : (∑ j : Fin r → Fin m₀, √(((cellX j).card : ℝ) * (badY j).card)) ≤
      √((m₀ : ℝ) ^ r * ∑ j : Fin r → Fin m₀, ((cellX j).card : ℝ) * (badY j).card) := by
    have haux := Real.sum_sqrt_mul_sqrt_le (univ : Finset (Fin r → Fin m₀))
      (f := fun _ => (1 : ℝ)) (g := fun j => ((cellX j).card : ℝ) * (badY j).card)
      (fun _ => zero_le_one) (fun _ => by positivity)
    simp only [Real.sqrt_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at haux
    rwa [Real.sqrt_mul (by positivity)]
  have hpow_le : (m₀ : ℝ) ^ r ≤ (m₀ : ℝ) ^ d :=
    pow_le_pow_right₀ (by exact_mod_cast hm₀) hr_le
  have h3 : √((m₀ : ℝ) ^ r * ∑ j : Fin r → Fin m₀, ((cellX j).card : ℝ) * (badY j).card) ≤
      √((m₀ : ℝ) ^ d * (#{p : X × Y | f p.1 p.2 = true} : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul hpow_le hbad_card_sum (sum_nonneg fun _ _ => by positivity)
      (by positivity))
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (hcs.trans h3) hlam))

/-- Approximate-isotropy `δ`-step for `oneSided_sparse_forster_bound`. -/
private theorem oneSided_sparse_forster_step {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) (M : Matrix X Y ℝ)
    {μ lam ε δ : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (hε : 0 < ε) (hδ : 0 < δ)
    (hfalse : ∀ x y, f x y = false → μ ≤ M x y)
    (hspec : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x, ∑ y, p x * M x y * q y| ≤ lam * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2)) :
    let d := signRank f
    let m₀ := Nat.ceil (2 * √(d : ℝ) / ε) + 1
    let Ecard := #{p : X × Y | f p.1 p.2 = true}
    let Spos := ∑ x : X, ∑ y : Y, if f x y = true then max 0 (M x y) else 0
    (Fintype.card Y : ℝ) * μ ≤ ((d : ℝ) / Fintype.card X + δ) *
      (lam * √((Fintype.card X : ℝ) * Fintype.card Y) + ε * Spos +
        lam * √((m₀ : ℝ) ^ d * (Ecard : ℝ)) + μ * (Ecard : ℝ)) := by
  classical
  intro d m₀ Ecard Spos
  have hm₀_pos : 0 < m₀ := Nat.succ_pos _
  obtain ⟨r, hr_le, a, b, ha, hb, hsign, hspread⟩ := exists_isotropic_unit_vectors f hδ
  set R : ℝ := (d : ℝ) / Fintype.card X + δ
  have hR0 : 0 < R := by
    have : (0 : ℝ) ≤ (d : ℝ) / Fintype.card X := by positivity
    linarith
  have hm₀_ge : 2 * √(r : ℝ) ≤ ε * (m₀ : ℝ) := by
    have h1 : 2 * √(r : ℝ) / ε ≤ 2 * √(d : ℝ) / ε :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.2 hr_le)) zero_le_two) hε.le
    have h2 : 2 * √(d : ℝ) / ε ≤ (m₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    linarith [(div_le_iff₀ hε).1 (h1.trans h2)]
  let cellX : (Fin r → Fin m₀) → Finset X :=
    fun j => univ.filter fun x => gridColor hm₀_pos (a x) = j
  let badY : (Fin r → Fin m₀) → Finset Y :=
    fun j => univ.filter fun y => ∀ x ∈ cellX j, f x y = true
  have hcellX : ∀ j x, x ∈ cellX j ↔ gridColor hm₀_pos (a x) = j := fun j x => by
    simp only [cellX, mem_filter, mem_univ, true_and]
  have hbadY : ∀ j y, y ∈ badY j ↔ ∀ x ∈ cellX j, f x y = true := fun j y => by
    simp only [badY, mem_filter, mem_univ, true_and]
  have hnonbad_lb := nonbad_sum_lower f M hm₀_pos hμ hε hm₀_ge hfalse a b ha hb hsign hspread
    cellX badY hcellX hbadY
  have htotal_split : (∑ x : X, ∑ y : Y, M x y * ⟪a x, b y⟫) =
      (∑ x : X, ∑ y : Y,
        if y ∈ badY (gridColor hm₀_pos (a x)) then (0 : ℝ) else M x y * ⟪a x, b y⟫) +
        ∑ j : Fin r → Fin m₀, ∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫ := by
    rw [bad_fiber_sum_eq (fun x => gridColor hm₀_pos (a x)) badY (fun x y => M x y * ⟪a x, b y⟫)]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  have htotal_ub : ∑ x : X, ∑ y : Y, M x y * ⟪a x, b y⟫ ≤
      lam * √((Fintype.card X : ℝ) * Fintype.card Y) := by
    have h1 := (le_abs_self _).trans (abs_sum_rect_inner_le M hlam hspec a b ha hb univ univ)
    simp only [card_univ] at h1
    rwa [Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc]
  have hbad_ub := bad_rect_sum_lower_bound f M hm₀_pos hr_le hlam hspec a b ha hb
    cellX badY (fun _ => rfl) hbadY
  have hcomb : (Fintype.card Y : ℝ) * μ / R ≤
      lam * √((Fintype.card X : ℝ) * Fintype.card Y) + ε * Spos +
        lam * √((m₀ : ℝ) ^ d * (Ecard : ℝ)) + μ * (Ecard : ℝ) := by
    have : (Fintype.card Y : ℝ) * (μ / R) = (Fintype.card Y : ℝ) * μ / R := by ring
    linarith [hnonbad_lb, htotal_split, htotal_ub, hbad_ub]
  linarith [(div_le_iff₀ hR0).1 hcomb]

/-- **One-sided sparse Forster sign-rank bound (bilinear form).**
Let `f : X → Y → Bool`, let `E = {(x, y) | f x y = true}` be the sparse `-1` set of
`signMatrix ℝ f`, and let `M : Matrix X Y ℝ` satisfy the bilinear spectral bound `lam` and the
**one-sided** margin condition `μ ≤ M x y` on all dense `+1` entries `f x y = false` (with no
sign condition on `E`). Then for every `ε > 0`, with `d = signRank f` and
`m₀ = ⌈2 √d / ε⌉ + 1`:
```
μ * |X| * |Y| ≤
  d * (lam * √(|X| * |Y|) +
       ε * ∑_{(x, y) ∈ E} max 0 (M x y) +
       lam * √(m₀ ^ d * |E|) +
       μ * |E|).
```
When `|E|` is small compared to `m₀ ^ (-d)` and `ε` cancels the positive `ℓ¹` mass of `M` on `E`,
this beats the margin-complexity barrier of two-sided Forster bounds and yields exponential
sign-rank lower bounds for `OR`-compositions. -/
theorem oneSided_sparse_forster_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (M : Matrix X Y ℝ) {μ lam ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 < ε)
    (hfalse : ∀ x y, f x y = false → μ ≤ M x y)
    (hspec : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x, ∑ y, p x * M x y * q y| ≤ lam * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2)) :
    μ * (Fintype.card X : ℝ) * Fintype.card Y ≤
      (signRank f : ℝ) *
        (lam * √(Fintype.card X * Fintype.card Y) +
          ε * (∑ x : X, ∑ y : Y, if f x y = true then max 0 (M x y) else 0) +
          lam * √(((Nat.ceil (2 * √(signRank f : ℝ) / ε) + 1 : ℕ) : ℝ) ^ signRank f *
            (#{p : X × Y | f p.1 p.2 = true} : ℝ)) +
          μ * (#{p : X × Y | f p.1 p.2 = true} : ℝ)) := by
  classical
  set d := signRank f
  set Ecard : ℕ := #{p : X × Y | f p.1 p.2 = true}
  set Spos : ℝ := ∑ x : X, ∑ y : Y, if f x y = true then max 0 (M x y) else 0
  set m₀ : ℕ := Nat.ceil (2 * √(d : ℝ) / ε) + 1
  have hSpos_nonneg : 0 ≤ Spos :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => by
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
  rcases isEmpty_or_nonempty X with hX | hXne
  · have hd0 : d = 0 := Nat.le_zero.1 ((signRank_le_card_left f).trans_eq Fintype.card_eq_zero)
    simp only [Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_mul, hd0, le_refl]
  rcases isEmpty_or_nonempty Y with hY | hYne
  · have hd0 : d = 0 := Nat.le_zero.1 ((signRank_le_card_right f).trans_eq Fintype.card_eq_zero)
    simp only [Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_mul, hd0, le_refl]
  have hm : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hlam : 0 ≤ lam := by
    have h := (abs_nonneg _).trans (hspec (fun _ => 1) (fun _ => 1))
    simp only [one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
    have hprod : 0 < √(Fintype.card X : ℝ) * √(Fintype.card Y : ℝ) :=
      mul_pos (Real.sqrt_pos.2 hm) (Real.sqrt_pos.2 hn)
    exact nonneg_of_mul_nonneg_left (by rwa [mul_assoc] at h) hprod
  set K : ℝ := lam * √((Fintype.card X : ℝ) * Fintype.card Y) + ε * Spos +
    lam * √((m₀ : ℝ) ^ d * (Ecard : ℝ)) + μ * (Ecard : ℝ)
  have hK0 : 0 ≤ K := by positivity
  exact mul_card_mul_card_le_of_forall_pos (Y := Y) hK0 fun δ hδ =>
    oneSided_sparse_forster_step f M hμ hlam hε hδ hfalse hspec

open scoped Matrix.Norms.L2Operator in
/-- **One-sided sparse Forster sign-rank bound (`L2Operator` spectral-norm form).** -/
theorem oneSided_sparse_forster_l2_opNorm {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y → Bool) (M : Matrix X Y ℝ) {μ ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 < ε)
    (hfalse : ∀ x y, f x y = false → μ ≤ M x y) :
    μ * (Fintype.card X : ℝ) * Fintype.card Y ≤
      (signRank f : ℝ) *
        (‖M‖ * √(Fintype.card X * Fintype.card Y) +
          ε * (∑ x : X, ∑ y : Y, if f x y = true then max 0 (M x y) else 0) +
          ‖M‖ * √(((Nat.ceil (2 * √(signRank f : ℝ) / ε) + 1 : ℕ) : ℝ) ^ signRank f *
            (#{p : X × Y | f p.1 p.2 = true} : ℝ)) +
          μ * (#{p : X × Y | f p.1 p.2 = true} : ℝ)) :=
  oneSided_sparse_forster_bound f M hμ hε hfalse (Matrix.abs_sum_mul_le_l2_opNorm M)

end Cslib.Communication
