/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.ParallelRepetition.AnalyticalNorm.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dinur–Steurer Single-Shot Contraction and Tensor-Power Parallel Repetition

This module proves the unconditional single-shot `(2 → (2, ∞))` operator-norm contraction
`‖G‖ ≤ 1 - (1 - λ²) δ² / 256` from spectral expansion `σ₂(B_G) ≤ |λ|` and unsatisfiability
`δ ≤ unsatVal`, and derives unconditional analytical parallel repetition for
`BiRegularProjGame.tensorPow`, following [Dinur and Steurer][DinurSteurer2014].

## Main results

* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.opNorm_le_of_unsatVal_sigma2`: unconditional
  Dinur–Steurer single-shot contraction `‖G‖ ≤ 1 - (1 - λ²) δ² / 256`.
* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.one_sub_unsatVal_tensorPow_le`: unconditional
  analytical parallel repetition on `Cslib.PCP.ConstraintGraph.unsatVal`.

## References

* [I. Dinur, D. Steurer, *Analytical Approach to Parallel Repetition*][DinurSteurer2014]
-/

public section

namespace Cslib.PCP.ParallelRepetition

open Finset
open scoped BigOperators

namespace BiRegularProjGame

noncomputable section

section Contraction

private lemma sqrt_one_sub_le {x : ℝ} (hx1 : x ≤ 1) :
    Real.sqrt (1 - x) ≤ 1 - x / 2 :=
  Real.sqrt_le_iff.mpr ⟨by linarith only [hx1], by
    have h : (1 - x / 2) ^ 2 - (1 - x) = (x / 2) ^ 2 := by ring
    linarith only [h, sq_nonneg (x / 2)]⟩

private lemma sqrt_avg_sq_add_le {U : Type*} [Fintype U] [Nonempty U] (x y : U → ℝ) :
    Real.sqrt ((∑ u : U, (x u + y u) ^ 2) / Fintype.card U) ≤
      Real.sqrt ((∑ u : U, x u ^ 2) / Fintype.card U) +
        Real.sqrt ((∑ u : U, y u ^ 2) / Fintype.card U) := by
  have hU : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hsx : 0 ≤ ∑ u : U, x u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hsy : 0 ≤ ∑ u : U, y u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ∑ u : U, x u * y u ≤
      Real.sqrt ((∑ u : U, x u ^ 2) * (∑ u : U, y u ^ 2)) :=
    Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq univ x y)
  have hsum : ∑ u : U, (x u + y u) ^ 2 =
      (∑ u : U, x u ^ 2) + 2 * (∑ u : U, x u * y u) + (∑ u : U, y u ^ 2) := by
    calc ∑ u : U, (x u + y u) ^ 2
        = ∑ u : U, (x u ^ 2 + 2 * (x u * y u) + y u ^ 2) :=
          sum_congr rfl fun _ _ => by ring
      _ = (∑ u : U, x u ^ 2) + 2 * (∑ u : U, x u * y u) + (∑ u : U, y u ^ 2) := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [add_sq, Real.sq_sqrt (div_nonneg hsx hU.le), Real.sq_sqrt (div_nonneg hsy hU.le),
    mul_assoc 2, ← Real.sqrt_mul (div_nonneg hsx hU.le), div_mul_div_comm, ← sq,
    Real.sqrt_div (mul_nonneg hsx hsy), Real.sqrt_sq hU.le, hsum, add_div, add_div]
  have hterm : 2 * (∑ u : U, x u * y u) / Fintype.card U ≤
      2 * (Real.sqrt ((∑ u : U, x u ^ 2) * (∑ u : U, y u ^ 2)) / Fintype.card U) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcs hU.le) (by norm_num)
  linarith

private lemma avg_sq_sub_const {V : Type*} [Fintype V] [Nonempty V] (w : V → ℝ) (c : ℝ) :
    (∑ v : V, (w v - c) ^ 2) / Fintype.card V =
      (∑ v : V, w v ^ 2) / Fintype.card V - 2 * c * ((∑ v : V, w v) / Fintype.card V) + c ^ 2 := by
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hexp : ∑ v : V, (w v - c) ^ 2 =
      (∑ v : V, w v ^ 2) - 2 * c * (∑ v : V, w v) + Fintype.card V * c ^ 2 := by
    calc ∑ v : V, (w v - c) ^ 2
        = ∑ v : V, (w v ^ 2 - 2 * c * w v + c ^ 2) := sum_congr rfl fun _ _ => by ring
      _ = (∑ v : V, w v ^ 2) - 2 * c * (∑ v : V, w v) + Fintype.card V * c ^ 2 := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [hexp, add_div, sub_div, mul_div_cancel_left₀ _ hVpos.ne', mul_div_assoc]

private lemma rounding_pointwise {V B : Type*} [Fintype B] [Nonempty B] [DecidableEq B]
    {p : V × B → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ v : V, ∑ b : B, p (v, b) ^ 2 ≤ 1) :
    ∃ bStar : V → B, ∀ v : V, ∀ b : B,
      p (v, b) ≤ 1 / Real.sqrt 2 +
        (1 - 1 / Real.sqrt 2) * (if b = bStar v then (1 : ℝ) else 0) := by
  choose bStar _ hbStar using fun v : V => exists_mem_eq_sup' univ_nonempty (fun b : B => p (v, b))
  refine ⟨bStar, fun v b => ?_⟩
  have hθ_pos : (0 : ℝ) < 1 / Real.sqrt 2 := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
  have hθ_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  by_cases h : b = bStar v
  · simp only [h, ↓reduceIte, mul_one, add_sub_cancel]
    have hsq : p (v, bStar v) ^ 2 ≤ 1 :=
      (single_le_sum (fun b' _ => sq_nonneg (p (v, b'))) (mem_univ (bStar v))).trans (hp1 v)
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (hsq.trans_eq (one_pow 2).symm)
  · simp only [h, ↓reduceIte, mul_zero, add_zero]
    have hpair : p (v, b) ^ 2 + p (v, bStar v) ^ 2 ≤ ∑ b' : B, p (v, b') ^ 2 := by
      have hsum := sum_le_sum_of_subset_of_nonneg (subset_univ ({b, bStar v} : Finset B))
        (fun b' _ _ => sq_nonneg (p (v, b')))
      rwa [sum_pair h] at hsum
    have hle_sq : p (v, b) ^ 2 ≤ p (v, bStar v) ^ 2 :=
      pow_le_pow_left₀ (hp0 (v, b)) (hbStar v ▸ le_sup' (fun b' => p (v, b')) (mem_univ b)) 2
    have hsq : p (v, b) ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by linarith [hp1 v, hθ_sq]
    exact le_of_pow_le_pow_left₀ two_ne_zero hθ_pos.le hsq

variable {U V E A B : Type*} [Fintype E] [DecidableEq U] [DecidableEq V]

private lemma avgB_pythagoras (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] (w : V → ℝ) :
    let μ := (∑ v : V, w v) / Fintype.card V
    (∑ u : U, (G.avgB w u) ^ 2) / Fintype.card U =
      μ ^ 2 + (∑ u : U, (G.avgB (fun v => w v - μ) u) ^ 2) / Fintype.card U := by
  have : Nonempty V := G.nonempty_right
  intro μ
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_perp : ∑ v : V, (w v - μ) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hVpos.ne', sub_self]
  have havg_split : ∀ u : U, G.avgB w u = μ + G.avgB (fun v => w v - μ) u := fun u => by
    have : G.avgB w u - G.avgB (fun v => w v - μ) u = G.avgB (fun _ => μ) u := by
      simp only [avgB, ← sub_div, ← sum_sub_distrib, sub_sub_cancel]
    rw [G.avgB_const] at this
    linarith
  have hsum_avg : ∑ u : U, G.avgB (fun v => w v - μ) u = 0 := by
    have h := G.avgB_expect (fun v => w v - μ)
    rw [hsum_perp, zero_div, div_eq_zero_iff] at h
    exact h.resolve_right hUpos.ne'
  have hexp : ∑ u : U, (G.avgB w u) ^ 2 =
      Fintype.card U * μ ^ 2 + 2 * μ * (∑ u : U, G.avgB (fun v => w v - μ) u) +
        ∑ u : U, (G.avgB (fun v => w v - μ) u) ^ 2 := by
    calc ∑ u : U, (G.avgB w u) ^ 2
        = ∑ u : U, (μ ^ 2 + 2 * μ * G.avgB (fun v => w v - μ) u +
            (G.avgB (fun v => w v - μ) u) ^ 2) :=
          sum_congr rfl fun u _ => by rw [havg_split u]; ring
      _ = Fintype.card U * μ ^ 2 + 2 * μ * (∑ u : U, G.avgB (fun v => w v - μ) u) +
            ∑ u : U, (G.avgB (fun v => w v - μ) u) ^ 2 := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [hexp, hsum_avg, mul_zero, add_zero, add_div, mul_div_cancel_left₀ _ hUpos.ne']

private lemma rowNorm_l2Sq_eq_one {V B : Type*} [Fintype V] [Fintype B] {g : V × B → ℝ}
    (hn : norm22Sq g = 1) :
    (∑ v : V, Real.sqrt (∑ b : B, g (v, b) ^ 2) ^ 2) / Fintype.card V = 1 := by
  have hsq : ∀ v, Real.sqrt (∑ b : B, g (v, b) ^ 2) ^ 2 = ∑ b : B, g (v, b) ^ 2 :=
    fun v => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  unfold norm22Sq at hn
  simpa only [hsq] using hn

private lemma case_small_mean (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] {δ lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hspec : G.Sigma2Le lam) {g : V × B → ℝ} (hn : norm22Sq g = 1)
    (hμ : (∑ v : V, Real.sqrt (∑ b : B, g (v, b) ^ 2)) / Fintype.card V ≤ 1 - δ ^ 2 / 128) :
    Real.sqrt (norm2InfSq (G.opT g)) ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
  have : Nonempty V := G.nonempty_right
  let w : V → ℝ := fun v => Real.sqrt (∑ b : B, g (v, b) ^ 2)
  let μ : ℝ := (∑ v : V, w v) / Fintype.card V
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hw2 : (∑ v : V, w v ^ 2) / Fintype.card V = 1 := rowNorm_l2Sq_eq_one hn
  have hμ0 : 0 ≤ μ := div_nonneg (sum_nonneg fun _ _ => Real.sqrt_nonneg _) hVpos.le
  have hμ_le : μ ≤ 1 - δ ^ 2 / 128 := hμ
  have hsum_perp : ∑ v : V, (w v - μ) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hVpos.ne', sub_self]
  have hperp2 : (∑ v : V, (w v - μ) ^ 2) / Fintype.card V = 1 - μ ^ 2 := by
    rw [avg_sq_sub_const w μ, hw2]
    change 1 - 2 * μ * μ + μ ^ 2 = 1 - μ ^ 2
    ring
  have h1ml0 : 0 ≤ 1 - lam ^ 2 :=
    sub_nonneg.mpr ((pow_le_pow_left₀ hlam0 hlam1.le 2).trans_eq (one_pow 2))
  have h1ml1 : 1 - lam ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg lam)
  have hd0 : 0 ≤ δ ^ 2 / 128 := by positivity
  have hd1 : δ ^ 2 / 128 ≤ 1 := by linarith only [hμ0, hμ_le]
  have hnorm_le : norm2InfSq (G.opT g) ≤ 1 - (1 - lam ^ 2) * (δ ^ 2 / 128) := by
    have h1 := G.norm2InfSq_opT_le_avgB_sq g
    have hpyth := G.avgB_pythagoras w
    have h2 := hspec (fun v => w v - μ) hsum_perp
    rw [hperp2] at h2
    have hμsq : μ ^ 2 ≤ μ := by
      rw [sq]
      exact mul_le_of_le_one_left hμ0 (by linarith only [hμ_le, hd0])
    have h1mμ : δ ^ 2 / 128 ≤ 1 - μ ^ 2 := by linarith only [hμ_le, hμsq]
    have hmul := mul_le_mul_of_nonneg_left h1mμ h1ml0
    have hid : μ ^ 2 + lam ^ 2 * (1 - μ ^ 2) = 1 - (1 - lam ^ 2) * (1 - μ ^ 2) := by ring
    linarith only [h1, hpyth, h2, hmul, hid]
  calc Real.sqrt (norm2InfSq (G.opT g))
      ≤ Real.sqrt (1 - (1 - lam ^ 2) * (δ ^ 2 / 128)) := Real.sqrt_le_sqrt hnorm_le
    _ ≤ 1 - (1 - lam ^ 2) * (δ ^ 2 / 128) / 2 :=
        sqrt_one_sub_le ((mul_le_mul h1ml1 hd1 hd0 zero_le_one).trans_eq (one_mul 1))
    _ = 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by ring

private lemma opT_rounding_sq_le (G : BiRegularProjGame U V E A B) [Fintype A] [Nonempty A]
    [DecidableEq B] {p : V × B → ℝ} (hp0 : ∀ x, 0 ≤ p x) (bStar : V → B)
    (hp_bound : ∀ v b, p (v, b) ≤ 1 / Real.sqrt 2 +
      (1 - 1 / Real.sqrt 2) * (if b = bStar v then (1 : ℝ) else 0)) (u : U) :
    (univ.sup' univ_nonempty (G.opT p u)) ^ 2 ≤
      1 / 2 + 1 / 2 *
        univ.sup' univ_nonempty (G.opT (fun x => if x.2 = bStar x.1 then (1 : ℝ) else 0) u) := by
  let θ : ℝ := 1 / Real.sqrt 2
  have hθ_sq : θ ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hθ_le : θ ≤ 1 := div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by norm_num)) (Real.sqrt_nonneg 2)
  let indOp : A → ℝ := G.opT (fun x => if x.2 = bStar x.1 then (1 : ℝ) else 0) u
  let X : ℝ := univ.sup' univ_nonempty indOp
  have hX0 : 0 ≤ X :=
    (G.opT_nonneg (fun _ => by split_ifs <;> norm_num) u (Classical.arbitrary A)).trans
      (le_sup' indOp (mem_univ _))
  have hX1 : X ≤ 1 := sup'_le univ_nonempty _ fun a _ => by
    dsimp only [indOp]
    rw [opT, div_le_one (Nat.cast_pos.mpr G.hpos.1)]
    calc ∑ e ∈ univ.filter (G.src · = u), (if G.π e a = bStar (G.dst e) then (1 : ℝ) else 0)
        ≤ ∑ _e ∈ univ.filter (G.src · = u), (1 : ℝ) :=
          sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = G.dL := by rw [sum_const, G.reg.1 u, nsmul_eq_mul, mul_one]
  have hsup_le : univ.sup' univ_nonempty (G.opT p u) ≤ θ + (1 - θ) * X :=
    sup'_le univ_nonempty _ fun a _ => by
      have hstep : G.opT p u a ≤ G.avgB (fun _ => θ) u + (1 - θ) * indOp a := by
        dsimp only [indOp]
        rw [opT, opT, avgB, ← mul_div_assoc, mul_sum, ← add_div, ← sum_add_distrib]
        exact div_le_div_of_nonneg_right
          (sum_le_sum fun e _ => hp_bound (G.dst e) (G.π e a)) (Nat.cast_nonneg _)
      rw [G.avgB_const] at hstep
      exact hstep.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (le_sup' indOp (mem_univ a)) (by linarith)) θ)
  have h1 : (univ.sup' univ_nonempty (G.opT p u)) ^ 2 ≤ (θ + (1 - θ) * X) ^ 2 :=
    pow_le_pow_left₀ ((G.opT_nonneg hp0 u (Classical.arbitrary A)).trans
      (le_sup' (G.opT p u) (mem_univ _))) hsup_le 2
  have hXsq : X ^ 2 ≤ X := by
    rw [sq]
    exact mul_le_of_le_one_left hX0 hX1
  have h2 : (θ + (1 - θ) * X) ^ 2 = θ ^ 2 + 2 * θ * (1 - θ) * X + (1 - θ) ^ 2 * X ^ 2 := by ring
  have hm := mul_le_mul_of_nonneg_left hXsq (sq_nonneg (1 - θ))
  have hid : θ ^ 2 + 2 * θ * (1 - θ) * X + (1 - θ) ^ 2 * X = 1 / 2 + 1 / 2 * X := by
    linear_combination (1 - X) * hθ_sq
  linarith only [h1, h2, hm, hid]

private lemma norm2InfSq_rounding_le (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype A] [Nonempty A] [Fintype B] {δ : ℝ} (hval : δ ≤ G.toConstraintGraph.unsatVal)
    {p : V × B → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ v : V, ∑ b : B, p (v, b) ^ 2 ≤ 1) :
    norm2InfSq (G.opT p) ≤ 1 - δ / 2 := by
  classical
  have : Nonempty B := G.nonempty_alphabetB
  obtain ⟨bStar, hp_bound⟩ := rounding_pointwise hp0 hp1
  let indOp : U → A → ℝ := G.opT (fun x => if x.2 = bStar x.1 then (1 : ℝ) else 0)
  let X : U → ℝ := fun u => univ.sup' univ_nonempty (indOp u)
  choose aStar _ haStar using fun u : U => exists_mem_eq_sup' univ_nonempty (indOp u)
  have havgX : (∑ u : U, X u) / Fintype.card U ≤ 1 - δ := by
    rw [show (∑ u : U, X u) / Fintype.card U =
        (#(univ.filter fun e => G.π e (aStar (G.src e)) = bStar (G.dst e)) : ℝ) / Fintype.card E
      from by simpa only [X, haStar, indOp] using G.avg_opT_ind_eq_satFrac aStar bStar]
    exact (G.satFrac_le_one_sub_unsatVal aStar bStar).trans (sub_le_sub_left hval 1)
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  calc norm2InfSq (G.opT p)
      ≤ (∑ u : U, (1 / 2 + 1 / 2 * X u)) / Fintype.card U :=
        div_le_div_of_nonneg_right
          (sum_le_sum fun u _ => G.opT_rounding_sq_le hp0 bStar hp_bound u) hUpos.le
    _ = 1 / 2 + 1 / 2 * ((∑ u : U, X u) / Fintype.card U) := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, add_div,
          mul_div_cancel_left₀ _ hUpos.ne', mul_div_assoc]
    _ ≤ 1 / 2 + 1 / 2 * (1 - δ) := by linarith
    _ = 1 - δ / 2 := by ring

private lemma case_large_mean_decomp (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype A] [Nonempty A] [Fintype B] {g : V × B → ℝ} (hg : ∀ x, 0 ≤ g x) :
    let w : V → ℝ := fun v => Real.sqrt (∑ b : B, g (v, b) ^ 2)
    let p : V × B → ℝ := fun x => if w x.1 = 0 then 0 else g x / w x.1
    (∀ x, 0 ≤ p x) ∧ (∀ v, ∑ b : B, p (v, b) ^ 2 ≤ 1) ∧
      Real.sqrt (norm2InfSq (G.opT g)) ≤
        Real.sqrt (norm2InfSq (G.opT p)) +
          Real.sqrt ((∑ u : U, (G.avgB (fun v => |w v - 1|) u) ^ 2) / Fintype.card U) := by
  intro w p
  have hp0 : ∀ x, 0 ≤ p x := fun x => by
    dsimp [p]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hg x) (Real.sqrt_nonneg _)
  have hp1 : ∀ v : V, ∑ b : B, p (v, b) ^ 2 ≤ 1 := fun v => by
    by_cases hw : w v = 0
    · simp [p, hw]
    · simp only [p, hw, ↓reduceIte, div_pow, ← sum_div]
      rw [div_le_one (pow_pos (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw)) 2),
        Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have hp_le_one : ∀ x, p x ≤ 1 := fun ⟨v, b⟩ => by
    have hsq : p (v, b) ^ 2 ≤ 1 :=
      (single_le_sum (fun b' _ => sq_nonneg (p (v, b'))) (mem_univ b)).trans (hp1 v)
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (hsq.trans_eq (one_pow 2).symm)
  have hg_diff : ∀ x : V × B, g x ≤ p x + |w x.1 - 1| := fun ⟨v, b⟩ => by
    by_cases hw : w v = 0
    · have hsum0 : ∑ b' : B, g (v, b') ^ 2 = 0 :=
        (Real.sqrt_eq_zero (sum_nonneg fun _ _ => sq_nonneg _)).mp hw
      have hgb : g (v, b) = 0 := sq_eq_zero_iff.mp
        ((sum_eq_zero_iff_of_nonneg fun b' _ => sq_nonneg (g (v, b'))).mp hsum0 b (mem_univ b))
      simp [p, hw, hgb]
    · have hgw : g (v, b) = w v * p (v, b) := by simp [p, hw, mul_div_cancel₀ _ hw]
      have h2 : (w v - 1) * p (v, b) ≤ |w v - 1| * 1 :=
        mul_le_mul (le_abs_self _) (hp_le_one (v, b)) (hp0 (v, b)) (abs_nonneg _)
      linarith
  have hsup_split : ∀ u : U, univ.sup' univ_nonempty (G.opT g u) ≤
      univ.sup' univ_nonempty (G.opT p u) + G.avgB (fun v => |w v - 1|) u := fun u =>
    sup'_le univ_nonempty _ fun a _ => by
      have hlin : G.opT g u a ≤ G.opT p u a + G.avgB (fun v => |w v - 1|) u := by
        simp only [opT, avgB, ← add_div, ← sum_add_distrib]
        exact div_le_div_of_nonneg_right
          (sum_le_sum fun e _ => hg_diff (G.dst e, G.π e a)) (Nat.cast_nonneg _)
      exact hlin.trans (add_le_add_left (le_sup' (G.opT p u) (mem_univ a)) _)
  refine ⟨hp0, hp1, ?_⟩
  have hle : norm2InfSq (G.opT g) ≤
      (∑ u : U, (univ.sup' univ_nonempty (G.opT p u) +
        G.avgB (fun v => |w v - 1|) u) ^ 2) / Fintype.card U :=
    div_le_div_of_nonneg_right (sum_le_sum fun u _ =>
      pow_le_pow_left₀ ((G.opT_nonneg hg u (Classical.arbitrary A)).trans
        (le_sup' (G.opT g u) (mem_univ _))) (hsup_split u) 2) (Nat.cast_nonneg _)
  exact (Real.sqrt_le_sqrt hle).trans (sqrt_avg_sq_add_le
    (fun u => univ.sup' univ_nonempty (G.opT p u))
    (fun u => G.avgB (fun v => |w v - 1|) u))

private lemma case_large_mean (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] {δ lam : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hval : δ ≤ G.toConstraintGraph.unsatVal)
    {g : V × B → ℝ} (hg : ∀ x, 0 ≤ g x) (hn : norm22Sq g = 1)
    (hμ : 1 - δ ^ 2 / 128 < (∑ v : V, Real.sqrt (∑ b : B, g (v, b) ^ 2)) / Fintype.card V) :
    Real.sqrt (norm2InfSq (G.opT g)) ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
  have : Nonempty V := G.nonempty_right
  let w : V → ℝ := fun v => Real.sqrt (∑ b : B, g (v, b) ^ 2)
  let μ : ℝ := (∑ v : V, w v) / Fintype.card V
  let p : V × B → ℝ := fun x => if w x.1 = 0 then 0 else g x / w x.1
  obtain ⟨hp0, hp1, htri⟩ := G.case_large_mean_decomp hg
  have hp_norm : Real.sqrt (norm2InfSq (G.opT p)) ≤ 1 - δ / 4 := by
    calc Real.sqrt (norm2InfSq (G.opT p))
        ≤ Real.sqrt (1 - δ / 2) := Real.sqrt_le_sqrt (G.norm2InfSq_rounding_le hval hp0 hp1)
      _ ≤ 1 - (δ / 2) / 2 := sqrt_one_sub_le (by linarith)
      _ = 1 - δ / 4 := by ring
  have herr_sq : (∑ v : V, |w v - 1| ^ 2) / Fintype.card V = 2 * (1 - μ) := by
    simp_rw [sq_abs]
    rw [avg_sq_sub_const w 1, rowNorm_l2Sq_eq_one hn]
    change 1 - 2 * 1 * μ + 1 ^ 2 = 2 * (1 - μ)
    ring
  have herr : Real.sqrt ((∑ u : U, (G.avgB (fun v => |w v - 1|) u) ^ 2) / Fintype.card U) ≤
      δ / 8 := by
    have h1 := G.avgB_contraction (fun v => |w v - 1|)
    rw [herr_sq] at h1
    have hμ' : 1 - δ ^ 2 / 128 < μ := hμ
    have h2 : 2 * (1 - μ) ≤ (δ / 8) ^ 2 := by linarith
    calc Real.sqrt ((∑ u : U, (G.avgB (fun v => |w v - 1|) u) ^ 2) / Fintype.card U)
        ≤ Real.sqrt ((δ / 8) ^ 2) := Real.sqrt_le_sqrt (h1.trans h2)
      _ = δ / 8 := Real.sqrt_sq (by linarith)
  have hfinal : 1 - δ / 4 + δ / 8 ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
    have hδsq : δ ^ 2 ≤ δ := by
      rw [sq]
      exact mul_le_of_le_one_left hδ0.le hδ1
    have hprod : (1 - lam ^ 2) * δ ^ 2 ≤ δ :=
      (mul_le_mul_of_nonneg_right (sub_le_self 1 (sq_nonneg lam)) (sq_nonneg δ)).trans
        (by rwa [one_mul])
    linarith only [hprod, hδ0]
  linarith

/-- **Unconditional Dinur–Steurer single-shot contraction**: if `val(G) ≤ 1 - δ` (`0 ≤ δ`) and
`σ₂(B_G) ≤ lam`, then `‖G‖_{2 → (2, ∞)} ≤ 1 - (1 - lam²) δ² / 256`. -/
theorem opNorm_le_of_unsatVal_sigma2 (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] {δ lam : ℝ}
    (hδ0 : 0 ≤ δ) (hval : δ ≤ G.toConstraintGraph.unsatVal) (hspec : G.Sigma2Le lam) :
    G.opNorm ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
  have hδ1 : δ ≤ 1 := hval.trans G.toConstraintGraph.unsatVal_le_one
  rcases eq_or_lt_of_le hδ0 with rfl | hδpos
  · simpa using G.opNorm_le_one
  by_cases hlam : 1 ≤ lam ^ 2
  · have hge : (1 : ℝ) ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
      have hnp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlam) (sq_nonneg δ)
      linarith only [hnp]
    exact G.opNorm_le_one.trans hge
  · have hlamlt : |lam| < 1 := by
      by_contra! h1
      refine hlam ?_
      rw [← sq_abs, ← one_pow 2]
      exact pow_le_pow_left₀ zero_le_one h1 2
    have hspec' : G.Sigma2Le |lam| := fun h hh => by simpa [sq_abs] using hspec h hh
    have hc0 : 0 ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
      have hprod := mul_le_mul (sub_le_self 1 (sq_nonneg lam))
        ((pow_le_pow_left₀ hδ0 hδ1 2).trans_eq (one_pow 2)) (sq_nonneg δ) zero_le_one
      linarith only [hprod, hδ0]
    rw [opNorm]
    refine Real.sqrt_le_iff.mpr ⟨hc0, csSup_le G.opNormSet_nonempty ?_⟩
    rintro _ ⟨g, hg, hn, rfl⟩
    have hsqrt : Real.sqrt (norm2InfSq (G.opT g)) ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
      by_cases hμ : (∑ v : V, Real.sqrt (∑ b : B, g (v, b) ^ 2)) / Fintype.card V ≤ 1 - δ ^ 2 / 128
      · simpa only [sq_abs] using G.case_small_mean (abs_nonneg lam) hlamlt hspec' hn hμ
      · exact G.case_large_mean hδpos hδ1 hval hg hn (lt_of_not_ge hμ)
    calc norm2InfSq (G.opT g)
        = (Real.sqrt (norm2InfSq (G.opT g))) ^ 2 := (Real.sq_sqrt (norm2InfSq_nonneg _)).symm
      _ ≤ (1 - (1 - lam ^ 2) * δ ^ 2 / 256) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2

/-- **Unconditional analytical parallel repetition on `Cslib.PCP.ConstraintGraph.unsatVal`**:
for every bi-regular 2-query projection game `G` (allowing parallel edges) with `0 ≤ δ ≤ unsatVal`
and `σ₂(B_G) ≤ lam`, the `(r + 1)`-fold tensor power has value at most
`(1 - (1 - lam²) δ² / 256)^(r + 1)`. -/
theorem one_sub_unsatVal_tensorPow_le (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Finite A] [Nonempty A] [Finite B] {δ lam : ℝ}
    (hδ0 : 0 ≤ δ) (hval : δ ≤ G.toConstraintGraph.unsatVal) (hspec : G.Sigma2Le lam) (r : ℕ) :
    1 - (G.tensorPow r).toConstraintGraph.unsatVal ≤
      (1 - (1 - lam ^ 2) * δ ^ 2 / 256) ^ (r + 1) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  calc 1 - (G.tensorPow r).toConstraintGraph.unsatVal
      ≤ (G.tensorPow r).opNorm := (G.tensorPow r).one_sub_unsatVal_le_opNorm
    _ = G.opNorm ^ (r + 1) := G.opNorm_tensorPow_eq r
    _ ≤ (1 - (1 - lam ^ 2) * δ ^ 2 / 256) ^ (r + 1) :=
        pow_le_pow_left₀ G.opNorm_nonneg (G.opNorm_le_of_unsatVal_sigma2 hδ0 hval hspec) (r + 1)

end Contraction

end

end BiRegularProjGame

end Cslib.PCP.ParallelRepetition
