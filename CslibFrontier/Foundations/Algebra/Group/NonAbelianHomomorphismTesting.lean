/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Quantile
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.Collision
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Abelian Group Homomorphism Testing and Self-Correction

This module establishes the Blum–Luby–Rubinfeld multiplicative consistency test and self-correction
inequality for functions between arbitrary (not necessarily abelian) finite groups `G` and `G'`.

1. Using the multiplicative vote `homVote f x y = f (x * y) * (f y)⁻¹`, independent votes agree
   with probability at least `1 - 2 ε`, where `ε` is the uniform multiplicative-test rejection
   probability.
2. Hence every plurality correction `φ` carries vote mass at least `1 - 2 ε`, and for `ε < 1 / 6`
   is a group homomorphism `G →* G'` at normalized Hamming distance `d ≤ 2 ε` from `f`.
3. By three pairwise-disjoint single-disagreement events on `(x, y, x * y)` (using left and right
   cancellation without commutativity), `3 d - 6 d² ≤ ε` holds for every homomorphism `h : G →* G'`.
4. Combining `d ≤ 2 ε` and `3 d - 6 d² ≤ ε` at `ε ≤ 1 / 10` yields `d ≤ 1 / 10`, and uniqueness
   follows because distinct homomorphisms disagree on at least half of `G`.

## Main definitions

* `Cslib.Group.NonAbelianHomomorphismTesting.homTestRejection`: uniform rejection probability
  `Pr_{r₁, r₂}[f (r₁ * r₂) ≠ f r₁ * f r₂]`.
* `Cslib.Group.NonAbelianHomomorphismTesting.homTestAgreement`: uniform agreement probability
  `Pr_{r₁, r₂}[f (r₁ * r₂) = f r₁ * f r₂]`.
* `Cslib.Group.NonAbelianHomomorphismTesting.homVote`: multiplicative vote `f (x * y) * (f y)⁻¹`.
* `Cslib.Group.NonAbelianHomomorphismTesting.IsHomPlurality`: plurality-vote predicate.
* `Cslib.Group.NonAbelianHomomorphismTesting.homCorrection`: bundled homomorphism for `ε < 1 / 6`.

## Main results

* `Cslib.Group.NonAbelianHomomorphismTesting.existsUnique_hom_of_homTestAgreement_ge`:
  if `Pr_{r₁, r₂}[f (r₁ * r₂) = f r₁ * f r₂] ≥ 9 / 10`, there exists a unique homomorphism
  `φ : G →* G'` with `Pr_x[f x ≠ φ x] ≤ 1 / 10`.
* Quadratic rejection bound `3 d - 6 d² ≤ ε` for arbitrary finite groups `G, G'`
  (`three_mul_disagreement_sub_six_sq_le_homTestRejection`).
* `Cslib.Group.NonAbelianHomomorphismTesting.selfCorrection_prob_ge`,
  `Cslib.Group.NonAbelianHomomorphismTesting.selfCorrection_card_ge`: self-correction lower bound
  `Pr_r[f (x * r) * f r⁻¹ = φ x] ≥ 8 / 10`.
-/

public section

namespace Cslib.Group.NonAbelianHomomorphismTesting

open scoped BigOperators
open Finset

section NonAbelianBLR

variable {G G' : Type*} [Group G] [Group G'] [Fintype G]

/-- Uniform rejection probability `Pr_{r₁, r₂ ∈ G}[f (r₁ * r₂) ≠ f r₁ * f r₂]`. -/
noncomputable def homTestRejection (f : G → G') : ℝ :=
  let _ := Classical.decEq G'
  𝔼 p : G × G, if f (p.1 * p.2) ≠ f p.1 * f p.2 then 1 else 0

/-- Uniform agreement probability `Pr_{r₁, r₂ ∈ G}[f (r₁ * r₂) = f r₁ * f r₂]`. -/
noncomputable def homTestAgreement (f : G → G') : ℝ :=
  let _ := Classical.decEq G'
  𝔼 p : G × G, if f (p.1 * p.2) = f p.1 * f p.2 then 1 else 0

/-- Normalized disagreement probability `Pr_{x ∈ G}[f x ≠ g x]`. -/
noncomputable def disagreementProb (f g : G → G') : ℝ :=
  let _ := Classical.decEq G'
  𝔼 x : G, if f x ≠ g x then 1 else 0

/-- Two-query multiplicative self-correction vote `f (x * y) * (f y)⁻¹`. -/
def homVote (f : G → G') (x y : G) : G' :=
  f (x * y) * (f y)⁻¹

/-- A function `φ` is a plurality correction of `f` if at every `x`, `φ x` attains the maximum
number of votes `homVote f x y` over `y ∈ G`. -/
def IsHomPlurality (f : G → G') (φ : G → G') : Prop :=
  let _ := Classical.decEq G'
  ∀ x b, #{y : G | homVote f x y = b} ≤ #{y : G | homVote f x y = φ x}

/-- Agreement and rejection probabilities sum to `1`. -/
theorem homTestAgreement_add_homTestRejection (f : G → G') :
    homTestAgreement f + homTestRejection f = 1 := by
  classical
  unfold homTestAgreement homTestRejection
  rw [← expect_add_distrib]
  have h1 : ∀ p : G × G,
      (if f (p.1 * p.2) = f p.1 * f p.2 then (1 : ℝ) else 0) +
        (if f (p.1 * p.2) ≠ f p.1 * f p.2 then 1 else 0) = 1 := by
    intro p; split_ifs <;> simp_all
  simp_rw [h1]
  exact Fintype.expect_const (1 : ℝ)

/-- Every function on a finite group admits a plurality correction. -/
theorem exists_isHomPlurality (f : G → G') : ∃ φ, IsHomPlurality f φ := by
  classical
  exact Classical.axiomOfChoice fun x ↦
    Fintype.exists_forall_card_filter_le_card_filter (homVote f x)

/-- An actual group homomorphism has zero rejection probability. -/
@[simp]
theorem homTestRejection_hom (f : G →* G') : homTestRejection (f : G → G') = 0 := by
  classical
  simp [homTestRejection, map_mul]

private theorem expect_mul_left (g : G → ℝ) (a : G) :
    (𝔼 x : G, g (a * x)) = 𝔼 x : G, g x :=
  Fintype.expect_equiv (Equiv.mulLeft a) _ _ fun _ ↦ rfl

private theorem expect_mul_right (g : G → ℝ) (a : G) :
    (𝔼 x : G, g (x * a)) = 𝔼 x : G, g x :=
  Fintype.expect_equiv (Equiv.mulRight a) _ _ fun _ ↦ rfl

private theorem expect_inv (g : G → ℝ) :
    (𝔼 x : G, g x⁻¹) = 𝔼 x : G, g x :=
  Fintype.expect_equiv (Equiv.inv G) _ _ fun _ ↦ rfl

private theorem homTestRejection_eq_expect (f : G → G') :
    homTestRejection f =
      let _ := Classical.decEq G'
      𝔼 a : G, 𝔼 b : G, if f (a * b) ≠ f a * f b then (1 : ℝ) else 0 := by
  classical
  exact Fintype.expect_prod_type _

/-- Independent multiplicative votes for `x` collide with probability at least
`1 - 2 * homTestRejection f`. -/
theorem homVote_collision_lower (f : G → G') (x : G) :
    1 - 2 * homTestRejection f ≤
      let _ := Classical.decEq G'
      𝔼 a : G, 𝔼 b : G, if homVote f x a = homVote f x b then (1 : ℝ) else 0 := by
  classical
  let bad (u v : G) : ℝ := if f (u * v) ≠ f u * f v then 1 else 0
  have point (a b : G) :
      1 - bad (x * a) (a⁻¹ * b) - bad a (a⁻¹ * b) ≤
        (if homVote f x a = homVote f x b then (1 : ℝ) else 0) := by
    by_cases h₁ : f ((x * a) * (a⁻¹ * b)) = f (x * a) * f (a⁻¹ * b) <;>
      by_cases h₂ : f (a * (a⁻¹ * b)) = f a * f (a⁻¹ * b) <;>
      by_cases hc : homVote f x a = homVote f x b <;>
      simp only [bad, h₁, h₂, hc, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
      norm_num
    have h1' : f (x * b) = f (x * a) * f (a⁻¹ * b) := by
      simpa [mul_assoc] using h₁
    have h2' : f b = f a * f (a⁻¹ * b) := by
      simpa [mul_assoc] using h₂
    have hinv : f (a⁻¹ * b) = (f a)⁻¹ * f b := by
      rw [h2', inv_mul_cancel_left]
    have heq : f (x * b) * (f b)⁻¹ = f (x * a) * (f a)⁻¹ := by
      rw [h1', hinv, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
    exact hc heq.symm
  have h := expect_le_expect (s := univ) (fun a _ ↦
    expect_le_expect (s := univ) (fun b _ ↦ point a b))
  have h₁ : (𝔼 a : G, 𝔼 b : G, bad (x * a) (a⁻¹ * b)) = homTestRejection f := by
    have hinner (a : G) : (𝔼 b : G, bad (x * a) (a⁻¹ * b)) = 𝔼 b : G, bad (x * a) b :=
      expect_mul_left (bad (x * a)) a⁻¹
    simp_rw [hinner]
    exact (expect_mul_left (fun a ↦ 𝔼 b : G, bad a b) x).trans (homTestRejection_eq_expect f).symm
  have h₂ : (𝔼 a : G, 𝔼 b : G, bad a (a⁻¹ * b)) = homTestRejection f := by
    have hinner (a : G) : (𝔼 b : G, bad a (a⁻¹ * b)) = 𝔼 b : G, bad a b :=
      expect_mul_left (bad a) a⁻¹
    simp_rw [hinner]
    exact (homTestRejection_eq_expect f).symm
  simp only [expect_sub_distrib, Fintype.expect_const, h₁, h₂] at h
  linarith

/-- Every plurality value carries vote probability at least `1 - 2 * homTestRejection f`. -/
theorem homVote_concentration (f : G → G') {φ : G → G'} (hφ : IsHomPlurality f φ) (x : G) :
    1 - 2 * homTestRejection f ≤
      let _ := Classical.decEq G'
      𝔼 y : G, if homVote f x y = φ x then (1 : ℝ) else 0 := by
  classical
  have hc : Cslib.Probability.PMF.collisionProbability
      ((Cslib.Probability.PMF.uniformOfFintype G).map (homVote f x)) =
      𝔼 a : G, 𝔼 b : G, if homVote f x a = homVote f x b then (1 : ℝ) else 0 := by
    rw [Cslib.Probability.PMF.collisionProbability_eq_probability]
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def,
      Cslib.Probability.PMF.toReal_uniformOfFintype_bind_apply,
      Cslib.Probability.PMF.toReal_uniformOfFintype_map_apply,
      decide_eq_true_eq, ← Fintype.expect_boole]
  obtain ⟨b, hb⟩ := Cslib.Probability.PMF.exists_le_toReal_of_le_collisionProbability
    ((Cslib.Probability.PMF.uniformOfFintype G).map (homVote f x))
    (hc.symm ▸ homVote_collision_lower f x)
  rw [Cslib.Probability.PMF.toReal_uniformOfFintype_map_apply, nnratCast_dens] at hb
  rw [Fintype.expect_boole, nnratCast_dens]
  exact hb.trans (div_le_div_of_nonneg_right (by exact_mod_cast hφ x b) (Nat.cast_nonneg _))

/-- Vote disagreement with a plurality correction is at most `2 * homTestRejection f`. -/
theorem homVote_error (f : G → G') {φ : G → G'} (hφ : IsHomPlurality f φ) (x : G) :
    (let _ := Classical.decEq G'
      𝔼 y : G, if φ x ≠ homVote f x y then (1 : ℝ) else 0) ≤ 2 * homTestRejection f := by
  classical
  have h := homVote_concentration f hφ x
  have he : (𝔼 y : G, if φ x ≠ homVote f x y then (1 : ℝ) else 0) =
      1 - 𝔼 y : G, if homVote f x y = φ x then (1 : ℝ) else 0 := by
    rw [← Fintype.expect_const (ι := G) (1 : ℝ), ← expect_sub_distrib]
    exact expect_congr rfl fun y _ ↦ by split_ifs <;> simp_all
  linarith

/-- Below rejection `1 / 6`, every plurality correction is a multiplicative homomorphism. -/
theorem isHomPlurality_mul (f : G → G') {φ : G → G'} (hφ : IsHomPlurality f φ)
    (hε : homTestRejection f < 1 / 6) (x y : G) : φ (x * y) = φ x * φ y := by
  classical
  let e (z r : G) : ℝ := if φ z ≠ homVote f z r then 1 else 0
  have hshift : (𝔼 r : G, e x (y * r)) = 𝔼 r : G, e x r :=
    expect_mul_left (e x) y
  have ht : (𝔼 r : G, (e x (y * r) + e y r + e (x * y) r)) < 1 := by
    rw [expect_add_distrib, expect_add_distrib, hshift]
    dsimp [e]
    linarith [homVote_error f hφ x, homVote_error f hφ y, homVote_error f hφ (x * y)]
  obtain ⟨r, -, hr⟩ := exists_lt_of_expect_lt univ_nonempty ht
  have ⟨hx, hy, hxy⟩ : φ x = homVote f x (y * r) ∧ φ y = homVote f y r ∧
      φ (x * y) = homVote f (x * y) r := by
    dsimp [e] at hr
    split_ifs at hr <;> simp_all
    all_goals norm_num at hr
  rw [hx, hy, hxy, homVote, homVote, homVote, mul_assoc x y r, mul_assoc,
    inv_mul_cancel_left]

/-- The plurality correction bundled as a group homomorphism `G →* G'` for rejection `< 1 / 6`. -/
noncomputable def homCorrection (f : G → G') {φ : G → G'} (hφ : IsHomPlurality f φ)
    (hε : homTestRejection f < 1 / 6) : G →* G' :=
  MonoidHom.mk' φ (isHomPlurality_mul f hφ hε)

/-- Evaluation of `homCorrection` matches the plurality function `φ`. -/
@[simp]
theorem homCorrection_apply (f : G → G') {φ : G → G'} (hφ : IsHomPlurality f φ)
    (hε : homTestRejection f < 1 / 6) (x : G) : homCorrection f hφ hε x = φ x := by
  unfold homCorrection
  rfl

/-- Below rejection `1 / 6`, the plurality correction disagrees with `f` on at most
`2 * homTestRejection f` of `G`. -/
theorem disagreementProb_le_two_mul_homTestRejection (f : G → G') {φ : G → G'}
    (hφ : IsHomPlurality f φ) (hε : homTestRejection f < 1 / 6) :
    disagreementProb f φ ≤ 2 * homTestRejection f := by
  classical
  have point (x : G) :
      (1 / 2 : ℝ) * (if f x ≠ φ x then 1 else 0) ≤
        𝔼 y : G, if f (x * y) ≠ f x * f y then (1 : ℝ) else 0 := by
    by_cases hx : f x = φ x
    · simp only [hx, ne_eq, not_true_eq_false, ite_false, mul_zero]
      exact expect_nonneg fun _ _ ↦ by positivity
    · have hc := homVote_concentration f hφ x
      have hm : (𝔼 y : G, if homVote f x y = φ x then (1 : ℝ) else 0) ≤
          𝔼 y : G, if f (x * y) ≠ f x * f y then (1 : ℝ) else 0 :=
        expect_le_expect fun y _ ↦ by
          by_cases hv : homVote f x y = φ x
          · have hn : f (x * y) ≠ f x * f y := fun he ↦
              hx (by rw [← hv, homVote, he, mul_inv_cancel_right])
            simp [hv, hn]
          · simp only [hv, ite_false]
            positivity
      simp only [hx, ne_eq, not_false_eq_true, ite_true, mul_one]
      linarith
  have h := expect_le_expect (s := univ) fun x _ ↦ point x
  rw [← mul_expect, ← homTestRejection_eq_expect] at h
  change (1 / 2 : ℝ) * disagreementProb f φ ≤ homTestRejection f at h
  linarith

private theorem disagreement_moments_mul (f : G → G') (h : G →* G') :
    let _ := Classical.decEq G'
    let a : G → ℝ := fun x ↦ if f x ≠ h x then 1 else 0
    let d := disagreementProb f h
    (𝔼 x : G, 𝔼 _y : G, a x) = d ∧
    (𝔼 _x : G, 𝔼 y : G, a y) = d ∧
    (𝔼 x : G, 𝔼 y : G, a (x * y)) = d ∧
    (𝔼 x : G, 𝔼 y : G, a x * a y) = d ^ 2 ∧
    (𝔼 x : G, 𝔼 y : G, a x * a (x * y)) = d ^ 2 ∧
    (𝔼 x : G, 𝔼 y : G, a y * a (x * y)) = d ^ 2 := by
  classical
  intro _ a d
  have hd : (𝔼 x : G, a x) = d := rfl
  refine ⟨by simpa only [Fintype.expect_const] using hd,
    by simpa only [Fintype.expect_const] using hd,
    by simp_rw [expect_mul_left, Fintype.expect_const, hd],
    by simp_rw [← mul_expect, ← expect_mul, hd, ← sq],
    by simp_rw [← mul_expect, expect_mul_left, ← expect_mul, hd, ← sq], ?_⟩
  rw [expect_comm]
  simp_rw [← mul_expect, expect_mul_right, ← expect_mul, hd, ← sq]

/-- Unconditional quadratic lower bound `3 d - 6 d² ≤ homTestRejection f` for any homomorphism
`h : G →* G'` between finite groups (not necessarily abelian). -/
theorem three_mul_disagreement_sub_six_sq_le_homTestRejection (f : G → G') (h : G →* G') :
    let d := disagreementProb f h
    3 * d - 6 * d ^ 2 ≤ homTestRejection f := by
  classical
  dsimp only
  let a : G → ℝ := fun x ↦ if f x ≠ h x then 1 else 0
  let p1 := fun x y ↦ if f x ≠ h x ∧ f y = h y ∧ f (x * y) = h (x * y) then (1 : ℝ) else 0
  let p2 := fun x y ↦ if f x = h x ∧ f y ≠ h y ∧ f (x * y) = h (x * y) then (1 : ℝ) else 0
  let p3 := fun x y ↦ if f x = h x ∧ f y = h y ∧ f (x * y) ≠ h (x * y) then (1 : ℝ) else 0
  have hsum_le (x y : G) :
      p1 x y + p2 x y + p3 x y ≤ if f (x * y) ≠ f x * f y then (1 : ℝ) else 0 := by
    have hm := h.map_mul x y
    have hdisj : p1 x y + p2 x y + p3 x y ≤ 1 := by
      dsimp only [p1, p2, p3]
      by_cases hx : f x = h x <;> by_cases hy : f y = h y <;>
        by_cases hxy : f (x * y) = h (x * y) <;>
        simp only [hx, hy, hxy, ne_eq, not_true_eq_false, not_false_eq_true, and_true,
          and_false, ite_true, ite_false, add_zero, zero_add] <;> norm_num
    by_cases hneq : f (x * y) ≠ f x * f y
    · simpa [hneq] using hdisj
    · push Not at hneq
      have h1 : p1 x y = 0 := ite_eq_right fun ⟨hx, hy, hxy⟩ ↦ False.elim <| by
        apply hx
        rw [hy, hxy, hm] at hneq
        exact mul_right_cancel hneq.symm
      have h2 : p2 x y = 0 := ite_eq_right fun ⟨hx, hy, hxy⟩ ↦ False.elim <| by
        apply hy
        rw [hx, hxy, hm] at hneq
        exact mul_left_cancel hneq.symm
      have h3 : p3 x y = 0 := ite_eq_right fun ⟨hx, hy, hxy⟩ ↦ False.elim <| by
        apply hxy
        rw [hneq, hx, hy, hm]
      simp [hneq, h1, h2, h3]
  have hp1 (x y : G) : a x - a x * a y - a x * a (x * y) ≤ p1 x y := by
    dsimp only [a, p1]
    by_cases hx : f x = h x <;> by_cases hy : f y = h y <;> by_cases hxy : f (x * y) = h (x * y) <;>
      simp_all
  have hp2 (x y : G) : a y - a x * a y - a y * a (x * y) ≤ p2 x y := by
    dsimp only [a, p2]
    by_cases hx : f x = h x <;> by_cases hy : f y = h y <;> by_cases hxy : f (x * y) = h (x * y) <;>
      simp_all
  have hp3 (x y : G) : a (x * y) - a x * a (x * y) - a y * a (x * y) ≤ p3 x y := by
    dsimp only [a, p3]
    by_cases hx : f x = h x <;> by_cases hy : f y = h y <;> by_cases hxy : f (x * y) = h (x * y) <;>
      simp_all
  have hpoint (x y : G) :
      (a x - a x * a y - a x * a (x * y)) +
        (a y - a x * a y - a y * a (x * y)) +
        (a (x * y) - a x * a (x * y) - a y * a (x * y)) ≤
        if f (x * y) ≠ f x * f y then (1 : ℝ) else 0 :=
    le_trans (add_le_add (add_le_add (hp1 x y) (hp2 x y)) (hp3 x y)) (hsum_le x y)
  have hexp := expect_le_expect (s := univ) fun x _ ↦
    expect_le_expect (s := univ) fun y _ ↦ hpoint x y
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := disagreement_moments_mul f h
  simp only [expect_add_distrib, expect_sub_distrib] at hexp
  dsimp only [a] at hexp ha hb hc hab hac hbc
  rw [ha, hb, hc, hab, hac, hbc, ← homTestRejection_eq_expect] at hexp
  linarith

/-- Two distinct group homomorphisms from a finite group `G` disagree on at least half of `G`. -/
theorem half_le_disagreementProb_of_ne {φ₁ φ₂ : G →* G'} (hne : φ₁ ≠ φ₂) :
    (1 / 2 : ℝ) ≤ disagreementProb φ₁ φ₂ := by
  classical
  let E : Subgroup G :=
    { carrier := {x | φ₁ x = φ₂ x}
      mul_mem' := fun {x y} hx hy ↦ by
        change φ₁ (x * y) = φ₂ (x * y)
        change φ₁ x = φ₂ x at hx
        change φ₁ y = φ₂ y at hy
        rw [map_mul, map_mul, hx, hy]
      one_mem' := by change φ₁ 1 = φ₂ 1; simp
      inv_mem' := fun {x} hx ↦ by
        change φ₁ x⁻¹ = φ₂ x⁻¹
        change φ₁ x = φ₂ x at hx
        rw [map_inv, map_inv, hx] }
  have hE_ne_top : E ≠ ⊤ := by
    intro htop
    apply hne
    ext x
    have : x ∈ E := htop ▸ Subgroup.mem_top x
    exact this
  have hidx_gt : 1 < E.index := by
    have hpos : 0 < E.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
    have hne1 : E.index ≠ 1 := fun h ↦ hE_ne_top (Subgroup.index_eq_one.mp h)
    omega
  have hmul := Subgroup.card_mul_index E
  have hcardE : 2 * Nat.card E ≤ Fintype.card G := by
    rw [Nat.card_eq_fintype_card (α := G)] at hmul
    nlinarith
  have hfilter : #{x : G | φ₁ x = φ₂ x} = Nat.card E := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset G)) (fun x ↦ φ₁ x = φ₂ x)
  rw [card_univ, hfilter] at hsplit
  have hne_card : #{x : G | φ₁ x ≠ φ₂ x} = #{x : G | ¬φ₁ x = φ₂ x} := rfl
  have hdis : (Fintype.card G : ℝ) ≤ 2 * (#{x : G | φ₁ x ≠ φ₂ x} : ℝ) := by
    exact_mod_cast (show Fintype.card G ≤ 2 * #{x : G | φ₁ x ≠ φ₂ x} by omega)
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hrew : disagreementProb φ₁ φ₂ = (#{x : G | φ₁ x ≠ φ₂ x} : ℝ) / (Fintype.card G : ℝ) := by
    unfold disagreementProb
    rw [Fintype.expect_boole, nnratCast_dens]
  rw [hrew, div_le_div_iff₀ (by norm_num) hGpos]
  linarith

omit [Group G] [Group G'] in
/-- Triangle inequality for normalized disagreement probability. -/
theorem disagreementProb_triangle (f g h : G → G') :
    disagreementProb f h ≤ disagreementProb f g + disagreementProb g h := by
  classical
  unfold disagreementProb
  rw [← expect_add_distrib]
  refine expect_le_expect fun x _ ↦ ?_
  by_cases h1 : f x = g x <;> by_cases h2 : g x = h x <;> by_cases h3 : f x = h x <;>
    simp_all

omit [Group G] [Group G'] in
/-- Symmetry of normalized disagreement probability. -/
theorem disagreementProb_symm (f g : G → G') :
    disagreementProb f g = disagreementProb g f := by
  classical
  unfold disagreementProb
  exact expect_congr rfl fun x _ ↦ by
    by_cases h : f x = g x
    · simp [h]
    · simp [h, Ne.symm h]

/-- Non-abelian homomorphism testing: if `f : G → G'` between finite
groups satisfies `Pr_{r₁, r₂ ∈ G}[f (r₁ * r₂) = f r₁ * f r₂] ≥ 9 / 10`, then there exists a
unique homomorphism `φ : G →* G'` such that `Pr_{x ∈ G}[f x ≠ φ x] ≤ 1 / 10`. -/
theorem existsUnique_hom_of_homTestAgreement_ge (f : G → G')
    (hagree : (9 / 10 : ℝ) ≤ homTestAgreement f) :
    ∃! φ : G →* G', disagreementProb f φ ≤ 1 / 10 := by
  have hrej : homTestRejection f ≤ 1 / 10 := by
    linarith [homTestAgreement_add_homTestRejection f]
  have hlt : homTestRejection f < 1 / 6 := by linarith
  obtain ⟨ψ, hψ⟩ := exists_isHomPlurality f
  let φ : G →* G' := homCorrection f hψ hlt
  have hφψ : (φ : G → G') = ψ := funext (homCorrection_apply f hψ hlt)
  have hd_le_fifth : disagreementProb f φ ≤ 1 / 5 := by
    rw [hφψ]
    have := disagreementProb_le_two_mul_homTestRejection f hψ hlt
    linarith
  have hquad := three_mul_disagreement_sub_six_sq_le_homTestRejection f φ
  dsimp only at hquad
  have hd_nonneg : 0 ≤ disagreementProb f φ := by
    classical
    exact expect_nonneg fun _ _ ↦ by positivity
  have hd_le_tenth : disagreementProb f φ ≤ 1 / 10 := by
    nlinarith
  refine ⟨φ, hd_le_tenth, fun φ' hφ' ↦ ?_⟩
  by_contra hne
  have hhalf := half_le_disagreementProb_of_ne hne
  have htri := disagreementProb_triangle φ' f φ
  rw [disagreementProb_symm φ' f] at htri
  linarith

/-- Self-correction probability bound: if `φ : G →* G'` satisfies
`Pr_{x ∈ G}[f x ≠ φ x] ≤ 1 / 10`, then for every `x ∈ G`,
`Pr_{r ∈ G}[f (x * r) * f r⁻¹ = φ x] ≥ 8 / 10`. -/
theorem selfCorrection_prob_ge (f : G → G') (φ : G →* G')
    (hclose : disagreementProb f φ ≤ 1 / 10) (x : G) :
    (8 / 10 : ℝ) ≤
      let _ := Classical.decEq G'
      𝔼 r : G, if f (x * r) * f r⁻¹ = φ x then (1 : ℝ) else 0 := by
  classical
  have hpoint (r : G) :
      (1 : ℝ) - (if f (x * r) ≠ φ (x * r) then 1 else 0) -
        (if f r⁻¹ ≠ φ r⁻¹ then 1 else 0) ≤
        if f (x * r) * f r⁻¹ = φ x then 1 else 0 := by
    have hmul : φ (x * r) * φ r⁻¹ = φ x := by
      rw [← map_mul, mul_inv_cancel_right]
    by_cases h1 : f (x * r) = φ (x * r) <;> by_cases h2 : f r⁻¹ = φ r⁻¹ <;>
      by_cases h3 : f (x * r) * f r⁻¹ = φ x <;>
      simp_all
  have hexp := expect_le_expect (s := univ) fun r _ ↦ hpoint r
  simp only [expect_sub_distrib, Fintype.expect_const] at hexp
  have h1 : (𝔼 r : G, if f (x * r) ≠ φ (x * r) then (1 : ℝ) else 0) = disagreementProb f φ :=
    expect_mul_left (fun z ↦ if f z ≠ φ z then (1 : ℝ) else 0) x
  have h2 : (𝔼 r : G, if f r⁻¹ ≠ φ r⁻¹ then (1 : ℝ) else 0) = disagreementProb f φ :=
    expect_inv (fun z ↦ if f z ≠ φ z then (1 : ℝ) else 0)
  rw [h1, h2] at hexp
  linarith

/-- Expression of `homTestAgreement` as the ratio of agreeing pairs to `|G × G|`. -/
theorem homTestAgreement_eq_card_div [DecidableEq G'] (f : G → G') :
    homTestAgreement f =
      ((univ.filter fun p : G × G ↦ f (p.1 * p.2) = f p.1 * f p.2).card : ℝ) /
        (Fintype.card (G × G) : ℝ) := by
  have h1 : homTestAgreement f =
      𝔼 p : G × G, if f (p.1 * p.2) = f p.1 * f p.2 then (1 : ℝ) else 0 := by
    unfold homTestAgreement
    exact expect_congr rfl fun p _ ↦ by split_ifs <;> rfl
  rw [h1, Fintype.expect_boole, nnratCast_dens]

/-- Cardinality form of the self-correction bound: if `φ : G →* G'` satisfies
`disagreementProb f φ ≤ 1 / 10`, then for every `x : G`, at least `(8 / 10) * |G|` elements
`r : G` satisfy `f (x * r) * f r⁻¹ = φ x`. -/
theorem selfCorrection_card_ge [DecidableEq G'] (f : G → G') (φ : G →* G')
    (hclose : disagreementProb f φ ≤ 1 / 10) (x : G) :
    (8 / 10 : ℝ) * (Fintype.card G : ℝ) ≤
      ((univ.filter fun r : G ↦ f (x * r) * f r⁻¹ = φ x).card : ℝ) := by
  have hprob := selfCorrection_prob_ge f φ hclose x
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hrew : (let _ := Classical.decEq G'
      𝔼 r : G, if f (x * r) * f r⁻¹ = φ x then (1 : ℝ) else 0) =
      ((univ.filter fun r : G ↦ f (x * r) * f r⁻¹ = φ x).card : ℝ) / (Fintype.card G : ℝ) := by
    have h1 : (let _ := Classical.decEq G'
        𝔼 r : G, if f (x * r) * f r⁻¹ = φ x then (1 : ℝ) else 0) =
        𝔼 r : G, if f (x * r) * f r⁻¹ = φ x then (1 : ℝ) else 0 :=
      expect_congr rfl fun r _ ↦ by split_ifs <;> rfl
    rw [h1, Fintype.expect_boole, nnratCast_dens]
  rw [hrew, le_div_iff₀ hGpos] at hprob
  exact hprob

end NonAbelianBLR

end Cslib.Group.NonAbelianHomomorphismTesting
