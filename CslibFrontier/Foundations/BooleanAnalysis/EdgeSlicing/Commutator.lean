/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# The commutator inequality of Wang–Zhang (edge slicing), elementary form

Prototype. Lemma 2.1 of Wang–Zhang (arXiv 2612.20555), stated without normalisation and proved by
finite sums over the cube instead of Fourier analysis. For `F` on the cube, an affine form
`L = b + ∑ a_i x_i` and a set `J` of coordinates,
`∑_{i∈J} a_i² C_i² ≤ (∑ L² F²) (4 ∑_{i∈J} E_i + 2 ∑ F²)`,
with `C_i = ∑ F(x) F(x^i)` and `E_i = ¼ ∑ (F(x) - F(x^i))²`.
-/

@[expose] public section

namespace Cslib.EdgeSlicing

open Finset Cslib.BitString

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Flip coordinate `i`. -/
def flip (i : ι) (x : ι → Bool) : ι → Bool := Function.update x i (!x i)

omit [Fintype ι] in
@[simp] theorem flip_apply_self (i : ι) (x : ι → Bool) : flip i x i = !x i := by
  simp [flip]

omit [Fintype ι] in
theorem flip_apply_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) : flip i x j = x j := by
  simp [flip, Function.update_of_ne h]

omit [Fintype ι] in
@[simp] theorem flip_flip (i : ι) (x : ι → Bool) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [flip_apply_ne h]

/-- Flipping a coordinate is a permutation of the cube. -/
def flipPerm (i : ι) : Equiv.Perm (ι → Bool) :=
  ⟨flip i, flip i, flip_flip i, flip_flip i⟩

theorem sum_flip (i : ι) (g : (ι → Bool) → ℝ) : ∑ x, g (flip i x) = ∑ x, g x :=
  Equiv.sum_comp (flipPerm i) g

/-- Affine form in the signs. -/
noncomputable def aff (b : ℝ) (a : ι → ℝ) (x : ι → Bool) : ℝ :=
  b + ∑ k, a k * signVal (x k)

theorem aff_flip (b : ℝ) (a : ι → ℝ) (i : ι) (x : ι → Bool) :
    aff b a (flip i x) = aff b a x - 2 * a i * signVal (x i) := by
  unfold aff
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
  have : ∑ k ∈ univ.erase i, a k * signVal (flip i x k) = ∑ k ∈ univ.erase i, a k * signVal (x k) :=
    sum_congr rfl fun k hk => by rw [flip_apply_ne (ne_of_mem_erase hk)]
  rw [this, flip_apply_self, signVal_not]
  ring

/-- Overlap `C_i = ∑ F(x) F(x^i)`. -/
noncomputable def overlap (i : ι) (F : (ι → Bool) → ℝ) : ℝ := ∑ x, F x * F (flip i x)

/-- Energy `E_i = ¼ ∑ (F(x) - F(x^i))²`. -/
noncomputable def energy (i : ι) (F : (ι → Bool) → ℝ) : ℝ :=
  (1 / 4) * ∑ x, (F x - F (flip i x)) ^ 2

/-- Mass `Z = ∑ F²`. -/
noncomputable def mass (F : (ι → Bool) → ℝ) : ℝ := ∑ x, F x ^ 2

theorem energy_nonneg (i : ι) (F : (ι → Bool) → ℝ) : 0 ≤ energy i F := by
  unfold energy; positivity

theorem mass_nonneg (F : (ι → Bool) → ℝ) : 0 ≤ mass F := by
  unfold mass; positivity

theorem overlap_eq (i : ι) (F : (ι → Bool) → ℝ) : overlap i F = mass F - 2 * energy i F := by
  unfold overlap mass energy
  have h := sum_flip i (fun x => F x ^ 2)
  have : ∑ x, (F x - F (flip i x)) ^ 2
      = ∑ x, F x ^ 2 + ∑ x, F (flip i x) ^ 2 - 2 * ∑ x, F x * F (flip i x) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [this, h]; ring

theorem overlap_le_mass (i : ι) (F : (ι → Bool) → ℝ) : overlap i F ≤ mass F := by
  rw [overlap_eq]; linarith [energy_nonneg i F]

/-- Identity (8): `∑ L F · σ_i F(x^i) = a_i C_i`. -/
theorem sum_aff_mul (b : ℝ) (a : ι → ℝ) (F : (ι → Bool) → ℝ) (i : ι) :
    ∑ x, aff b a x * F x * (signVal (x i) * F (flip i x)) = a i * overlap i F := by
  set S := ∑ x, aff b a x * F x * (signVal (x i) * F (flip i x))
  have h1 : S = ∑ x, aff b a (flip i x) * F (flip i x) * (signVal (flip i x i) * F x) := by
    simp only [S]; rw [← sum_flip i]; simp only [flip_flip]
  have h2 : 2 * S = 2 * (a i * overlap i F) := by
    have : 2 * S = S + S := by ring
    rw [this]
    conv_lhs => arg 2; rw [h1]
    unfold overlap
    rw [← sum_add_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [aff_flip, flip_apply_self, signVal_not]
    have hs := signVal_mul_self (x i)
    linear_combination (2 * a i * F x * F (flip i x)) * hs
  linarith

/-- Off-diagonal vanishing: `∑ σ_i σ_j F(x) F(x^j) = 0` for `i ≠ j`. -/
theorem sum_sign_sign_flip {i j : ι} (hij : i ≠ j) (F : (ι → Bool) → ℝ) :
    ∑ x, signVal (x i) * signVal (x j) * (F x * F (flip j x)) = 0 := by
  set S := ∑ x, signVal (x i) * signVal (x j) * (F x * F (flip j x))
  have h1 : S = ∑ x, signVal (flip j x i) * signVal (flip j x j) * (F (flip j x) * F x) := by
    simp only [S]; rw [← sum_flip j]; simp only [flip_flip]
  have : S = -S := by
    conv_lhs => rw [h1]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [flip_apply_ne hij, flip_apply_self, signVal_not]; ring
  linarith

/-- Even part. -/
noncomputable def evenP (i : ι) (F : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ := (F x + F (flip i x)) / 2

/-- Odd part (times the sign). -/
noncomputable def oddQ (i : ι) (F : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  signVal (x i) * (F x - F (flip i x)) / 2

theorem sum_oddQ_sq (i : ι) (F : (ι → Bool) → ℝ) : ∑ x, oddQ i F x ^ 2 = energy i F := by
  unfold oddQ energy; rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hs := signVal_mul_self (x i)
  linear_combination ((F x - F (flip i x)) ^ 2 / 4) * hs

/-- The pair identity behind `[A, A*] = ∑ u_i² R_i`. -/
theorem sum_pair (i j : ι) (F : (ι → Bool) → ℝ) :
    ∑ x, (signVal (x i) * evenP i F x * (signVal (x j) * evenP j F x) - oddQ i F x * oddQ j F x)
      = if i = j then overlap i F else 0 := by
  split_ifs with h
  · subst h
    unfold overlap
    refine sum_congr rfl fun x _ => ?_
    unfold evenP oddQ
    have hs := signVal_mul_self (x i)
    linear_combination ((F x + F (flip i x)) ^ 2 / 4 - (F x - F (flip i x)) ^ 2 / 4) * hs
  · have e : ∀ x, signVal (x i) * evenP i F x * (signVal (x j) * evenP j F x)
        - oddQ i F x * oddQ j F x
        = (1 / 2) * (signVal (x i) * signVal (x j) * (F x * F (flip j x)))
          + (1 / 2) * (signVal (x j) * signVal (x i) * (F x * F (flip i x))) := by
      intro x; unfold evenP oddQ; ring
    simp_rw [e]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sign_sign_flip h, sum_sign_sign_flip (Ne.symm h)]
    simp

theorem sum_sq_sum (J : Finset ι) (v : ι → (ι → Bool) → ℝ) :
    ∑ x, (∑ i ∈ J, v i x) ^ 2 = ∑ i ∈ J, ∑ j ∈ J, ∑ x, v i x * v j x := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

/-- **Lemma 2.1 of Wang–Zhang**, unnormalised, with indicator weights on `J`. -/
theorem commutator_ineq (b : ℝ) (a : ι → ℝ) (F : (ι → Bool) → ℝ) (J : Finset ι) :
    ∑ i ∈ J, a i ^ 2 * overlap i F ^ 2
      ≤ (∑ x, aff b a x ^ 2 * F x ^ 2) * (4 * ∑ i ∈ J, energy i F + 2 * mass F) := by
  set u : ι → ℝ := fun i => a i * overlap i F with hu
  set Q := ∑ i ∈ J, a i ^ 2 * overlap i F ^ 2 with hQ
  have hQu : Q = ∑ i ∈ J, u i ^ 2 := sum_congr rfl fun i _ => by simp only [hu]; ring
  set T := ∑ x, aff b a x ^ 2 * F x ^ 2
  set Etot := ∑ i ∈ J, energy i F
  have hE : 0 ≤ Etot := sum_nonneg fun i _ => energy_nonneg i F
  have hZ := mass_nonneg F
  have hT : 0 ≤ T := sum_nonneg fun x _ => by positivity
  have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => by positivity
  -- D, A, A*
  set D : (ι → Bool) → ℝ := fun x => ∑ i ∈ J, u i * (signVal (x i) * F (flip i x))
  set A : (ι → Bool) → ℝ := fun x => ∑ i ∈ J, u i * oddQ i F x
  set As : (ι → Bool) → ℝ := fun x => ∑ i ∈ J, u i * (signVal (x i) * evenP i F x)
  have hD : ∀ x, D x = As x - A x := by
    intro x; simp only [D, A, As]; rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold evenP oddQ
    ring
  -- identity (8)
  have h8 : ∑ x, aff b a x * F x * D x = Q := by
    simp only [D, mul_sum]
    rw [sum_comm, hQu]
    refine sum_congr rfl fun i _ => ?_
    have := sum_aff_mul b a F i
    calc ∑ x, aff b a x * F x * (u i * (signVal (x i) * F (flip i x)))
        = u i * ∑ x, aff b a x * F x * (signVal (x i) * F (flip i x)) := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = u i ^ 2 := by rw [this]; simp [hu]; ring
  -- Cauchy–Schwarz
  have hCS : Q ^ 2 ≤ T * ∑ x, D x ^ 2 := by
    rw [← h8]
    have := sum_mul_sq_le_sq_mul_sq univ (fun x => aff b a x * F x) D
    calc (∑ x, aff b a x * F x * D x) ^ 2 ≤ (∑ x, (aff b a x * F x) ^ 2) * ∑ x, D x ^ 2 := this
      _ = T * ∑ x, D x ^ 2 := by congr 1; exact sum_congr rfl fun x _ => by ring
  -- ‖A‖² ≤ Q · Etot
  have hA : ∑ x, A x ^ 2 ≤ Q * Etot := by
    calc ∑ x, A x ^ 2 ≤ ∑ x, (∑ i ∈ J, u i ^ 2) * ∑ i ∈ J, oddQ i F x ^ 2 :=
          sum_le_sum fun x _ => sum_mul_sq_le_sq_mul_sq J u (fun i => oddQ i F x)
      _ = Q * Etot := by
          rw [← mul_sum, sum_comm, hQu]
          congr 1
          exact sum_congr rfl fun i _ => sum_oddQ_sq i F
  -- ‖A*‖² = ‖A‖² + ∑ u² C
  have hAs : ∑ x, As x ^ 2 = ∑ x, A x ^ 2 + ∑ i ∈ J, u i ^ 2 * overlap i F := by
    simp only [As, A]
    rw [sum_sq_sum, sum_sq_sum, ← sub_eq_iff_eq_add', ← sum_sub_distrib]
    calc ∑ i ∈ J, (∑ j ∈ J, ∑ x, u i * (signVal (x i) * evenP i F x) *
            (u j * (signVal (x j) * evenP j F x))
          - ∑ j ∈ J, ∑ x, u i * oddQ i F x * (u j * oddQ j F x))
        = ∑ i ∈ J, ∑ j ∈ J, u i * u j * (if i = j then overlap i F else 0) := by
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_pair i j F, ← sum_sub_distrib, mul_sum]
          exact sum_congr rfl fun x _ => by ring
      _ = ∑ i ∈ J, u i ^ 2 * overlap i F := by
          refine sum_congr rfl fun i hi => ?_
          simp only [mul_ite, mul_zero]
          rw [sum_ite_eq J i, ite_eq_left_iff.mpr (fun h => absurd hi h)]; ring
  have hCZ : ∑ i ∈ J, u i ^ 2 * overlap i F ≤ Q * mass F := by
    rw [hQu, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (overlap_le_mass i F) (sq_nonneg _)
  have hDsq : ∑ x, D x ^ 2 ≤ Q * (4 * Etot + 2 * mass F) := by
    have : ∑ x, D x ^ 2 ≤ 2 * ∑ x, As x ^ 2 + 2 * ∑ x, A x ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun x _ => by rw [hD]; nlinarith [sq_nonneg (As x + A x)]
    nlinarith [hA, hAs, hCZ]
  -- conclude
  rcases hQ0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : Q ^ 2 ≤ T * (Q * (4 * Etot + 2 * mass F)) :=
      hCS.trans (mul_le_mul_of_nonneg_left hDsq hT)
    nlinarith

end Cslib.EdgeSlicing
