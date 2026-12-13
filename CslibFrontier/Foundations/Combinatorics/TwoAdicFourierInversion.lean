/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cosine Fourier Inversion for Signed Integer Empirical Sums

Defines the exact collision probability `twoAdicCollisionProb` of independent signed integer draws
from `{-W, …, W}`, proves the empirical pushforward identity `twoAdicCollisionProb_emp`, and
establishes the cosine Fourier inversion formula `twoAdicCollisionProb_eq_integral` on `[-π, π]`.

## Main definitions

* `Cslib.Combinatorics.twoAdicDelta`, `Cslib.Combinatorics.twoAdicM`: heavy-mode probability
  threshold `1 / (8 * (2 * W + 1))` and sample half-count `⌈600 * W³ * log (100 * W)⌉`.
* `Cslib.Combinatorics.signedInt`: signed integer coefficient (`false ↦ a`, `true ↦ -a`).
* `Cslib.Combinatorics.twoAdicCollisionProb`: exact finite collision probability `Pr[Z = 0]`.
* `Cslib.Combinatorics.empCountWeight`: normalized empirical probability mass function of a map
  `v : α → ℤ` over a nonempty finset `A`.

## Main results

* `Cslib.Combinatorics.empCountWeight_nonneg`, `Cslib.Combinatorics.sum_empCountWeight`:
  probability-weight properties of `empCountWeight`.
* `Cslib.Combinatorics.twoAdicCollisionProb_emp`: equality between the direct product count of
  zero signed sums over `A₁ × A₂` and `twoAdicCollisionProb` under `empCountWeight`.
* `Cslib.Combinatorics.twoAdicCollisionProb_eq_integral`: exact cosine Fourier inversion formula
  on `[-π, π]`.
-/

public section

namespace Cslib.Combinatorics

open Finset Real
open scoped BigOperators

section Definitions

/-- Heavy-value probability threshold `δ = 1 / (8 * (2 * W + 1))`. -/
@[expose] noncomputable def twoAdicDelta (W : ℕ) : ℝ :=
  1 / (8 * (2 * (W : ℝ) + 1))

/-- Sample half-count `M = ⌈600 * W³ * log (100 * W)⌉`. -/
@[expose] noncomputable def twoAdicM (W : ℕ) : ℕ :=
  Nat.ceil (600 * (W : ℝ) ^ 3 * Real.log (100 * (W : ℝ)))

/-- Integer signed summand `a` when `b = false`, and `-a` when `b = true`. -/
@[expose] def signedInt (b : Bool) (a : ℤ) : ℤ :=
  if b then -a else a

/-- Exact collision probability `Pr[Z = 0]` for `m₁` draws from `μ₁` and `m₂` draws from `μ₂` on
`Icc (-W) W` with independent uniform signs. -/
@[expose] noncomputable def twoAdicCollisionProb (μ₁ μ₂ : ℤ → ℝ) (W m₁ m₂ : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ (m₁ + m₂)) *
    ∑ x : Fin m₁ → Icc (-(W : ℤ)) W,
    ∑ y : Fin m₂ → Icc (-(W : ℤ)) W,
      (∏ i : Fin m₁, μ₁ (x i).val) * (∏ j : Fin m₂, μ₂ (y j).val) *
        ∑ σ : Fin m₁ → Bool, ∑ τ : Fin m₂ → Bool,
          if (∑ i, signedInt (σ i) (x i).val) + (∑ j, signedInt (τ j) (y j).val) = 0 then
            (1 : ℝ)
          else 0

/-- Empirical probability weight of `a : ℤ` under `v : α → ℤ` over a nonempty finset `A`. -/
@[expose] noncomputable def empCountWeight {α : Type*} (A : Finset α)
    (v : α → ℤ) (a : ℤ) : ℝ :=
  (#(A.filter fun t => v t = a) : ℝ) / (#A : ℝ)

theorem empCountWeight_nonneg {α : Type*} (A : Finset α) (v : α → ℤ) (a : ℤ) :
    0 ≤ empCountWeight A v a := by
  unfold empCountWeight; positivity

theorem sum_empCountWeight {α : Type*} {A : Finset α} (hA : A.Nonempty)
    {W : ℕ} {v : α → ℤ} (hv : ∀ t ∈ A, v t ∈ Icc (-(W : ℤ)) W) :
    ∑ a ∈ Icc (-(W : ℤ)) W, empCountWeight A v a = 1 := by
  unfold empCountWeight; rw [← sum_div, ← Nat.cast_sum]
  have hpart : ∑ a ∈ Icc (-(W : ℤ)) W, #(A.filter fun t => v t = a) = #A := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact congrArg Finset.card (Finset.filter_true_of_mem hv)
  rw [hpart, div_self (Nat.cast_ne_zero.mpr hA.card_pos.ne')]

end Definitions

section EmpiricalPushforward

private theorem card_filter_eq_card_univ_subtype {α : Type*} (A : Finset α)
    (v : α → ℤ) (c : ℤ) :
    #(A.filter fun t => v t = c) =
      #(open scoped Classical in Finset.univ.filter fun t : A => v t.val = c) := by
  classical
  symm
  refine Finset.card_bij (fun t _ => t.val)
    (fun t ht => Finset.mem_filter.mpr ⟨t.property, (Finset.mem_filter.mp ht).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩)

private theorem sum_fiber_emp_aux {α : Type*} {A : Finset α} (hA : A.Nonempty)
    {W m : ℕ} {v : α → ℤ} (hv : ∀ t ∈ A, v t ∈ Icc (-(W : ℤ)) W)
    (g : (Fin m → ℤ) → ℝ) :
    (∑ x : Fin m → A, g (fun i => v (x i).val)) =
      (#A : ℝ) ^ m * ∑ z : Fin m → Icc (-(W : ℤ)) W,
        (∏ i : Fin m, empCountWeight A v (z i).val) * g (fun i => (z i).val) := by
  classical
  have hpow : (0 : ℝ) < (#A : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hA.card_pos) m
  let f : (Fin m → A) → (Fin m → Icc (-(W : ℤ)) W) := fun x i => ⟨v (x i).val, hv _ (x i).property⟩
  have hlhs : (∑ z : Fin m → Icc (-(W : ℤ)) W,
      (∏ i : Fin m, (#(A.filter fun t => v t = (z i).val) : ℝ)) * g (fun i => (z i).val)) =
      ∑ x : Fin m → A, g (fun i => v (x i).val) := by
    rw [← Finset.sum_fiberwise Finset.univ f fun x => g (fun i => v (x i).val)]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hcongr : ∑ x ∈ Finset.univ.filter (fun x => f x = z), g (fun i => v (x i).val) =
        (#(Finset.univ.filter (fun x => f x = z)) : ℝ) * g (fun i => (z i).val) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : (fun i => v (x i).val) = fun i => (z i).val :=
        funext fun i => congrArg (fun p => (p i).val) (Finset.mem_filter.mp hx).2
      rw [hx']
    have hbij : Finset.univ.filter (fun x : Fin m → A => f x = z) =
        Fintype.piFinset fun i : Fin m =>
          Finset.univ.filter fun t : A => v t.val = (z i).val := by
      ext x; simp [Fintype.mem_piFinset, funext_iff, f, Subtype.ext_iff]
    rw [hcongr, hbij, Fintype.card_piFinset, Nat.cast_prod]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; exact card_filter_eq_card_univ_subtype A v (z i).val
  rw [← hlhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hprod : (∏ i : Fin m, empCountWeight A v (z i).val) =
      (∏ i : Fin m, (#(A.filter fun t => v t = (z i).val) : ℝ)) / (#A : ℝ) ^ m := by
    unfold empCountWeight
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, ← mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hpow.ne']

/-- Pushing uniform product draws over finite `A₁ × A₂` forward along `(v₁, v₂)` equals
`twoAdicCollisionProb` under the empirical weights. -/
theorem twoAdicCollisionProb_emp {α₁ α₂ : Type*}
    {A₁ : Finset α₁} {A₂ : Finset α₂} (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty)
    {W m₁ m₂ : ℕ} {v₁ : α₁ → ℤ} {v₂ : α₂ → ℤ}
    (hv₁ : ∀ t ∈ A₁, v₁ t ∈ Icc (-(W : ℤ)) W) (hv₂ : ∀ t ∈ A₂, v₂ t ∈ Icc (-(W : ℤ)) W) :
    (∑ x : Fin m₁ → A₁, ∑ y : Fin m₂ → A₂, ∑ σ : Fin m₁ → Bool, ∑ τ : Fin m₂ → Bool,
        if (∑ i, signedInt (σ i) (v₁ (x i).val)) +
            (∑ j, signedInt (τ j) (v₂ (y j).val)) = 0 then (1 : ℝ) else 0) /
      ((#A₁ : ℝ) ^ m₁ * (#A₂ : ℝ) ^ m₂ * (2 : ℝ) ^ (m₁ + m₂)) =
      twoAdicCollisionProb (empCountWeight A₁ v₁) (empCountWeight A₂ v₂) W m₁ m₂ := by
  have hA₁p : (0 : ℝ) < (#A₁ : ℝ) ^ m₁ := pow_pos (Nat.cast_pos.mpr hA₁.card_pos) m₁
  have hA₂p : (0 : ℝ) < (#A₂ : ℝ) ^ m₂ := pow_pos (Nat.cast_pos.mpr hA₂.card_pos) m₂
  let H (u₁ : Fin m₁ → ℤ) (u₂ : Fin m₂ → ℤ) : ℝ :=
    ∑ σ : Fin m₁ → Bool, ∑ τ : Fin m₂ → Bool,
      if (∑ i, signedInt (σ i) (u₁ i)) + (∑ j, signedInt (τ j) (u₂ j)) = 0 then (1 : ℝ) else 0
  have hstep₁ : ∑ x : Fin m₁ → A₁, ∑ y : Fin m₂ → A₂, H (fun i => v₁ (x i).val)
      (fun j => v₂ (y j).val) =
      ∑ x : Fin m₁ → A₁, (#A₂ : ℝ) ^ m₂ * ∑ z₂ : Fin m₂ → Icc (-(W : ℤ)) W,
        (∏ j : Fin m₂, empCountWeight A₂ v₂ (z₂ j).val) *
          H (fun i => v₁ (x i).val) (fun j => (z₂ j).val) :=
    Finset.sum_congr rfl fun x _ => sum_fiber_emp_aux hA₂ hv₂ fun u₂ => H (fun i => v₁ (x i).val) u₂
  have hstep₂ : (∑ x : Fin m₁ → A₁, ∑ z₂ : Fin m₂ → Icc (-(W : ℤ)) W,
        (∏ j : Fin m₂, empCountWeight A₂ v₂ (z₂ j).val) *
          H (fun i => v₁ (x i).val) (fun j => (z₂ j).val)) =
      (#A₁ : ℝ) ^ m₁ * ∑ z₁ : Fin m₁ → Icc (-(W : ℤ)) W,
        (∏ i : Fin m₁, empCountWeight A₁ v₁ (z₁ i).val) *
          ∑ z₂ : Fin m₂ → Icc (-(W : ℤ)) W, (∏ j : Fin m₂, empCountWeight A₂ v₂ (z₂ j).val) *
            H (fun i => (z₁ i).val) (fun j => (z₂ j).val) :=
    sum_fiber_emp_aux hA₁ hv₁ fun u₁ =>
      ∑ z₂ : Fin m₂ → Icc (-(W : ℤ)) W,
        (∏ j : Fin m₂, empCountWeight A₂ v₂ (z₂ j).val) * H u₁ (fun j => (z₂ j).val)
  have hnum : (∑ x : Fin m₁ → A₁, ∑ y : Fin m₂ → A₂, H (fun i => v₁ (x i).val)
      (fun j => v₂ (y j).val)) = (#A₁ : ℝ) ^ m₁ * (#A₂ : ℝ) ^ m₂ *
      ∑ z₁ : Fin m₁ → Icc (-(W : ℤ)) W, ∑ z₂ : Fin m₂ → Icc (-(W : ℤ)) W,
        (∏ i : Fin m₁, empCountWeight A₁ v₁ (z₁ i).val) *
          (∏ j : Fin m₂, empCountWeight A₂ v₂ (z₂ j).val) *
            H (fun i => (z₁ i).val) (fun j => (z₂ j).val) := by
    rw [hstep₁, ← Finset.mul_sum, hstep₂, mul_left_comm, ← mul_assoc]
    refine congrArg _ (Finset.sum_congr rfl fun z₁ _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z₂ _ => (mul_assoc _ _ _).symm
  change (∑ x : Fin m₁ → A₁, ∑ y : Fin m₂ → A₂, H (fun i => v₁ (x i).val)
    (fun j => v₂ (y j).val)) / _ = _
  rw [hnum, twoAdicCollisionProb, one_div]
  simp only [H]
  have hcancel : (#A₁ : ℝ) ^ m₁ * (#A₂ : ℝ) ^ m₂ ≠ 0 := (mul_pos hA₁p hA₂p).ne'
  have h2ne : (2 : ℝ) ^ (m₁ + m₂) ≠ 0 := pow_ne_zero (m₁ + m₂) two_ne_zero
  field_simp [hcancel, h2ne]

end EmpiricalPushforward

section FourierInversion

private theorem integral_finset_sum_cont {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∑ i ∈ s, ∫ θ in a..b, f i θ = ∫ θ in a..b, ∑ i ∈ s, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp_rw [Finset.sum_empty]; rw [intervalIntegral.integral_zero]
  | insert i s hi ih =>
    have hii : IntervalIntegrable (f i) MeasureTheory.volume a b :=
      (hf i (Finset.mem_insert_self i s)).intervalIntegrable a b
    have hf_sub : ∀ j ∈ s, Continuous (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hcont : Continuous fun θ => ∑ j ∈ s, f j θ := by fun_prop
    have hcont_int : IntervalIntegrable (fun θ => ∑ j ∈ s, f j θ) MeasureTheory.volume a b :=
      hcont.intervalIntegrable a b
    have ih' := ih hf_sub
    rw [Finset.sum_insert hi, ih', ← intervalIntegral.integral_add hii hcont_int]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Finset.sum_insert hi]

private theorem integral_cos_int_mul (z : ℤ) :
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.cos (θ * (z : ℝ)) =
      if z = 0 then (1 : ℝ) else 0 := by
  by_cases hz : z = 0
  · subst hz
    rw [show (if (0 : ℤ) = 0 then (1 : ℝ) else 0) = 1 from rfl]
    simp only [Int.cast_zero, mul_zero, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
    field_simp [Real.pi_ne_zero]; ring
  · rw [ite_eq_right_iff.mpr fun h => absurd h hz]
    have hzd : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz
    have hder : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t => Real.sin (t * (z : ℝ)) / (z : ℝ)) (Real.cos (θ * (z : ℝ))) θ :=
      fun θ _ => by
        simpa [mul_one, hzd] using (((hasDerivAt_id' θ).mul_const (z : ℝ)).sin.div_const (z : ℝ))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _)
    have hsin1 : Real.sin (Real.pi * (z : ℝ)) = 0 := by rw [mul_comm]; exact Real.sin_int_mul_pi z
    have hsin2 : Real.sin ((-Real.pi) * (z : ℝ)) = 0 := by
      rw [neg_mul, Real.sin_neg, mul_comm, Real.sin_int_mul_pi z, neg_zero]
    rw [hint, hsin1, hsin2]; simp

private theorem sum_cos_signedInt_add (n : ℕ) (a : Fin n → ℤ) (c θ : ℝ) :
    ∑ σ : Fin n → Bool, Real.cos (c + θ * ∑ i, (signedInt (σ i) (a i) : ℝ)) =
      (2 : ℝ) ^ n * Real.cos c * ∏ i, Real.cos (θ * (a i : ℝ)) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    let split : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun σ => (σ 0, Fin.tail σ)
        left_inv := fun _ => rfl
        right_inv := fun σ => Fin.cons_self_tail σ }
    rw [← Equiv.sum_comp split, Fintype.sum_prod_type]
    have hpair (b : Bool) (σ' : Fin n → Bool) :
        (∑ i : Fin (n + 1), (signedInt (split (b, σ') i) (a i) : ℝ)) =
          (signedInt b (a 0) : ℝ) + ∑ j : Fin n, (signedInt (σ' j) (a j.succ) : ℝ) := by
      rw [Fin.sum_univ_succ]; rfl
    have hinner (b : Bool) :
        ∑ σ' : Fin n → Bool, Real.cos (c + θ * ∑ i, (signedInt (split (b, σ') i) (a i) : ℝ)) =
          (2 : ℝ) ^ n * Real.cos (c + θ * (signedInt b (a 0) : ℝ)) *
            ∏ j : Fin n, Real.cos (θ * (a j.succ : ℝ)) := by
      have hterm (σ' : Fin n → Bool) :
          Real.cos (c + θ * ∑ i, (signedInt (split (b, σ') i) (a i) : ℝ)) =
            Real.cos ((c + θ * (signedInt b (a 0) : ℝ)) +
              θ * ∑ j : Fin n, (signedInt (σ' j) (a j.succ) : ℝ)) := by
        rw [hpair b σ']; ring_nf
      rw [Finset.sum_congr rfl fun σ' _ => hterm σ']
      exact ih (fun j => a j.succ) (c + θ * (signedInt b (a 0) : ℝ))
    simp_rw [hinner, Fintype.sum_bool]
    have hst : (signedInt true (a 0) : ℝ) = -(a 0 : ℝ) := by simp [signedInt]
    have hsf : (signedInt false (a 0) : ℝ) = (a 0 : ℝ) := by simp [signedInt]
    rw [hst, hsf]
    have hcos_sum : Real.cos (c + θ * -(a 0 : ℝ)) + Real.cos (c + θ * (a 0 : ℝ)) =
        2 * Real.cos c * Real.cos (θ * (a 0 : ℝ)) := by
      rw [mul_neg, ← sub_eq_add_neg, Real.cos_sub, Real.cos_add]; ring
    rw [Fin.prod_univ_succ, ← add_mul, ← mul_add, hcos_sum, pow_succ']; ring

private theorem sum_cos_signedInt_pair {m₁ m₂ : ℕ} (a : Fin m₁ → ℤ) (b : Fin m₂ → ℤ) (θ : ℝ) :
    ∑ σ : Fin m₁ → Bool, ∑ τ : Fin m₂ → Bool,
      Real.cos (θ * ((∑ i, signedInt (σ i) (a i)) + (∑ j, signedInt (τ j) (b j) : ℤ) : ℤ)) =
      (2 : ℝ) ^ (m₁ + m₂) * (∏ i, Real.cos (θ * (a i : ℝ))) *
        ∏ j, Real.cos (θ * (b j : ℝ)) := by
  have hcast (σ : Fin m₁ → Bool) (τ : Fin m₂ → Bool) :
      θ * ((∑ i, signedInt (σ i) (a i)) + (∑ j, signedInt (τ j) (b j) : ℤ) : ℤ) =
        (θ * ∑ i, (signedInt (σ i) (a i) : ℝ)) + θ * ∑ j, (signedInt (τ j) (b j) : ℝ) := by
    push_cast; ring
  simp_rw [hcast, sum_cos_signedInt_add m₂ b, ← Finset.sum_mul, ← Finset.mul_sum]
  have h0 := sum_cos_signedInt_add m₁ a 0 θ
  simp only [zero_add, Real.cos_zero, mul_one] at h0
  rw [h0, pow_add]; ring

private theorem sum_prod_weight_cos {W m : ℕ} (μ : ℤ → ℝ) (θ : ℝ) :
    ∑ x : Fin m → Icc (-(W : ℤ)) W,
      (∏ i : Fin m, μ (x i).val) * ∏ i : Fin m, Real.cos (θ * ((x i).val : ℝ)) =
      (∑ a ∈ Icc (-(W : ℤ)) W, μ a * Real.cos (θ * (a : ℝ))) ^ m := by
  classical
  have hprod : ∑ x : Fin m → Icc (-(W : ℤ)) W, ∏ i : Fin m, μ (x i).val *
      Real.cos (θ * ((x i).val : ℝ)) =
      ∏ i : Fin m, ∑ a : Icc (-(W : ℤ)) W, μ a.val * Real.cos (θ * (a.val : ℝ)) := by
    rw [Fintype.prod_sum]
  simp_rw [← Finset.prod_mul_distrib, hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_coe_sort (Icc (-(W : ℤ)) W) fun a => μ a * Real.cos (θ * (a : ℝ))]

private lemma twoAdicCollisionProb_sign_integral {W m₁ m₂ : ℕ}
    (x : Fin m₁ → Icc (-(W : ℤ)) W) (y : Fin m₂ → Icc (-(W : ℤ)) W) :
    (∑ σ : Fin m₁ → Bool, ∑ τ : Fin m₂ → Bool,
      if (∑ i, signedInt (σ i) (x i).val) + (∑ j, signedInt (τ j) (y j).val) = 0 then
        (1 : ℝ)
      else 0) = (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
        (2 : ℝ) ^ (m₁ + m₂) * (∏ i, Real.cos (θ * ((x i).val : ℝ))) *
          ∏ j, Real.cos (θ * ((y j).val : ℝ)) := by
  have hrew : (∑ σ : Fin m₁ → Bool, ∑ τ : Fin m₂ → Bool,
      if (∑ i, signedInt (σ i) (x i).val) + (∑ j, signedInt (τ j) (y j).val) = 0 then
        (1 : ℝ)
      else 0) = ∑ σ : Fin m₁ → Bool, ∑ τ : Fin m₂ → Bool,
        (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
          Real.cos (θ * (((∑ i, signedInt (σ i) (x i).val) +
            (∑ j, signedInt (τ j) (y j).val) : ℤ) : ℝ)) :=
    Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ =>
      (integral_cos_int_mul _).symm
  rw [hrew]; simp_rw [← Finset.mul_sum]; congr 1
  have hinner_sum (σ : Fin m₁ → Bool) :
      (∑ τ : Fin m₂ → Bool, ∫ θ in (-Real.pi)..Real.pi, Real.cos (θ * (((∑ i,
        signedInt (σ i) (x i).val) + (∑ j, signedInt (τ j) (y j).val) : ℤ) : ℝ))) =
        ∫ θ in (-Real.pi)..Real.pi, ∑ τ : Fin m₂ → Bool, Real.cos (θ * (((∑ i,
          signedInt (σ i) (x i).val) + (∑ j, signedInt (τ j) (y j).val) : ℤ) : ℝ)) :=
    integral_finset_sum_cont _ _ _ _ fun τ _ => by fun_prop
  have hcont_σ (σ : Fin m₁ → Bool) : Continuous fun θ : ℝ => ∑ τ : Fin m₂ → Bool,
      Real.cos (θ * (((∑ i, signedInt (σ i) (x i).val) +
        (∑ j, signedInt (τ j) (y j).val) : ℤ) : ℝ)) := by fun_prop
  simp_rw [hinner_sum]
  rw [integral_finset_sum_cont _ _ _ _ fun σ _ => hcont_σ σ]
  refine intervalIntegral.integral_congr fun θ _ => ?_; exact sum_cos_signedInt_pair _ _ θ

private lemma twoAdicCollisionProb_eq_integral_outer (μ₁ μ₂ : ℤ → ℝ) (W m₁ m₂ : ℕ) :
    twoAdicCollisionProb μ₁ μ₂ W m₁ m₂ = (1 / (2 * Real.pi)) *
      ∑ x : Fin m₁ → Icc (-(W : ℤ)) W, ∑ y : Fin m₂ → Icc (-(W : ℤ)) W,
        ∫ θ in (-Real.pi)..Real.pi,
          ((∏ i : Fin m₁, μ₁ (x i).val) * ∏ i, Real.cos (θ * ((x i).val : ℝ))) *
          ((∏ j : Fin m₂, μ₂ (y j).val) * ∏ j, Real.cos (θ * ((y j).val : ℝ))) := by
  rw [twoAdicCollisionProb]
  have hterm (x : Fin m₁ → Icc (-(W : ℤ)) W) (y : Fin m₂ → Icc (-(W : ℤ)) W) :
      ((∏ i : Fin m₁, μ₁ (x i).val) * (∏ j : Fin m₂, μ₂ (y j).val) *
        ∑ σ : Fin m₁ → Bool, ∑ τ : Fin m₂ → Bool,
          if (∑ i, signedInt (σ i) (x i).val) + (∑ j, signedInt (τ j) (y j).val) = 0 then
            (1 : ℝ)
          else 0) =
        ((1 / (2 * Real.pi)) * (2 : ℝ) ^ (m₁ + m₂)) *
          ∫ θ in (-Real.pi)..Real.pi,
            ((∏ i : Fin m₁, μ₁ (x i).val) * ∏ i, Real.cos (θ * ((x i).val : ℝ))) *
            ((∏ j : Fin m₂, μ₂ (y j).val) * ∏ j, Real.cos (θ * ((y j).val : ℝ))) := by
    rw [twoAdicCollisionProb_sign_integral x y]
    calc ((∏ i : Fin m₁, μ₁ (x i).val) * (∏ j : Fin m₂, μ₂ (y j).val)) *
            ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
              (2 : ℝ) ^ (m₁ + m₂) * (∏ i, Real.cos (θ * ((x i).val : ℝ))) *
                ∏ j, Real.cos (θ * ((y j).val : ℝ)))
        = (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
            ((∏ i : Fin m₁, μ₁ (x i).val) * (∏ j : Fin m₂, μ₂ (y j).val)) *
              ((2 : ℝ) ^ (m₁ + m₂) * (∏ i, Real.cos (θ * ((x i).val : ℝ))) *
                ∏ j, Real.cos (θ * ((y j).val : ℝ))) := by
            rw [mul_left_comm _ (1 / (2 * Real.pi)), ← intervalIntegral.integral_const_mul]
      _ = (1 / (2 * Real.pi)) * ((2 : ℝ) ^ (m₁ + m₂) * ∫ θ in (-Real.pi)..Real.pi,
            ((∏ i : Fin m₁, μ₁ (x i).val) * ∏ i, Real.cos (θ * ((x i).val : ℝ))) *
            ((∏ j : Fin m₂, μ₂ (y j).val) * ∏ j, Real.cos (θ * ((y j).val : ℝ)))) := by
            congr 1; rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun θ _ => ?_; ring
      _ = _ := by ring
  have hsum_eq := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => hterm x y
  rw [hsum_eq]; simp_rw [← Finset.mul_sum]; rw [← mul_assoc, ← mul_assoc]
  congr 1; have h2ne : (2 : ℝ) ^ (m₁ + m₂) ≠ 0 := pow_ne_zero (m₁ + m₂) two_ne_zero
  field_simp [h2ne, Real.pi_ne_zero]

/-- **Exact cosine Fourier inversion identity** on `[-π, π]` for `twoAdicCollisionProb`. -/
theorem twoAdicCollisionProb_eq_integral (μ₁ μ₂ : ℤ → ℝ) (W m₁ m₂ : ℕ) :
    twoAdicCollisionProb μ₁ μ₂ W m₁ m₂ =
      (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
        (∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ))) ^ m₁ *
        (∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))) ^ m₂ := by
  rw [twoAdicCollisionProb_eq_integral_outer]; congr 1
  have hinner_y (x : Fin m₁ → Icc (-(W : ℤ)) W) :
      (∑ y : Fin m₂ → Icc (-(W : ℤ)) W, ∫ θ in (-Real.pi)..Real.pi,
        ((∏ i : Fin m₁, μ₁ (x i).val) * ∏ i, Real.cos (θ * ((x i).val : ℝ))) *
        ((∏ j : Fin m₂, μ₂ (y j).val) * ∏ j, Real.cos (θ * ((y j).val : ℝ)))) =
        ∫ θ in (-Real.pi)..Real.pi, ∑ y : Fin m₂ → Icc (-(W : ℤ)) W,
          ((∏ i : Fin m₁, μ₁ (x i).val) * ∏ i, Real.cos (θ * ((x i).val : ℝ))) *
          ((∏ j : Fin m₂, μ₂ (y j).val) * ∏ j, Real.cos (θ * ((y j).val : ℝ))) :=
    integral_finset_sum_cont _ _ _ _ fun y _ => by fun_prop
  have hcont_x (x : Fin m₁ → Icc (-(W : ℤ)) W) : Continuous fun θ : ℝ =>
      ∑ y : Fin m₂ → Icc (-(W : ℤ)) W,
        ((∏ i : Fin m₁, μ₁ (x i).val) * ∏ i, Real.cos (θ * ((x i).val : ℝ))) *
        ((∏ j : Fin m₂, μ₂ (y j).val) * ∏ j, Real.cos (θ * ((y j).val : ℝ))) := by fun_prop
  simp_rw [hinner_y]
  rw [integral_finset_sum_cont _ _ _ _ fun x _ => hcont_x x]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_prod_weight_cos]

end FourierInversion

end Cslib.Combinatorics
