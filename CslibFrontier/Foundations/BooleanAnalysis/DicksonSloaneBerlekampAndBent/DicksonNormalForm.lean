/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine Invariants and Walsh Spectrum of Canonical Dickson Normal Forms

This module establishes affine invariance of Hamming weight, polar forms, symplectic radicals, and
Walsh–Hadamard spectra, and evaluates those invariants explicitly on `dicksonNormalForm n h ε c`.

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.dickson_invariants_and_weight`: for any quadratic Boolean
  function `f` affinely equivalent to `dicksonNormalForm n h ε c`, establishes
  `2 * h + Module.finrank (ZMod 2) (polarRadical f hf) = n`, the radical constancy criterion
  `ε = false ↔ ∀ u ∈ polarRadical f hf, f u = f 0`, and the exact Hamming weight formula.

## Implementation notes

* `boolWalshSum_dicksonNormalForm` factors the `2 ^ n`-term Walsh sum through the coordinate
  equivalence `splitDicksonEquiv`, separating the `h` hyperbolic `2`-bit blocks from the `n - 2 * h`
  radical coordinates so the product collapses by `Fintype.prod_sum`.
* Affine transport of Walsh spectra uses the transpose equivalence `dualLinearEquiv L` so
  `boolWalshSum f (dualLinearEquiv L β) = zmod2Sign (b ⬝ᵥ β) * boolWalshSum g β`.
-/

assert_not_exists Real

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

public section

/-! ### Affine invariance of weight, polar radical, and Walsh transform -/

private theorem boolHammingWeight_eq_of_isAffineEquiv {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (h : IsAffineEquiv f g) : boolHammingWeight f = boolHammingWeight g := by
  obtain ⟨L, b, hfg⟩ := h
  let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := L.toEquiv.trans (Equiv.addRight b)
  unfold boolHammingWeight
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, by simpa [e, hfg x] using hx.2⟩
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_filter] at hy ⊢
    refine ⟨mem_univ _, ?_⟩
    have hval := hfg (e.symm y)
    have he : L (e.symm y) + b = y := e.apply_symm_apply y
    rw [he] at hval
    rw [hval]
    exact hy.2

private theorem quadPolarForm_affine {n m : ℕ} {f : (Fin m → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (u v : Fin n → ZMod 2) (s : Fin m → ZMod 2) :
    quadPolarForm (fun x => f (L x + s)) u v = quadPolarForm f (L u) (L v) := by
  have hlin := quadPolarForm_add_left hf (L u) (L v) s
  unfold quadPolarForm at hlin ⊢
  dsimp only
  rw [map_add, map_zero, zero_add]
  have h1 : f (L u + L v + s) + f (L u + s) + f (L v + s) + f s +
      (f (L u + L v) + f (L u) + f (L v) + f 0) + (f s + f s) + (f 0 + f 0) =
      (f (L u + L v + s) + f (L u + L v) + f s + f 0) +
      ((f (L u + s) + f (L u) + f s + f 0) + (f (L v + s) + f (L v) + f s + f 0)) := by ring
  have hzero : f (L u + L v + s) + f (L u + s) + f (L v + s) + f s +
      (f (L u + L v) + f (L u) + f (L v) + f 0) = 0 := by
    have h2 : f (L u + L v + s) + f (L u + s) + f (L v + s) + f s +
        (f (L u + L v) + f (L u) + f (L v) + f 0) + (f s + f s) + (f 0 + f 0) = 0 := by
      rw [h1, hlin, CharTwo.add_self_eq_zero]
    rwa [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero] at h2
  exact CharTwo.add_eq_zero.mp hzero

theorem mem_polarRadical_of_affine {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (hg : boolAlgDeg g ≤ 2)
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2)
    (hfg : ∀ x, f x = g (L x + b)) (u : Fin n → ZMod 2) :
    u ∈ polarRadical f hf ↔ L u ∈ polarRadical g hg := by
  have hpol : ∀ x y, quadPolarForm f x y = quadPolarForm g (L x) (L y) := fun x y => by
    rw [funext hfg]
    exact quadPolarForm_affine hg L.toLinearMap x y b
  constructor
  · intro hu w
    have h := hu (L.symm w)
    rw [hpol, L.apply_symm_apply] at h
    exact h
  · intro hLu v
    rw [hpol]
    exact hLu (L v)

private theorem finrank_polarRadical_eq_of_affine {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (hg : boolAlgDeg g ≤ 2) (h : IsAffineEquiv f g) :
    Module.finrank (ZMod 2) (polarRadical f hf) =
      Module.finrank (ZMod 2) (polarRadical g hg) := by
  obtain ⟨L, b, hfg⟩ := h
  let e : polarRadical f hf ≃ₗ[ZMod 2] polarRadical g hg :=
    { toFun := fun u => ⟨L u.val, (mem_polarRadical_of_affine hf hg L b hfg u.val).mp u.property⟩
      invFun := fun v => ⟨L.symm v.val, by
        rw [mem_polarRadical_of_affine hf hg L b hfg, L.apply_symm_apply]
        exact v.property⟩
      map_add' := fun u₁ u₂ => by
        ext i
        simp
      map_smul' := fun c u => by
        ext i
        simp
      left_inv := fun u => by
        ext i
        simp
      right_inv := fun v => by
        ext i
        simp }
  exact e.finrank_eq

theorem radical_val_eq_of_affine {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (hg : boolAlgDeg g ≤ 2)
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2)
    (hfg : ∀ x, f x = g (L x + b)) {u : Fin n → ZMod 2} (hu : u ∈ polarRadical f hf) :
    f u + f 0 = g (L u) + g 0 := by
  have hLu : L u ∈ polarRadical g hg :=
    (mem_polarRadical_of_affine hf hg L b hfg u).mp hu
  have h0 : quadPolarForm g (L u) b = 0 := hLu b
  unfold quadPolarForm at h0
  rw [hfg u, hfg 0, map_zero, zero_add]
  apply CharTwo.add_eq_zero.mp
  calc g (L u + b) + g b + (g (L u) + g 0)
      = g (L u + b) + g (L u) + g b + g 0 := by ring
    _ = 0 := h0

/-- Transpose of an `𝔽₂`-linear endomorphism with respect to the standard dot product. -/
def dualLinearMap {n : ℕ} (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun β i := dotProduct (L (Pi.single i 1)) β
  map_add' β₁ β₂ := by
    ext i
    simp [dotProduct_add]
  map_smul' c β := by
    ext i
    simp [dotProduct_smul]

theorem dotProduct_dualLinearMap {n : ℕ}
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (x β : Fin n → ZMod 2) :
    dotProduct x (dualLinearMap L β) = dotProduct (L x) β := by
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [hx, map_sum, sum_dotProduct]
  simp [dotProduct, dualLinearMap, Finset.mul_sum, mul_assoc]

/-- Transpose linear equivalence `dualLinearMap L` of an invertible `𝔽₂`-linear map `L`. -/
@[expose] def dualLinearEquiv {n : ℕ} (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun := dualLinearMap L.toLinearMap
  invFun := dualLinearMap L.symm.toLinearMap
  map_add' := (dualLinearMap L.toLinearMap).map_add'
  map_smul' := (dualLinearMap L.toLinearMap).map_smul'
  left_inv β := by
    ext i
    have hl : dotProduct (Pi.single i (1 : ZMod 2))
        (dualLinearMap L.symm.toLinearMap (dualLinearMap L.toLinearMap β)) =
        (dualLinearMap L.symm.toLinearMap (dualLinearMap L.toLinearMap β)) i := by
      simp [dotProduct, Pi.single_apply]
    have hr : dotProduct (Pi.single i (1 : ZMod 2)) β = β i := by
      simp [dotProduct, Pi.single_apply]
    rw [← hl, dotProduct_dualLinearMap L.symm.toLinearMap,
      dotProduct_dualLinearMap L.toLinearMap]
    simp [L.apply_symm_apply, hr]
  right_inv β := by
    ext i
    have hl : dotProduct (Pi.single i (1 : ZMod 2))
        (dualLinearMap L.toLinearMap (dualLinearMap L.symm.toLinearMap β)) =
        (dualLinearMap L.toLinearMap (dualLinearMap L.symm.toLinearMap β)) i := by
      simp [dotProduct, Pi.single_apply]
    have hr : dotProduct (Pi.single i (1 : ZMod 2)) β = β i := by
      simp [dotProduct, Pi.single_apply]
    rw [← hl, dotProduct_dualLinearMap L.toLinearMap,
      dotProduct_dualLinearMap L.symm.toLinearMap]
    simp [L.symm_apply_apply, hr]

theorem boolWalshSum_affine {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2)
    (hfg : ∀ x, f x = g (L x + b)) (β : Fin n → ZMod 2) :
    boolWalshSum f (dualLinearEquiv L β) = zmod2Sign (dotProduct b β) * boolWalshSum g β := by
  let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := L.toEquiv.trans (Equiv.addRight b)
  rw [boolWalshSum_eq_sum_sign, boolWalshSum_eq_sum_sign, Finset.mul_sum]
  rw [← Equiv.sum_comp e fun y => zmod2Sign (dotProduct b β) * zmod2Sign (g y + dotProduct y β)]
  refine sum_congr rfl fun x _ => ?_
  have hdot : dotProduct x (dualLinearEquiv L β) = dotProduct (L x) β :=
    dotProduct_dualLinearMap L.toLinearMap x β
  rw [hfg x, hdot, ← zmod2Sign_add]
  congr 1
  change g (L x + b) + dotProduct (L x) β = dotProduct b β + (g (L x + b) + dotProduct (L x + b) β)
  rw [add_dotProduct]
  calc g (L x + b) + dotProduct (L x) β
      = g (L x + b) + dotProduct (L x) β + (dotProduct b β + dotProduct b β) := by
          rw [CharTwo.add_self_eq_zero, add_zero]
    _ = dotProduct b β + (g (L x + b) + (dotProduct (L x) β + dotProduct b β)) := by ring

/-! ### Degree, polar radical, Walsh spectrum, and weight of `dicksonNormalForm` -/

section CanonicalDickson

variable {n h : ℕ} {ε : Bool} {c : ZMod 2}

theorem boolAlgDeg_dicksonNormalForm_le (n h : ℕ) (ε : Bool) (c : ZMod 2) :
    boolAlgDeg (dicksonNormalForm n h ε c) ≤ 2 := by
  have hsum : boolAlgDeg (fun x : Fin n → ZMod 2 =>
      ∑ i ∈ range h, if hi : 2 * i + 1 < n then
        x ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * x ⟨2 * i + 1, hi⟩
      else 0) ≤ 2 :=
    boolAlgDeg_sum_le (range h) _ fun i _ => by
      by_cases hi : 2 * i + 1 < n
      · simp only [hi, ↓reduceDIte]
        exact (boolAlgDeg_mul_le _ _).trans
          (Nat.add_le_add (boolAlgDeg_coord_le_one _) (boolAlgDeg_coord_le_one _))
      · simp only [hi, ↓reduceDIte]
        rw [boolAlgDeg_const]
        exact Nat.zero_le 2
  have hlin : boolAlgDeg (fun x : Fin n → ZMod 2 =>
      if ε then (if hε : 2 * h < n then x ⟨2 * h, hε⟩ else 0) else 0) ≤ 2 := by
    cases ε
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [boolAlgDeg_const]
      exact Nat.zero_le 2
    · by_cases hε : 2 * h < n
      · simp only [↓reduceIte, hε, ↓reduceDIte]
        exact (boolAlgDeg_coord_le_one _).trans (by omega)
      · simp only [↓reduceIte, hε, ↓reduceDIte]
        rw [boolAlgDeg_const]
        exact Nat.zero_le 2
  refine (boolAlgDeg_add_le _ (fun _ => c)).trans
    (max_le ((boolAlgDeg_add_le _ _).trans (max_le hsum hlin)) ?_)
  rw [boolAlgDeg_const]
  exact Nat.zero_le 2

theorem dicksonNormalForm_succ (hn : 2 ≤ n) (x : Fin n → ZMod 2) :
    dicksonNormalForm n (h + 1) ε c x =
      x ⟨0, by omega⟩ * x ⟨1, by omega⟩ +
      dicksonNormalForm (n - 2) h ε c (fun j => x ⟨j.val + 2, by omega⟩) := by
  unfold dicksonNormalForm
  rw [Finset.sum_range_succ']
  have h01 : 2 * 0 + 1 < n := by omega
  simp only [mul_zero, zero_add, h01, ↓reduceDIte]
  have hsum_shift :
      (∑ i ∈ range h, if hi : 2 * (i + 1) + 1 < n then
        x ⟨2 * (i + 1), Nat.lt_trans (Nat.lt_succ_self (2 * (i + 1))) hi⟩ *
          x ⟨2 * (i + 1) + 1, hi⟩
      else 0) =
      ∑ i ∈ range h, if hi : 2 * i + 1 < n - 2 then
        x ⟨2 * i + 2, by omega⟩ * x ⟨2 * i + 1 + 2, by omega⟩
      else 0 := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : 2 * i + 1 < n - 2
    · have hi' : 2 * (i + 1) + 1 < n := by omega
      simp only [hi, hi', ↓reduceDIte]
      congr 1
    · have hi' : ¬ (2 * (i + 1) + 1 < n) := by omega
      simp [hi, hi']
  have hlin_shift :
      (if ε then if hε : 2 * (h + 1) < n then x ⟨2 * (h + 1), hε⟩ else 0 else 0) =
      (if ε then if hε : 2 * h < n - 2 then x ⟨2 * h + 2, by omega⟩ else 0 else 0) := by
    cases ε
    · rfl
    · by_cases hε : 2 * h < n - 2
      · have hε' : 2 * (h + 1) < n := by omega
        simp only [↓reduceIte, hε, hε', ↓reduceDIte]
        exact congrArg x (Fin.ext (show 2 * (h + 1) = 2 * h + 2 by omega))
      · have hε' : ¬ (2 * (h + 1) < n) := by omega
        simp [hε, hε']
  rw [hsum_shift, hlin_shift]
  ring

private theorem quadPolarForm_dicksonNormalForm (u v : Fin n → ZMod 2) :
    quadPolarForm (dicksonNormalForm n h ε c) u v =
      ∑ i ∈ range h,
        if hi : 2 * i + 1 < n then
          u ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * v ⟨2 * i + 1, hi⟩ +
          u ⟨2 * i + 1, hi⟩ * v ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩
        else 0 := by
  have hdef : dicksonNormalForm n h ε c = fun x =>
      ((∑ i ∈ range h,
          if hi : 2 * i + 1 < n then
            x ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * x ⟨2 * i + 1, hi⟩
          else 0) +
        (if ε then (if hε : 2 * h < n then x ⟨2 * h, hε⟩ else 0) else 0)) + c := rfl
  rw [hdef, quadPolarForm_add, quadPolarForm_const, add_zero, quadPolarForm_add]
  have hlin_zero :
      quadPolarForm (fun x : Fin n → ZMod 2 =>
        if ε then (if hε : 2 * h < n then x ⟨2 * h, hε⟩ else 0) else 0) u v = 0 := by
    cases ε
    · simpa using quadPolarForm_const (0 : ZMod 2) u v
    · by_cases hε : 2 * h < n
      · simp only [↓reduceIte, hε, ↓reduceDIte]
        have hdot : (fun x : Fin n → ZMod 2 => x ⟨2 * h, hε⟩) =
            fun x => dotProduct x (Pi.single ⟨2 * h, hε⟩ 1) := funext fun x => by
          simp [dotProduct, Pi.single_apply]
        rw [hdot, quadPolarForm_dotProduct]
      · simp only [↓reduceIte, hε, ↓reduceDIte]
        exact quadPolarForm_const (0 : ZMod 2) u v
  rw [hlin_zero, add_zero]
  unfold quadPolarForm
  simp only [← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : 2 * i + 1 < n
  · simp only [hi, ↓reduceDIte, Pi.add_apply, Pi.zero_apply, mul_zero, add_zero]
    have hpair : ∀ x₁ x₂ y₁ y₂ : ZMod 2,
        (x₁ + y₁) * (x₂ + y₂) + x₁ * x₂ + y₁ * y₂ = x₁ * y₂ + x₂ * y₁ :=
      fun x₁ x₂ y₁ y₂ => by
        fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> rfl
    exact hpair _ _ _ _
  · simp [hi]

theorem mem_polarRadical_dicksonNormalForm (hh : 2 * h ≤ n) (u : Fin n → ZMod 2) :
    u ∈ polarRadical (dicksonNormalForm n h ε c) (boolAlgDeg_dicksonNormalForm_le n h ε c) ↔
      ∀ j : Fin n, j.val < 2 * h → u j = 0 := by
  constructor
  · intro hu j hj
    let q : ℕ := j.val / 2
    have hq : q < h := by omega
    have hq1 : 2 * q + 1 < n := by omega
    -- Pair `j` with its symplectic partner `2 * q + 1` or `2 * q` to isolate `u j`.
    by_cases hev : j.val % 2 = 0
    · have hj_eq : j = ⟨2 * q, Nat.lt_trans (Nat.lt_succ_self (2 * q)) hq1⟩ :=
        Fin.ext (show j.val = 2 * (j.val / 2) by omega)
      have h0 := hu (Pi.single ⟨2 * q + 1, hq1⟩ 1)
      rw [quadPolarForm_dicksonNormalForm, Finset.sum_eq_single q] at h0
      · simp only [hq1, ↓reduceDIte, Pi.single_apply] at h0
        have hne : (⟨2 * q, Nat.lt_trans (Nat.lt_succ_self (2 * q)) hq1⟩ : Fin n) ≠
            ⟨2 * q + 1, hq1⟩ := Fin.ne_of_val_ne (show 2 * q ≠ 2 * q + 1 by omega)
        simp only [↓reduceIte, mul_one, hne, mul_zero, add_zero] at h0
        rw [hj_eq]
        exact h0
      · intro i hi hne
        have hi_lt : i < h := mem_range.mp hi
        have hi1 : 2 * i + 1 < n := by omega
        simp only [hi1, ↓reduceDIte, Pi.single_apply]
        have h1 : (⟨2 * i + 1, hi1⟩ : Fin n) ≠ ⟨2 * q + 1, hq1⟩ :=
          Fin.ne_of_val_ne (show 2 * i + 1 ≠ 2 * q + 1 by omega)
        have h2 : (⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi1⟩ : Fin n) ≠
            ⟨2 * q + 1, hq1⟩ := Fin.ne_of_val_ne (show 2 * i ≠ 2 * q + 1 by omega)
        simp [h1, h2]
      · intro hnot
        exact absurd (mem_range.mpr hq) hnot
    · have hj_eq : j = ⟨2 * q + 1, hq1⟩ :=
        Fin.ext (show j.val = 2 * (j.val / 2) + 1 by omega)
      have h0 := hu (Pi.single ⟨2 * q, Nat.lt_trans (Nat.lt_succ_self (2 * q)) hq1⟩ 1)
      rw [quadPolarForm_dicksonNormalForm, Finset.sum_eq_single q] at h0
      · simp only [hq1, ↓reduceDIte, Pi.single_apply] at h0
        have hne : (⟨2 * q + 1, hq1⟩ : Fin n) ≠
            ⟨2 * q, Nat.lt_trans (Nat.lt_succ_self (2 * q)) hq1⟩ :=
          Fin.ne_of_val_ne (show 2 * q + 1 ≠ 2 * q by omega)
        simp only [hne, ↓reduceIte, mul_zero, mul_one, zero_add] at h0
        rw [hj_eq]
        exact h0
      · intro i hi hne
        have hi_lt : i < h := mem_range.mp hi
        have hi1 : 2 * i + 1 < n := by omega
        simp only [hi1, ↓reduceDIte, Pi.single_apply]
        have h1 : (⟨2 * i + 1, hi1⟩ : Fin n) ≠
            ⟨2 * q, Nat.lt_trans (Nat.lt_succ_self (2 * q)) hq1⟩ :=
          Fin.ne_of_val_ne (show 2 * i + 1 ≠ 2 * q by omega)
        have h2 : (⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi1⟩ : Fin n) ≠
            ⟨2 * q, Nat.lt_trans (Nat.lt_succ_self (2 * q)) hq1⟩ :=
          Fin.ne_of_val_ne (show 2 * i ≠ 2 * q by omega)
        simp [h1, h2]
      · intro hnot
        exact absurd (mem_range.mpr hq) hnot
  · intro hu v
    rw [quadPolarForm_dicksonNormalForm]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < h := mem_range.mp hi
    have hi1 : 2 * i + 1 < n := by omega
    have h2i1 : 2 * i + 1 < 2 * h := by omega
    simp only [hi1, ↓reduceDIte]
    rw [hu ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi1⟩
      (Nat.mul_lt_mul_of_pos_left hi_lt (by decide)), hu ⟨2 * i + 1, hi1⟩ h2i1]
    simp

theorem finrank_polarRadical_dicksonNormalForm (hh : 2 * h ≤ n) :
    2 * h + Module.finrank (ZMod 2)
        (polarRadical (dicksonNormalForm n h ε c) (boolAlgDeg_dicksonNormalForm_le n h ε c)) =
      n := by
  let e : polarRadical (dicksonNormalForm n h ε c)
      (boolAlgDeg_dicksonNormalForm_le n h ε c) ≃ₗ[ZMod 2]
      (Fin (n - 2 * h) → ZMod 2) :=
    { toFun := fun u k => u.val ⟨2 * h + k.val, by omega⟩
      invFun := fun r => ⟨fun j => if hj : 2 * h ≤ j.val then r ⟨j.val - 2 * h, by omega⟩ else 0,
        (mem_polarRadical_dicksonNormalForm hh _).mpr fun j hj => by
          have hnot : ¬ (2 * h ≤ j.val) := by omega
          simp [hnot]⟩
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl
      left_inv := fun u => by
        ext j
        by_cases hj : 2 * h ≤ j.val
        · simp only [hj, ↓reduceDIte]
          exact congrArg u.val (Fin.ext (show 2 * h + (j.val - 2 * h) = j.val by omega))
        · simp only [hj, ↓reduceDIte]
          exact ((mem_polarRadical_dicksonNormalForm hh u.val).mp u.property j (by omega)).symm
      right_inv := fun r => by
        ext k
        have hk : 2 * h ≤ 2 * h + k.val := by omega
        simp only [hk, ↓reduceDIte]
        exact congrArg r (Fin.ext (show 2 * h + k.val - 2 * h = k.val by omega)) }
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

private theorem radical_const_dicksonNormalForm (hv : ValidDicksonTriple n h ε c) :
    (ε = false ↔
      ∀ u ∈ polarRadical (dicksonNormalForm n h ε c) (boolAlgDeg_dicksonNormalForm_le n h ε c),
        dicksonNormalForm n h ε c u = dicksonNormalForm n h ε c 0) := by
  have hh : 2 * h ≤ n := hv.two_mul_le
  constructor
  · intro hε u hu
    subst hε
    have hu0 := (mem_polarRadical_dicksonNormalForm hh u).mp hu
    unfold dicksonNormalForm
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi_lt : i < h := mem_range.mp hi
    by_cases hi1 : 2 * i + 1 < n
    · simp only [hi1, ↓reduceDIte, Pi.zero_apply, mul_zero]
      rw [hu0 ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi1⟩
        (Nat.mul_lt_mul_of_pos_left hi_lt (by decide)), zero_mul]
    · simp [hi1]
  · intro hall
    cases hε : ε
    · rfl
    · exfalso
      subst hε
      have h2h : 2 * h < n := hv.two_mul_lt
      let u : Fin n → ZMod 2 := Pi.single ⟨2 * h, h2h⟩ 1
      have hu : u ∈ polarRadical (dicksonNormalForm n h true c)
          (boolAlgDeg_dicksonNormalForm_le n h true c) := by
        rw [mem_polarRadical_dicksonNormalForm hh]
        intro j hj
        simp only [u, Pi.single_apply]
        rw [ite_eq_right]
        intro heq
        have := congrArg Fin.val heq
        dsimp at this
        omega
      have heq := hall u hu
      unfold dicksonNormalForm at heq
      have hsumu : (∑ i ∈ range h, if hi : 2 * i + 1 < n then
          u ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * u ⟨2 * i + 1, hi⟩
        else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_lt : i < h := mem_range.mp hi
        have hi1 : 2 * i + 1 < n := by omega
        simp only [hi1, ↓reduceDIte, u, Pi.single_apply]
        have hne : (⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi1⟩ : Fin n) ≠ ⟨2 * h, h2h⟩ :=
          fun h' => by
            have := congrArg Fin.val h'
            dsimp at this
            omega
        simp [hne]
      have hsum0 : (∑ i ∈ range h, if hi : 2 * i + 1 < n then
          (0 : Fin n → ZMod 2) ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ *
            (0 : Fin n → ZMod 2) ⟨2 * i + 1, hi⟩
        else 0) = 0 := Finset.sum_eq_zero fun i _ => by split_ifs <;> simp
      rw [hsumu, hsum0] at heq
      simp only [zero_add, ↓reduceIte, h2h, ↓reduceDIte, u, Pi.single_eq_same, Pi.zero_apply] at heq
      have h10 : (1 : ZMod 2) = 0 := by
        have := congrArg (· + c) heq
        simp only [CharTwo.add_cancel_right, CharTwo.add_self_eq_zero] at this
        exact this
      exact one_ne_zero h10

private def splitDicksonEquiv (hh : 2 * h ≤ n) :
    (Fin n → ZMod 2) ≃ (Fin h → ZMod 2 × ZMod 2) × (Fin (n - 2 * h) → ZMod 2) where
  toFun x :=
    (fun i => (x ⟨2 * i.val, by omega⟩, x ⟨2 * i.val + 1, by omega⟩),
     fun k => x ⟨2 * h + k.val, by omega⟩)
  invFun pr j :=
    if hj : j.val < 2 * h then
      if j.val % 2 = 0 then (pr.fst ⟨j.val / 2, by omega⟩).fst
      else (pr.fst ⟨j.val / 2, by omega⟩).snd
    else
      pr.snd ⟨j.val - 2 * h, by omega⟩
  left_inv x := by
    ext j
    by_cases hj : j.val < 2 * h
    · simp only [hj, ↓reduceDIte]
      by_cases hev : j.val % 2 = 0
      · simp only [hev, ↓reduceIte]
        exact congrArg x (Fin.ext (show 2 * (j.val / 2) = j.val by omega))
      · simp only [hev, ↓reduceIte]
        exact congrArg x (Fin.ext (show 2 * (j.val / 2) + 1 = j.val by omega))
    · simp only [hj, ↓reduceDIte]
      exact congrArg x (Fin.ext (show 2 * h + (j.val - 2 * h) = j.val by omega))
  right_inv pr := by
    rcases pr with ⟨p, r⟩
    apply Prod.ext
    · ext i
      · have hlt : 2 * i.val < 2 * h := by omega
        have hev : (2 * i.val) % 2 = 0 := by omega
        simp only [hlt, ↓reduceDIte, hev, ↓reduceIte]
        exact congrArg (fun k => (p k).fst) (Fin.ext (show 2 * i.val / 2 = i.val by omega))
      · have hlt : 2 * i.val + 1 < 2 * h := by omega
        have hodd : ¬ ((2 * i.val + 1) % 2 = 0) := by omega
        simp only [hlt, ↓reduceDIte, hodd, ↓reduceIte]
        exact congrArg (fun k => (p k).snd) (Fin.ext (show (2 * i.val + 1) / 2 = i.val by omega))
    · ext k
      have hnot : ¬ (2 * h + k.val < 2 * h) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg r (Fin.ext (show 2 * h + k.val - 2 * h = k.val by omega))

private theorem sum_zmod2Sign_pair (a b : ZMod 2) :
    (∑ u : ZMod 2 × ZMod 2, zmod2Sign (u.fst * u.snd + u.fst * a + u.snd * b)) =
      2 * zmod2Sign (a * b) := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem sum_zmod2Sign_bit (t : ZMod 2) :
    (∑ r : ZMod 2, zmod2Sign (r * t)) = if t = 0 then 2 else 0 := by
  fin_cases t <;> rfl

theorem dickson_linear_term_eq_sum (hv : ValidDicksonTriple n h ε c) (hh : 2 * h ≤ n)
    (x : Fin n → ZMod 2) :
    (if ε then if hε : 2 * h < n then x ⟨2 * h, hε⟩ else 0 else 0) =
      ∑ k : Fin (n - 2 * h),
        x ⟨2 * h + k.val, by omega⟩ * (if ε = true ∧ k.val = 0 then 1 else 0) := by
  cases ε
  · simp
  · have h2h : 2 * h < n := hv.two_mul_lt
    simp only [↓reduceIte, h2h, ↓reduceDIte, true_and]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n - 2 * h))]
    · simp
    · intro k _ hne
      have hkv : k.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      simp [hkv]
    · intro hnot
      exact absurd (mem_univ _) hnot

theorem boolWalshSum_dicksonNormalForm (hv : ValidDicksonTriple n h ε c)
    (α : Fin n → ZMod 2) :
    boolWalshSum (dicksonNormalForm n h ε c) α =
      if ∀ k : Fin (n - 2 * h),
          α ⟨2 * h + k.val, Nat.add_lt_of_lt_sub' k.isLt⟩ =
            if ε = true ∧ k.val = 0 then 1 else 0 then
        zmod2Sign c * (2 : ℤ) ^ (n - h) *
          ∏ i : Fin h, zmod2Sign
            (α ⟨2 * i.val, Nat.lt_of_lt_of_le (by omega) hv.two_mul_le⟩ *
             α ⟨2 * i.val + 1, Nat.lt_of_lt_of_le (by omega) hv.two_mul_le⟩)
      else 0 := by
  have hh : 2 * h ≤ n := hv.two_mul_le
  let e := splitDicksonEquiv hh
  let gP (i : Fin h) (u : ZMod 2 × ZMod 2) : ℤ :=
    zmod2Sign (u.fst * u.snd + u.fst * α ⟨2 * i.val, by omega⟩ +
      u.snd * α ⟨2 * i.val + 1, by omega⟩)
  let gR (k : Fin (n - 2 * h)) (r : ZMod 2) : ℤ :=
    zmod2Sign (r * (α ⟨2 * h + k.val, by omega⟩ + if ε = true ∧ k.val = 0 then 1 else 0))
  -- Step 1: Factor each signed summand across the `h` hyperbolic pairs and `n - 2 * h` tail bits.
  have hval : ∀ x : Fin n → ZMod 2,
      zmod2Sign (dicksonNormalForm n h ε c x + dotProduct x α) =
        zmod2Sign c * (∏ i : Fin h, gP i ((e x).fst i)) *
          (∏ k : Fin (n - 2 * h), gR k ((e x).snd k)) := fun x => by
    have hdot : dotProduct x α =
        (∑ i : Fin h,
          (x ⟨2 * i.val, by omega⟩ * α ⟨2 * i.val, by omega⟩ +
           x ⟨2 * i.val + 1, by omega⟩ * α ⟨2 * i.val + 1, by omega⟩)) +
        (∑ k : Fin (n - 2 * h), x ⟨2 * h + k.val, by omega⟩ * α ⟨2 * h + k.val, by omega⟩) := by
      unfold dotProduct
      rw [fin_sum_split hh, fin_sum_two_mul h (fun j => x ⟨j.val, by omega⟩ * α ⟨j.val, by omega⟩)]
    have hqsum : (∑ i ∈ range h, if hi : 2 * i + 1 < n then
        x ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * x ⟨2 * i + 1, hi⟩
      else 0) = ∑ i : Fin h, x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun i _ => ?_
      rw [dite_eq_left (by omega : 2 * i.val + 1 < n)]
    have hlin := dickson_linear_term_eq_sum hv hh x
    have harg : dicksonNormalForm n h ε c x + dotProduct x α =
        c +
        (∑ i : Fin h,
          (x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ +
           x ⟨2 * i.val, by omega⟩ * α ⟨2 * i.val, by omega⟩ +
           x ⟨2 * i.val + 1, by omega⟩ * α ⟨2 * i.val + 1, by omega⟩)) +
        (∑ k : Fin (n - 2 * h),
          x ⟨2 * h + k.val, by omega⟩ *
            (α ⟨2 * h + k.val, by omega⟩ + if ε = true ∧ k.val = 0 then 1 else 0)) := by
      sum_ring [dicksonNormalForm, hqsum, hlin, hdot]
    rw [harg, zmod2Sign_add, zmod2Sign_add, zmod2Sign_sum, zmod2Sign_sum]
    rfl
  -- Step 2: Reindex via `splitDicksonEquiv` and evaluate each pair and radical factor.
  rw [boolWalshSum_eq_sum_sign]
  simp_rw [hval]
  rw [Equiv.sum_comp e (fun pr => zmod2Sign c * (∏ i : Fin h, gP i (pr.fst i)) *
    (∏ k : Fin (n - 2 * h), gR k (pr.snd k))), Fintype.sum_prod_type]
  have hfactor :
      (∑ p : Fin h → ZMod 2 × ZMod 2, ∑ r : Fin (n - 2 * h) → ZMod 2,
        zmod2Sign c * (∏ i : Fin h, gP i (p i)) * (∏ k : Fin (n - 2 * h), gR k (r k))) =
      zmod2Sign c * (∏ i : Fin h, ∑ u : ZMod 2 × ZMod 2, gP i u) *
        (∏ k : Fin (n - 2 * h), ∑ r : ZMod 2, gR k r) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Fintype.prod_sum]
  rw [hfactor]
  have hgP : ∀ i : Fin h, (∑ u : ZMod 2 × ZMod 2, gP i u) =
      2 * zmod2Sign (α ⟨2 * i.val, by omega⟩ * α ⟨2 * i.val + 1, by omega⟩) :=
    fun i => sum_zmod2Sign_pair _ _
  have hgR : ∀ k : Fin (n - 2 * h), (∑ r : ZMod 2, gR k r) =
      if α ⟨2 * h + k.val, by omega⟩ + (if ε = true ∧ k.val = 0 then 1 else 0) = 0 then (2 : ℤ)
      else 0 :=
    fun k => sum_zmod2Sign_bit _
  simp_rw [hgP, hgR]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Step 3: Split on whether `α` matches the radical character condition.
  by_cases hall : ∀ k : Fin (n - 2 * h),
      α ⟨2 * h + k.val, by omega⟩ = if ε = true ∧ k.val = 0 then 1 else 0
  · rw [ite_eq_left hall]
    have htail : (∏ k : Fin (n - 2 * h),
        if α ⟨2 * h + k.val, by omega⟩ + (if ε = true ∧ k.val = 0 then 1 else 0) = 0 then (2 : ℤ)
        else 0) = (2 : ℤ) ^ (n - 2 * h) := by
      have hterm : ∀ k : Fin (n - 2 * h),
          (if α ⟨2 * h + k.val, by omega⟩ + (if ε = true ∧ k.val = 0 then 1 else 0) = 0 then
            (2 : ℤ) else 0) = 2 := fun k => by simp [hall k, CharTwo.add_self_eq_zero]
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hexp : h + (n - 2 * h) = n - h := by omega
    have hpow : (2 : ℤ) ^ (n - h) = (2 : ℤ) ^ h * (2 : ℤ) ^ (n - 2 * h) := by
      rw [← pow_add, hexp]
    rw [htail, hpow]
    ring
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hzero : (∏ j : Fin (n - 2 * h),
        if α ⟨2 * h + j.val, by omega⟩ + (if ε = true ∧ j.val = 0 then 1 else 0) = 0 then (2 : ℤ)
        else 0) = 0 := by
      refine Finset.prod_eq_zero (mem_univ k) ?_
      rw [ite_eq_right]
      intro hadd
      exact hk (CharTwo.add_eq_zero.mp hadd)
    rw [hzero, mul_zero]

theorem dicksonNormalForm_walsh_spectrum (hv : ValidDicksonTriple n h ε c) :
    let g := dicksonNormalForm n h ε c
    let hg := boolAlgDeg_dicksonNormalForm_le n h ε c
    (∀ β : Fin n → ZMod 2,
      boolWalshSum g β ≠ 0 ↔ ∀ v ∈ polarRadical g hg, g v + g 0 = dotProduct v β) ∧
    (univ.filter fun β : Fin n → ZMod 2 => boolWalshSum g β ≠ 0).card = 2 ^ (2 * h) ∧
    (∀ β : Fin n → ZMod 2,
      boolWalshSum g β ≠ 0 → boolWalshSum g β ^ 2 = (2 : ℤ) ^ (2 * n - 2 * h)) := by
  have hh : 2 * h ≤ n := hv.two_mul_le
  let g := dicksonNormalForm n h ε c
  have hg : boolAlgDeg g ≤ 2 := boolAlgDeg_dicksonNormalForm_le n h ε c
  have hg_supp : ∀ β : Fin n → ZMod 2,
      boolWalshSum g β ≠ 0 ↔
        ∀ k : Fin (n - 2 * h),
          β ⟨2 * h + k.val, by omega⟩ = if ε = true ∧ k.val = 0 then 1 else 0 := fun β => by
    rw [boolWalshSum_dicksonNormalForm hv β]
    by_cases hall : ∀ k : Fin (n - 2 * h),
        β ⟨2 * h + k.val, by omega⟩ = if ε = true ∧ k.val = 0 then 1 else 0
    · rw [ite_eq_left hall]
      refine iff_of_true (mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (by decide))) ?_) hall
      · rcases ZMod.eq_zero_or_one c with rfl | rfl <;> decide
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => by
          rcases ZMod.eq_zero_or_one (β ⟨2 * i.val, by omega⟩ * β ⟨2 * i.val + 1, by omega⟩)
            with h' | h' <;> rw [h'] <;> decide
    · rw [ite_eq_right hall]
      exact iff_of_false (not_not.mpr rfl) hall
  have hg_rad_val : ∀ v ∈ polarRadical g hg,
      g v + g 0 = if ε then if hε : 2 * h < n then v ⟨2 * h, hε⟩ else 0 else 0 := fun v hv' => by
    have hv0 := (mem_polarRadical_dicksonNormalForm hh v).mp hv'
    dsimp only [g, dicksonNormalForm]
    have hsumv : (∑ i ∈ range h, if hi : 2 * i + 1 < n then
        v ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * v ⟨2 * i + 1, hi⟩
      else 0) = 0 := Finset.sum_eq_zero fun i hi => by
        have hi_lt : i < h := mem_range.mp hi
        have hi1 : 2 * i + 1 < n := by omega
        simp only [hi1, ↓reduceDIte]
        rw [hv0 ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi1⟩
          (Nat.mul_lt_mul_of_pos_left hi_lt (by decide)), zero_mul]
    have hsum0 : (∑ i ∈ range h, if hi : 2 * i + 1 < n then
        (0 : Fin n → ZMod 2) ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ *
          (0 : Fin n → ZMod 2) ⟨2 * i + 1, hi⟩
      else 0) = 0 := Finset.sum_eq_zero fun i _ => by split_ifs <;> simp
    have hlin0 : (if ε then if hε : 2 * h < n then (0 : Fin n → ZMod 2) ⟨2 * h, hε⟩
      else 0 else 0) = 0 := by split_ifs <;> rfl
    rw [hsumv, hsum0, hlin0, zero_add, zero_add, zero_add, CharTwo.add_cancel_right]
  refine ⟨fun β => ?_, ?_, fun β hne => ?_⟩
  · rw [hg_supp β]
    constructor
    · intro hall v hv'
      have hv0 := (mem_polarRadical_dicksonNormalForm hh v).mp hv'
      have hdot : dotProduct v β =
          ∑ k : Fin (n - 2 * h), v ⟨2 * h + k.val, by omega⟩ * β ⟨2 * h + k.val, by omega⟩ := by
        unfold dotProduct
        rw [fin_sum_split hh, Finset.sum_eq_zero fun j _ => by
          rw [hv0 ⟨j.val, by omega⟩ j.isLt, zero_mul], zero_add]
      rw [hdot, hg_rad_val v hv']
      simp_rw [hall]
      exact dickson_linear_term_eq_sum hv hh v
    · intro hall k
      let v : Fin n → ZMod 2 := Pi.single ⟨2 * h + k.val, by omega⟩ 1
      have hv' : v ∈ polarRadical g hg := (mem_polarRadical_dicksonNormalForm hh v).mpr fun j hj =>
        by simp [v, show j ≠ ⟨2 * h + k.val, by omega⟩ from
          fun h' => by have := congrArg Fin.val h'; dsimp at this; omega]
      have hgv := hall v hv'
      rw [hg_rad_val v hv', show dotProduct v β = β ⟨2 * h + k.val, by omega⟩ by
        simp [v, dotProduct, Pi.single_apply]] at hgv
      rw [← hgv]
      cases ε
      · simp
      · have h2h : 2 * h < n := hv.two_mul_lt
        simp only [↓reduceIte, h2h, ↓reduceDIte, true_and, v, Pi.single_apply]
        exact if_congr (by simp [Fin.ext_iff]) rfl rfl
  · let tgt : Fin (n - 2 * h) → ZMod 2 := fun k => if ε = true ∧ k.val = 0 then 1 else 0
    have hbij : (univ.filter fun β : Fin n → ZMod 2 => boolWalshSum g β ≠ 0).card =
        (univ : Finset (Fin (2 * h) → ZMod 2)).card :=
      Finset.card_bij (fun β _ => (finSplitLinearEquiv hh β).fst) (fun _ _ => mem_univ _)
        (fun β₁ hβ₁ β₂ hβ₂ heq => (finSplitLinearEquiv hh).injective (Prod.ext heq
          (funext fun k => ((hg_supp β₁).mp (mem_filter.mp hβ₁).2 k).trans
            ((hg_supp β₂).mp (mem_filter.mp hβ₂).2 k).symm)))
        fun a _ => ⟨(finSplitLinearEquiv hh).symm (a, tgt),
          mem_filter.mpr ⟨mem_univ _, (hg_supp _).mpr fun k =>
            congrFun (congrArg Prod.snd ((finSplitLinearEquiv hh).apply_symm_apply (a, tgt))) k⟩,
          congrArg Prod.fst ((finSplitLinearEquiv hh).apply_symm_apply (a, tgt))⟩
    rw [hbij, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  · rw [boolWalshSum_dicksonNormalForm hv β, ite_eq_left ((hg_supp β).mp hne),
      mul_pow, mul_pow, zmod2Sign_sq, one_mul, ← Finset.prod_pow,
      Finset.prod_eq_one fun i _ => zmod2Sign_sq _, mul_one, ← pow_mul]
    congr 1
    omega

theorem dicksonNormalForm_weight (hv : ValidDicksonTriple n h ε c) (hn : 1 ≤ n) :
    boolHammingWeight (dicksonNormalForm n h ε c) =
      if ε then 2 ^ (n - 1)
      else if c = 0 then 2 ^ (n - 1) - 2 ^ (n - 1 - h)
      else 2 ^ (n - 1) + 2 ^ (n - 1 - h) := by
  have hh : 2 * h ≤ n := hv.two_mul_le
  cases ε
  · have hval : boolWalshSum (dicksonNormalForm n h false c) 0 =
        zmod2Sign c * (2 : ℤ) ^ (n - h) := by
      simpa [zmod2Sign_zero] using boolWalshSum_dicksonNormalForm hv 0
    have hsub_eq : n - 1 - h = (n - h) - 1 := by omega
    rcases ZMod.eq_zero_or_one c with rfl | rfl
    · simp only [zmod2Sign_zero, one_mul] at hval
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsub_eq]
      exact (boolHammingWeight_eq_sub_iff_walsh_zero hn (by omega : 1 ≤ n - h)
        (by omega) _).mpr hval
    · simp only [zmod2Sign_one, neg_one_mul] at hval
      simp only [Bool.false_eq_true, one_ne_zero, ↓reduceIte]
      rw [hsub_eq]
      exact (boolHammingWeight_eq_add_iff_walsh_zero hn (by omega : 1 ≤ n - h) _).mpr hval
  · have h2h : 2 * h < n := hv.two_mul_lt
    have hval := boolWalshSum_dicksonNormalForm hv 0
    have hw := boolWalshSum_zero_eq (dicksonNormalForm n h true c)
    have h2n : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := (mul_pow_sub_one (by omega) 2).symm
    have hnot : ¬ ∀ k : Fin (n - 2 * h),
        (0 : Fin n → ZMod 2) ⟨2 * h + k.val, by omega⟩ =
          if true = true ∧ k.val = 0 then 1 else 0 := fun hall => by
      have h0 := hall ⟨0, by omega⟩
      simp at h0
    rw [ite_eq_right hnot] at hval
    simp only [↓reduceIte]
    zify
    linarith only [hw, hval, h2n]

/-- Canonical invariants and exact Hamming weight of a quadratic Boolean function `f` affinely
equivalent to `dicksonNormalForm n h ε c`. -/
theorem dickson_invariants_and_weight {f : (Fin n → ZMod 2) → ZMod 2} (hf : boolAlgDeg f ≤ 2)
    (hv : ValidDicksonTriple n h ε c) (heq : IsAffineEquiv f (dicksonNormalForm n h ε c)) :
    2 * h + Module.finrank (ZMod 2) (polarRadical f hf) = n ∧
    (ε = false ↔ ∀ u ∈ polarRadical f hf, f u = f 0) ∧
    (1 ≤ n → boolHammingWeight f =
      if ε then 2 ^ (n - 1)
      else if c = 0 then 2 ^ (n - 1) - 2 ^ (n - 1 - h)
      else 2 ^ (n - 1) + 2 ^ (n - 1 - h)) := by
  have hh : 2 * h ≤ n := hv.two_mul_le
  have hg : boolAlgDeg (dicksonNormalForm n h ε c) ≤ 2 := boolAlgDeg_dicksonNormalForm_le n h ε c
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_polarRadical_eq_of_affine hf hg heq]
    exact finrank_polarRadical_dicksonNormalForm hh
  · rw [radical_const_dicksonNormalForm hv]
    obtain ⟨L, b, hfg⟩ := heq
    constructor
    · intro hall u hu
      have hval := radical_val_eq_of_affine hf hg L b hfg hu
      have hLu : L u ∈ polarRadical (dicksonNormalForm n h ε c) hg :=
        (mem_polarRadical_of_affine hf hg L b hfg u).mp hu
      rw [hall (L u) hLu, CharTwo.add_self_eq_zero] at hval
      exact CharTwo.add_eq_zero.mp hval
    · intro hall v hv'
      let u := L.symm v
      have hu : u ∈ polarRadical f hf := by
        rw [mem_polarRadical_of_affine hf hg L b hfg]
        simpa [u] using hv'
      have hval := radical_val_eq_of_affine hf hg L b hfg hu
      rw [hall u hu, CharTwo.add_self_eq_zero] at hval
      have hv_eq : L u = v := L.apply_symm_apply v
      rw [hv_eq] at hval
      exact CharTwo.add_eq_zero.mp hval.symm
  · intro hn
    rw [boolHammingWeight_eq_of_isAffineEquiv heq]
    exact dicksonNormalForm_weight hv hn

end CanonicalDickson

end

end Cslib.BooleanAnalysis.DicksonBent
