/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Truth
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Payment
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The tail of a raw row

The entries of a matrix below the smallest rate belong to no bin. Their contribution to a raw row is
a line of the smallest scale that is never read: its true table is supported on the terminal mask of
this scale, and its estimate is zero.

## Main definitions

* `tailLine`: the line of a matrix of small entries.

## Main results

* `account_tailLine`: its account.
* `rootDistPow_mask_le`: the error of a deterministic table on a mask.
* `rootDistPow_tailLine_le`, `pays_tailLine`: its error and the payment.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation NormalizedMoments
open scoped BigOperators

variable {P J : ℕ} [Fact P.Prime]

open Classical in
/-- The line of the matrix `T` at the exponent `n`. -/
@[expose] noncomputable def tailLine (F : RowFrame P J) (D : ZMod P) (n : ℕ)
    (T : Matrix (ZMod P) (ZMod P) ℝ) : RowLine P J where
  k := n
  sign := 1
  truth σ x y := if F.Y D n σ y then T x y / rate n else 0
  est _ _ _ _ := 0

open Classical in
theorem dens_mask (F : RowFrame P J) (D : ZMod P) (k : ℕ) (y : ZMod P) :
    (dens ({A | F.mask D k A y} : Finset (FrameChannel P 4 1)) : ℝ) = gridMass P k := by
  unfold gridMass
  rw [← dens_frame (side_le P k) (CopyPadding.identifier D F.st y)]
  congr 2
  ext A
  simp only [mem_filter, mem_univ, true_and]
  exact Iff.rfl

open Classical in
/-- The account of a tail. -/
theorem account_tailLine (F : RowFrame P J) (D : ZMod P) {n : ℕ} (hn : F.a ≤ n)
    (T : Matrix (ZMod P) (ZMod P) ℝ) (x y : ZMod P) :
    (tailLine F D n T).account F D x y = T x y / rate F.a := by
  have hmean : conditionalTableMean (F.X D) (F.Y D F.a) (tailLine F D n T).truth x y =
      𝔼 A ∈ ({A | F.mask D F.a A y} : Finset (FrameChannel P 4 1)),
        if F.mask D n A y then T x y / rate n else 0 :=
    expect_terminal F D F.a (fun A => if F.mask D n A y then T x y / rate n else 0) x y
  have hsub : ({A | F.mask D n A y} : Finset (FrameChannel P 4 1)) ⊆
      ({A | F.mask D F.a A y} : Finset (FrameChannel P 4 1)) := fun A hA =>
    mem_filter.2 ⟨mem_univ _, mem_retentionBox.2 fun i =>
      (mem_retentionBox.1 (mem_filter.1 hA).2 i).trans_le (side_anti hn)⟩
  have hexp := expect_mul_dens_div_of_subset hsub (F.mask_nonempty D n y)
    (fun A => if F.mask D n A y then T x y / rate n else 0) fun A _ hA => by
      rw [ite_eq_right fun h => hA (mem_filter.2 ⟨mem_univ _, h⟩)]
  rw [dens_mask, dens_mask, ← mul_expect] at hexp
  have hone : 𝔼 A ∈ ({A | F.mask D n A y} : Finset (FrameChannel P 4 1)),
      (if F.mask D n A y then T x y / rate n else 0) = T x y / rate n := by
    rw [expect_congr rfl fun A hA => by rw [ite_eq_left (mem_filter.1 hA).2]]
    exact expect_const (M := ℝ) (F.mask_nonempty D n y) _
  rw [hone] at hexp
  have hr := (rate_pos n).ne'
  have ha := (rate_pos F.a).ne'
  rw [RowLine.account, hmean]
  simp only [tailLine, one_mul]
  rw [lineScale, max_eq_right hn, mul_assoc, hexp]
  field_simp

theorem tailLine_mem (F : RowFrame P J) (D : ZMod P) (n : ℕ) {T : Matrix (ZMod P) (ZMod P) ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ x y, T x y ∈ Set.Icc 0 (C * rate n)) (σ : Environment P J)
    (x y : ZMod P) : (tailLine F D n T).truth σ x y ∈ Set.Icc 0 C := by
  unfold tailLine
  dsimp only
  split_ifs
  · exact ⟨div_nonneg (hT x y).1 (rate_pos n).le, (div_le_iff₀ (rate_pos n)).2 (hT x y).2⟩
  · exact ⟨le_rfl, hC⟩

open Classical in
theorem dens_pair (F : RowFrame P J) (D : ZMod P) (k : ℕ) (x y : ZMod P) :
    (dens ({σ | F.X D σ x ∧ F.Y D k σ y} : Finset (Environment P J)) : ℝ) =
      gridMass P F.u * gridMass P k := by
  have h := independent (P := P) F.source F.terminal F.ne.symm (side P F.u) (side P k)
    (CopyPadding.identifier D F.ss x) (CopyPadding.identifier D F.st y)
  have h₁ := dens_frame (side_le P F.u) (CopyPadding.identifier D F.ss x)
  have h₂ := dens_frame (side_le P k) (CopyPadding.identifier D F.st y)
  have h' := congrArg (NNRat.cast : ℚ≥0 → ℝ) h
  rw [NNRat.cast_mul] at h'
  unfold gridMass
  rw [← h₁, ← h₂]
  convert h' using 2
  congr 1
  ext A
  simp only [mem_filter, mem_univ, true_and]
  exact Iff.rfl

open Classical in
/-- Some environment retains a source and a terminal. -/
theorem pair_nonempty (F : RowFrame P J) (D : ZMod P) (k : ℕ) (x y : ZMod P) :
    ({σ | F.X D σ x ∧ F.Y D k σ y} : Finset (Environment P J)).Nonempty := by
  have h : (0 : ℝ) < dens ({σ | F.X D σ x ∧ F.Y D k σ y} : Finset (Environment P J)) := by
    rw [dens_pair]
    exact mul_pos (gridMass_pos _) (gridMass_pos _)
  exact dens_pos.1 (by exact_mod_cast h)

open Classical in
/-- The error of a deterministic table on a mask is bounded by the mass of its rows. -/
theorem rootDistPow_mask_le (F : RowFrame P J) (D : ZMod P) {Hz : Horizon P} {n k : ℕ}
    (hn : n ≤ Hz.maxExponent) (hu : F.u ≤ Hz.maxExponent) (hkn : k ≤ n)
    {T : ZMod P → ZMod P → ℝ} (hT : ∀ x y, 0 ≤ T x y) {Mass : ℝ}
    (hMass : ∀ x, ∑ y, T x y ≤ Mass / rate k) :
    rootDistPow 4 P (rate F.u) (F.X D) (F.Y D n)
      (fun σ x y => if F.Y D n σ y then T x y else 0) 0 ≤ 256 * Mass := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hu0 := rate_pos F.u
  have hk0 := rate_pos k
  have hMass0 : 0 ≤ Mass := by
    have h := mul_nonneg ((sum_nonneg fun y _ => hT 0 y).trans (hMass 0)) hk0.le
    rwa [div_mul_cancel₀ _ hk0.ne'] at h
  calc _ = (P * rate F.u)⁻¹ * 𝔼 σ, ∑ x ∈ ({x | F.X D σ x} : Finset (ZMod P)),
          ∑ y ∈ ({y | F.Y D n σ y} : Finset (ZMod P)), T x y := by
        simp only [rootDistPow, rowNormPow, Nat.cast_ofNat]
        congr 1
        refine expect_congr rfl fun σ _ => sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
        rw [ite_eq_left (mem_filter.1 hy).2]
        simp only [Pi.zero_apply]
        rw [Real.zero_rpow (by norm_num), sub_zero, abs_of_nonneg (Real.rpow_nonneg (hT x y) _)]
        have := Real.rpow_inv_natCast_pow (hT x y) (n := 4) (by decide)
        simpa using this
    _ = (P * rate F.u)⁻¹ * ∑ x, ∑ y, gridMass P F.u * gridMass P n * T x y := by
        rw [expect_filtered_sum_eq (X := F.X D) (Y := F.Y D n) fun _ x y => T x y]
        congr 1
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [← dens_pair F D n x y, ← Fintype.expect_boole, expect_mul]
        exact expect_congr rfl fun σ _ => by split_ifs <;> simp
    _ ≤ (P * rate F.u)⁻¹ * ∑ _x : ZMod P, 256 * rate F.u * Mass := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
        rw [← mul_sum]
        have h₁ := gridMass_le Hz hu
        have h₂ := (gridMass_le Hz hn).trans
          (mul_le_mul_of_nonneg_left (rate_antitone hkn) (by norm_num))
        have h₃ := (gridMass_pos (P := P) n).le
        have h₄ := (gridMass_pos (P := P) F.u).le
        have h₅ : 0 ≤ ∑ y, T x y := sum_nonneg fun y _ => hT x y
        calc _ ≤ 16 * rate F.u * (16 * rate k) * (Mass / rate k) := by
              gcongr
              exact hMass x
          _ = _ := by field_simp; ring
    _ = 256 * Mass := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        field_simp

open Classical in
/-- The error of a tail is bounded by the mass of its rows. -/
theorem rootDistPow_tailLine_le (F : RowFrame P J) (D : ZMod P) {Hz : Horizon P} {n : ℕ}
    (hn : n ≤ Hz.maxExponent) (hu : F.u ≤ Hz.maxExponent) {T : Matrix (ZMod P) (ZMod P) ℝ}
    (hT : ∀ x y, 0 ≤ T x y) {Mass : ℝ} (hMass : ∀ x, ∑ y, T x y ≤ Mass) (m : ℕ) :
    rootDistPow 4 P (rate F.u) (F.X D) (F.Y D n) (tailLine F D n T).truth
      ((tailLine F D n T).est m) ≤ 256 * Mass :=
  rootDistPow_mask_le F D hn hu le_rfl (T := fun x y => T x y / rate n)
    (fun x y => div_nonneg (hT x y) (rate_pos n).le) fun x => by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (hMass x) (rate_pos n).le

/-- A tail is paid by any task whose budget fits below the smallest scale. -/
theorem pays_tailLine {A M r a u n : ℕ} (hr : 1 ≤ r) (hn : 8 * a + M ≤ 8 * n) {c : ℝ} (hc : 0 ≤ c) :
    Pays M (lineOffset a n) (c * ((2 ^ A)⁻¹ * allowance A M r a u)) fun _ => c := by
  intro m hm
  dsimp only
  have hoff : ((lineOffset a n : ℤ) : ℝ) = 4 * ((a : ℝ) - n) := by
    simp only [lineOffset]; push_cast; ring
  have hn' : 8 * (a : ℝ) + M ≤ 8 * n := by exact_mod_cast hn
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hm' : (m : ℝ) ≤ M := by exact_mod_cast hm.le
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hAr : (A : ℝ) ≤ A * r := by nlinarith
  have hAinv : ((2 : ℝ) ^ A)⁻¹ = (2 : ℝ) ^ (-(A : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [allowance_eq, hAinv, ← Real.rpow_add (by norm_num), mul_comm _ c, mul_assoc,
    ← Real.rpow_add (by norm_num), binNormCost]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hc
  rw [hoff]
  split_ifs with h0
  · rw [abs_of_nonneg h0]
    linarith
  · rw [abs_of_neg (not_le.1 h0)]
    linarith

end Matrix.HierarchyParams.H4RankEnvironment
