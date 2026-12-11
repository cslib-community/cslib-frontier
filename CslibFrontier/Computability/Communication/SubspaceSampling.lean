/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.FourierFolding
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-codimension monochromatic affine subspaces via Fourier density decay

This module proves the monochromatic affine-subspace existence theorem of [TsangWongXieZhang2013]
by iterative single-parity coordinate elimination (`splitEquiv`) and minority-fraction decay,
together with `Bool`-linear subspace parameterization via `BitString.linearMapZModEquiv`.

## Main results

* `Cslib.Communication.exists_const_affineSubspace_of_fourierSparsity`: every Boolean function
  `f : (ι → Bool) → Bool` of `±1`-Fourier sparsity `s` is constant on an affine subspace defined
  by at most `(Nat.sqrt s + 1) * Nat.clog 2 (s + 1)` parity equations [TsangWongXieZhang2013].
* `Cslib.Communication.exists_submodule_retract`: linear parameterization `(L, π)` of any
  `Bool`-submodule `V : Submodule Bool (ι → Bool)` with `L (π v) = v` on `V` and `im(L) ⊆ V`.

## References

* [H. Y. Tsang, C. H. Wong, N. Xie, S. Zhang, *Fourier Sparsity, Spectral Norm, and the
  Log-Rank Conjecture*][TsangWongXieZhang2013]
-/

public section

namespace Cslib.Communication

open Finset BitString
open scoped BigOperators

/-! ### Monochromatic affine subspace via Fourier density decay -/

section MonochromaticSubspace

private theorem splitEquiv_sum_erase {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Finset κ)
    (i₀ : κ) (f : κ → Bool) (y : {j : κ // j ≠ i₀} → Bool)
    (hfg : ∀ j, (hj : j ≠ i₀) → f j = y ⟨j, hj⟩) :
    ∑ i ∈ S.erase i₀, f i = ∑ j : {j : κ // j ≠ i₀}, if j.val ∈ S then y j else false := by
  simp_rw [← Bool.zero_eq_false]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hj).2⟩)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun j hj => ⟨j.val, Finset.mem_erase.mpr ⟨j.property, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
    (fun j hj => hfg j (Finset.mem_erase.mp hj).1)

private theorem splitEquiv_left_inv {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Finset κ)
    (i₀ : κ) (hi₀ : i₀ ∈ S) (x : κ → Bool) :
    (fun i => if _ : i = i₀ then
        parityOn S x + ∑ j : {j : κ // j ≠ i₀}, if j.val ∈ S then x j.val else false
      else x i) = x := by
  ext i
  by_cases hi : i = i₀
  · subst hi
    simp only [↓reduceDIte]
    rw [parityOn_eq_sum, ← Finset.add_sum_erase S x hi₀,
      splitEquiv_sum_erase S i x (fun j => x j.val) (fun _ _ => rfl)]
    rw [add_assoc, BooleanRing.add_self, add_zero]
  · simp [hi]

private theorem splitEquiv_right_inv {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Finset κ)
    (i₀ : κ) (hi₀ : i₀ ∈ S) (p : Bool × ({j : κ // j ≠ i₀} → Bool)) :
    (parityOn S (fun i => if h : i = i₀ then
        p.1 + ∑ j : {j : κ // j ≠ i₀}, if j.val ∈ S then p.2 j else false
      else p.2 ⟨i, h⟩),
      fun j : {j : κ // j ≠ i₀} => if h : j.val = i₀ then
        p.1 + ∑ j' : {j : κ // j ≠ i₀}, if j'.val ∈ S then p.2 j' else false
      else p.2 ⟨j.val, h⟩) = p := by
  rcases p with ⟨b, y⟩
  ext
  · simp only
    rw [parityOn_eq_sum, ← Finset.add_sum_erase S _ hi₀]
    simp only [↓reduceDIte]
    rw [splitEquiv_sum_erase S i₀ _ y (fun _ hj => dite_eq_right hj)]
    rw [add_assoc, BooleanRing.add_self, add_zero]
  · rename_i j
    simp [j.property]

/-- Single-bit affine coordinate elimination splitting `(κ → Bool)` across `parityOn S* x`. -/
private def splitEquiv {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Finset κ) (i₀ : κ)
    (hi₀ : i₀ ∈ S) : (κ → Bool) ≃ Bool × ({j : κ // j ≠ i₀} → Bool) where
  toFun x := (parityOn S x, fun j => x j.val)
  invFun p i :=
    if h : i = i₀ then p.1 + ∑ j : {j : κ // j ≠ i₀}, if j.val ∈ S then p.2 j else false
    else p.2 ⟨i, h⟩
  left_inv := splitEquiv_left_inv S i₀ hi₀
  right_inv := splitEquiv_right_inv S i₀ hi₀

private def splitHom {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Finset κ) (i₀ : κ)
    (hi₀ : i₀ ∈ S) : ({j : κ // j ≠ i₀} → Bool) →ₗ[Bool] (κ → Bool) where
  toFun y := (splitEquiv S i₀ hi₀).symm (false, y)
  map_add' y₁ y₂ := by
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp only [splitEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte, Pi.add_apply]
      have hzero : ∀ a : Bool, false + a = a := fun a => by cases a <;> rfl
      simp_rw [hzero]
      have hsplit (j : {j : κ // j ≠ i}) :
          (if j.val ∈ S then y₁ j + y₂ j else false) =
            (if j.val ∈ S then y₁ j else false) + (if j.val ∈ S then y₂ j else false) := by
        by_cases hj : j.val ∈ S
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          rfl
      simp_rw [hsplit, Finset.sum_add_distrib]
    · simp [splitEquiv, hi]
  map_smul' b y := by
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp only [splitEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      have hzero : ∀ a : Bool, false + a = a := fun a => by cases a <;> rfl
      simp_rw [hzero]
      have hfm : ∀ a : Bool, false * a = false := fun a => by cases a <;> rfl
      have htm : ∀ a : Bool, true * a = a := fun a => by cases a <;> rfl
      cases b
      · simp_rw [hfm]
        simp only [ite_self, show (false : Bool) = 0 from rfl, Finset.sum_const_zero]
      · simp_rw [htm]
    · cases b <;> simp [splitEquiv, hi]

private theorem splitEquiv_symm_true {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Finset κ)
    (i₀ : κ) (hi₀ : i₀ ∈ S) (y : {j : κ // j ≠ i₀} → Bool) :
    (splitEquiv S i₀ hi₀).symm (true, y) = Pi.single i₀ true + splitHom S i₀ hi₀ y := by
  ext i
  by_cases hi : i = i₀
  · subst hi
    simp only [splitEquiv, splitHom, Equiv.coe_fn_symm_mk, ↓reduceDIte, Pi.add_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
    rw [show (false : Bool) = 0 from rfl, zero_add]
  · simp [splitEquiv, splitHom, hi]

private noncomputable def minorityFrac {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) : ℝ :=
  min (𝔼 x, BitString.bitVal ℝ (h x)) (𝔼 x, BitString.bitVal ℝ (!h x))

private theorem minorityFrac_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) : 0 ≤ minorityFrac h :=
  le_min (Finset.expect_nonneg fun _ _ => by cases h _ <;> norm_num)
    (Finset.expect_nonneg fun _ _ => by cases h _ <;> norm_num)

private theorem expect_bitVal_add_not {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) :
    (𝔼 x, BitString.bitVal ℝ (h x)) + (𝔼 x, BitString.bitVal ℝ (!h x)) = 1 := by
  rw [← Finset.expect_add_distrib]
  have h1 : ∀ x, BitString.bitVal ℝ (h x) + BitString.bitVal ℝ (!h x) = 1 := fun x => by
    cases h x <;> norm_num
  simp_rw [h1]
  exact Fintype.expect_const 1

private theorem minorityFrac_le_half {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) : minorityFrac h ≤ 1 / 2 := by
  have hsum := expect_bitVal_add_not h
  rcases le_total (𝔼 x, BitString.bitVal ℝ (h x)) (𝔼 x, BitString.bitVal ℝ (!h x)) with hle | hle
  · rw [minorityFrac, min_eq_left hle]
    linarith
  · rw [minorityFrac, min_eq_right hle]
    linarith

private theorem min_two_eq (a b : ℝ) : min a b = (a + b) / 2 - |a - b| / 2 := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

private noncomputable def minorityIndicator {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) : (κ → Bool) → ℝ :=
  fun x => BitString.bitVal ℝ (if (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2 then h x else !h x)

private theorem minorityIndicator_eq_pos {κ : Type*} [Fintype κ] [DecidableEq κ]
    {h : (κ → Bool) → Bool} (hle : (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2) :
    minorityIndicator h = fun x => BitString.bitVal ℝ (h x) := by
  ext x
  dsimp only [minorityIndicator]
  rw [ite_eq_left hle]

private theorem minorityIndicator_eq_neg {κ : Type*} [Fintype κ] [DecidableEq κ]
    {h : (κ → Bool) → Bool} (hle : ¬ (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2) :
    minorityIndicator h = fun x => BitString.bitVal ℝ (!h x) := by
  ext x
  dsimp only [minorityIndicator]
  rw [ite_eq_right hle]

private theorem expect_minorityIndicator {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) : 𝔼 x, minorityIndicator h x = minorityFrac h := by
  have hsum := expect_bitVal_add_not h
  by_cases hle : (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2
  · rw [minorityIndicator_eq_pos hle, minorityFrac, min_eq_left (by linarith)]
  · rw [minorityIndicator_eq_neg hle, minorityFrac, min_eq_right (by linarith)]

private theorem sum_fourierCoeff_sq_minorityIndicator {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) :
    ∑ T : Finset κ, BitString.fourierCoeff (minorityIndicator h) T ^ 2 = minorityFrac h := by
  simp_rw [sq]
  rw [← BitString.expect_mul_eq_sum_fourierCoeff_mul (minorityIndicator h) (minorityIndicator h),
    ← expect_minorityIndicator h]
  refine Finset.expect_congr rfl fun x _ => ?_
  dsimp only [minorityIndicator]
  by_cases hle : (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2 <;>
    simp only [hle, ↓reduceIte] <;> cases h x <;> norm_num

private theorem abs_fourierCoeff_minorityIndicator_of_ne_empty {κ : Type*} [Fintype κ]
    [DecidableEq κ] (h : (κ → Bool) → Bool) {T : Finset κ} (hT : T ≠ ∅) :
    |BitString.fourierCoeff (minorityIndicator h) T| =
      (1 / 2 : ℝ) * |BitString.fourierCoeff (fun x => BitString.signVal (h x)) T| := by
  have hTne : T.Nonempty := Finset.ne_empty_iff_nonempty.mp hT
  have hneg : BitString.fourierCoeff (fun x => BitString.signVal (!h x)) T =
      -BitString.fourierCoeff (fun x => BitString.signVal (h x)) T := by
    have hfn : (fun x => BitString.signVal (!h x)) =
        fun x => (-1 : ℝ) * BitString.signVal (h x) := by
      ext x
      cases h x <;> norm_num
    rw [hfn, BitString.fourierCoeff_const_mul, neg_one_mul]
  by_cases hle : (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2
  · rw [minorityIndicator_eq_pos hle, BitString.fourierCoeff_bitVal_of_nonempty h hTne, abs_div,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv, one_div, mul_comm]
  · rw [minorityIndicator_eq_neg hle,
      BitString.fourierCoeff_bitVal_of_nonempty (fun x => !h x) hTne, hneg, abs_div, abs_neg,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv, one_div, mul_comm]

private theorem minorityFrac_ge_inv_sparsity {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) {s : ℕ} (hs : fourierSparsitySign h ≤ s)
    (hnonconst : ∃ x₀ x₁, h x₀ ≠ h x₁) :
    (s + 1 : ℝ)⁻¹ ≤ minorityFrac h := by
  let g₀₁ := minorityIndicator h
  have hex_one : ∃ x : κ → Bool, g₀₁ x = 1 := by
    obtain ⟨x₀, x₁, hne⟩ := hnonconst
    have hchoose : ∀ b : Bool, ∃ x : κ → Bool, h x = b := fun b => by
      cases hx₀ : h x₀ <;> cases hx₁ : h x₁ <;> cases b
      all_goals first | exact ⟨x₀, hx₀⟩ | exact ⟨x₁, hx₁⟩ | exact absurd (hx₀.trans hx₁.symm) hne
    by_cases hle : (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2
    · obtain ⟨x, hx⟩ := hchoose true
      exact ⟨x, by simp [g₀₁, minorityIndicator_eq_pos hle, hx]⟩
    · obtain ⟨x, hx⟩ := hchoose false
      exact ⟨x, by simp [g₀₁, minorityIndicator_eq_neg hle, hx]⟩
  let suppG := fourierSupport g₀₁
  have hsuppG_card : #suppG ≤ s + 1 := by
    let suppH := fourierSupport fun x => BitString.signVal (h x)
    have hsub : suppG ⊆ insert (∅ : Finset κ) suppH := by
      intro T hT
      by_cases hT0 : T = ∅
      · subst hT0
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        simp only [suppG, suppH, fourierSupport, Finset.mem_filter, Finset.mem_univ,
          true_and] at hT ⊢
        intro h0
        apply hT
        have := abs_fourierCoeff_minorityIndicator_of_ne_empty h hT0
        rw [h0, abs_zero, mul_zero, abs_eq_zero] at this
        exact this
    have hs_h : #suppH ≤ s := hs
    finset_card
  obtain ⟨x_one, hx_one⟩ := hex_one
  have hexpand := BitString.sum_fourierCoeff_mul_chi g₀₁ x_one
  rw [hx_one] at hexpand
  have h1_le : (1 : ℝ) ≤ ∑ T ∈ suppG, |BitString.fourierCoeff g₀₁ T| := by
    calc (1 : ℝ) = ∑ T : Finset κ, BitString.fourierCoeff g₀₁ T * BitString.chi ℝ T x_one :=
          hexpand.symm
      _ = ∑ T ∈ suppG, BitString.fourierCoeff g₀₁ T * BitString.chi ℝ T x_one := by
          refine (Finset.sum_subset (Finset.subset_univ suppG) ?_).symm
          intro T _ hT
          simp only [suppG, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and,
            not_not] at hT
          simp [hT]
      _ ≤ ∑ T ∈ suppG, |BitString.fourierCoeff g₀₁ T * BitString.chi ℝ T x_one| :=
          Finset.sum_le_sum fun _ _ => le_abs_self _
      _ = ∑ T ∈ suppG, |BitString.fourierCoeff g₀₁ T| := by
          refine Finset.sum_congr rfl fun T _ => by simp [abs_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq suppG (fun _ => (1 : ℝ))
    (fun T => |BitString.fourierCoeff g₀₁ T|)
  have h1_sq : (1 : ℝ) ≤ (#suppG : ℝ) * ∑ T ∈ suppG, BitString.fourierCoeff g₀₁ T ^ 2 := by
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    exact (show (1 : ℝ) ≤ (∑ T ∈ suppG, |BitString.fourierCoeff g₀₁ T|) ^ 2 by nlinarith).trans hcs
  have hsum_eq : ∑ T ∈ suppG, BitString.fourierCoeff g₀₁ T ^ 2 = minorityFrac h := by
    rw [← sum_fourierCoeff_sq_minorityIndicator h]
    refine Finset.sum_subset (Finset.subset_univ suppG) ?_
    intro T _ hT
    simp only [suppG, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hT
    simp [hT]
  have hm_nonneg : 0 ≤ minorityFrac h := minorityFrac_nonneg h
  rw [hsum_eq] at h1_sq
  have hspos : (0 : ℝ) < s + 1 := by positivity
  rw [inv_eq_one_div, div_le_iff₀ hspos]
  cast_nlinarith [hsuppG_card]

private theorem exists_large_fourierCoeff_minority {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) {m : ℕ} (hm : 1 ≤ m) (hspec : spectralNorm h ≤ m)
    (hp_pos : 0 < minorityFrac h) :
    ∃ T : Finset κ, T.Nonempty ∧
      minorityFrac h / m ≤ |BitString.fourierCoeff (minorityIndicator h) T| := by
  let g₀₁ := minorityIndicator h
  have hp_le : minorityFrac h ≤ 1 / 2 := minorityFrac_le_half h
  have hvar : ∑ T ∈ Finset.univ.erase (∅ : Finset κ), BitString.fourierCoeff g₀₁ T ^ 2 =
      minorityFrac h * (1 - minorityFrac h) := by
    have hparseval := sum_fourierCoeff_sq_minorityIndicator h
    have h0 : BitString.fourierCoeff g₀₁ ∅ = minorityFrac h := by
      rw [BitString.fourierCoeff_empty]
      exact expect_minorityIndicator h
    rw [← Finset.sum_erase_add Finset.univ (fun T => BitString.fourierCoeff g₀₁ T ^ 2)
      (Finset.mem_univ (∅ : Finset κ)), h0] at hparseval
    linarith
  have hnonempty_var : (Finset.univ.erase (∅ : Finset κ)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hvar
    nlinarith
  obtain ⟨Tstar, hTstar_mem, hTstar_max⟩ :=
    Finset.exists_max_image (Finset.univ.erase (∅ : Finset κ))
      (fun T => |BitString.fourierCoeff g₀₁ T|) hnonempty_var
  have hTstar_nonempty : Tstar.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hTstar_mem).1
  have hL1_erase : ∑ T ∈ Finset.univ.erase (∅ : Finset κ), |BitString.fourierCoeff g₀₁ T| ≤
      (m : ℝ) / 2 := by
    calc ∑ T ∈ Finset.univ.erase (∅ : Finset κ), |BitString.fourierCoeff g₀₁ T|
        = ∑ T ∈ Finset.univ.erase (∅ : Finset κ),
            (1 / 2 : ℝ) * |BitString.fourierCoeff (fun x => BitString.signVal (h x)) T| :=
          Finset.sum_congr rfl fun T hT =>
            abs_fourierCoeff_minorityIndicator_of_ne_empty h (Finset.mem_erase.mp hT).1
      _ = (1 / 2 : ℝ) * ∑ T ∈ Finset.univ.erase (∅ : Finset κ),
            |BitString.fourierCoeff (fun x => BitString.signVal (h x)) T| := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * spectralNorm h := by
          gcongr
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => abs_nonneg _
      _ ≤ (m : ℝ) / 2 := by linarith
  have hsq_le :
      ∑ T ∈ Finset.univ.erase (∅ : Finset κ), BitString.fourierCoeff g₀₁ T ^ 2 ≤
        |BitString.fourierCoeff g₀₁ Tstar| *
          ∑ T ∈ Finset.univ.erase (∅ : Finset κ), |BitString.fourierCoeff g₀₁ T| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT => ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hTstar_max T hT) (abs_nonneg _)
  have hprod : minorityFrac h / 2 ≤ |BitString.fourierCoeff g₀₁ Tstar| * ((m : ℝ) / 2) := by
    calc minorityFrac h / 2 ≤ minorityFrac h * (1 - minorityFrac h) := by nlinarith
      _ = ∑ T ∈ Finset.univ.erase (∅ : Finset κ), BitString.fourierCoeff g₀₁ T ^ 2 := hvar.symm
      _ ≤ |BitString.fourierCoeff g₀₁ Tstar| *
            ∑ T ∈ Finset.univ.erase (∅ : Finset κ), |BitString.fourierCoeff g₀₁ T| := hsq_le
      _ ≤ |BitString.fourierCoeff g₀₁ Tstar| * ((m : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hL1_erase (abs_nonneg _)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine ⟨Tstar, hTstar_nonempty, ?_⟩
  rw [div_le_iff₀ hmpos]
  linarith

private theorem splitEquiv_branch_expectations {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) (T : Finset κ) (i₀ : κ) (hi₀ : i₀ ∈ T) :
    let pf := 𝔼 y : {j : κ // j ≠ i₀} → Bool,
      minorityIndicator h ((splitEquiv T i₀ hi₀).symm (false, y))
    let pt := 𝔼 y : {j : κ // j ≠ i₀} → Bool,
      minorityIndicator h ((splitEquiv T i₀ hi₀).symm (true, y))
    (pf + pt) / 2 = minorityFrac h ∧
      (pf - pt) / 2 = BitString.fourierCoeff (minorityIndicator h) T := by
  let g₀₁ := minorityIndicator h
  have hbool (φ : Bool → ℝ) : 𝔼 b : Bool, φ b = (φ false + φ true) / 2 := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [Fintype.card_bool]
    ring
  refine ⟨?_, ?_⟩
  · rw [← expect_minorityIndicator h, Fintype.expect_equiv (splitEquiv T i₀ hi₀)
      g₀₁ (fun p => g₀₁ ((splitEquiv T i₀ hi₀).symm p)) (fun x => by simp),
      Fintype.expect_prod_type]
    simp_rw [hbool]
    rfl
  · have hchi_b (b : Bool) (y : {j : κ // j ≠ i₀} → Bool) :
        BitString.chi ℝ T ((splitEquiv T i₀ hi₀).symm (b, y)) = BitString.signVal b := by
      rw [BitString.chi_eq_signVal_parityOn]
      have hpar : parityOn T ((splitEquiv T i₀ hi₀).symm (b, y)) = b :=
        congrArg Prod.fst ((splitEquiv T i₀ hi₀).apply_symm_apply (b, y))
      rw [hpar]
    have heq : (𝔼 x : κ → Bool, BitString.chi ℝ T x * g₀₁ x) =
        𝔼 p : Bool × ({j : κ // j ≠ i₀} → Bool),
          BitString.chi ℝ T ((splitEquiv T i₀ hi₀).symm p) *
            g₀₁ ((splitEquiv T i₀ hi₀).symm p) :=
      Fintype.expect_equiv (splitEquiv T i₀ hi₀) _ _ (fun x => by simp)
    have hex_swap :
        (𝔼 p : Bool × ({j : κ // j ≠ i₀} → Bool),
          BitString.chi ℝ T ((splitEquiv T i₀ hi₀).symm p) *
            g₀₁ ((splitEquiv T i₀ hi₀).symm p)) =
        𝔼 b : Bool, BitString.signVal b *
          (𝔼 y : {j : κ // j ≠ i₀} → Bool, g₀₁ ((splitEquiv T i₀ hi₀).symm (b, y))) := by
      rw [Fintype.expect_prod_type]
      refine Finset.expect_congr rfl fun b _ => ?_
      simp_rw [hchi_b b, ← Finset.mul_expect]
    have hfc_eq : BitString.fourierCoeff g₀₁ T = 𝔼 x : κ → Bool, BitString.chi ℝ T x * g₀₁ x := by
      rw [BitString.fourierCoeff_eq_sum]
      have hcard : (Fintype.card (κ → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card κ := by simp
      rw [← hcard, ← Fintype.expect_eq_sum_div_card]
      refine Finset.expect_congr rfl fun x _ => mul_comm _ _
    rw [hfc_eq, heq, hex_swap, hbool]
    simp only [BitString.signVal_false, one_mul, BitString.signVal_true, neg_mul]
    ring

private theorem splitEquiv_affine_bounds {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) (T : Finset κ) (i₀ : κ) (hi₀ : i₀ ∈ T) (b : Bool) :
    fourierSparsitySign (fun y => h ((splitEquiv T i₀ hi₀).symm (b, y))) ≤ fourierSparsitySign h ∧
      spectralNorm (fun y => h ((splitEquiv T i₀ hi₀).symm (b, y))) ≤ spectralNorm h := by
  cases b
  · exact ⟨by simpa [splitHom] using fourierSparsitySign_affine_comp_le h 0 (splitHom T i₀ hi₀),
      by simpa [splitHom] using spectralNorm_affine_comp_le h 0 (splitHom T i₀ hi₀)⟩
  · have hfn : (fun y => h ((splitEquiv T i₀ hi₀).symm (true, y))) =
        fun y => h (Pi.single i₀ true + splitHom T i₀ hi₀ y) :=
      funext fun y => congrArg h (splitEquiv_symm_true T i₀ hi₀ y)
    rw [hfn]
    exact ⟨fourierSparsitySign_affine_comp_le h (Pi.single i₀ true) (splitHom T i₀ hi₀),
      spectralNorm_affine_comp_le h (Pi.single i₀ true) (splitHom T i₀ hi₀)⟩

/-- **TWXZ13 Density-Decay Step** ([TsangWongXieZhang2013]): if `h : (κ → Bool) → Bool` is
nonconstant with `fourierSparsitySign h ≤ s` (`1 ≤ s`) and `spectralNorm h ≤ m` (`1 ≤ m`), then
`(s + 1 : ℝ)⁻¹ ≤ minorityFrac h` and there exist a nonempty parity `T*` and branch `b_min`
reducing `minorityFrac` by at least a `(1 - 1 / m)` factor while preserving sparsity and spectral
norm bounds. -/
private theorem density_decay_step {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) {s m : ℕ} (hs : fourierSparsitySign h ≤ s) (hm : 1 ≤ m)
    (hspec : spectralNorm h ≤ m) (hnonconst : ∃ x₀ x₁, h x₀ ≠ h x₁) :
    (s + 1 : ℝ)⁻¹ ≤ minorityFrac h ∧
      ∃ (T : Finset κ) (hT : T.Nonempty) (b : Bool),
        let i₀ := hT.choose
        let h' : ({j : κ // j ≠ i₀} → Bool) → Bool :=
          fun y => h ((splitEquiv T i₀ hT.choose_spec).symm (b, y))
        minorityFrac h' ≤ minorityFrac h * (1 - (m : ℝ)⁻¹) ∧
        fourierSparsitySign h' ≤ fourierSparsitySign h ∧
        spectralNorm h' ≤ spectralNorm h := by
  have hp_lb : (s + 1 : ℝ)⁻¹ ≤ minorityFrac h := minorityFrac_ge_inv_sparsity h hs hnonconst
  have hp_pos : 0 < minorityFrac h := lt_of_lt_of_le (by positivity) hp_lb
  obtain ⟨Tstar, hTstar_nonempty, hM_lb⟩ :=
    exists_large_fourierCoeff_minority h hm hspec hp_pos
  let i₀ := hTstar_nonempty.choose
  have hi₀ : i₀ ∈ Tstar := hTstar_nonempty.choose_spec
  let pf := 𝔼 y : {j : κ // j ≠ i₀} → Bool,
    minorityIndicator h ((splitEquiv Tstar i₀ hi₀).symm (false, y))
  let pt := 𝔼 y : {j : κ // j ≠ i₀} → Bool,
    minorityIndicator h ((splitEquiv Tstar i₀ hi₀).symm (true, y))
  obtain ⟨havg, hdiff⟩ := splitEquiv_branch_expectations h Tstar i₀ hi₀
  let b_branch : Bool := if pf ≤ pt then false else true
  have hbounds := splitEquiv_affine_bounds h Tstar i₀ hi₀ b_branch
  refine ⟨hp_lb, Tstar, hTstar_nonempty, b_branch, ?_, hbounds.1, hbounds.2⟩
  have hmin_le : min pf pt ≤ minorityFrac h * (1 - (m : ℝ)⁻¹) := by
    have hm2 := min_two_eq pf pt
    have habs : |pf - pt| / 2 = |(pf - pt) / 2| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : minorityFrac h * (m : ℝ)⁻¹ ≤
        |BitString.fourierCoeff (minorityIndicator h) Tstar| := by
      simpa [div_eq_mul_inv] using hM_lb
    rw [havg, habs, hdiff] at hm2
    linarith
  have hbranch_eq : (𝔼 y : {j : κ // j ≠ i₀} → Bool,
      minorityIndicator h ((splitEquiv Tstar i₀ hi₀).symm (b_branch, y))) = min pf pt := by
    by_cases hpfpt : pf ≤ pt
    · simp [b_branch, hpfpt, pf]
    · simp [b_branch, hpfpt, min_eq_right (le_of_not_ge hpfpt), pt]
  have hmin_branch :
      minorityFrac (fun y => h ((splitEquiv Tstar i₀ hi₀).symm (b_branch, y))) ≤
        𝔼 y : {j : κ // j ≠ i₀} → Bool,
          minorityIndicator h ((splitEquiv Tstar i₀ hi₀).symm (b_branch, y)) := by
    unfold minorityFrac
    by_cases hle : (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2
    · rw [minorityIndicator_eq_pos hle]
      exact min_le_left _ _
    · rw [minorityIndicator_eq_neg hle]
      exact min_le_right _ _
  exact hmin_branch.trans (hbranch_eq.le.trans hmin_le)

private theorem exists_const_affine_of_decay {n s m : ℕ} (hm : 1 ≤ m) :
    ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (h : (κ → Bool) → Bool),
      fourierSparsitySign h ≤ s → spectralNorm h ≤ m →
      minorityFrac h * (1 - (m : ℝ)⁻¹) ^ n < (s + 1 : ℝ)⁻¹ →
      ∃ (Ss : List (Finset κ)) (a : κ → Bool),
        Ss.length ≤ n ∧ ∀ x : κ → Bool,
          (∀ S ∈ Ss, parityOn S x = parityOn S a) → h x = h a := by
  induction n with
  | zero =>
      intro κ _ _ h hs' hspec hlt
      simp only [pow_zero, mul_one] at hlt
      refine ⟨[], 0, by simp, fun x _ => ?_⟩
      by_contra hne
      have := (density_decay_step h hs' hm hspec ⟨x, 0, hne⟩).1
      linarith
  | succ n ih =>
      intro κ _ _ h hs' hspec hlt
      by_cases hconst : ∀ x : κ → Bool, h x = h 0
      · exact ⟨[], 0, by simp, fun x _ => hconst x⟩
      · push Not at hconst
        obtain ⟨x₀, hx₀⟩ := hconst
        obtain ⟨_, T, hT, b, hmin, hs_sub, hspec_sub⟩ :=
          density_decay_step h hs' hm hspec ⟨x₀, 0, hx₀⟩
        let i₀ := hT.choose
        have hi₀ := hT.choose_spec
        let h' : ({j : κ // j ≠ i₀} → Bool) → Bool :=
          fun y => h ((splitEquiv T i₀ hi₀).symm (b, y))
        have hdecay_pos : 0 ≤ (1 - (m : ℝ)⁻¹) ^ n := by
          apply pow_nonneg
          have : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
          linarith
        have hlt' : minorityFrac h' * (1 - (m : ℝ)⁻¹) ^ n < (s + 1 : ℝ)⁻¹ := by
          calc minorityFrac h' * (1 - (m : ℝ)⁻¹) ^ n
              ≤ (minorityFrac h * (1 - (m : ℝ)⁻¹)) * (1 - (m : ℝ)⁻¹) ^ n :=
                mul_le_mul_of_nonneg_right hmin hdecay_pos
            _ = minorityFrac h * (1 - (m : ℝ)⁻¹) ^ (n + 1) := by ring
            _ < (s + 1 : ℝ)⁻¹ := hlt
        obtain ⟨Ss', a', hlen', ha'⟩ := ih h' (hs_sub.trans hs') (hspec_sub.trans hspec) hlt'
        let valEmb : {j : κ // j ≠ i₀} ↪ κ := ⟨Subtype.val, Subtype.val_injective⟩
        let a : κ → Bool := (splitEquiv T i₀ hi₀).symm (b, a')
        refine ⟨T :: Ss'.map (Finset.map valEmb), a, by simpa using Nat.succ_le_succ hlen', ?_⟩
        intro x hx
        have hTx : parityOn T x = parityOn T a :=
          hx T (List.mem_cons_self ..)
        have hTa : parityOn T a = b :=
          congrArg Prod.fst ((splitEquiv T i₀ hi₀).apply_symm_apply (b, a'))
        let y : {j : κ // j ≠ i₀} → Bool := fun j => x j.val
        have hx_eq : x = (splitEquiv T i₀ hi₀).symm (b, y) := by
          have hpair : splitEquiv T i₀ hi₀ x = (b, y) := by
            ext <;> simp [splitEquiv, hTx, hTa, y]
          rw [← hpair, Equiv.symm_apply_apply]
        have hy_Ss : ∀ S ∈ Ss', parityOn S y = parityOn S a' := by
          intro S hS
          have hmemb : S.map valEmb ∈ T :: Ss'.map (Finset.map valEmb) :=
            List.mem_cons_of_mem _ (List.mem_map_of_mem hS)
          have heq := hx (S.map valEmb) hmemb
          have hmap (z : κ → Bool) :
              parityOn (S.map valEmb) z = parityOn S (fun j => z j.val) := by
            simp only [parityOn_eq_sum, Finset.sum_map]
            rfl
          have ha'_eq : (fun j : {j : κ // j ≠ i₀} => a j.val) = a' := by
            ext j
            exact congrArg (fun p => p.2 j) ((splitEquiv T i₀ hi₀).apply_symm_apply (b, a'))
          rw [hmap x, hmap a, ha'_eq] at heq
          exact heq
        have hfa := ha' y hy_Ss
        change h ((splitEquiv T i₀ hi₀).symm (b, y)) = h a at hfa
        rwa [← hx_eq] at hfa

/-- **Existence of a low-codimension monochromatic affine subspace** ([TsangWongXieZhang2013]):
every Boolean function `f : (ι → Bool) → Bool` of `±1`-Fourier sparsity `s` is constant on an
affine subspace defined by at most `(Nat.sqrt s + 1) * Nat.clog 2 (s + 1)` parity equations. -/
theorem exists_const_affineSubspace_of_fourierSparsity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    ∃ (Ss : List (Finset ι)) (a : ι → Bool),
      Ss.length ≤
        (Nat.sqrt (fourierSparsitySign f) + 1) * Nat.clog 2 (fourierSparsitySign f + 1) ∧
      ∀ x : ι → Bool,
        (∀ S ∈ Ss, parityOn S x = parityOn S a) → f x = f a := by
  set s := fourierSparsitySign f
  set m := Nat.sqrt s + 1
  have hm1 : 1 ≤ m := by omega
  have hspec_le_m : spectralNorm f ≤ m := by
    have hsqrt : √(s : ℝ) ≤ m := by
      have hs_lt : s < m ^ 2 := by
        simpa [m, sq] using Nat.lt_succ_sqrt' s
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hs_lt.le⟩
    exact (spectralNorm_le_sqrt_fourierSparsitySign f).trans hsqrt
  have hber : (1 - (m : ℝ)⁻¹) ^ m ≤ 1 / 2 := by
    have hm_pos : (0 : ℝ) < m := by positivity
    have h1 := Real.one_sub_pow_le_one_div_one_add_mul (p := (m : ℝ)⁻¹) (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast hm1)) m
    have hm_cancel : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm_pos.ne'
    rwa [hm_cancel, show (1 + 1 : ℝ) = 2 by norm_num] at h1
  have hpow : (1 - (m : ℝ)⁻¹) ^ (m * Nat.clog 2 (s + 1)) ≤ (s + 1 : ℝ)⁻¹ := by
    rw [pow_mul]
    calc ((1 - (m : ℝ)⁻¹) ^ m) ^ Nat.clog 2 (s + 1)
        ≤ (1 / 2 : ℝ) ^ Nat.clog 2 (s + 1) :=
          pow_le_pow_left₀ (pow_nonneg (by
            have : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm1)
            linarith) _) hber _
      _ = ((2 ^ Nat.clog 2 (s + 1) : ℕ) : ℝ)⁻¹ := by simp [one_div, inv_pow]
      _ ≤ (s + 1 : ℝ)⁻¹ := by
          gcongr
          exact_mod_cast Nat.le_pow_clog (by norm_num) (s + 1)
  have hlt : minorityFrac f * (1 - (m : ℝ)⁻¹) ^ (m * Nat.clog 2 (s + 1)) < (s + 1 : ℝ)⁻¹ := by
    have hp_le := minorityFrac_le_half f
    have hpow_nonneg : 0 ≤ (1 - (m : ℝ)⁻¹) ^ (m * Nat.clog 2 (s + 1)) :=
      pow_nonneg (by
        have : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm1)
        linarith) _
    have hspos : (0 : ℝ) < (s + 1 : ℝ)⁻¹ := by positivity
    calc minorityFrac f * (1 - (m : ℝ)⁻¹) ^ (m * Nat.clog 2 (s + 1))
        ≤ (1 / 2 : ℝ) * (1 - (m : ℝ)⁻¹) ^ (m * Nat.clog 2 (s + 1)) :=
          mul_le_mul_of_nonneg_right hp_le hpow_nonneg
      _ ≤ (1 / 2 : ℝ) * (s + 1 : ℝ)⁻¹ := by linarith
      _ < (s + 1 : ℝ)⁻¹ := by linarith
  exact exists_const_affine_of_decay hm1 f le_rfl hspec_le_m hlt

/-- Parameterize a `Bool`-linear subspace `V : Submodule Bool (ι → Bool)` over `ZMod 2` via
`BitString.linearMapZModEquiv`, returning `k`, `L : (Fin k → Bool) →ₗ[Bool] (ι → Bool)`, and
`π : (ι → Bool) →ₗ[Bool] (Fin k → Bool)` with `∀ v ∈ V, L (π v) = v` and `∀ u, L u ∈ V`. -/
theorem exists_submodule_retract {ι : Type*} [Finite ι]
    (V : Submodule Bool (ι → Bool)) :
    ∃ (k : ℕ) (L : (Fin k → Bool) →ₗ[Bool] (ι → Bool))
      (π : (ι → Bool) →ₗ[Bool] (Fin k → Bool)),
      (∀ v ∈ V, L (π v) = v) ∧ ∀ u, L u ∈ V := by
  classical
  let W := BitString.submoduleZModIso ι V
  let k := Module.finrank (ZMod 2) W
  let eW : (Fin k → ZMod 2) ≃ₗ[ZMod 2] W :=
    LinearEquiv.ofFinrankEq (Fin k → ZMod 2) W (by simp [k])
  let LZ : (Fin k → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) := W.subtype.comp eW.toLinearMap
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
  let q := W.projectionOnto C hWC
  let πZ : (ι → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) := eW.symm.toLinearMap.comp q
  let L : (Fin k → Bool) →ₗ[Bool] (ι → Bool) := (BitString.linearMapZModEquiv (Fin k) ι).symm LZ
  let π : (ι → Bool) →ₗ[Bool] (Fin k → Bool) := (BitString.linearMapZModEquiv ι (Fin k)).symm πZ
  have hπ : ∀ x, BitString.toZModSpace (Fin k) (π x) = πZ (BitString.toZModSpace ι x) :=
    fun x => by
      dsimp [π]
      rw [BitString.linearMapZModEquiv_symm_apply]
      exact (BitString.toZModSpace (Fin k)).apply_symm_apply _
  have hL : ∀ y, BitString.toZModSpace ι (L y) = LZ (BitString.toZModSpace (Fin k) y) :=
    fun y => by
      dsimp [L]
      rw [BitString.linearMapZModEquiv_symm_apply]
      exact (BitString.toZModSpace ι).apply_symm_apply _
  refine ⟨k, L, π, fun v hv => ?_, fun u => ?_⟩
  · have hvW : BitString.toZModSpace ι v ∈ W :=
      BitString.toZModSpace_mem_submoduleZModIso.mpr hv
    apply (BitString.toZModSpace ι).injective
    rw [hL, hπ]
    dsimp [LZ, πZ, q]
    rw [eW.apply_symm_apply]
    exact Subtype.ext_iff.mp (Submodule.projectionOnto_apply_left hWC ⟨_, hvW⟩)
  · have hmem : BitString.toZModSpace ι (L u) ∈ W := by
      rw [hL]
      exact (eW (BitString.toZModSpace (Fin k) u)).property
    exact BitString.toZModSpace_mem_submoduleZModIso.mp hmem

end MonochromaticSubspace

end Cslib.Communication
