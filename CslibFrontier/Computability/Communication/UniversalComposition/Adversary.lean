/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.KhrapchenkoTiling
public import CslibFrontier.Computability.Communication.KRWUniversal
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Walsh–Fourier–Hoffman, derangement, and Hamming-1 tiling bounds for `KRWUniversalCompose`

This module proves unconditional adversary / rectangle-tiling lower bounds for
`KRWUniversalCompose m n` (`U_m ⋄_{KRW} U_n`):

1. **Walsh–Fourier–Hoffman non-equality tensor bound (`card_mul_card_le_of_forall_exists_eq`)**:
   any rectangle `A × B ⊆ (Fin t → BitString n)²` avoiding coordinatewise non-equal pairs
   satisfies `#A * #B * (2 ^ n - 1) ^ 2 ≤ (2 ^ (t * n)) ^ 2`, giving per-leaf slice and
   cross-fiber intersection bounds on `KRWUniversalCompose m n`.
2. **Derangement diagonal tiling bound (`two_pow_pred_le_relTilingNumber_krwUniversalCompose`,
   `pred_le_ecomplexity_krwUniversalCompose_left`)**: `2 ^ (m - 1) ≤ relTilingNumber` and
   `m - 1 ≤ CC(U_m ⋄_{KRW} U_n)` for all `m, n : ℕ`.
3. **Hamming-1 fiber tiling bound (`mul_two_pow_pred_le_relTilingNumber_krwUniversalCompose`,
   `clog_add_sub_one_le_ecomplexity_krwUniversalCompose`)**: `m * 2 ^ (n - 1) ≤ relTilingNumber`
   and `Nat.clog 2 m + n - 1 ≤ CC(U_m ⋄_{KRW} U_n)` for all `m, n : ℕ`.

## Main results

* `Cslib.Communication.card_mul_card_le_of_forall_exists_eq`,
  `.card_slice_mul_le_of_krwUniversalCompose`,
  `.card_inter_fiber_le_of_krwUniversalCompose`: tensor non-equality and per-leaf fiber bounds.
* `Cslib.Communication.two_pow_pred_le_relTilingNumber_krwUniversalCompose`,
  `.mul_two_pow_pred_le_relTilingNumber_krwUniversalCompose`,
  `.pred_le_ecomplexity_krwUniversalCompose_left`,
  `.clog_add_sub_one_le_ecomplexity_krwUniversalCompose`: unconditional tiling and depth bounds.
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString

/-! ### Shared coordinate-projection fiber bound -/

/-- Fiber cardinality bound for restricting `Fin m → BitString n` to a coordinate subset `I`:
every fiber over `I` has size at most `2 ^ ((m - I.card) * n)`. -/
private theorem card_le_card_image_restrict_mul_two_pow {m n : ℕ}
    (I : Finset (Fin m)) (S : Finset (Fin m → BitString n)) :
    S.card ≤
      (S.image fun W : Fin m → BitString n => fun i : {j : Fin m // j ∈ I} => W i.val).card *
        2 ^ ((m - I.card) * n) := by
  classical
  let complI : Finset (Fin m) := Finset.univ \ I
  have hcompl_card : complI.card = m - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  let restrict (W : Fin m → BitString n) : {j : Fin m // j ∈ I} → BitString n := fun j => W j.val
  let toPair (W : Fin m → BitString n) :
      ({j : Fin m // j ∈ I} → BitString n) × ({j : Fin m // j ∈ complI} → BitString n) :=
    (restrict W, fun j => W j.val)
  have hinj : Function.Injective toPair := by
    intro W₁ W₂ hW
    funext j
    by_cases hj : j ∈ I
    · exact congrFun (congrArg Prod.fst hW) ⟨j, hj⟩
    · exact congrFun (congrArg Prod.snd hW) ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hsub : S.image toPair ⊆
      (S.image restrict) ×ˢ (Finset.univ : Finset ({j : Fin m // j ∈ complI} → BitString n)) := by
    intro p hp
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem restrict hW, Finset.mem_univ _⟩
  calc S.card = (S.image toPair).card := (Finset.card_image_of_injective S hinj).symm
    _ ≤ ((S.image restrict) ×ˢ
          (Finset.univ : Finset ({j : Fin m // j ∈ complI} → BitString n))).card :=
        Finset.card_le_card hsub
    _ = (S.image restrict).card * Fintype.card ({j : Fin m // j ∈ complI} → BitString n) := by
        rw [Finset.card_product, Finset.card_univ]
    _ = (S.image restrict).card * 2 ^ ((m - I.card) * n) := by
        congr 1
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          Fintype.card_coe, hcompl_card, ← pow_mul, mul_comm]

/-! ### Walsh–Fourier–Hoffman non-equality tensor bound on `(K_{2^n})^{⊗ t}` -/

section FourierHoffmanTensor

private noncomputable def neqBlockWeight (n : ℕ) (S : Finset (Fin n)) : ℝ :=
  if S = ∅ then 1 - ((2 : ℝ) ^ n)⁻¹ else -((2 : ℝ) ^ n)⁻¹

private theorem neqBlock_fourier_eq {n : ℕ} (x y : BitString n) :
    (if x ≠ y then (1 : ℝ) else 0) =
      ∑ S : Finset (Fin n), neqBlockWeight n S * chi ℝ S x * chi ℝ S y := by
  have hsum : ∑ S : Finset (Fin n), chi ℝ S x * chi ℝ S y =
      if x = y then (2 : ℝ) ^ n else 0 := by
    simpa only [Fintype.card_fin] using (sum_chi_mul_chi x y : _ = _)
  have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hsplit :
      ∑ S : Finset (Fin n), neqBlockWeight n S * chi ℝ S x * chi ℝ S y =
        1 - ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n), chi ℝ S x * chi ℝ S y := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n))),
      ← Finset.add_sum_erase Finset.univ (fun S => ((2 : ℝ) ^ n)⁻¹ * (chi ℝ S x * chi ℝ S y))
        (Finset.mem_univ (∅ : Finset (Fin n)))]
    simp only [neqBlockWeight, ↓reduceIte, chi_empty, mul_one]
    have htail :
        ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
            (if S = ∅ then 1 - ((2 : ℝ) ^ n)⁻¹ else -((2 : ℝ) ^ n)⁻¹) *
              chi ℝ S x * chi ℝ S y =
          -(∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
              ((2 : ℝ) ^ n)⁻¹ * (chi ℝ S x * chi ℝ S y)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hne : S ≠ ∅ := Finset.ne_of_mem_erase hS
      simp only [hne, ↓reduceIte]
      ring
    rw [htail]
    ring
  rw [hsplit, hsum]
  by_cases hxy : x = y
  · simp only [hxy, ne_eq, not_true_eq_false, ↓reduceIte, inv_mul_cancel₀ h2pos, sub_self]
  · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte, mul_zero, sub_zero]

private theorem prod_abs_le_const_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {c : ℝ} (hf : ∀ i ∈ s, |f i| ≤ c) :
    ∏ i ∈ s, |f i| ≤ c ^ s.card :=
  (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hf).trans_eq (Finset.prod_const c)

private theorem abs_prod_neqBlockWeight_le {t n : ℕ} (hn : 1 ≤ n)
    {T : Fin t → Finset (Fin n)} (hT : T ≠ fun _ => ∅) :
    |∏ i : Fin t, neqBlockWeight n (T i)| ≤
      (1 - ((2 : ℝ) ^ n)⁻¹) ^ t / ((2 : ℝ) ^ n - 1) := by
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
    exact_mod_cast this
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hinv_le : ((2 : ℝ) ^ n)⁻¹ ≤ 1 - ((2 : ℝ) ^ n)⁻¹ := by
    have : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2ge
    linarith
  have h1sub_pos : (0 : ℝ) < 1 - ((2 : ℝ) ^ n)⁻¹ := by linarith
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin t, T i ≠ ∅ := by
    by_contra hall
    push Not at hall
    exact hT (funext hall)
  rw [Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hhead : |neqBlockWeight n (T i₀)| = ((2 : ℝ) ^ n)⁻¹ := by
    simp only [neqBlockWeight, hi₀, ↓reduceIte, abs_neg, abs_of_pos (inv_pos.mpr h2pos)]
  have hrest : ∏ i ∈ Finset.univ.erase i₀, |neqBlockWeight n (T i)| ≤
      (1 - ((2 : ℝ) ^ n)⁻¹) ^ (t - 1) := by
    have h1 := prod_abs_le_const_pow (Finset.univ.erase i₀) (fun i => neqBlockWeight n (T i))
      (c := 1 - ((2 : ℝ) ^ n)⁻¹) fun i _ => by
        by_cases hi : T i = ∅
        · simp only [neqBlockWeight, hi, ↓reduceIte, abs_of_pos h1sub_pos, le_rfl]
        · simp only [neqBlockWeight, hi, ↓reduceIte, abs_neg,
            abs_of_pos (inv_pos.mpr h2pos), hinv_le]
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin] using h1
  have hratio : ((2 : ℝ) ^ n)⁻¹ * (1 - ((2 : ℝ) ^ n)⁻¹) ^ (t - 1) =
      (1 - ((2 : ℝ) ^ n)⁻¹) ^ t / ((2 : ℝ) ^ n - 1) := by
    have ht1 : 1 ≤ t := Fin.pos i₀
    have hpow : (1 - ((2 : ℝ) ^ n)⁻¹) ^ t =
        (1 - ((2 : ℝ) ^ n)⁻¹) * (1 - ((2 : ℝ) ^ n)⁻¹) ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    rw [hpow, eq_div_iff hden_pos.ne']
    have hmul : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n - 1) = 1 - ((2 : ℝ) ^ n)⁻¹ := by
      rw [mul_sub, inv_mul_cancel₀ h2pos.ne', mul_one]
    calc ((2 : ℝ) ^ n)⁻¹ * (1 - ((2 : ℝ) ^ n)⁻¹) ^ (t - 1) * ((2 : ℝ) ^ n - 1)
        = (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n - 1)) * (1 - ((2 : ℝ) ^ n)⁻¹) ^ (t - 1) := by ring
      _ = (1 - ((2 : ℝ) ^ n)⁻¹) * (1 - ((2 : ℝ) ^ n)⁻¹) ^ (t - 1) := by rw [hmul]
  rw [hhead, ← hratio]
  exact mul_le_mul_of_nonneg_left hrest (inv_nonneg.mpr h2pos.le)

private theorem sum_tensor_chi_sq {t n : ℕ} (A : Finset (Fin t → BitString n)) :
    ∑ T : Fin t → Finset (Fin n), (∑ X ∈ A, ∏ i : Fin t, chi ℝ (T i) (X i)) ^ 2 =
      (2 : ℝ) ^ (t * n) * (A.card : ℝ) := by
  have hsq : ∀ T : Fin t → Finset (Fin n),
      (∑ X ∈ A, ∏ i : Fin t, chi ℝ (T i) (X i)) ^ 2 =
        ∑ X ∈ A, ∑ Y ∈ A, ∏ i : Fin t, (chi ℝ (T i) (X i) * chi ℝ (T i) (Y i)) := fun T => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [← Finset.prod_mul_distrib]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hinner : ∀ X ∈ A,
      ∑ T : Fin t → Finset (Fin n),
          ∑ Y ∈ A, ∏ i : Fin t, (chi ℝ (T i) (X i) * chi ℝ (T i) (Y i)) =
        (2 : ℝ) ^ (t * n) := fun X hX => by
    rw [Finset.sum_comm]
    have hY : ∀ Y ∈ A,
        ∑ T : Fin t → Finset (Fin n), ∏ i : Fin t, (chi ℝ (T i) (X i) * chi ℝ (T i) (Y i)) =
          if X = Y then (2 : ℝ) ^ (t * n) else 0 := fun Y _ => by
      rw [← Fintype.prod_sum (fun i S => chi ℝ S (X i) * chi ℝ S (Y i))]
      have hcoord : ∀ i : Fin t,
          ∑ S : Finset (Fin n), chi ℝ S (X i) * chi ℝ S (Y i) =
            if X i = Y i then (2 : ℝ) ^ n else 0 := fun i => by
        simpa only [Fintype.card_fin] using (sum_chi_mul_chi (X i) (Y i) : _ = _)
      simp_rw [hcoord]
      by_cases hXY : X = Y
      · subst hXY
        simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
          mul_comm]
      · simp only [hXY, ↓reduceIte]
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hXY
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])
    rw [Finset.sum_congr rfl hY, Finset.sum_ite_eq A X, ite_eq_left hX]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem sum_tensor_neqBlockWeight_eq_zero {t n : ℕ}
    (A B : Finset (Fin t → BitString n))
    (havoid : ∀ X ∈ A, ∀ Y ∈ B, ∃ i : Fin t, X i = Y i) :
    ∑ T : Fin t → Finset (Fin n),
      (∏ i : Fin t, neqBlockWeight n (T i)) *
        (∑ X ∈ A, ∏ i : Fin t, chi ℝ (T i) (X i)) *
        (∑ Y ∈ B, ∏ i : Fin t, chi ℝ (T i) (Y i)) = 0 := by
  have hpoint : ∀ X ∈ A, ∀ Y ∈ B,
      ∑ T : Fin t → Finset (Fin n),
        (∏ i : Fin t, neqBlockWeight n (T i)) *
          (∏ i : Fin t, chi ℝ (T i) (X i)) *
          (∏ i : Fin t, chi ℝ (T i) (Y i)) = 0 := fun X hX Y hY => by
    have hfactor :
        ∑ T : Fin t → Finset (Fin n),
          (∏ i : Fin t, neqBlockWeight n (T i)) *
            (∏ i : Fin t, chi ℝ (T i) (X i)) *
            (∏ i : Fin t, chi ℝ (T i) (Y i)) =
        ∏ i : Fin t, ∑ S : Finset (Fin n),
          neqBlockWeight n S * chi ℝ S (X i) * chi ℝ S (Y i) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [hfactor]
    obtain ⟨i₀, hi₀⟩ := havoid X hX Y hY
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [← neqBlock_fourier_eq, ite_eq_right (not_not.mpr hi₀)]
  have hT (T : Fin t → Finset (Fin n)) :
      (∏ i : Fin t, neqBlockWeight n (T i)) *
        (∑ X ∈ A, ∏ i : Fin t, chi ℝ (T i) (X i)) *
        (∑ Y ∈ B, ∏ i : Fin t, chi ℝ (T i) (Y i)) =
      ∑ X ∈ A, ∑ Y ∈ B,
        (∏ i : Fin t, neqBlockWeight n (T i)) *
          (∏ i : Fin t, chi ℝ (T i) (X i)) *
          (∏ i : Fin t, chi ℝ (T i) (Y i)) := by
    sum_ring
  simp_rw [hT]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun X hX => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun Y hY => hpoint X hX Y hY

private theorem card_mul_sub_one_le_sum_abs_tensor_chi {t n : ℕ} (hn : 1 ≤ n)
    (A B : Finset (Fin t → BitString n))
    (havoid : ∀ X ∈ A, ∀ Y ∈ B, ∃ i : Fin t, X i = Y i) :
    (A.card : ℝ) * (B.card : ℝ) * ((2 : ℝ) ^ n - 1) ≤
      ∑ T : Fin t → Finset (Fin n),
        |∑ X ∈ A, ∏ i : Fin t, chi ℝ (T i) (X i)| *
          |∑ Y ∈ B, ∏ i : Fin t, chi ℝ (T i) (Y i)| := by
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
    exact_mod_cast this
  have h1sub_pos : (0 : ℝ) < (1 - ((2 : ℝ) ^ n)⁻¹) ^ t := by
    have : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2ge
    exact pow_pos (by linarith) t
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  let T₀ : Fin t → Finset (Fin n) := fun _ => ∅
  let aHat (T : Fin t → Finset (Fin n)) : ℝ := ∑ X ∈ A, ∏ i : Fin t, chi ℝ (T i) (X i)
  let bHat (T : Fin t → Finset (Fin n)) : ℝ := ∑ Y ∈ B, ∏ i : Fin t, chi ℝ (T i) (Y i)
  have hmain : (1 - ((2 : ℝ) ^ n)⁻¹) ^ t * (A.card : ℝ) * (B.card : ℝ) =
      -(∑ T ∈ Finset.univ.erase T₀, (∏ i : Fin t, neqBlockWeight n (T i)) * aHat T * bHat T) := by
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun T => (∏ i : Fin t, neqBlockWeight n (T i)) * aHat T * bHat T)
      (Finset.mem_univ T₀)).trans (sum_tensor_neqBlockWeight_eq_zero A B havoid)
    have hT₀ : (∏ i : Fin t, neqBlockWeight n (T₀ i)) * aHat T₀ * bHat T₀ =
        (1 - ((2 : ℝ) ^ n)⁻¹) ^ t * (A.card : ℝ) * (B.card : ℝ) := by
      simp only [aHat, bHat, T₀, chi_empty, neqBlockWeight, ↓reduceIte, Finset.prod_const_one,
        Finset.sum_const, nsmul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    linarith
  have htail_le :
      (1 - ((2 : ℝ) ^ n)⁻¹) ^ t * (A.card : ℝ) * (B.card : ℝ) ≤
        ((1 - ((2 : ℝ) ^ n)⁻¹) ^ t / ((2 : ℝ) ^ n - 1)) *
          ∑ T ∈ Finset.univ.erase T₀, |aHat T| * |bHat T| := by
    calc (1 - ((2 : ℝ) ^ n)⁻¹) ^ t * (A.card : ℝ) * (B.card : ℝ)
        ≤ |(1 - ((2 : ℝ) ^ n)⁻¹) ^ t * (A.card : ℝ) * (B.card : ℝ)| := le_abs_self _
      _ = |∑ T ∈ Finset.univ.erase T₀,
            (∏ i : Fin t, neqBlockWeight n (T i)) * aHat T * bHat T| := by rw [hmain, abs_neg]
      _ ≤ ∑ T ∈ Finset.univ.erase T₀,
            |(∏ i : Fin t, neqBlockWeight n (T i)) * aHat T * bHat T| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ T ∈ Finset.univ.erase T₀,
            ((1 - ((2 : ℝ) ^ n)⁻¹) ^ t / ((2 : ℝ) ^ n - 1)) * (|aHat T| * |bHat T|) := by
            refine Finset.sum_le_sum fun T hT => ?_
            rw [abs_mul, abs_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (abs_prod_neqBlockWeight_le hn (Finset.ne_of_mem_erase hT))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = ((1 - ((2 : ℝ) ^ n)⁻¹) ^ t / ((2 : ℝ) ^ n - 1)) *
            ∑ T ∈ Finset.univ.erase T₀, |aHat T| * |bHat T| := (Finset.mul_sum _ _ _).symm
  have h1 : (A.card : ℝ) * (B.card : ℝ) * ((2 : ℝ) ^ n - 1) ≤
      ∑ T ∈ Finset.univ.erase T₀, |aHat T| * |bHat T| := by
    refine le_of_mul_le_mul_left ?_ h1sub_pos
    have hmul := mul_le_mul_of_nonneg_right htail_le hden_pos.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hden_pos.ne'] at hmul
    linarith
  exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset T₀ _)
    (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)))

/-- **Walsh–Fourier–Hoffman non-equality tensor bound:** on `(K_{2^n})^{⊗ t}`,
any rectangle `A × B ⊆ (Fin t → BitString n)²` avoiding all coordinatewise non-equal pairs
(`∀ X ∈ A, ∀ Y ∈ B, ∃ i, X i = Y i`) satisfies `#A * #B * (2 ^ n - 1) ^ 2 ≤ (2 ^ (t * n)) ^ 2`. -/
theorem card_mul_card_le_of_forall_exists_eq {t n : ℕ}
    (A B : Finset (Fin t → BitString n))
    (havoid : ∀ X ∈ A, ∀ Y ∈ B, ∃ i : Fin t, X i = Y i) :
    A.card * B.card * (2 ^ n - 1) ^ 2 ≤ (2 ^ (t * n)) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let aHat (T : Fin t → Finset (Fin n)) : ℝ := ∑ X ∈ A, ∏ i : Fin t, chi ℝ (T i) (X i)
  let bHat (T : Fin t → Finset (Fin n)) : ℝ := ∑ Y ∈ B, ∏ i : Fin t, chi ℝ (T i) (Y i)
  have hcancel := card_mul_sub_one_le_sum_abs_tensor_chi hn A B havoid
  have hcs : (∑ T : Fin t → Finset (Fin n), |aHat T| * |bHat T|) ^ 2 ≤
      (∑ T : Fin t → Finset (Fin n), (aHat T) ^ 2) *
        (∑ T : Fin t → Finset (Fin n), (bHat T) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun T => |aHat T|) (g := fun T => |bHat T|)
    simpa only [sq_abs] using h
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  have hreal : ((A.card : ℝ) * (B.card : ℝ) * ((2 : ℝ) ^ n - 1)) ^ 2 ≤
      ((2 : ℝ) ^ (t * n)) ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) := by
    calc ((A.card : ℝ) * (B.card : ℝ) * ((2 : ℝ) ^ n - 1)) ^ 2
        ≤ (∑ T : Fin t → Finset (Fin n), |aHat T| * |bHat T|) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hcancel 2
      _ ≤ (∑ T : Fin t → Finset (Fin n), (aHat T) ^ 2) *
            (∑ T : Fin t → Finset (Fin n), (bHat T) ^ 2) := hcs
      _ = ((2 : ℝ) ^ (t * n) * (A.card : ℝ)) * ((2 : ℝ) ^ (t * n) * (B.card : ℝ)) := by
            rw [sum_tensor_chi_sq A, sum_tensor_chi_sq B]
      _ = ((2 : ℝ) ^ (t * n)) ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) := by ring
  rcases Nat.eq_zero_or_pos (A.card * B.card) with hAB0 | hABpos
  · rw [hAB0, Nat.zero_mul]
    exact Nat.zero_le _
  · have hABposR : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hABpos
    have hreal2 :
        (A.card : ℝ) * (B.card : ℝ) * ((2 : ℝ) ^ n - 1) ^ 2 ≤ ((2 : ℝ) ^ (t * n)) ^ 2 := by
      refine le_of_mul_le_mul_right ?_ hABposR
      calc (A.card : ℝ) * (B.card : ℝ) * ((2 : ℝ) ^ n - 1) ^ 2 * ((A.card : ℝ) * (B.card : ℝ))
          = ((A.card : ℝ) * (B.card : ℝ) * ((2 : ℝ) ^ n - 1)) ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ (t * n)) ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) := hreal
    have hcast :
        ((A.card * B.card * (2 ^ n - 1) ^ 2 : ℕ) : ℝ) ≤ (((2 ^ (t * n)) ^ 2 : ℕ) : ℝ) := by
      have h1le : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1le, Nat.cast_ofNat, Nat.cast_one]
        using hreal2
    exact_mod_cast hcast

/-- **Per-leaf slice product bound for `KRWUniversalCompose m n`:** on any valid leaf `A × B`
labelled `(i*, j*)`, for any distinct outer strings `u ≠ v` and bit `c`, the slices
`A_{u, c} = {X | (u, X) ∈ A ∧ X i* j* = c}` and `B_{v, c} = {Y | (v, Y) ∈ B ∧ Y i* j* = c}`
satisfy `#A_{u,c} * #B_{v,c} * (2 ^ n - 1) ^ 2 ≤ (2 ^ (m * n)) ^ 2`. -/
theorem card_slice_mul_le_of_krwUniversalCompose {m n : ℕ}
    {A B : Set (BitString m × (Fin m → BitString n))} {out : Fin m × Fin n}
    (hrect : ∀ a ∈ A, ∀ b ∈ B, KRWUniversalCompose m n a b out)
    {u v : BitString m} (huv : u ≠ v) (c : Bool)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    (Finset.univ.filter fun X : Fin m → BitString n => (u, X) ∈ A ∧ X out.1 out.2 = c).card *
      (Finset.univ.filter fun Y : Fin m → BitString n => (v, Y) ∈ B ∧ Y out.1 out.2 = c).card *
      (2 ^ n - 1) ^ 2 ≤ (2 ^ (m * n)) ^ 2 := by
  classical
  let diffS : Finset (Fin m) := Finset.univ.filter fun i => u i ≠ v i
  set t := diffS.card
  let e : Fin t ≃ {i : Fin m // i ∈ diffS} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe diffS)).symm
  let proj (X : Fin m → BitString n) : Fin t → BitString n := fun k => X (e k).val
  let Au := Finset.univ.filter fun X : Fin m → BitString n => (u, X) ∈ A ∧ X out.1 out.2 = c
  let Bv := Finset.univ.filter fun Y : Fin m → BitString n => (v, Y) ∈ B ∧ Y out.1 out.2 = c
  let PA : Finset (Fin t → BitString n) := Au.image proj
  let PB : Finset (Fin t → BitString n) := Bv.image proj
  have havoid : ∀ x ∈ PA, ∀ y ∈ PB, ∃ k : Fin t, x k = y k := by
    intro x hx y hy
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hy
    simp only [Au, Bv, Finset.mem_filter, Finset.mem_univ, true_and] at hX hY
    by_contra hnone
    push Not at hnone
    have hcons : ∀ i : Fin m, u i ≠ v i → X i ≠ Y i := by
      intro i hi
      have himem : i ∈ diffS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hk := hnone (e.symm ⟨i, himem⟩)
      simpa only [proj, Equiv.apply_symm_apply] using hk
    have hdiff := (krwUniversalCompose_iff.mp (hrect (u, X) hX.1 (v, Y) hY.1)) ⟨huv, hcons⟩
    exact hdiff (hX.2.trans hY.2.symm)
  have htensor := card_mul_card_le_of_forall_exists_eq PA PB havoid
  have hfiber (S : Finset (Fin m → BitString n)) :
      S.card ≤ (S.image proj).card * 2 ^ ((m - t) * n) := by
    have hcard_eq :
        (S.image fun W : Fin m → BitString n => fun i : {j : Fin m // j ∈ diffS} => W i.val).card =
          (S.image proj).card := by
      let reidx : ({j : Fin m // j ∈ diffS} → BitString n) → (Fin t → BitString n) :=
        fun f k => f (e k)
      have hinj : Function.Injective reidx := fun f g hfg =>
        funext fun i => by simpa [reidx] using congrFun hfg (e.symm i)
      rw [← Finset.card_image_of_injective _ hinj, Finset.image_image]
      rfl
    simpa only [hcard_eq] using card_le_card_image_restrict_mul_two_pow diffS S
  have ht_le : t ≤ m := (Finset.card_le_univ diffS).trans_eq (Fintype.card_fin m)
  have hpow : (2 ^ (t * n)) ^ 2 * (2 ^ ((m - t) * n)) ^ 2 = (2 ^ (m * n)) ^ 2 := by
    rw [← mul_pow, ← pow_add, ← Nat.add_mul, Nat.add_sub_cancel' ht_le]
  calc Au.card * Bv.card * (2 ^ n - 1) ^ 2
      ≤ (PA.card * 2 ^ ((m - t) * n)) * (PB.card * 2 ^ ((m - t) * n)) * (2 ^ n - 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (hfiber Au) (hfiber Bv))
    _ = (PA.card * PB.card * (2 ^ n - 1) ^ 2) * (2 ^ ((m - t) * n)) ^ 2 := by ring
    _ ≤ (2 ^ (t * n)) ^ 2 * (2 ^ ((m - t) * n)) ^ 2 := Nat.mul_le_mul_right _ htensor
    _ = (2 ^ (m * n)) ^ 2 := hpow

/-- **Per-leaf cross-fiber intersection bound:** on any valid leaf `A × B` of
`KRWUniversalCompose m n`, for any distinct outer strings `u ≠ v`,
`#(A_u ∩ B_v) * (2 ^ n - 1) ≤ 2 * 2 ^ (m * n)`. -/
theorem card_inter_fiber_le_of_krwUniversalCompose {m n : ℕ}
    {A B : Set (BitString m × (Fin m → BitString n))} {out : Fin m × Fin n}
    (hrect : ∀ a ∈ A, ∀ b ∈ B, KRWUniversalCompose m n a b out)
    {u v : BitString m} (huv : u ≠ v)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    (Finset.univ.filter fun W : Fin m → BitString n => (u, W) ∈ A ∧ (v, W) ∈ B).card *
      (2 ^ n - 1) ≤ 2 * 2 ^ (m * n) := by
  classical
  let S := Finset.univ.filter fun W : Fin m → BitString n => (u, W) ∈ A ∧ (v, W) ∈ B
  have hsplit : S.card = (S.filter fun W => W out.1 out.2 = false).card +
      (S.filter fun W => W out.1 out.2 = true).card := by
    simpa only [Bool.not_eq_false] using
      (Finset.card_filter_add_card_filter_not (s := S) (p := fun W => W out.1 out.2 = false)).symm
  have hhalf (c : Bool) :
      (S.filter fun W => W out.1 out.2 = c).card * (2 ^ n - 1) ≤ 2 ^ (m * n) := by
    let Au := Finset.univ.filter fun X : Fin m → BitString n => (u, X) ∈ A ∧ X out.1 out.2 = c
    let Bv := Finset.univ.filter fun Y : Fin m → BitString n => (v, Y) ∈ B ∧ Y out.1 out.2 = c
    have hleA : (S.filter fun W => W out.1 out.2 = c).card ≤ Au.card :=
      Finset.card_le_card fun W hW => by
        simp only [S, Au, Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
        exact ⟨hW.1.1, hW.2⟩
    have hleB : (S.filter fun W => W out.1 out.2 = c).card ≤ Bv.card :=
      Finset.card_le_card fun W hW => by
        simp only [S, Bv, Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
        exact ⟨hW.1.2, hW.2⟩
    have hsq : ((S.filter fun W => W out.1 out.2 = c).card * (2 ^ n - 1)) ^ 2 ≤
        (2 ^ (m * n)) ^ 2 := by
      calc ((S.filter fun W => W out.1 out.2 = c).card * (2 ^ n - 1)) ^ 2
          = (S.filter fun W => W out.1 out.2 = c).card *
              (S.filter fun W => W out.1 out.2 = c).card * (2 ^ n - 1) ^ 2 := by ring
        _ ≤ Au.card * Bv.card * (2 ^ n - 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hleA hleB)
        _ ≤ (2 ^ (m * n)) ^ 2 := card_slice_mul_le_of_krwUniversalCompose hrect huv c
    by_contra hlt
    push Not at hlt
    have hlt_sq : (2 ^ (m * n)) ^ 2 <
        ((S.filter fun W => W out.1 out.2 = c).card * (2 ^ n - 1)) ^ 2 :=
      Nat.pow_lt_pow_left hlt two_ne_zero
    omega
  have h0 := hhalf false
  have h1 := hhalf true
  change S.card * (2 ^ n - 1) ≤ 2 * 2 ^ (m * n)
  rw [hsplit, Nat.add_mul]
  omega

end FourierHoffmanTensor

/-! ### Derangement diagonal bound and Hamming-1 fiber tiling bound -/

section DerangementAndHammingFiber

private theorem card_eq_sum_splitHead_sides {m n : ℕ}
    (S : Finset (BitString (m + 1) × (Fin (m + 1) → BitString n))) :
    let splitHead (a : BitString (m + 1) × (Fin (m + 1) → BitString n)) :=
      (Fin.tail a.1, Fin.tail a.2)
    let side (c : Bool) (x : BitString n) :=
      (S.filter fun a => a.1 0 = c ∧ a.2 0 = x).image splitHead
    S.card = ∑ x : BitString n, (side false x).card + ∑ x : BitString n, (side true x).card := by
  classical
  intro splitHead side
  have hside_card (c : Bool) (x : BitString n) :
      (side c x).card = (S.filter fun a => a.1 0 = c ∧ a.2 0 = x).card := by
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    have ht1 : Fin.tail a.1 = Fin.tail b.1 := congrArg Prod.fst hab
    have ht2 : Fin.tail a.2 = Fin.tail b.2 := congrArg Prod.snd hab
    refine Prod.ext (Fin.cons_self_tail a.1 ▸ Fin.cons_self_tail b.1 ▸ ?_)
      (Fin.cons_self_tail a.2 ▸ Fin.cons_self_tail b.2 ▸ ?_)
    · rw [ha.2.1, hb.2.1, ht1]
    · rw [ha.2.2, hb.2.2, ht2]
  have hside_sum (c : Bool) :
      (S.filter fun a => a.1 0 = c).card = ∑ x : BitString n, (side c x).card := by
    simp_rw [hside_card]
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨ha, hc⟩ => ⟨a.2 0, ha, hc, rfl⟩, fun ⟨_, ha, hc, _⟩ => ⟨ha, hc⟩⟩
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro a hax hay
      simp only [Finset.mem_filter] at hax hay
      exact hxy (hax.2.2.symm.trans hay.2.2)
  rw [← hside_sum false, ← hside_sum true]
  simpa only [Bool.not_eq_false] using
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun a => a.1 0 = false)).symm

/-- **Inductive derangement bound:** any set `S ⊆ BitString m × (Fin m → BitString n)` avoiding all
consistency-valid distinct-outer pairs (`∀ a ∈ S, ∀ b ∈ S, a.1 ≠ b.1 → ∃ i, a.1 i ≠ b.1 i ∧
a.2 i = b.2 i`) has cardinality at most `2 ^ (m * n)` (for `1 ≤ n`). -/
private theorem card_le_two_pow_mul_of_forall_ne_exists_eq {n : ℕ} (hn : 1 ≤ n) :
    ∀ (m : ℕ) (S : Finset (BitString m × (Fin m → BitString n))),
      (∀ a ∈ S, ∀ b ∈ S, a.1 ≠ b.1 → ∃ i : Fin m, a.1 i ≠ b.1 i ∧ a.2 i = b.2 i) →
      S.card ≤ 2 ^ (m * n)
  | 0, S, _ => by
    calc S.card ≤ (Finset.univ : Finset (BitString 0 × (Fin 0 → BitString n))).card :=
          Finset.card_le_univ _
      _ = 1 := by simp
      _ = 2 ^ (0 * n) := by simp
  | m + 1, S, hS => by
    classical
    let e : BitString n := fun _ => true
    have he_ne : ∀ x : BitString n, x ≠ x + e := fun x h => by
      have h0 := congrFun h ⟨0, hn⟩
      simp only [Pi.add_apply, Bool.add_eq_xor, e] at h0
      cases hx : x ⟨0, hn⟩ <;> simp_all
    let splitHead (a : BitString (m + 1) × (Fin (m + 1) → BitString n)) :=
      (Fin.tail a.1, Fin.tail a.2)
    let side (c : Bool) (x : BitString n) :=
      (S.filter fun a => a.1 0 = c ∧ a.2 0 = x).image splitHead
    let L := side false
    let R := side true
    have hpair (x : BitString n) : (L x).card + (R (x + e)).card ≤ 2 ^ (m * n) := by
      have hdisj : Disjoint (L x) (R (x + e)) := by
        rw [Finset.disjoint_left]
        intro p hpL hpR
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpL
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hpR
        simp only [Finset.mem_filter] at ha hb
        have hne0 : a.1 ≠ b.1 := fun h =>
          Bool.noConfusion ((ha.2.1.symm.trans (congrFun h 0)).trans hb.2.1)
        obtain ⟨i, hi1, hi2⟩ := hS a ha.1 b hb.1 hne0
        refine Fin.cases ?_ (fun i' => ?_) i hi1 hi2
        · intro _ h0
          exact he_ne x (ha.2.2.symm.trans (h0.trans hb.2.2))
        · intro htail _
          exact htail (congrFun (congrArg Prod.fst hba).symm i')
      have hunion : ∀ p ∈ L x ∪ R (x + e), ∀ q ∈ L x ∪ R (x + e),
          p.1 ≠ q.1 → ∃ i : Fin m, p.1 i ≠ q.1 i ∧ p.2 i = q.2 i := by
        have hmem_union (r : BitString m × (Fin m → BitString n)) (hr : r ∈ L x ∪ R (x + e)) :
            ∃ a ∈ S, ((a.1 0 = false ∧ a.2 0 = x) ∨ (a.1 0 = true ∧ a.2 0 = x + e)) ∧
              splitHead a = r := by
          rcases Finset.mem_union.mp hr with hrL | hrR
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hrL
            simp only [Finset.mem_filter] at ha
            exact ⟨a, ha.1, Or.inl ha.2, rfl⟩
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hrR
            simp only [Finset.mem_filter] at ha
            exact ⟨a, ha.1, Or.inr ha.2, rfl⟩
        intro p hp q hq hpq
        obtain ⟨a, ha, ha0, rfl⟩ := hmem_union p hp
        obtain ⟨b, hb, hb0, rfl⟩ := hmem_union q hq
        have h0 : a.1 0 = b.1 0 ∨ a.2 0 ≠ b.2 0 := by
          rcases ha0 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hb0 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
          · exact Or.inl (ha1.trans hb1.symm)
          · exact Or.inr (ha2.trans_ne (hb2 ▸ he_ne x))
          · exact Or.inr (ha2.trans_ne (hb2 ▸ (he_ne x).symm))
          · exact Or.inl (ha1.trans hb1.symm)
        obtain ⟨i, hi1, hi2⟩ := hS a ha b hb (fun h => hpq (congrArg Fin.tail h))
        refine Fin.cases ?_ (fun i' h1 h2 => ⟨i', h1, h2⟩) i hi1 hi2
        intro h1 h2
        exact h0.elim (absurd · h1) (absurd h2)
      rw [← Finset.card_union_of_disjoint hdisj]
      exact card_le_two_pow_mul_of_forall_ne_exists_eq hn m (L x ∪ R (x + e)) hunion
    have hshift : ∑ x : BitString n, (R x).card = ∑ x : BitString n, (R (x + e)).card :=
      (Fintype.sum_equiv (Equiv.addRight e) (fun x => (R (x + e)).card)
        (fun x => (R x).card) (fun _ => rfl)).symm
    calc S.card
        = ∑ x : BitString n, ((L x).card + (R (x + e)).card) := by
            rw [card_eq_sum_splitHead_sides S, hshift, Finset.sum_add_distrib]
      _ ≤ ∑ _x : BitString n, 2 ^ (m * n) := Finset.sum_le_sum fun x _ => hpair x
      _ = 2 ^ n * 2 ^ (m * n) := by simp [Finset.sum_const]
      _ = 2 ^ ((m + 1) * n) := by rw [← pow_add, Nat.succ_mul, add_comm]

private theorem false_of_rectanglePartition_empty {X Y Z : Type*} [Nonempty X] [Nonempty Y]
    [IsEmpty Z] (P : RectanglePartition X Y Z) : False := by
  obtain ⟨r, _, _⟩ := P.partition (Classical.arbitrary X) (Classical.arbitrary Y)
  exact IsEmpty.false (P.output r)

/-- **Derangement rectangle-tiling lower bound:** every rectangle partition solving
`KRWUniversalCompose m n` has at least `2 ^ (m - 1)` pieces (and at least `2 ^ m / 2`,
i.e. `m - 1` bits, upgraded to `m` via `UniversalRel` or `n ≥ 2`). -/
theorem two_pow_pred_le_relTilingNumber_krwUniversalCompose {m n : ℕ} :
    ((2 ^ (m - 1) : ℕ) : ℕ∞) ≤
      relTilingNumber (KRWUniversalCompose m n) Set.univ Set.univ := by
  classical
  refine le_relTilingNumber_iff.mpr fun P hP => Nat.cast_le.mpr ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (false_of_rectanglePartition_empty P).elim
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (false_of_rectanglePartition_empty P).elim
  have hP' := RectanglePartition.solves_iff.mp hP
  have hpiece (r : Fin P.size) :
      (Finset.univ.filter fun a : BitString m × (Fin m → BitString n) =>
        a ∈ P.alice r ∧ a ∈ P.bob r).card ≤ 2 * 2 ^ (m * n) := by
    let S := Finset.univ.filter fun a : BitString m × (Fin m → BitString n) =>
      a ∈ P.alice r ∧ a ∈ P.bob r
    have hsplit : S.card = (S.filter fun a => a.2 (P.output r).1 (P.output r).2 = false).card +
        (S.filter fun a => a.2 (P.output r).1 (P.output r).2 = true).card := by
      simpa only [Bool.not_eq_false] using
        (Finset.card_filter_add_card_filter_not (s := S)
          (p := fun a => a.2 (P.output r).1 (P.output r).2 = false)).symm
    have hhalf (c : Bool) :
        (S.filter fun a => a.2 (P.output r).1 (P.output r).2 = c).card ≤ 2 ^ (m * n) := by
      refine card_le_two_pow_mul_of_forall_ne_exists_eq hn m _ fun a ha b hb hab => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra hnone
      push Not at hnone
      have hdiff := (krwUniversalCompose_iff.mp
        (hP' r a (Set.mem_univ _) b (Set.mem_univ _) ha.1.1 hb.1.2)) ⟨hab, hnone⟩
      exact hdiff (ha.2.trans hb.2.symm)
    have h0 := hhalf false
    have h1 := hhalf true
    change S.card ≤ 2 * 2 ^ (m * n)
    omega
  have hcov : (Finset.univ : Finset (BitString m × (Fin m → BitString n))) ⊆
      Finset.univ.biUnion fun r : Fin P.size =>
        Finset.univ.filter fun a => a ∈ P.alice r ∧ a ∈ P.bob r := by
    intro a _
    obtain ⟨r, hr, _⟩ := P.partition a a
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  have hcard_univ : (Finset.univ : Finset (BitString m × (Fin m → BitString n))).card =
      2 ^ m * 2 ^ (m * n) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm n m]
  have htot : 2 ^ m * 2 ^ (m * n) ≤ P.size * (2 * 2 ^ (m * n)) := by
    calc 2 ^ m * 2 ^ (m * n)
        = (Finset.univ : Finset (BitString m × (Fin m → BitString n))).card := hcard_univ.symm
      _ ≤ (Finset.univ.biUnion fun r : Fin P.size =>
            Finset.univ.filter fun a => a ∈ P.alice r ∧ a ∈ P.bob r).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ r : Fin P.size,
            (Finset.univ.filter fun a => a ∈ P.alice r ∧ a ∈ P.bob r).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin P.size, 2 * 2 ^ (m * n) := Finset.sum_le_sum fun r _ => hpiece r
      _ = P.size * (2 * 2 ^ (m * n)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpow : 2 ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have hpos : 0 < 2 * 2 ^ (m * n) := Nat.mul_pos two_pos Nat.one_le_two_pow
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 2 ^ (m - 1) * (2 * 2 ^ (m * n)) = (2 ^ (m - 1) * 2) * 2 ^ (m * n) := by ring
    _ = 2 ^ m * 2 ^ (m * n) := by rw [← hpow]
    _ ≤ P.size * (2 * 2 ^ (m * n)) := htot

/-- Elementary inequality `k * 2 ^ (m * n - k * n) ≤ 2 ^ ((m - 1) * n)` for `1 ≤ k ≤ m, 1 ≤ n`. -/
private theorem mul_two_pow_sub_le_two_pow_pred_mul {m n k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hn : 1 ≤ n) :
    k * 2 ^ ((m - k) * n) ≤ 2 ^ ((m - 1) * n) := by
  have hk_pow : k ≤ 2 ^ ((k - 1) * n) := by
    have h1 : k ≤ 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => exact Nat.succ_le_of_lt (Nat.lt_two_pow_self)
    exact h1.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ hn))
  calc k * 2 ^ ((m - k) * n)
      ≤ 2 ^ ((k - 1) * n) * 2 ^ ((m - k) * n) := Nat.mul_le_mul_right _ hk_pow
    _ = 2 ^ ((k - 1) * n + (m - k) * n) := (pow_add 2 _ _).symm
    _ = 2 ^ ((m - 1) * n) := by
        congr 1
        rw [← Nat.add_mul]
        congr 1
        omega

/-- **Hamming-1 fiber leaf bound:** on any valid leaf `A × B` of `KRWUniversalCompose m n`
(`1 ≤ m, 1 ≤ n`) and bit `c`, summing `#(A_{u, c} ∩ B_{u ⊕ e_i, c})` over all `u : BitString m`
and all `i : Fin m` is at most `2 ^ m * 2 ^ ((m - 1) * n)`. -/
private theorem sum_hammingOne_inter_leaf_krwUniversalCompose_le {m n : ℕ} (hn : 1 ≤ n)
    {A B : Set (BitString m × (Fin m → BitString n))} {out : Fin m × Fin n}
    (hrect : ∀ a ∈ A, ∀ b ∈ B, KRWUniversalCompose m n a b out) (c : Bool)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    ∑ u : BitString m, ∑ i : Fin m,
      (Finset.univ.filter fun W : Fin m → BitString n =>
        (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c).card ≤
      2 ^ m * 2 ^ ((m - 1) * n) := by
  classical
  have hu_le (u : BitString m) :
      ∑ i : Fin m,
        (Finset.univ.filter fun W : Fin m → BitString n =>
          (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c).card ≤
        2 ^ ((m - 1) * n) := by
    let Au : Finset (Fin m → BitString n) :=
      Finset.univ.filter fun W => (u, W) ∈ A ∧ W out.1 out.2 = c
    let active : Finset (Fin m) :=
      Finset.univ.filter fun i =>
        ∃ W : Fin m → BitString n,
          (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c
    have hsum_active :
        ∑ i : Fin m,
            (Finset.univ.filter fun W : Fin m → BitString n =>
              (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c).card ≤
          active.card * Au.card := by
      have hsub : ∀ i : Fin m,
          (Finset.univ.filter fun W : Fin m → BitString n =>
            (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c).card ≤
            if i ∈ active then Au.card else 0 := fun i => by
        by_cases hi : i ∈ active
        · rw [ite_eq_left hi]
          exact Finset.card_le_card fun W hW => by
            simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
            exact ⟨hW.1, hW.2.2⟩
        · rw [ite_eq_right hi]
          have hempty : (Finset.univ.filter fun W : Fin m → BitString n =>
              (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c) = ∅ := by
            refine Finset.eq_empty_of_forall_notMem fun W hW => hi ?_
            simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
            exact ⟨W, hW⟩
          rw [hempty, Finset.card_empty]
      calc ∑ i : Fin m, _
          ≤ ∑ i : Fin m, if i ∈ active then Au.card else 0 := Finset.sum_le_sum fun i _ => hsub i
        _ = active.card * Au.card := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
    rcases Nat.eq_zero_or_pos active.card with hact0 | hact_pos
    · rw [hact0, Nat.zero_mul] at hsum_active
      exact hsum_active.trans (Nat.zero_le _)
    · have hpin : ∀ i ∈ active, ∃ z : BitString n, ∀ W ∈ Au, W i = z := by
        intro i hi
        simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨W₀, _, hB₀, hbit₀⟩ := hi
        refine ⟨W₀ i, fun W hW => ?_⟩
        simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and] at hW
        by_contra hne
        have huv : u ≠ Function.update u i (!u i) := fun h => by
          have hi0 := congrFun h i
          rw [Function.update_self] at hi0
          cases hu : u i <;> rw [hu] at hi0 <;> exact Bool.noConfusion hi0
        have hcons : ∀ j : Fin m, u j ≠ Function.update u i (!u i) j → W j ≠ W₀ j := by
          intro j hj
          by_cases hji : j = i
          · subst hji
            exact hne
          · rw [Function.update_of_ne hji] at hj
            exact absurd rfl hj
        have hdiff := (krwUniversalCompose_iff.mp
          (hrect (u, W) hW.1 (Function.update u i (!u i), W₀) hB₀)) ⟨huv, hcons⟩
        exact hdiff (hW.2.trans hbit₀.symm)
      choose z hz using hpin
      have himg_le :
          (Au.image fun W : Fin m → BitString n =>
            fun j : {j : Fin m // j ∈ active} => W j.val).card ≤ 1 := by
        refine (Finset.card_le_card (t := {fun j : {j : Fin m // j ∈ active} => z j.val j.property})
          fun f hf => ?_).trans_eq (Finset.card_singleton _)
        obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hf
        exact Finset.mem_singleton.mpr (funext fun j => hz j.val j.property W hW)
      have hAu_le : Au.card ≤ 2 ^ ((m - active.card) * n) :=
        (card_le_card_image_restrict_mul_two_pow active Au).trans
          (by simpa only [one_mul] using Nat.mul_le_mul_right _ himg_le)
      have hact_le : active.card ≤ m :=
        (Finset.card_le_univ active).trans_eq (Fintype.card_fin m)
      exact hsum_active.trans ((Nat.mul_le_mul_left _ hAu_le).trans
        (mul_two_pow_sub_le_two_pow_pred_mul hact_pos hact_le hn))
  calc ∑ u : BitString m, ∑ i : Fin m, _
      ≤ ∑ _u : BitString m, 2 ^ ((m - 1) * n) := Finset.sum_le_sum fun u _ => hu_le u
    _ = 2 ^ m * 2 ^ ((m - 1) * n) := by simp [Finset.sum_const]

/-- **Hamming-1 rectangle-tiling lower bound:** for every `m, n : ℕ`, every rectangle
partition solving `KRWUniversalCompose m n` has at least `m * 2 ^ (n - 1)` pieces. -/
theorem mul_two_pow_pred_le_relTilingNumber_krwUniversalCompose {m n : ℕ} :
    ((m * 2 ^ (n - 1) : ℕ) : ℕ∞) ≤
      relTilingNumber (KRWUniversalCompose m n) Set.univ Set.univ := by
  classical
  refine le_relTilingNumber_iff.mpr fun P hP => Nat.cast_le.mpr ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (false_of_rectanglePartition_empty P).elim
  have hP' := RectanglePartition.solves_iff.mp hP
  have hpiece (r : Fin P.size) :
      ∑ u : BitString m, ∑ i : Fin m,
        (Finset.univ.filter fun W : Fin m → BitString n =>
          (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r).card ≤
        2 * (2 ^ m * 2 ^ ((m - 1) * n)) := by
    have hsplit_ui (u : BitString m) (i : Fin m) :
        (Finset.univ.filter fun W : Fin m → BitString n =>
          (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r).card =
        (Finset.univ.filter fun W : Fin m → BitString n =>
          (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r ∧
            W (P.output r).1 (P.output r).2 = false).card +
        (Finset.univ.filter fun W : Fin m → BitString n =>
          (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r ∧
            W (P.output r).1 (P.output r).2 = true).card := by
      simpa only [Finset.filter_filter, and_assoc, Bool.not_eq_false] using
        (Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter fun W : Fin m → BitString n =>
            (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r)
          (p := fun W => W (P.output r).1 (P.output r).2 = false)).symm
    simp_rw [hsplit_ui, Finset.sum_add_distrib]
    have h0 := sum_hammingOne_inter_leaf_krwUniversalCompose_le hn
      (fun a ha b hb => hP' r a (Set.mem_univ _) b (Set.mem_univ _) ha hb) false
    have h1 := sum_hammingOne_inter_leaf_krwUniversalCompose_le hn
      (fun a ha b hb => hP' r a (Set.mem_univ _) b (Set.mem_univ _) ha hb) true
    omega
  have hcov :
      ∑ u : BitString m, ∑ i : Fin m, (2 ^ (m * n) : ℕ) ≤
        ∑ r : Fin P.size, ∑ u : BitString m, ∑ i : Fin m,
          (Finset.univ.filter fun W : Fin m → BitString n =>
            (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r).card := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin P.size)))]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin P.size)))]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsub : (Finset.univ : Finset (Fin m → BitString n)) ⊆
        Finset.univ.biUnion fun r : Fin P.size =>
          Finset.univ.filter fun W =>
            (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r := by
      intro W _
      obtain ⟨r, hr, _⟩ := P.partition (u, W) (Function.update u i (!u i), W)
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    calc 2 ^ (m * n)
        = (Finset.univ : Finset (Fin m → BitString n)).card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
      _ ≤ (Finset.univ.biUnion fun r : Fin P.size =>
            Finset.univ.filter fun W =>
              (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r).card :=
          Finset.card_le_card hsub
      _ ≤ _ := Finset.card_biUnion_le
  have htot : m * 2 ^ m * 2 ^ (m * n) ≤ P.size * (2 * (2 ^ m * 2 ^ ((m - 1) * n))) := by
    have hlhs : ∑ _u : BitString m, ∑ _i : Fin m, (2 ^ (m * n) : ℕ) = m * 2 ^ m * 2 ^ (m * n) := by
      simp [Finset.sum_const, BitString, mul_left_comm, mul_assoc]
    calc m * 2 ^ m * 2 ^ (m * n)
        = ∑ _u : BitString m, ∑ _i : Fin m, (2 ^ (m * n) : ℕ) := hlhs.symm
      _ ≤ ∑ r : Fin P.size, ∑ u : BitString m, ∑ i : Fin m, _ := hcov
      _ ≤ ∑ _r : Fin P.size, 2 * (2 ^ m * 2 ^ ((m - 1) * n)) :=
          Finset.sum_le_sum fun r _ => hpiece r
      _ = P.size * (2 * (2 ^ m * 2 ^ ((m - 1) * n))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpow : 2 ^ (m * n) = 2 ^ (n - 1) * (2 * 2 ^ ((m - 1) * n)) := by
    have h1 : 2 ^ (m * n) = 2 ^ n * 2 ^ ((m - 1) * n) := by
      rw [← pow_add]
      congr 1
      have : n + (m - 1) * n = (1 + (m - 1)) * n := by rw [Nat.add_mul, one_mul]
      rw [this, Nat.add_sub_cancel' hm]
    have h2 : 2 ^ n = 2 ^ (n - 1) * 2 := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    rw [h1, h2]
    ring
  have hpos : 0 < 2 * (2 ^ m * 2 ^ ((m - 1) * n)) :=
    Nat.mul_pos two_pos (Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc m * 2 ^ (n - 1) * (2 * (2 ^ m * 2 ^ ((m - 1) * n)))
      = m * 2 ^ m * (2 ^ (n - 1) * (2 * 2 ^ ((m - 1) * n))) := by ring
    _ = m * 2 ^ m * 2 ^ (m * n) := by rw [← hpow]
    _ ≤ P.size * (2 * (2 ^ m * 2 ^ ((m - 1) * n))) := htot

/-- **Unconditional derangement outer-width bound:** `m - 1 ≤ CC(U_m ⋄_{KRW} U_n)` for all
`m, n : ℕ`. -/
theorem pred_le_ecomplexity_krwUniversalCompose_left {m n : ℕ} :
    ((m - 1 : ℕ) : ℕ∞) ≤ Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ := by
  have h := clog_le_ecomplexity_of_relTilingNumber
    (two_pow_pred_le_relTilingNumber_krwUniversalCompose (m := m) (n := n))
  simpa only [Nat.clog_pow 2 (m - 1) one_lt_two] using h

/-- **Unconditional Hamming-1 communication depth lower bound (zero asymptotic threshold):**
for all `m, n : ℕ`, `Nat.clog 2 m + n - 1 ≤ CC(U_m ⋄_{KRW} U_n)`. -/
theorem clog_add_sub_one_le_ecomplexity_krwUniversalCompose {m n : ℕ} :
    ((Nat.clog 2 m + n - 1 : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Protocol.le_ecomplexity_iff.mpr fun p _ =>
      Fin.elim0 (p.run (fun _ => false, fun _ _ => false) (fun _ => false, fun _ _ => false)).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Protocol.le_ecomplexity_iff.mpr fun p _ =>
      Fin.elim0 (p.run (fun _ => false, fun _ _ => false) (fun _ => false, fun _ _ => false)).2
  have h := clog_le_ecomplexity_of_relTilingNumber
    (mul_two_pow_pred_le_relTilingNumber_krwUniversalCompose (m := m) (n := n))
  refine le_trans (Nat.cast_le.mpr ?_) h
  rw [Nat.clog_mul_base_pow one_lt_two hm.ne' (n - 1)]
  omega

end DerangementAndHammingFiber

end Cslib.Communication
