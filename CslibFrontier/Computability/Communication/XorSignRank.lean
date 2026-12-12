/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.SignRank
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Computability.Communication.Forster
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Forster Sign-Rank Bound and Fourier `ℓ₁` Primal Duality for XOR Functions

This module establishes the Fourier-analytic robust Forster sign-rank bound and its Hahn–Banach
primal dual for two-party XOR functions `fun x y => g (x + y)` on `(ι → Bool) × (ι → Bool)`
(following the sign-rank duality framework of [ChattopadhyayMande2018] and [Forster2002], presented
as self-contained formalizations in this library's exact models without primary-source theorem/page
locators):

* `Cslib.Communication.forster_xor_robust_bound`: if `|fourierCoeff ψ S| ≤ L` for every `S`, then
  for every margin threshold `μ : ℝ`,
  `μ ≤ (L + 𝔼 z, max 0 (μ - signVal (g z) * ψ z)) * signRank (fun x y => g (x + y))`.
* `Cslib.Communication.exists_fourierL1_primal_of_signRank`: by Hahn–Banach separation between
  the Fourier `ℓ₁` unit ball and `[0, 1]`-aligned weak sign-representations of `g` paired with
  a quantile/CVaR hinge identity, there exists `p : (ι → Bool) → ℝ` with Fourier `ℓ₁`-norm at
  most `1`, `0 ≤ signVal (g z) * p z ≤ 1` pointwise, and average correlation at least
  `1 / signRank (fun x y => g (x + y))`.

## Main results

* `Cslib.Communication.forster_xor_robust_bound`: robust Forster sign-rank bound for XOR functions.
* `Cslib.Communication.exists_fourierL1_primal_of_signRank`: Fourier `ℓ₁` primal existence from
  sign-rank via Hahn–Banach separation.

## References

* [A. Chattopadhyay, N. S. Mande, *A short list of equalities induces large
  sign-rank*][ChattopadhyayMande2018]
* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
-/

public section

namespace Cslib.Communication

open Finset BitString
open scoped BigOperators Pointwise

/-- **Robust Forster sign-rank bound for XOR functions**: if `|fourierCoeff ψ S| ≤ L` for every
`S : Finset ι`, then for every threshold `μ : ℝ`,
`μ ≤ (L + 𝔼 z, max 0 (μ - signVal (g z) * ψ z)) * signRank (fun x y => g (x + y))`. -/
theorem forster_xor_robust_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) (ψ : (ι → Bool) → ℝ) {μ L : ℝ}
    (hL : ∀ S : Finset ι, |fourierCoeff ψ S| ≤ L) :
    μ ≤ (L + 𝔼 z : ι → Bool, max 0 (μ - signVal (g z) * ψ z)) *
      (signRank (fun x y : ι → Bool => g (x + y)) : ℝ) := by
  set C : ℝ := (2 : ℝ) ^ Fintype.card ι
  have hC_pos : 0 < C := by positivity
  have hcard : (Fintype.card (ι → Bool) : ℝ) = C := by
    simp only [C, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  let M : Matrix (ι → Bool) (ι → Bool) ℝ := Matrix.of fun x y => ψ (x + y)
  have hspec : ∀ (p q : (ι → Bool) → ℝ),
      |∑ x, ∑ y, p x * M x y * q y| ≤
        (L * C) * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2) := by
    intro p q
    have hbilin :
        (∑ x : ι → Bool, ∑ y : ι → Bool, p x * M x y * q y) =
          ∑ S : Finset ι,
            fourierCoeff ψ S * ((∑ x, p x * chi ℝ S x) * (∑ y, q y * chi ℝ S y)) := by
      have hexp (x y : ι → Bool) :
          p x * M x y * q y =
            ∑ S : Finset ι, fourierCoeff ψ S * (p x * chi ℝ S x) * (q y * chi ℝ S y) := by
        dsimp only [M, Matrix.of_apply]
        rw [← sum_fourierCoeff_mul_chi ψ (x + y), Finset.mul_sum, Finset.sum_mul]
        exact sum_congr rfl fun S _ => by rw [chi_add]; ring
      simp_rw [hexp]
      sum_ring
    have hsum_eq (f : (ι → Bool) → ℝ) (S : Finset ι) :
        (∑ x : ι → Bool, f x * chi ℝ S x) = C * fourierCoeff f S := by
      rw [fourierCoeff_eq_sum]
      exact (mul_div_cancel₀ _ hC_pos.ne').symm
    have hparseval (f : (ι → Bool) → ℝ) :
        √(∑ S : Finset ι, fourierCoeff f S ^ 2) = √(∑ x, f x ^ 2) / √C := by
      rw [← expect_sq_eq_sum_fourierCoeff_sq, Fintype.expect_eq_sum_div_card, hcard,
        Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _)]
    have hL_nn : 0 ≤ L := (abs_nonneg _).trans (hL ∅)
    rw [hbilin]
    calc |∑ S : Finset ι, fourierCoeff ψ S *
            ((∑ x, p x * chi ℝ S x) * (∑ y, q y * chi ℝ S y))|
        ≤ ∑ S : Finset ι, |fourierCoeff ψ S *
            ((∑ x, p x * chi ℝ S x) * (∑ y, q y * chi ℝ S y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S : Finset ι, |fourierCoeff ψ S| *
            ((C * |fourierCoeff p S|) * (C * |fourierCoeff q S|)) :=
          sum_congr rfl fun S _ => by
            rw [hsum_eq p S, hsum_eq q S, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hC_pos]
      _ ≤ ∑ S : Finset ι, L * ((C * |fourierCoeff p S|) * (C * |fourierCoeff q S|)) :=
          sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hL S) (by positivity)
      _ = (L * (C * C)) * ∑ S : Finset ι, |fourierCoeff p S| * |fourierCoeff q S| := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ (L * (C * C)) *
            (√(∑ S : Finset ι, |fourierCoeff p S| ^ 2) *
              √(∑ S : Finset ι, |fourierCoeff q S| ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.sum_mul_le_sqrt_mul_sqrt univ
              (fun S => |fourierCoeff p S|) (fun S => |fourierCoeff q S|)) (by positivity)
      _ = (L * (C * C)) * ((√(∑ x, p x ^ 2) / √C) * (√(∑ y, q y ^ 2) / √C)) := by
          simp only [sq_abs, hparseval]
      _ = (L * C) * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2) := by
          have hsq : √C * √C = C := Real.mul_self_sqrt hC_pos.le
          calc (L * (C * C)) * ((√(∑ x, p x ^ 2) / √C) * (√(∑ y, q y ^ 2) / √C))
              = L * (C * C / (√C * √C)) * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2) := by ring
            _ = (L * C) * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2) := by
                rw [hsq, mul_div_cancel_right₀ C hC_pos.ne']
  have hforster := mul_card_mul_card_le_add_mul_signRank
    (fun x y : ι → Bool => g (x + y)) M (μ := μ) hspec
  rw [hcard, Real.sqrt_mul_self hC_pos.le] at hforster
  have hdef_sum :
      (∑ x : ι → Bool, ∑ y : ι → Bool,
        max 0 (μ - signMatrix ℝ (fun a b : ι → Bool => g (a + b)) x y * M x y)) =
      (C * C) * 𝔼 z : ι → Bool, max 0 (μ - signVal (g z) * ψ z) := by
    have hinner (x : ι → Bool) :
        (∑ y : ι → Bool,
          max 0 (μ - signMatrix ℝ (fun a b : ι → Bool => g (a + b)) x y * M x y)) =
        ∑ z : ι → Bool, max 0 (μ - signVal (g z) * ψ z) :=
      Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
    simp only [hinner, sum_const, card_univ, nsmul_eq_mul, hcard, Fintype.expect_eq_sum_div_card]
    field_simp [hC_pos.ne']
  rw [hdef_sum] at hforster
  exact le_of_mul_le_mul_right (by linarith :
    μ * (C * C) ≤ ((L + 𝔼 z : ι → Bool, max 0 (μ - signVal (g z) * ψ z)) *
      (signRank (fun x y : ι → Bool => g (x + y)) : ℝ)) * (C * C)) (mul_pos hC_pos hC_pos)

/-- **Quantile / CVaR hinge identity on a finite type**: for any `v : X → ℝ` on a nonempty finite
type `X` and `α ∈ (0, 1]`, there exist `u : X → ℝ` taking values in `[0, 1]` with `𝔼 z, u z = α`
and a threshold `τ : ℝ` such that `∀ z, max 0 (τ - v z) = (τ - v z) * u z`. -/
private theorem exists_quantile_hinge {X : Type*} [Fintype X] [Nonempty X]
    (v : X → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ (u : X → ℝ) (τ : ℝ), (∀ z, 0 ≤ u z ∧ u z ≤ 1) ∧ (𝔼 z, u z) = α ∧
      ∀ z, max 0 (τ - v z) = (τ - v z) * u z := by
  let _ : LinearOrder X :=
    LinearOrder.lift' (fun x => toLex (v x, Fintype.equivFin X x))
      fun _ _ h => (Fintype.equivFin X).injective (congrArg (fun p => (ofLex p).2) h)
  let M : ℕ := Fintype.card X
  let e : Fin M ≃ X := (monoEquivOfFin X rfl).toEquiv
  have he_mono : Monotone (v ∘ e) := fun i j hij => by
    rcases Prod.Lex.le_iff.mp ((monoEquivOfFin X rfl).monotone hij) with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hM_pos : 0 < M := Fintype.card_pos
  set Stot : ℝ := α * (M : ℝ)
  have hStot_pos : 0 < Stot := by positivity
  have hStot_le : Stot ≤ (M : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg M) hα1
  let kNat : ℕ := min (M - 1) ⌊Stot⌋₊
  have hk_lt : kNat < M := lt_of_le_of_lt (min_le_left _ _) (by omega)
  let k : Fin M := ⟨kNat, hk_lt⟩
  let uFin : Fin M → ℝ := fun i => min 1 (max 0 (Stot - (i.val : ℝ)))
  have hk_le : (kNat : ℝ) ≤ Stot :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hStot_pos.le)
  have hlt_k1 : Stot ≤ (kNat : ℝ) + 1 := by
    by_cases hmin : M - 1 ≤ ⌊Stot⌋₊
    · rw [show kNat = M - 1 from min_eq_left hmin]
      have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel hM_pos
      cast_linarith
    · rw [show kNat = ⌊Stot⌋₊ from min_eq_right (le_of_not_ge hmin)]
      exact (Nat.lt_floor_add_one Stot).le
  have hu_lt {i : Fin M} (hi : i < k) : uFin i = 1 := by
    have : (i.val : ℝ) + 1 ≤ (kNat : ℝ) := by exact_mod_cast (show i.val < kNat from hi)
    simp only [uFin, max_eq_right (by linarith : (0 : ℝ) ≤ Stot - (i.val : ℝ)),
      min_eq_left (by linarith : (1 : ℝ) ≤ Stot - (i.val : ℝ))]
  have hu_eq : uFin k = Stot - (kNat : ℝ) := by
    simp only [uFin, k, max_eq_right (by linarith : (0 : ℝ) ≤ Stot - (kNat : ℝ)),
      min_eq_right (by linarith : Stot - (kNat : ℝ) ≤ 1)]
  have hu_gt {i : Fin M} (hi : k < i) : uFin i = 0 := by
    have : (kNat : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast (show kNat < i.val from hi)
    simp only [uFin, max_eq_left (by linarith : Stot - (i.val : ℝ) ≤ 0), min_eq_right zero_le_one]
  have hsum_u : (∑ i : Fin M, uFin i) = Stot := by
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin M)) (· < k)]
    have hS1 : (∑ i : Fin M with i < k, uFin i) = (kNat : ℝ) := by
      rw [sum_congr rfl fun i hi => hu_lt (mem_filter.mp hi).2, sum_const, nsmul_eq_mul, mul_one,
        show (univ.filter (· < k)) = Finset.Iio k from by
          ext i
          simp only [mem_filter, mem_univ, true_and, Finset.mem_Iio],
        Fin.card_Iio]
    have hS2 : (∑ i : Fin M with ¬ i < k, uFin i) = Stot - (kNat : ℝ) := by
      rw [Finset.sum_eq_single_of_mem k (mem_filter.mpr ⟨mem_univ k, lt_irrefl k⟩)
        fun i hi hne => hu_gt (lt_of_le_of_ne (not_lt.mp (mem_filter.mp hi).2) hne.symm), hu_eq]
    linarith
  refine ⟨fun z => uFin (e.symm z), v (e k), fun z =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, ?_, fun z => ?_⟩
  · rw [Fintype.expect_eq_sum_div_card,
      show (∑ z : X, uFin (e.symm z)) = ∑ i : Fin M, uFin i by
        simpa only [Equiv.symm_apply_apply] using (e.sum_comp (fun z => uFin (e.symm z))).symm,
      hsum_u]
    exact mul_div_cancel_right₀ α (by positivity)
  · dsimp only
    set i := e.symm z
    have hvz : v z = v (e i) := by simp only [i, Equiv.apply_symm_apply]
    rw [hvz]
    rcases lt_trichotomy i k with hlt | heq | hgt
    · rw [hu_lt hlt, mul_one,
        max_eq_right (sub_nonneg.mpr (show v (e i) ≤ v (e k) from he_mono hlt.le))]
    · rw [heq, sub_self, zero_mul, max_self]
    · rw [hu_gt hgt, mul_zero,
        max_eq_left (sub_nonpos.mpr (show v (e k) ≤ v (e i) from he_mono hgt.le))]

/-- **Hahn–Banach primal existence from robust Forster sign-rank** [ChattopadhyayMande2018]:
for every `g : (ι → Bool) → Bool`, there exists a real function `p` with Fourier `ℓ₁`-norm at
most `1` that weakly sign-represents `g` in `[0, 1]` with average correlation at least
`1 / signRank (fun x y => g (x + y))`. -/
theorem exists_fourierL1_primal_of_signRank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) :
    ∃ p : (ι → Bool) → ℝ,
      (∑ S : Finset ι, |fourierCoeff p S|) ≤ 1 ∧
      (∀ z : ι → Bool, 0 ≤ signVal (g z) * p z ∧ signVal (g z) * p z ≤ 1) ∧
      1 / (signRank (fun x y : ι → Bool => g (x + y)) : ℝ) ≤
        𝔼 z : ι → Bool, signVal (g z) * p z := by
  classical
  let R : ℝ := (signRank (fun x y : ι → Bool => g (x + y)) : ℝ)
  have hR_ge_one : 1 ≤ R :=
    Nat.one_le_cast.mpr (Nat.succ_le_of_lt (signRank_pos (fun x y : ι → Bool => g (x + y))))
  have hR_pos : 0 < R := by linarith
  set α : ℝ := 1 / R
  let E := (ι → Bool) → ℝ
  let F : E := fun z => signVal (g z)
  have hFF (u : E) (z : ι → Bool) : F z * (F z * u z) = u z := by
    rw [← mul_assoc, show F z * F z = 1 from signVal_mul_self (g z), one_mul]
  let mulF : E →ₗ[ℝ] E :=
    { toFun := fun u z => F z * u z
      map_add' := fun u v => funext fun z => mul_add _ _ _
      map_smul' := fun a u => funext fun z => by
        change F z * (a * u z) = a * (F z * u z)
        ring }
  have hmulF (u : E) (z : ι → Bool) : mulF u z = F z * u z := rfl
  let Bhat : Set (Finset ι → ℝ) := {c | (∑ S : Finset ι, |c S|) ≤ 1}
  have hBhat_conv : Convex ℝ Bhat := fun c₁ hc₁ c₂ hc₂ a b ha hb hab =>
    (sum_le_sum fun S _ => (abs_add_le (a * c₁ S) (b * c₂ S)).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]).trans <| by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith [show (∑ S, |c₁ S|) ≤ 1 from hc₁, show (∑ S, |c₂ S|) ≤ 1 from hc₂]
  have hBhat_compact : IsCompact Bhat :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
      (isClosed_le (continuous_finsetSum univ fun S _ => (continuous_apply S).abs) continuous_const)
      fun c hc S _ => abs_le.mp <|
        (Finset.single_le_sum (f := fun T => |c T|) (fun _ _ => abs_nonneg _) (mem_univ S)).trans hc
  let A : Set E := (fourierTransform.symm : (Finset ι → ℝ) ≃ₗ[ℝ] E).toLinearMap '' Bhat
  let U : Set E := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) ∩ {u : E | α ≤ 𝔼 z, u z}
  let D : Set E := mulF '' U
  have hU_conv : Convex ℝ U :=
    (convex_pi fun _ _ => convex_Icc (0 : ℝ) 1).inter fun u₁ hu₁ u₂ hu₂ a b ha hb hab => by
      change α ≤ 𝔼 z, (a * u₁ z + b * u₂ z)
      rw [expect_add_distrib, ← mul_expect, ← mul_expect]
      exact (show a * α + b * α = α by rw [← add_mul, hab, one_mul]).symm.trans_le
        (add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hu₂ hb))
  have hU_compact : IsCompact U :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right <| by
      simp_rw [Fintype.expect_eq_sum_div_card]
      exact isClosed_le continuous_const <|
        (continuous_finsetSum univ fun z _ => continuous_apply z).div_const _
  by_cases h0 : (0 : E) ∈ A - D
  · rcases Set.mem_sub.mp h0 with ⟨_, ⟨c, hc, rfl⟩, _, ⟨u, ⟨hu1, hu2⟩, rfl⟩, hpq⟩
    have heq : fourierTransform.symm c = mulF u := sub_eq_zero.mp hpq
    refine ⟨mulF u, ?_, fun z => ?_, ?_⟩
    · rwa [← heq, show fourierCoeff (fourierTransform.symm c) = c from
        fourierTransform.apply_symm_apply c]
    · simpa only [F, hmulF, hFF] using Set.mem_Icc.mp (hu1 z (Set.mem_univ z))
    · simpa only [F, hmulF, hFF] using (show α ≤ 𝔼 z, u z from hu2)
  exfalso
  obtain ⟨L, c, hL_lt, hc_lt⟩ := geometric_hahn_banach_closed_point
    ((hBhat_conv.linear_image _).sub (hU_conv.linear_image mulF))
    (sub_eq_add_neg A D ▸
      ((hBhat_compact.image (continuous_pi fun z =>
          continuous_finsetSum univ fun S _ => (continuous_apply S).mul continuous_const)).add
        (hU_compact.image (continuous_pi fun z =>
          continuous_const.mul (continuous_apply z))).neg).isClosed) h0
  have hc_neg : c < 0 := by simpa only [map_zero] using hc_lt
  set C : ℝ := (2 : ℝ) ^ Fintype.card ι
  let ψ : E := fun z => C * L (Pi.single z 1)
  have hL_eq (h : E) : L h = 𝔼 z : ι → Bool, ψ z * h z := by
    conv_lhs =>
      rw [show h = ∑ z : ι → Bool, h z • Pi.single z (1 : ℝ) from funext fun x => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
          mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]]
    rw [map_sum, Fintype.expect_eq_sum_div_card,
      show (Fintype.card (ι → Bool) : ℝ) = C by
        simp only [C, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat],
      show (∑ z : ι → Bool, ψ z * h z) = C * ∑ z : ι → Bool, L (h z • Pi.single z 1) by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun z _ => by
          rw [map_smul, smul_eq_mul]
          dsimp only [ψ]
          ring,
      mul_div_cancel_left₀ _ (by positivity)]
  obtain ⟨u, τ, hu_bnd, hexp_u, hhinge⟩ :=
    exists_quantile_hinge (fun z => F z * ψ z) (α := α) (by positivity)
      (div_le_one_of_le₀ hR_ge_one hR_pos.le)
  have hhinge_exp : (𝔼 z : ι → Bool, max 0 (τ - F z * ψ z)) = τ * α - L (mulF u) := by
    rw [show (fun z : ι → Bool => max 0 (τ - F z * ψ z)) = fun z => τ * u z - ψ z * mulF u z from
        funext fun z => by
          rw [hhinge z, hmulF]
          ring,
      expect_sub_distrib, ← mul_expect, hexp_u, ← hL_eq (mulF u)]
  let Lmax : ℝ := Finset.univ.sup' univ_nonempty fun S : Finset ι => |fourierCoeff ψ S|
  obtain ⟨S₀, -, hS₀⟩ :=
    Finset.exists_mem_eq_sup' univ_nonempty (fun S : Finset ι => |fourierCoeff ψ S|)
  have hchi_lt (s : ℝ) (hs : |s| = 1) : s * fourierCoeff ψ S₀ - L (mulF u) < c := by
    have hlt := hL_lt _ (Set.sub_mem_sub (a := fun z : ι → Bool => s * chi ℝ S₀ z)
      ⟨Pi.single S₀ s, by
        change (∑ T : Finset ι, |(Pi.single S₀ s : Finset ι → ℝ) T|) ≤ 1
        simp only [Pi.single_apply, apply_ite abs, abs_zero, hs, sum_ite_eq', mem_univ,
          ite_true, le_refl],
        funext fun z => by
          change (∑ T : Finset ι, (Pi.single S₀ s : Finset ι → ℝ) T * chi ℝ T z) = s * chi ℝ S₀ z
          simp only [Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]⟩
      ⟨u, ⟨fun z _ => hu_bnd z, hexp_u.ge⟩, rfl⟩)
    rw [map_sub, hL_eq] at hlt
    rwa [show (𝔼 z : ι → Bool, ψ z * (s * chi ℝ S₀ z)) = s * fourierCoeff ψ S₀ by
      rw [fourierCoeff, mul_expect]
      exact expect_congr rfl fun _ _ => by ring] at hlt
  have hLmax_lt : Lmax < L (mulF u) := by
    rw [show Lmax = |fourierCoeff ψ S₀| from hS₀, abs_lt]
    exact ⟨by linarith [hchi_lt (-1) (by norm_num)], by linarith [hchi_lt 1 abs_one]⟩
  have hforster := forster_xor_robust_bound g ψ (μ := τ) (L := Lmax)
    fun S => Finset.le_sup' (fun S : Finset ι => |fourierCoeff ψ S|) (mem_univ S)
  change τ ≤ (Lmax + 𝔼 z : ι → Bool, max 0 (τ - F z * ψ z)) * R at hforster
  rw [hhinge_exp] at hforster
  nlinarith [show (Lmax + (τ * α - L (mulF u))) * R = τ + (Lmax - L (mulF u)) * R by
    linear_combination τ * (div_mul_cancel₀ 1 hR_pos.ne')]

end Cslib.Communication
