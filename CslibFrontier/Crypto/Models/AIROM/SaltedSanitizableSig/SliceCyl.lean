/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Generic Uniform-Slice Cylinder Helpers for Signer-Accountability

Internal proof scaffolding shared by `SigAccCham.lean` and `SigAccTagHit.lean` (not re-exported by
the umbrella module). Provides cylinder averages `sliceCyl` over a uniform random function
`g : U -> R` conditioned on agreement with a reference function `g0` on a list `seen : List U`,
together with linearity, fresh-coordinate splitting, coordinate-shift independence, and finite
indicator-sum bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability

section SliceCyl

variable {U R : Type} [Fintype U] [DecidableEq U] [Fintype R] [DecidableEq R]

/-- Average of `F g` over `g ~ uniformOracle U R` restricted to the cylinder
`{ g | forall u in seen, g u = g0 u }`. -/
@[expose] public noncomputable def sliceCyl [Nonempty R] (seen : List U) (g0 : U → R)
    (F : (U → R) → ℝ) : ℝ :=
  ∑ g : U → R, (uniformOracle U R g).toReal * if ∀ u ∈ seen, g u = g0 u then F g else 0

/-- `sliceCyl` preserves nonnegativity. -/
public theorem sliceCyl_nonneg [Nonempty R] (seen : List U) (g0 : U → R) {F : (U → R) → ℝ}
    (hF : ∀ g, 0 ≤ F g) : 0 ≤ sliceCyl seen g0 F :=
  Finset.sum_nonneg fun g _ => mul_nonneg ENNReal.toReal_nonneg (by
    split_ifs
    · exact hF g
    · exact le_rfl)

/-- `sliceCyl` of the zero function is `0`. -/
public theorem sliceCyl_zero [Nonempty R] (seen : List U) (g0 : U → R) :
    sliceCyl seen g0 (fun _ => 0) = 0 := by
  simp [sliceCyl]

/-- `sliceCyl` on the empty cylinder of the constant `1` function equals `1`. -/
public theorem sliceCyl_nil_one [Nonempty R] (g0 : U → R) :
    sliceCyl ([] : List U) g0 (fun _ => 1) = 1 := by
  simp [sliceCyl, Probability.PMF.sum_toReal]

/-- Pointwise congruence on the cylinder event. -/
public theorem sliceCyl_congr [Nonempty R] (seen : List U) (g0 : U → R) {F1 F2 : (U → R) → ℝ}
    (h : ∀ g, (∀ u ∈ seen, g u = g0 u) → F1 g = F2 g) :
    sliceCyl seen g0 F1 = sliceCyl seen g0 F2 :=
  Finset.sum_congr rfl fun g _ => congrArg _ (by
    by_cases hc : ∀ u ∈ seen, g u = g0 u
    · simp [h g hc]
    · simp [hc])

/-- Pointwise monotonicity on the cylinder event. -/
public theorem sliceCyl_le_of_forall [Nonempty R] (seen : List U) (g0 : U → R)
    {F1 F2 : (U → R) → ℝ} (h : ∀ g, (∀ u ∈ seen, g u = g0 u) → F1 g ≤ F2 g) :
    sliceCyl seen g0 F1 ≤ sliceCyl seen g0 F2 :=
  Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (by
    by_cases hc : ∀ u ∈ seen, g u = g0 u
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact h g hc
    · rw [ite_eq_right hc, ite_eq_right hc]) ENNReal.toReal_nonneg

/-- Upper bound by cylinder mass when `F g <= 1`. -/
public theorem sliceCyl_le_one [Nonempty R] (seen : List U) (g0 : U → R) {F : (U → R) → ℝ}
    (hF : ∀ g, F g ≤ 1) : sliceCyl seen g0 F ≤ sliceCyl seen g0 (fun _ => 1) :=
  sliceCyl_le_of_forall seen g0 fun g _ => hF g

/-- Pulls a scalar factor and finite sum out of `sliceCyl`. -/
public theorem sliceCyl_mul_sum [Nonempty R] {ι : Type} (s : Finset ι) (seen : List U)
    (g0 : U → R) (c : ℝ) (F : ι → (U → R) → ℝ) :
    sliceCyl seen g0 (fun g => c * ∑ i ∈ s, F i g) = c * ∑ i ∈ s, sliceCyl seen g0 (F i) := by
  unfold sliceCyl
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hc : ∀ u ∈ seen, g u = g0 u
  · simp only [ite_eq_left hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [ite_eq_right hc, mul_zero, Finset.sum_const_zero]

/-- Pulls a uniform-factor finite sum `sum_i (c * F i g)` out of `sliceCyl`. -/
public theorem sliceCyl_sum_mul [Nonempty R] {ι : Type} (s : Finset ι) (seen : List U)
    (g0 : U → R) (c : ℝ) (F : ι → (U → R) → ℝ) :
    sliceCyl seen g0 (fun g => ∑ i ∈ s, c * F i g) = c * ∑ i ∈ s, sliceCyl seen g0 (F i) := by
  simp_rw [← Finset.mul_sum]
  exact sliceCyl_mul_sum s seen g0 c F

/-- Pulls a `PMF`-weighted `tsum` out of `sliceCyl` and applies a uniform support bound. -/
public theorem sliceCyl_tsum_pmf_le [Nonempty R] {β : Type} (ν : PMF β) (seen : List U)
    (g0 : U → R) (F : β → (U → R) → ℝ) (hF : ∀ b g, 0 ≤ F b g ∧ F b g ≤ 1) {C : ℝ}
    (hbound : ∀ b ∈ ν.support, sliceCyl seen g0 (F b) ≤ C * sliceCyl seen g0 (fun _ => 1)) :
    sliceCyl seen g0 (fun g => ∑' b, (ν b).toReal * F b g) ≤
      C * sliceCyl seen g0 (fun _ => 1) := by
  have hsw : sliceCyl seen g0 (fun g => ∑' b, (ν b).toReal * F b g) =
      ∑' b, (ν b).toReal * sliceCyl seen g0 (F b) := by
    unfold sliceCyl
    have h1 (g : U → R) : (uniformOracle U R g).toReal *
        (if ∀ u ∈ seen, g u = g0 u then ∑' b, (ν b).toReal * F b g else 0) =
        ∑' b, (ν b).toReal * ((uniformOracle U R g).toReal *
          if ∀ u ∈ seen, g u = g0 u then F b g else 0) := by
      by_cases hc : ∀ u ∈ seen, g u = g0 u
      · simp only [ite_eq_left hc, ← tsum_mul_left]
        exact tsum_congr fun b => by ring
      · simp only [ite_eq_right hc, mul_zero, tsum_zero]
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum]
    · exact tsum_congr fun b => by rw [← Finset.mul_sum]
    · intro g _
      exact Summable.of_nonneg_of_le
        (fun b => mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg (by
          split_ifs
          · exact (hF b g).1
          · exact le_rfl)))
        (fun b => mul_le_of_le_one_right ENNReal.toReal_nonneg
          ((mul_le_of_le_one_right ENNReal.toReal_nonneg (by
            split_ifs
            · exact (hF b g).2
            · exact zero_le_one)).trans
            (Probability.PMF.toReal_apply_le_one _ _)))
        (Probability.PMF.summable_toReal ν)
  rw [hsw]
  have hsL : Summable fun b => (ν b).toReal * sliceCyl seen g0 (F b) :=
    Summable.of_nonneg_of_le
      (fun b => mul_nonneg ENNReal.toReal_nonneg (sliceCyl_nonneg seen g0 fun g => (hF b g).1))
      (fun b => mul_le_of_le_one_right ENNReal.toReal_nonneg
        ((sliceCyl_le_one seen g0 fun g => (hF b g).2).trans
          ((Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
            (by split_ifs <;> norm_num)).trans_eq (Probability.PMF.sum_toReal _))))
      (Probability.PMF.summable_toReal ν)
  refine (Summable.tsum_le_tsum (fun b => ?_) hsL
    ((Probability.PMF.summable_toReal ν).mul_right _)).trans_eq
    (by rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul])
  by_cases hb : b ∈ ν.support
  · exact mul_le_mul_of_nonneg_left (hbound b hb) ENNReal.toReal_nonneg
  · rw [PMF.mem_support_iff, not_not] at hb
    simp [hb]

/-- Splits a cylinder average along a fresh coordinate `u` not in `seen`. -/
public theorem sliceCyl_split_fresh [Nonempty R] {seen : List U} {u : U} (hu : u ∉ seen)
    (g0 : U → R) (F : R → (U → R) → ℝ) :
    sliceCyl seen g0 (fun g => F (g u) g) =
      ∑ y : R, sliceCyl (u :: seen) (Function.update g0 u y) (fun g => F y g) := by
  unfold sliceCyl
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single (g u)]
  · congr 1
    by_cases hseen : ∀ w ∈ seen, g w = g0 w
    · have hcons : ∀ w ∈ u :: seen, g w = Function.update g0 u (g u) w := fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hws
        · simp
        · rw [Function.update_of_ne (fun (h : w = u) => hu (h ▸ hws))]
          exact hseen w hws
      rw [ite_eq_left hseen, ite_eq_left hcons]
    · have hcons : ¬ ∀ w ∈ u :: seen, g w = Function.update g0 u (g u) w := fun hc =>
        hseen fun w hw => by
          have h := hc w (List.mem_cons_of_mem u hw)
          rwa [Function.update_of_ne (fun (he : w = u) => hu (he ▸ hw))] at h
      rw [ite_eq_right hseen, ite_eq_right hcons]
  · intro y _ hne
    have hnot : ¬ ∀ w ∈ u :: seen, g w = Function.update g0 u y w := fun hc =>
      hne.symm (by simpa using hc u List.mem_cons_self)
    rw [ite_eq_right hnot, mul_zero]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

/-- Fresh-coordinate shift independence: if `F` ignores coordinate `u` not in `seen`, then
restricting to `g u = v` scales `sliceCyl` by `1 / |R|`. -/
public theorem sliceCyl_indep_fresh [AddCommGroup R] {seen : List U} {u : U} (hu : u ∉ seen)
    (g0 : U → R) (v : R) (F : (U → R) → ℝ) (hF : ∀ g y, F (Function.update g u y) = F g) :
    sliceCyl (u :: seen) (Function.update g0 u v) F =
      (Fintype.card R : ℝ)⁻¹ * sliceCyl seen g0 F := by
  have heq (y : R) :
      sliceCyl (u :: seen) (Function.update g0 u y) F =
        sliceCyl (u :: seen) (Function.update g0 u v) F := by
    let e : (U → R) ≃ (U → R) :=
      { toFun := fun g => Function.update g u (g u + (v - y))
        invFun := fun g => Function.update g u (g u - (v - y))
        left_inv := fun g => by
          funext w
          by_cases hw : w = u
          · subst hw
            simp
          · simp [hw]
        right_inv := fun g => by
          funext w
          by_cases hw : w = u
          · subst hw
            simp
          · simp [hw] }
    unfold sliceCyl
    refine Fintype.sum_equiv e _ _ fun g => ?_
    have hunif : (uniformOracle U R g).toReal = (uniformOracle U R (e g)).toReal := by
      simp [uniformOracle, PMF.uniformOfFintype_apply]
    have hiff : (∀ w ∈ u :: seen, g w = Function.update g0 u y w) ↔
        ∀ w ∈ u :: seen, e g w = Function.update g0 u v w := by
      constructor <;> intro h w hw
      · rcases List.mem_cons.mp hw with rfl | hws
        · have hgu : g w = y := by simpa using h w List.mem_cons_self
          simp [e, hgu]
        · have hne : w ≠ u := fun he => hu (he ▸ hws : u ∈ seen)
          simpa [e, hne] using h w (List.mem_cons_of_mem u hws)
      · rcases List.mem_cons.mp hw with rfl | hws
        · have hgu : g w + (v - y) = v := by simpa [e] using h w List.mem_cons_self
          simp only [Function.update_self]
          exact add_right_cancel (b := v - y) (by simpa [sub_add_cancel] using hgu)
        · have hne : w ≠ u := fun he => hu (he ▸ hws : u ∈ seen)
          simpa [e, hne] using h w (List.mem_cons_of_mem u hws)
    have hFe : F (e g) = F g := hF g (g u + (v - y))
    rw [hunif, hFe]
    by_cases hc : ∀ w ∈ u :: seen, g w = Function.update g0 u y w
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
  have hsum : sliceCyl seen g0 F =
      (Fintype.card R : ℝ) * sliceCyl (u :: seen) (Function.update g0 u v) F := by
    rw [sliceCyl_split_fresh hu g0 (fun _ g => F g)]
    simp_rw [heq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- Specializes `sliceCyl_indep_fresh` to cylinder mass `F = fun _ => 1`. -/
public theorem sliceCyl_coord_uniform [AddCommGroup R] {seen : List U} {u : U} (hu : u ∉ seen)
    (g0 : U → R) (v : R) :
    sliceCyl (u :: seen) (Function.update g0 u v) (fun _ => 1) =
      (Fintype.card R : ℝ)⁻¹ * sliceCyl seen g0 (fun _ => 1) :=
  sliceCyl_indep_fresh hu g0 v (fun _ => 1) fun _ _ => rfl

/-- Support congruence for `PMF.bind`. -/
public theorem pmf_bind_congr_support {α β : Type} (μ : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ μ.support, f x = g x) : μ.bind f = μ.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ μ.support
  · rw [h x hx]
  · rw [PMF.mem_support_iff, not_not] at hx
    simp [hx]

/-- Indicator-vs-fallback finite sum bound: if at most `k` elements satisfy `P`, then
`sum_x (if P x then 1 else c) <= k + |A| * c` for `0 <= c`. -/
public theorem sum_ite_one_else_le {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    {c : ℝ} (hc : 0 ≤ c) {k : ℝ} (hk : ((Finset.univ.filter P).card : ℝ) ≤ k) :
    ∑ x : α, (if P x then (1 : ℝ) else c) ≤ k + (Fintype.card α : ℝ) * c := by
  calc ∑ x : α, (if P x then (1 : ℝ) else c)
      ≤ ∑ x : α, ((if P x then (1 : ℝ) else 0) + c) :=
        Finset.sum_le_sum fun x _ => by split_ifs <;> linarith
    _ = ((Finset.univ.filter P).card : ℝ) + (Fintype.card α : ℝ) * c := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ ≤ k + (Fintype.card α : ℝ) * c := by linarith

/-- Averages a cylinder inequality across a uniform `Fin (d + 1)` sample. -/
public theorem sliceCyl_unifFin_avg_le [Nonempty R] {d : ℕ} (seen : List U) (g0 : U → R)
    (F G : Fin (d + 1) → (U → R) → ℝ) {B : ℝ}
    (h : ∀ c : Fin (d + 1), sliceCyl seen g0 (F c) ≤ sliceCyl seen g0 (G c) + B) :
    sliceCyl seen g0 (fun g => ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1), F c g) ≤
      sliceCyl seen g0 (fun g => ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1), G c g) + B := by
  rw [sliceCyl_mul_sum, sliceCyl_mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => h c)
    (by positivity)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), one_mul]

end SliceCyl

end Cslib.Crypto.AIROM.SaltedSanitizableSig
