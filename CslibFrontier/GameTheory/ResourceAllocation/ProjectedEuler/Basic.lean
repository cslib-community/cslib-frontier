/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.NetworkUtilityMax.Lyapunov
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Projected Euler discretization and uniqueness for projected orthant dynamics

This module provides:

1. **Monotonicity and uniqueness**: `sub_mul_projDrift_sub_le` and
   `eqOn_of_monotone_projDrift_traj` prove global uniqueness on `[0, ∞)` for Carathéodory
   projected-orthant trajectories with monotone unprojected drift.
2. **Projected Euler scheme and grid estimates**: `projEulerSeq`, `projEulerInterp`, global
   Lipschitz estimates for the piecewise-linear interpolant (`abs_projEulerInterp_sub_le`), and
   grid-endpoint and continuity-modulus helpers used by the compact-selection existence theorem
   in `ProjectedEuler.CompactSelection`.

## Main definitions

* `Cslib.GameTheory.projEulerSeq`: explicit projected Euler sequence on the nonnegative orthant.
* `Cslib.GameTheory.projEulerInterp`: piecewise-linear interpolant of an Euler sequence.

## Main results

* `Cslib.GameTheory.sub_mul_projDrift_sub_le`
* `Cslib.GameTheory.eqOn_of_monotone_projDrift_traj`
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Monotonicity of `projDrift` and global uniqueness -/

/-- Two-point monotonicity inequality for the orthant projection `projDrift`: for `0 ≤ p` and
`0 ≤ q`, `(p - q) * (projDrift a p - projDrift b q) ≤ (p - q) * (a - b)`. -/
theorem sub_mul_projDrift_sub_le {a b p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p - q) * (projDrift a p - projDrift b q) ≤ (p - q) * (a - b) := by
  have h1 : (p - q) * projDrift a p ≤ (p - q) * a := mul_projDrift_le hp hq
  have h2 : (q - p) * projDrift b q ≤ (q - p) * b := mul_projDrift_le hq hp
  linarith

/-- Global uniqueness of Carathéodory projected-orthant trajectories under a monotone unprojected
drift: if `p₁ 0 = p₂ 0` and `∑ l, (p₁ s l - p₂ s l) * (F₁ s l - F₂ s l) ≤ 0` for all `s ≥ 0`, then
`p₁ t = p₂ t` for all `t ≥ 0`. -/
theorem eqOn_of_monotone_projDrift_traj {L : Type*} [Fintype L]
    {p₁ p₂ F₁ F₂ : ℝ → L → ℝ}
    (hp₁0 : ∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p₁ t l)
    (hp₂0 : ∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p₂ t l)
    (hp₁ : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => projDrift (F₁ s l) (p₁ s l)) volume 0 t ∧
        p₁ t l = p₁ 0 l + ∫ s in (0 : ℝ)..t, projDrift (F₁ s l) (p₁ s l))
    (hp₂ : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => projDrift (F₂ s l) (p₂ s l)) volume 0 t ∧
        p₂ t l = p₂ 0 l + ∫ s in (0 : ℝ)..t, projDrift (F₂ s l) (p₂ s l))
    (hinit : p₁ 0 = p₂ 0)
    (hmono : ∀ s ∈ Ici (0 : ℝ), ∑ l, (p₁ s l - p₂ s l) * (F₁ s l - F₂ s l) ≤ 0) :
    ∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t := by
  let q : ℝ → L → ℝ := fun t l => p₁ t l - p₂ t l
  let dq : ℝ → L → ℝ := fun s l => projDrift (F₁ s l) (p₁ s l) - projDrift (F₂ s l) (p₂ s l)
  have hq_traj : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => dq s l) volume 0 t ∧
        q t l = q 0 l + ∫ s in (0 : ℝ)..t, dq s l := fun l t ht => by
    refine ⟨(hp₁ l t ht).1.sub (hp₂ l t ht).1, ?_⟩
    rw [intervalIntegral.integral_sub (hp₁ l t ht).1 (hp₂ l t ht).1]
    dsimp only [q]
    linarith [(hp₁ l t ht).2, (hp₂ l t ht).2]
  intro t ht
  obtain ⟨hint, heq⟩ := lyapunov_sub_eq_integral (pStar := (0 : L → ℝ)) hq_traj le_rfl ht
  simp only [Pi.zero_apply] at heq hint
  have hq0_eq : q 0 = 0 := funext fun l => by simp [q, hinit]
  have hV0 : lyapunov (0 : L → ℝ) (q 0) = 0 := by rw [hq0_eq, lyapunov_eq_zero_iff]
  have hint_nonpos : ∫ s in (0 : ℝ)..t, ∑ l, (q s l - 0) * dq s l ≤ 0 := by
    have hle := intervalIntegral.integral_mono_on ht hint intervalIntegrable_const fun s hs => by
      have hs0 : s ∈ Ici (0 : ℝ) := hs.1
      calc ∑ l, (q s l - 0) * dq s l
          = ∑ l, (p₁ s l - p₂ s l) * (projDrift (F₁ s l) (p₁ s l) - projDrift (F₂ s l) (p₂ s l)) :=
            Finset.sum_congr rfl fun l _ => by simp [q, dq]
        _ ≤ ∑ l, (p₁ s l - p₂ s l) * (F₁ s l - F₂ s l) :=
            Finset.sum_le_sum fun l _ => sub_mul_projDrift_sub_le (hp₁0 s hs0 l) (hp₂0 s hs0 l)
        _ ≤ 0 := hmono s hs0
    rwa [intervalIntegral.integral_zero] at hle
  have hVt0 : lyapunov (0 : L → ℝ) (q t) = 0 :=
    le_antisymm (by linarith) (lyapunov_nonneg 0 (q t))
  have hqt0 : q t = 0 := lyapunov_eq_zero_iff.mp hVt0
  funext l
  have hl := congrFun hqt0 l
  simp only [q, Pi.zero_apply, sub_eq_zero] at hl
  exact hl

/-! ### Explicit projected Euler discretization and grid estimates -/

/-- Explicit projected Euler sequence with step size `h` on the nonnegative orthant:
`p_{k + 1, l} = max 0 (p_{k, l} + h * (g (p_k) l - (c₀ l + svc (sel p_k) l)))`. -/
@[expose] noncomputable def projEulerSeq {L S : Type*}
    (g : (L → ℝ) → L → ℝ) (c₀ : L → ℝ) (svc : (S → ℝ) →ₗ[ℝ] (L → ℝ))
    (sel : (L → ℝ) → (S → ℝ)) (p₀ : L → ℝ) (h : ℝ) : ℕ → L → ℝ
  | 0 => p₀
  | k + 1 => fun l =>
      let pk := projEulerSeq g c₀ svc sel p₀ h k
      max 0 (pk l + h * (g pk l - (c₀ l + svc (sel pk) l)))

/-- Piecewise-linear interpolation of an Euler sequence `seq` with uniform step size `h > 0`,
extended constantly by `seq 0` for `t ≤ 0`. -/
@[expose] noncomputable def projEulerInterp {L : Type*}
    (seq : ℕ → L → ℝ) (h t : ℝ) (l : L) : ℝ :=
  if t ≤ 0 then seq 0 l
  else
    let k : ℕ := Nat.floor (t / h)
    let θ : ℝ := t / h - (k : ℝ)
    (1 - θ) * seq k l + θ * seq (k + 1) l

theorem projEulerSeq_nonneg {L S : Type*}
    (g : (L → ℝ) → L → ℝ) (c₀ : L → ℝ) (svc : (S → ℝ) →ₗ[ℝ] (L → ℝ))
    (sel : (L → ℝ) → (S → ℝ)) {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l) (h : ℝ) :
    ∀ k l, 0 ≤ projEulerSeq g c₀ svc sel p₀ h k l
  | 0, l => hp₀ l
  | _ + 1, _ => le_max_left 0 _

theorem abs_max_zero_add_sub_le {a d h B : ℝ} (ha : 0 ≤ a) (hh : 0 < h)
    (hd : |d| ≤ B) : |max 0 (a + h * d) - a| ≤ h * B := by
  rcases le_or_gt 0 (a + h * d) with hpos | hneg
  · rw [max_eq_right hpos, add_sub_cancel_left, abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left hd hh.le
  · rw [max_eq_left hneg.le, zero_sub, abs_neg, abs_of_nonneg ha]
    have h1 : a ≤ h * (-d) := by linarith
    have h2 : -d ≤ B := (neg_le_abs d).trans hd
    have h3 : h * (-d) ≤ h * B := mul_le_mul_of_nonneg_left h2 hh.le
    linarith

theorem projEulerInterp_zero {L : Type*} (seq : ℕ → L → ℝ) (h : ℝ) :
    projEulerInterp seq h 0 = seq 0 := by
  funext l
  simp [projEulerInterp]

private theorem projEulerInterp_nat_mul {L : Type*} (seq : ℕ → L → ℝ) {h : ℝ} (hh : 0 < h)
    (k : ℕ) (l : L) : projEulerInterp seq h ((k : ℝ) * h) l = seq k l := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [projEulerInterp]
  · have hpos : 0 < (k : ℝ) * h := mul_pos (Nat.cast_pos.mpr hk) hh
    simp only [projEulerInterp, not_le.mpr hpos, ↓reduceIte, mul_div_cancel_right₀ _ hh.ne',
      Nat.floor_natCast, sub_self, sub_zero, one_mul, zero_mul, add_zero]

theorem projEulerInterp_nonneg {L : Type*} {seq : ℕ → L → ℝ}
    (hseq : ∀ k l, 0 ≤ seq k l) {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (l : L) :
    0 ≤ projEulerInterp seq h t l := by
  unfold projEulerInterp
  split_ifs with hle
  · exact hseq 0 l
  · have hdiv : 0 ≤ t / h := div_nonneg ht hh.le
    have hθ0 : 0 ≤ t / h - (Nat.floor (t / h) : ℝ) := sub_nonneg.mpr (Nat.floor_le hdiv)
    have hθ1 : t / h - (Nat.floor (t / h) : ℝ) ≤ 1 := by
      linarith [Nat.lt_floor_add_one (t / h)]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (hseq _ l)) (mul_nonneg hθ0 (hseq _ l))

theorem sum_Ico_succ_sub_self (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show a + (m + 1) = (a + m) + 1 by omega, Finset.sum_Ico_succ_top (Nat.le_add_right a m),
      ih]
    ring

private theorem abs_projEulerInterp_sub_le_of_le {L : Type*} {seq : ℕ → L → ℝ} {h B : ℝ}
    (hh : 0 < h) (hstep : ∀ k l, |seq (k + 1) l - seq k l| ≤ h * B)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (l : L) :
    |projEulerInterp seq h t l - projEulerInterp seq h s l| ≤ B * (t - s) := by
  have hformula : ∀ u : ℝ, 0 ≤ u →
      projEulerInterp seq h u l =
        (1 - (u / h - (Nat.floor (u / h) : ℝ))) * seq (Nat.floor (u / h)) l +
        (u / h - (Nat.floor (u / h) : ℝ)) * seq (Nat.floor (u / h) + 1) l := fun u hu => by
    rcases eq_or_lt_of_le hu with rfl | hpos
    · simp [projEulerInterp]
    · simp [projEulerInterp, not_le.mpr hpos]
  have hcell : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      b ≤ ((Nat.floor (a / h) + 1 : ℕ) : ℝ) * h →
      |projEulerInterp seq h b l - projEulerInterp seq h a l| ≤ B * (b - a) := by
    intro a b ha hab hb_le
    set k := Nat.floor (a / h)
    have hfa := hformula a ha
    have hfb : projEulerInterp seq h b l =
        (1 - (b / h - (k : ℝ))) * seq k l + (b / h - (k : ℝ)) * seq (k + 1) l := by
      rcases eq_or_lt_of_le hb_le with rfl | hb_lt
      · rw [projEulerInterp_nat_mul seq hh (k + 1) l, mul_div_cancel_right₀ _ hh.ne']
        push_cast
        ring
      · have hkb : Nat.floor (b / h) = k :=
          le_antisymm (Nat.lt_succ_iff.mp ((Nat.floor_lt (div_nonneg (ha.trans hab) hh.le)).mpr
            ((div_lt_iff₀ hh).mpr hb_lt)))
            (Nat.floor_mono (div_le_div_of_nonneg_right hab hh.le))
        rw [hformula b (ha.trans hab), hkb]
    rw [hfb, hfa]
    have hdiff : ((1 - (b / h - (k : ℝ))) * seq k l + (b / h - (k : ℝ)) * seq (k + 1) l) -
        ((1 - (a / h - (k : ℝ))) * seq k l + (a / h - (k : ℝ)) * seq (k + 1) l) =
        ((b - a) / h) * (seq (k + 1) l - seq k l) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hh.le)]
    calc (b - a) / h * |seq (k + 1) l - seq k l|
        ≤ (b - a) / h * (h * B) :=
          mul_le_mul_of_nonneg_left (hstep k l) (div_nonneg (sub_nonneg.mpr hab) hh.le)
      _ = B * (b - a) := by field_simp [hh.ne']
  have hind : ∀ n : ℕ, ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      Nat.floor (b / h) - Nat.floor (a / h) = n →
      |projEulerInterp seq h b l - projEulerInterp seq h a l| ≤ B * (b - a) := by
    intro n
    induction n with
    | zero =>
      intro a b ha hab hsub
      have hfloor_eq : Nat.floor (b / h) = Nat.floor (a / h) :=
        le_antisymm (Nat.sub_eq_zero_iff_le.mp hsub)
          (Nat.floor_mono (div_le_div_of_nonneg_right hab hh.le))
      refine hcell ha hab ?_
      have hlt : b / h < (Nat.floor (a / h) : ℝ) + 1 := hfloor_eq ▸ Nat.lt_floor_add_one (b / h)
      push_cast
      exact ((div_lt_iff₀ hh).mp hlt).le
    | succ n ih =>
      intro a b ha hab hsub
      set k := Nat.floor (a / h)
      set u : ℝ := ((k + 1 : ℕ) : ℝ) * h
      have hau : a ≤ u := by
        have hlt : a / h < ((k + 1 : ℕ) : ℝ) := by
          push_cast
          exact Nat.lt_floor_add_one (a / h)
        exact ((div_lt_iff₀ hh).mp hlt).le
      have hub : u ≤ b := by
        have hk1 : k + 1 ≤ Nat.floor (b / h) := by omega
        exact (le_div_iff₀ hh).mp ((Nat.cast_le.mpr hk1).trans
          (Nat.floor_le (div_nonneg (ha.trans hab) hh.le)))
      have hfu : Nat.floor (u / h) = k + 1 := by
        rw [mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
      have h1 := hcell ha hau le_rfl
      have h2 := ih (ha.trans hau) hub (by rw [hfu]; omega)
      have htri : |projEulerInterp seq h b l - projEulerInterp seq h a l| ≤
          |projEulerInterp seq h b l - projEulerInterp seq h u l| +
          |projEulerInterp seq h u l - projEulerInterp seq h a l| := by
        simpa only [sub_add_sub_cancel] using abs_add_le
          (projEulerInterp seq h b l - projEulerInterp seq h u l)
          (projEulerInterp seq h u l - projEulerInterp seq h a l)
      linarith
  exact hind _ hs hst rfl

/-- Global `B`-Lipschitz estimate for `projEulerInterp` on `[0, ∞)`. -/
theorem abs_projEulerInterp_sub_le {L : Type*} {seq : ℕ → L → ℝ} {h B : ℝ}
    (hh : 0 < h) (hstep : ∀ k l, |seq (k + 1) l - seq k l| ≤ h * B)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (l : L) :
    |projEulerInterp seq h t l - projEulerInterp seq h s l| ≤ B * |t - s| := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact abs_projEulerInterp_sub_le_of_le hh hstep hs hst l
  · rw [abs_sub_comm (projEulerInterp seq h t l), abs_sub_comm t s,
      abs_of_nonneg (sub_nonneg.mpr hts)]
    exact abs_projEulerInterp_sub_le_of_le hh hstep ht hts l

/-- Finite uniform average `(1 / (k₂ - k₁)) ∑_{k ∈ Ico k₁ k₂} v k` of points in a convex set `K`
lies in `K`. -/
theorem avg_mem_of_convex {S : Type*} {K : Set (S → ℝ)} (hK : Convex ℝ K)
    {k₁ k₂ : ℕ} (hk : k₁ < k₂) {v : ℕ → S → ℝ} (hv : ∀ k ∈ Finset.Ico k₁ k₂, v k ∈ K) :
    (((k₂ - k₁ : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.Ico k₁ k₂, v k) ∈ K := by
  have hcard : (Finset.Ico k₁ k₂).card = k₂ - k₁ := Nat.card_Ico k₁ k₂
  have hpos : (0 : ℝ) < ((k₂ - k₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  have hsum_w : ∑ _k ∈ Finset.Ico k₁ k₂, (((k₂ - k₁ : ℕ) : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  have hmem := hK.sum_mem (t := Finset.Ico k₁ k₂) (w := fun _ => (((k₂ - k₁ : ℕ) : ℝ)⁻¹))
    (z := v) (fun _ _ => inv_nonneg.mpr hpos.le) hsum_w hv
  simpa only [Finset.smul_sum] using hmem

/-- Enlarging a modulus radius `r` on the nonnegative orthant by a small margin `ρ > 0` increases
oscillation of a continuous function `g` by at most `η`. -/
theorem exists_enlarged_orthant_modulus {L : Type*} [Finite L]
    {g : (L → ℝ) → L → ℝ} (hg_cont : ContinuousOn g {q | ∀ l', 0 ≤ q l'})
    {p₀ : L → ℝ} (hp₀ : ∀ l', 0 ≤ p₀ l') {r ε η : ℝ} (hr : 0 ≤ r) (hη : 0 < η) (l : L)
    (hg_mod : ∀ q, (∀ l', 0 ≤ q l') → (∀ l', |q l' - p₀ l'| ≤ r) → |g q l - g p₀ l| ≤ ε) :
    ∃ ρ > 0, ∀ q, (∀ l', 0 ≤ q l') → (∀ l', |q l' - p₀ l'| ≤ ρ + r) →
      |g q l - g p₀ l| ≤ ε + η := by
  let : Fintype L := Fintype.ofFinite L
  let bigBox : Set (L → ℝ) := Set.pi Set.univ fun l' => Icc 0 (p₀ l' + r + 1)
  have hbig_comp : IsCompact bigBox := isCompact_univ_pi fun _ => isCompact_Icc
  have hbig_cont : ContinuousOn (fun q => g q l) bigBox :=
    ((continuous_apply l).continuousOn.comp hg_cont (mapsTo_univ _ _)).mono
      fun q hq l' => (hq l' (Set.mem_univ l')).1
  obtain ⟨ρ, hρ_pos, hρ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp (hbig_comp.uniformContinuousOn_of_continuous hbig_cont) η hη
  refine ⟨min (ρ / 2) 1, lt_min (half_pos hρ_pos) zero_lt_one, fun q hq0 hq_dist => ?_⟩
  let q' : L → ℝ := fun l' => max (max 0 (p₀ l' - r)) (min (p₀ l' + r) (q l'))
  have hq'_nn : ∀ l', 0 ≤ q' l' := fun l' => (le_max_left 0 _).trans (le_max_left _ _)
  have hq'_le : ∀ l', q' l' ≤ p₀ l' + r := fun l' =>
    max_le (max_le (by linarith [hp₀ l']) (by linarith)) (min_le_left _ _)
  have hq'_ge : ∀ l', p₀ l' - r ≤ q' l' := fun l' => (le_max_right 0 _).trans (le_max_left _ _)
  have hq'_big : q' ∈ bigBox := fun l' _ => ⟨hq'_nn l', (hq'_le l').trans (by linarith)⟩
  have hq_big : q ∈ bigBox := fun l' _ =>
    ⟨hq0 l', by linarith [(abs_le.mp (hq_dist l')).2, (min_le_right (ρ / 2) 1 : min (ρ / 2) 1 ≤ 1)]⟩
  have hdist_qq' : dist q q' < ρ := by
    rw [dist_pi_lt_iff hρ_pos]
    intro l'
    rw [Real.dist_eq]
    have hd := abs_le.mp (hq_dist l')
    have hρ2 : min (ρ / 2) 1 ≤ ρ / 2 := min_le_left _ _
    dsimp only [q']
    rcases le_or_gt (q l') (p₀ l' - r) with hlo | hmid1
    · have hmax0 : max 0 (p₀ l' - r) = p₀ l' - r := max_eq_right (by linarith [hq0 l'])
      rw [hmax0, min_eq_right (by linarith), max_eq_left hlo,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith
    · rcases le_or_gt (q l') (p₀ l' + r) with hmid2 | hhi
      · rw [min_eq_right hmid2, max_eq_right (max_le (hq0 l') hmid1.le), sub_self, abs_zero]
        exact hρ_pos
      · rw [min_eq_left hhi.le, max_eq_right (max_le (by linarith [hp₀ l']) (by linarith)),
          abs_of_nonneg (by linarith)]
        linarith
  have hg_qq' := hρ_uc q hq_big q' hq'_big hdist_qq'
  rw [Real.dist_eq] at hg_qq'
  have hg_q' := hg_mod q' hq'_nn fun l' =>
    abs_le.mpr ⟨by linarith [hq'_ge l'], by linarith [hq'_le l']⟩
  have htri : |g q l - g p₀ l| ≤ |g q l - g q' l| + |g q' l - g p₀ l| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (g q l - g q' l) (g q' l - g p₀ l)
  linarith

/-- Endpoint approximation relating `p (t + δ) l - p t l` to Euler grid endpoints
`seq k₂ l - seq k₁ l` when `k₁ = ⌈t / h⌉` and `k₂ = ⌊(t + δ) / h⌋`. -/
theorem abs_sub_euler_endpoints_le {L : Type*} {seq : ℕ → L → ℝ} {p : ℝ → L → ℝ}
    {h t δ B tol : ℝ} (l : L) (hh : 0 < h) (ht : 0 ≤ t) (hB : 0 ≤ B) (hh3 : h < δ / 3)
    (hlip : ∀ s ∈ Ici (0 : ℝ), ∀ u ∈ Ici (0 : ℝ), |p u l - p s l| ≤ B * |u - s|)
    (hunif : ∀ s ∈ Icc (0 : ℝ) (t + δ), |projEulerInterp seq h s l - p s l| < tol) :
    |(p (t + δ) l - p t l) - (seq (Nat.floor ((t + δ) / h)) l - seq (Nat.ceil (t / h)) l)| ≤
      2 * tol + 2 * B * h := by
  let k₁ : ℕ := Nat.ceil (t / h)
  let k₂ : ℕ := Nat.floor ((t + δ) / h)
  have hδ : 0 < δ := by linarith
  have hk1_lo : t ≤ (k₁ : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hk1_hi : (k₁ : ℝ) * h ≤ t + h := by
    have h1 := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg ht hh.le)).le hh.le
    have h2 : (t / h + 1) * h = t + h := by field_simp [hh.ne']
    linarith
  have hk2_hi : (k₂ : ℝ) * h ≤ t + δ :=
    (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (by linarith) hh.le))
  have hk2_lo : t + δ - h ≤ (k₂ : ℝ) * h := by
    have h1 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ((t + δ) / h)).le hh.le
    have h2 : ((t + δ) / h) * h = t + δ := div_mul_cancel₀ _ hh.ne'
    linarith
  have hu1 := hunif ((k₁ : ℝ) * h) ⟨ht.trans hk1_lo, by linarith⟩
  have hu2 := hunif ((k₂ : ℝ) * h) ⟨by linarith, hk2_hi⟩
  rw [projEulerInterp_nat_mul _ hh] at hu1 hu2
  have hp1 := hlip t ht ((k₁ : ℝ) * h) (ht.trans hk1_lo)
  rw [abs_of_nonneg (sub_nonneg.mpr hk1_lo)] at hp1
  have hp2 := hlip ((k₂ : ℝ) * h) (Set.mem_Ici.mpr (by linarith)) (t + δ)
    (Set.mem_Ici.mpr (by linarith))
  rw [abs_of_nonneg (sub_nonneg.mpr hk2_hi)] at hp2
  have hlip1 : |p ((k₁ : ℝ) * h) l - p t l| ≤ B * h :=
    hp1.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
  have hlip2 : |p (t + δ) l - p ((k₂ : ℝ) * h) l| ≤ B * h :=
    hp2.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
  have hsub : (p (t + δ) l - p t l) - (seq k₂ l - seq k₁ l) =
      (p (t + δ) l - p ((k₂ : ℝ) * h) l) - (seq k₂ l - p ((k₂ : ℝ) * h) l) +
      (p ((k₁ : ℝ) * h) l - p t l) + (seq k₁ l - p ((k₁ : ℝ) * h) l) := by ring
  rw [hsub]
  have htri1 := abs_add_le
    ((p (t + δ) l - p ((k₂ : ℝ) * h) l) - (seq k₂ l - p ((k₂ : ℝ) * h) l) +
      (p ((k₁ : ℝ) * h) l - p t l))
    (seq k₁ l - p ((k₁ : ℝ) * h) l)
  have htri2 := abs_add_le
    ((p (t + δ) l - p ((k₂ : ℝ) * h) l) - (seq k₂ l - p ((k₂ : ℝ) * h) l))
    (p ((k₁ : ℝ) * h) l - p t l)
  have htri3 := abs_sub
    (p (t + δ) l - p ((k₂ : ℝ) * h) l)
    (seq k₂ l - p ((k₂ : ℝ) * h) l)
  linarith

theorem ceil_div_lt_floor_add_div {t δ h : ℝ} (ht : 0 ≤ t) (hh : 0 < h)
    (hh3 : h < δ / 3) : Nat.ceil (t / h) < Nat.floor ((t + δ) / h) := by
  have h1 : (Nat.ceil (t / h) : ℝ) < t / h + 1 := Nat.ceil_lt_add_one (div_nonneg ht hh.le)
  have h2 : (t + δ) / h - 1 < (Nat.floor ((t + δ) / h) : ℝ) := by
    linarith [Nat.lt_floor_add_one ((t + δ) / h)]
  have h3 : (t + δ) / h - t / h = δ / h := by ring
  have h4 : 3 < δ / h := (lt_div_iff₀ hh).mpr (by linarith)
  exact_mod_cast (by linarith : (Nat.ceil (t / h) : ℝ) < (Nat.floor ((t + δ) / h) : ℝ))

private theorem mul_step_mem_Icc_of_mem_Ico {t δ h : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hh : 0 < h)
    {k : ℕ} (hk : k ∈ Finset.Ico (Nat.ceil (t / h)) (Nat.floor ((t + δ) / h))) :
    t ≤ (k : ℝ) * h ∧ (k : ℝ) * h ≤ t + δ := by
  have hk1 : (Nat.ceil (t / h) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1
  have hk2 : (k : ℝ) ≤ (Nat.floor ((t + δ) / h) : ℝ) :=
    Nat.cast_le.mpr (Finset.mem_Ico.mp hk).2.le
  have hlo : t / h ≤ (Nat.ceil (t / h) : ℝ) := Nat.le_ceil _
  have hhi : (Nat.floor ((t + δ) / h) : ℝ) ≤ (t + δ) / h :=
    Nat.floor_le (div_nonneg (by linarith) hh.le)
  exact ⟨(div_le_iff₀ hh).mp (hlo.trans hk1), (le_div_iff₀ hh).mp (hk2.trans hhi)⟩

theorem sub_ceil_floor_mul_bounds {t δ h : ℝ} (ht : 0 ≤ t) (hh : 0 < h)
    (hh3 : h < δ / 3) :
    δ - 2 * h ≤ ((Nat.floor ((t + δ) / h) - Nat.ceil (t / h) : ℕ) : ℝ) * h ∧
      ((Nat.floor ((t + δ) / h) - Nat.ceil (t / h) : ℕ) : ℝ) * h ≤ δ := by
  have hδ : 0 < δ := by linarith
  have hlt := ceil_div_lt_floor_add_div ht hh hh3
  rw [Nat.cast_sub hlt.le]
  have h1 : (Nat.ceil (t / h) : ℝ) < t / h + 1 := Nat.ceil_lt_add_one (div_nonneg ht hh.le)
  have h2 : t / h ≤ (Nat.ceil (t / h) : ℝ) := Nat.le_ceil _
  have h3 : (Nat.floor ((t + δ) / h) : ℝ) ≤ (t + δ) / h :=
    Nat.floor_le (div_nonneg (by linarith) hh.le)
  have h4 : (t + δ) / h - 1 < (Nat.floor ((t + δ) / h) : ℝ) := by
    linarith [Nat.lt_floor_add_one ((t + δ) / h)]
  have hdiv : (t + δ) / h - t / h = δ / h := by ring
  constructor
  · have hmul := mul_le_mul_of_nonneg_right
      (by linarith : δ / h - 2 ≤ (Nat.floor ((t + δ) / h) : ℝ) - (Nat.ceil (t / h) : ℝ)) hh.le
    have h6 : (δ / h - 2) * h = δ - 2 * h := by field_simp [hh.ne']
    linarith
  · have hmul := mul_le_mul_of_nonneg_right
      (by linarith : (Nat.floor ((t + δ) / h) : ℝ) - (Nat.ceil (t / h) : ℝ) ≤ δ / h) hh.le
    have h6 : δ / h * h = δ := div_mul_cancel₀ δ hh.ne'
    linarith

theorem abs_eulerSeq_sub_limit_le {L : Type*} {seq : ℕ → L → ℝ} {p : ℝ → L → ℝ}
    {h t δ B tol : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hlip : ∀ l', ∀ s ∈ Ici (0 : ℝ), ∀ u ∈ Ici (0 : ℝ), |p u l' - p s l'| ≤ B * |u - s|)
    (hunif : ∀ s ∈ Icc (0 : ℝ) (t + δ), ∀ l', |projEulerInterp seq h s l' - p s l'| < tol)
    {k : ℕ} (hk : k ∈ Finset.Ico (Nat.ceil (t / h)) (Nat.floor ((t + δ) / h))) (l' : L) :
    |seq k l' - p t l'| ≤ tol + B * δ := by
  obtain ⟨hk_lo, hk_hi⟩ := mul_step_mem_Icc_of_mem_Ico ht hδ hh hk
  have hu_eq : projEulerInterp seq h ((k : ℝ) * h) l' = seq k l' :=
    projEulerInterp_nat_mul seq hh k l'
  have h1 := hunif ((k : ℝ) * h) ⟨ht.trans hk_lo, hk_hi⟩ l'
  have h2 := hlip l' t ht ((k : ℝ) * h) (ht.trans hk_lo)
  rw [abs_of_nonneg (sub_nonneg.mpr hk_lo)] at h2
  have h3 : B * ((k : ℝ) * h - t) ≤ B * δ := mul_le_mul_of_nonneg_left (by linarith) hB
  have htri : |seq k l' - p t l'| ≤
      |projEulerInterp seq h ((k : ℝ) * h) l' - p ((k : ℝ) * h) l'| +
      |p ((k : ℝ) * h) l' - p t l'| := by
    rw [← hu_eq]
    simpa only [sub_add_sub_cancel] using abs_add_le
      (projEulerInterp seq h ((k : ℝ) * h) l' - p ((k : ℝ) * h) l')
      (p ((k : ℝ) * h) l' - p t l')
  linarith

end Cslib.GameTheory
