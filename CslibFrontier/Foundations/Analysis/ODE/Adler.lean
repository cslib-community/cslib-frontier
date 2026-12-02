/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `Mathlib/Analysis/ODE/Autonomous.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Scalar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Adler's equation: locking of a first-order phase-locked loop

The phase error `φ` of a first-order phase-locked loop with a sinusoidal phase detector, and the
phase of an oscillator injected with a weak external signal, obey **Adler's equation**

  `φ̇ = Δω - K sin φ`,  `K > 0`,

where `Δω` is the frequency offset and `K` the loop gain (locking strength). This is Eq. (9b) of
[Adler1946], p. 354, written there as `dα/dt = -B sin α + Δω₀`, with `B` for `K` and `Δω₀` for
`Δω`.
`Adler.field K Δω` is the right-hand side and a solution is a global integral curve
`IsIntegralCurve φ (fun _ => Adler.field K Δω)`.

## Results

General (any `K`, `Δω`):
* `Adler.exists_solution`, `Adler.eq_of_apply_eq`: solutions exist for all time from every
  initial phase and are unique; `Adler.monotone_or_antitone`: each solution is monotone.

Write `a = arcsin (Δω / K)`.
* `Adler.field_eq_zero_iff` (`|Δω| ≤ K`): the equilibria are `a + 2πk` and `π - a + 2πk`.
* `Adler.tendsto_equilibrium` (`|Δω| ≤ K`): every solution converges to an equilibrium, and
  `Adler.tendsto_deriv_zero`: `φ̇ → 0`.

Locking, `|Δω| < K` (the locking condition of [Adler1946], Eq. (13a), p. 355, equivalently
`|K_A| < 1`, Eq. (15c), p. 355, with his `K_A = Δω₀ / B`):
* `Adler.isExponentiallyStableAt`: each `a + 2πk` is locally exponentially stable at the rate
  `√(K² - Δω²)` (`Adler.isLyapunovStableAt`: hence Lyapunov stable).
* `Adler.not_isLyapunovStableAt` (also for `Δω = K`): each `π - a + 2πk` is not Lyapunov stable.
* `Adler.ratio_eq`: along a solution that does not start at an unstable equilibrium,
  `sin ((φ - a) / 2) / sin ((φ - (π - a)) / 2)` decays exactly like `exp (-√(K² - Δω²) t)`.
  This is Adler's closed-form solution (Eq. (20a), p. 356, in the half-angle tangent form) in a
  form without poles.
* `Adler.tendsto_of_mem_Ioo`: the basin of `a + 2πk` contains `(-π - a + 2πk, π - a + 2πk)`.
* `Adler.exists_tendsto_exp`: every solution not starting at an unstable equilibrium converges
  to a stable one, with `|φ t - (a + 2πk)| ≤ C exp (-√(K² - Δω²) t)` for `t ≥ 0`.
* `Adler.locks_iff`: a solution locks (`Adler.Locks`) iff it does not start at an unstable
  equilibrium.

The boundary `|Δω| = K`:
* `Adler.not_isLyapunovStableAt_of_abs_eq`: no equilibrium is Lyapunov stable, so
  `Adler.not_locks_of_abs_eq`: no solution locks, although every solution converges to an
  equilibrium (`Adler.tendsto_equilibrium`). The equilibria `π/2 + 2πk` (for `Δω = K`) attract
  from below and repel above: an arbitrarily small perturbation upward causes a full cycle slip.

Cycle slipping, `|Δω| > K`:
* `Adler.abs_deriv_ge`: `|φ̇| ≥ |Δω| - K > 0`;
* `Adler.add_mul_le` and `Adler.tendsto_atTop` (`Δω > K`), `Adler.tendsto_atBot` (`Δω < -K`):
  the phase grows at least linearly and tends to `±∞`; `Adler.not_locks_of_lt_abs`.

## Lock

`Adler.Locks K Δω φ` says that the solution `φ` converges to a Lyapunov-stable equilibrium.
Convergence alone (`φ → e`, equivalently `φ̇ → 0` here) is weaker: at `|Δω| = K` every
solution converges, but to an equilibrium that a small disturbance leaves by a cycle slip.

Adler's mean beat frequency `√(Δω² - K²)` for `|Δω| > K` (Eq. (18a), p. 356) is not proved here.
-/

public section

open Set Filter Topology Real

namespace Adler

/-- The right-hand side of Adler's equation `φ̇ = Δω - K sin φ`. -/
@[expose] noncomputable def field (K Δω φ : ℝ) : ℝ := Δω - K * sin φ

/-- A solution of Adler's equation **locks** if it converges to a Lyapunov-stable equilibrium. -/
@[expose] def Locks (K Δω : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∃ e, IsLyapunovStableAt (field K Δω) e ∧ Tendsto φ atTop (𝓝 e)

variable {K Δω : ℝ} {φ : ℝ → ℝ}

/-- The field is globally Lipschitz with constant `|K|`. -/
theorem lipschitzWith_field (K Δω : ℝ) : LipschitzWith (Real.nnabs K) (field K Δω) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    simp only [field, Real.dist_eq, Real.coe_nnabs]
    rw [show Δω - K * sin a - (Δω - K * sin b) = -(K * (sin a - sin b)) by ring, abs_neg,
      abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le a b) (abs_nonneg K)

/-- **Existence.** Through every initial phase there is a solution defined for all time. -/
theorem exists_solution (K Δω φ₀ : ℝ) :
    ∃ φ : ℝ → ℝ, φ 0 = φ₀ ∧ IsIntegralCurve φ (fun _ => field K Δω) := by
  refine exists_isIntegralCurve_of_lipschitzWith (L := Real.nnabs Δω + Real.nnabs K)
    (fun y => ?_) (lipschitzWith_field K Δω) φ₀
  simp only [field, Real.norm_eq_abs, NNReal.coe_add, Real.coe_nnabs]
  calc |Δω - K * sin y| ≤ |Δω| + |K * sin y| := abs_sub _ _
    _ ≤ |Δω| + |K| := by
        rw [abs_mul]
        linarith [mul_le_of_le_one_right (abs_nonneg K) (abs_sin_le_one y)]

/-- **Uniqueness.** Two solutions that agree at one time agree everywhere. -/
theorem eq_of_apply_eq {ψ : ℝ → ℝ} (hφ : IsIntegralCurve φ (fun _ => field K Δω))
    (hψ : IsIntegralCurve ψ (fun _ => field K Δω)) {t₀ : ℝ} (h : φ t₀ = ψ t₀) : φ = ψ :=
  ODE_solution_unique_univ (s := fun _ => univ)
    (fun _ => (lipschitzWith_field K Δω).lipschitzOnWith) (fun t => ⟨hφ t, trivial⟩)
    (fun t => ⟨hψ t, trivial⟩) h

/-- Every solution is monotone (nondecreasing or nonincreasing). -/
theorem monotone_or_antitone (hφ : IsIntegralCurve φ (fun _ => field K Δω)) :
    Monotone φ ∨ Antitone φ := by
  have hL := lipschitzWith_field K Δω
  rcases lt_trichotomy (field K Δω (φ 0)) 0 with h | h | h
  · exact Or.inr (hφ.strictAnti_of_neg hL h).antitone
  · have hc := hφ.eq_const_of_eq_zero hL h
    exact Or.inl fun a b _ => by rw [hc a, hc b]
  · exact Or.inl (hφ.strictMono_of_pos hL h).monotone

/-! ### Symmetries -/

theorem field_add_int_mul_two_pi (y : ℝ) (k : ℤ) :
    field K Δω (y + k * (2 * π)) = field K Δω y := by
  simp only [field, sin_add_int_mul_two_pi]

theorem field_neg (y : ℝ) : field K (-Δω) (-y) = -field K Δω y := by
  simp only [field, sin_neg]; ring

/-- Shifting a solution by a multiple of `2π` gives a solution. -/
theorem add_int_mul_two_pi (hφ : IsIntegralCurve φ (fun _ => field K Δω)) (k : ℤ) :
    IsIntegralCurve (fun t => φ t + k * (2 * π)) (fun _ => field K Δω) := fun t => by
  simpa only [field_add_int_mul_two_pi] using (hφ t).add_const (k * (2 * π))

/-- Reflecting a solution, `φ ↦ -φ`, gives a solution for the opposite offset `-Δω`. -/
theorem neg_solution (hφ : IsIntegralCurve φ (fun _ => field K Δω)) :
    IsIntegralCurve (fun t => -φ t) (fun _ => field K (-Δω)) := fun t => by
  have h := (hφ t).neg
  rwa [← field_neg] at h

/-- Lyapunov stability is preserved by the reflection `(Δω, e) ↦ (-Δω, -e)`. -/
theorem isLyapunovStableAt_neg {e : ℝ} (hst : IsLyapunovStableAt (field K Δω) e) :
    IsLyapunovStableAt (field K (-Δω)) (-e) := by
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hst ε hε
  refine ⟨δ, hδ, fun x hx h0 t ht => ?_⟩
  have hx' : IsIntegralCurve (fun t => -x t) (fun _ => field K Δω) := by
    simpa only [neg_neg] using neg_solution hx
  have h := H _ hx' (by
    simp only [Real.dist_eq] at h0 ⊢
    rwa [show -x 0 - e = -(x 0 - -e) by ring, abs_neg]) t ht
  simp only [Real.dist_eq] at h ⊢
  rwa [show x t - -e = -(-x t - e) by ring, abs_neg]

/-! ### Equilibria -/

section Equilibria

variable (hK : 0 < K)
include hK

private theorem div_mem_Icc (h : |Δω| ≤ K) : -1 ≤ Δω / K ∧ Δω / K ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact ⟨by rw [le_div_iff₀ hK]; linarith, by rw [div_le_iff₀ hK]; linarith⟩

private theorem div_mem_Ioo (h : |Δω| < K) : -1 < Δω / K ∧ Δω / K < 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact ⟨by rw [lt_div_iff₀ hK]; linarith, by rw [div_lt_iff₀ hK]; linarith⟩

private theorem sin_arcsin_div (h : |Δω| ≤ K) : sin (arcsin (Δω / K)) = Δω / K :=
  sin_arcsin (div_mem_Icc hK h).1 (div_mem_Icc hK h).2

/-- `√(K² - Δω²) = K cos (arcsin (Δω / K))`, the slope of the field at the stable
equilibrium. -/
private theorem mul_cos_arcsin : K * cos (arcsin (Δω / K)) = √(K ^ 2 - Δω ^ 2) := by
  rw [cos_arcsin]
  calc K * √(1 - (Δω / K) ^ 2) = √(K ^ 2) * √(1 - (Δω / K) ^ 2) := by rw [Real.sqrt_sq hK.le]
    _ = √(K ^ 2 * (1 - (Δω / K) ^ 2)) := (Real.sqrt_mul (sq_nonneg K) _).symm
    _ = √(K ^ 2 - Δω ^ 2) := by congr 1; field_simp

/-- The factorization `Δω - K sin φ = 2 K sin ((φ - a) / 2) sin ((φ - (π - a)) / 2)` with
`a = arcsin (Δω / K)`, for `|Δω| ≤ K`. -/
theorem field_eq_mul (h : |Δω| ≤ K) (y : ℝ) :
    field K Δω y = 2 * K * sin ((y - arcsin (Δω / K)) / 2) *
      sin ((y - (π - arcsin (Δω / K))) / 2) := by
  set a := arcsin (Δω / K)
  have hs : sin a = Δω / K := sin_arcsin_div hK h
  have h2 := two_mul_sin_mul_sin ((y - a) / 2) ((y - (π - a)) / 2)
  rw [show (y - a) / 2 - (y - (π - a)) / 2 = π / 2 - a by ring,
    show (y - a) / 2 + (y - (π - a)) / 2 = y - π / 2 by ring, cos_pi_div_two_sub,
    cos_sub_pi_div_two, hs] at h2
  calc field K Δω y = K * (Δω / K - sin y) := by
        unfold field; rw [mul_sub, mul_div_cancel₀ _ hK.ne']
    _ = K * (2 * sin ((y - a) / 2) * sin ((y - (π - a)) / 2)) := by rw [h2]
    _ = _ := by ring

/-- **The equilibria** for `|Δω| ≤ K`: `a + 2πk` and `π - a + 2πk`, with `a = arcsin (Δω / K)`.
-/
theorem field_eq_zero_iff (h : |Δω| ≤ K) (y : ℝ) :
    field K Δω y = 0 ↔ ∃ k : ℤ, y = arcsin (Δω / K) + k * (2 * π) ∨
      y = π - arcsin (Δω / K) + k * (2 * π) := by
  have hsin : field K Δω y = 0 ↔ sin (arcsin (Δω / K)) = sin y := by
    rw [sin_arcsin_div hK h, field, sub_eq_zero, div_eq_iff hK.ne']
    constructor <;> intro h' <;> linarith
  rw [hsin, sin_eq_sin_iff]
  refine exists_congr fun k => or_congr ?_ ?_ <;> constructor <;> intro h' <;> linarith

theorem field_arcsin (h : |Δω| ≤ K) (k : ℤ) :
    field K Δω (arcsin (Δω / K) + k * (2 * π)) = 0 :=
  (field_eq_zero_iff hK h _).2 ⟨k, Or.inl rfl⟩

theorem field_pi_sub_arcsin (h : |Δω| ≤ K) (k : ℤ) :
    field K Δω (π - arcsin (Δω / K) + k * (2 * π)) = 0 :=
  (field_eq_zero_iff hK h _).2 ⟨k, Or.inr rfl⟩

/-- Below the stable equilibrium `a`, down to the unstable `-π - a`, the field is positive. -/
theorem field_pos (h : |Δω| ≤ K) {y : ℝ}
    (hy : y ∈ Ioo (-π - arcsin (Δω / K)) (arcsin (Δω / K))) : 0 < field K Δω y := by
  have ha1 := neg_pi_div_two_le_arcsin (Δω / K)
  have ha2 := arcsin_le_pi_div_two (Δω / K)
  rw [field_eq_mul hK h]
  have hA : sin ((y - arcsin (Δω / K)) / 2) < 0 :=
    sin_neg_of_neg_of_neg_pi_lt (by linarith [hy.2]) (by linarith [hy.1])
  have hB : sin ((y - (π - arcsin (Δω / K))) / 2) < 0 :=
    sin_neg_of_neg_of_neg_pi_lt (by linarith [hy.2]) (by linarith [hy.1])
  calc (0 : ℝ) < 2 * K * (sin ((y - arcsin (Δω / K)) / 2) *
        sin ((y - (π - arcsin (Δω / K))) / 2)) :=
        mul_pos (by linarith) (mul_pos_of_neg_of_neg hA hB)
    _ = _ := by ring

/-- Above the stable equilibrium `a`, up to the unstable `π - a`, the field is negative. -/
theorem field_neg_of_mem (h : |Δω| ≤ K) {y : ℝ}
    (hy : y ∈ Ioo (arcsin (Δω / K)) (π - arcsin (Δω / K))) : field K Δω y < 0 := by
  have ha1 := neg_pi_div_two_le_arcsin (Δω / K)
  have ha2 := arcsin_le_pi_div_two (Δω / K)
  rw [field_eq_mul hK h]
  have hA : 0 < sin ((y - arcsin (Δω / K)) / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
  have hB : sin ((y - (π - arcsin (Δω / K))) / 2) < 0 :=
    sin_neg_of_neg_of_neg_pi_lt (by linarith [hy.2]) (by linarith [hy.1])
  calc 2 * K * sin ((y - arcsin (Δω / K)) / 2) * sin ((y - (π - arcsin (Δω / K))) / 2)
      = -(2 * K * (sin ((y - arcsin (Δω / K)) / 2) *
          -sin ((y - (π - arcsin (Δω / K))) / 2))) := by ring
    _ < 0 := neg_neg_of_pos (mul_pos (by linarith) (mul_pos hA (by linarith)))

end Equilibria

/-! ### Convergence -/

section Convergence

variable (hK : 0 < K)
include hK

/-- A solution starting in `(-π - a + 2πk, a + 2πk]` converges to `a + 2πk` (`|Δω| ≤ K`). -/
theorem tendsto_of_mem_Ioc (h : |Δω| ≤ K) (hφ : IsIntegralCurve φ (fun _ => field K Δω))
    (k : ℤ)
    (h0 : φ 0 ∈ Ioc (-π - arcsin (Δω / K) + k * (2 * π)) (arcsin (Δω / K) + k * (2 * π))) :
    Tendsto φ atTop (𝓝 (arcsin (Δω / K) + k * (2 * π))) := by
  set a := arcsin (Δω / K)
  have hψ := add_int_mul_two_pi hφ (-k)
  have hL := lipschitzWith_field K Δω
  set ψ := fun t => φ t + ((-k : ℤ) : ℝ) * (2 * π)
  have hψ0 : ψ 0 ∈ Ioc (-π - a) a := by
    simp only [ψ, Int.cast_neg]; constructor <;> linarith [h0.1, h0.2]
  have hlim : Tendsto ψ atTop (𝓝 a) := by
    rcases hψ0.2.lt_or_eq with hlt | heq
    · exact hψ.tendsto_of_pos_of_eq_zero hL (t₀ := 0) hlt
        (fun y hy => field_pos hK h ⟨by linarith [hψ0.1, hy.1], hy.2⟩)
        (by simpa using field_arcsin hK h 0)
    · have hc := hψ.eq_const_of_eq_zero hL (t₀ := 0)
        (by rw [heq]; simpa using field_arcsin hK h 0)
      rw [show ψ = fun _ => a from funext fun t => (hc t).trans heq]
      exact tendsto_const_nhds
  have := hlim.add_const (k * (2 * π))
  simpa [ψ] using this

/-- A solution starting in `[a + 2πk, π - a + 2πk)` converges to `a + 2πk` (`|Δω| ≤ K`). -/
theorem tendsto_of_mem_Ico (h : |Δω| ≤ K) (hφ : IsIntegralCurve φ (fun _ => field K Δω))
    (k : ℤ)
    (h0 : φ 0 ∈ Ico (arcsin (Δω / K) + k * (2 * π)) (π - arcsin (Δω / K) + k * (2 * π))) :
    Tendsto φ atTop (𝓝 (arcsin (Δω / K) + k * (2 * π))) := by
  set a := arcsin (Δω / K)
  have hψ := add_int_mul_two_pi hφ (-k)
  have hL := lipschitzWith_field K Δω
  set ψ := fun t => φ t + ((-k : ℤ) : ℝ) * (2 * π)
  have hψ0 : ψ 0 ∈ Ico a (π - a) := by
    simp only [ψ, Int.cast_neg]; constructor <;> linarith [h0.1, h0.2]
  have hlim : Tendsto ψ atTop (𝓝 a) := by
    rcases hψ0.1.lt_or_eq with hlt | heq
    · exact hψ.tendsto_of_neg_of_eq_zero hL (t₀ := 0) hlt
        (fun y hy => field_neg_of_mem hK h ⟨hy.1, by linarith [hψ0.2, hy.2]⟩)
        (by simpa using field_arcsin hK h 0)
    · have hc := hψ.eq_const_of_eq_zero hL (t₀ := 0)
        (by rw [← heq]; simpa using field_arcsin hK h 0)
      rw [show ψ = fun _ => a from funext fun t => (hc t).trans heq.symm]
      exact tendsto_const_nhds
  have := hlim.add_const (k * (2 * π))
  simpa [ψ] using this

/-- **Basin of attraction** for `|Δω| < K`: a solution starting strictly between the unstable
equilibria `-π - a + 2πk` and `π - a + 2πk` converges to the stable `a + 2πk`. -/
theorem tendsto_of_mem_Ioo (h : |Δω| < K) (hφ : IsIntegralCurve φ (fun _ => field K Δω))
    (k : ℤ) (h0 : φ 0 ∈ Ioo (-π - arcsin (Δω / K) + k * (2 * π))
      (π - arcsin (Δω / K) + k * (2 * π))) :
    Tendsto φ atTop (𝓝 (arcsin (Δω / K) + k * (2 * π))) := by
  rcases le_or_gt (φ 0) (arcsin (Δω / K) + k * (2 * π)) with hle | hlt
  · exact tendsto_of_mem_Ioc hK h.le hφ k ⟨h0.1, hle⟩
  · exact tendsto_of_mem_Ico hK h.le hφ k ⟨hlt.le, h0.2⟩

/-- **Every solution converges to an equilibrium** when `|Δω| ≤ K`. -/
theorem tendsto_equilibrium (h : |Δω| ≤ K) (hφ : IsIntegralCurve φ (fun _ => field K Δω)) :
    ∃ e, field K Δω e = 0 ∧ Tendsto φ atTop (𝓝 e) := by
  set a := arcsin (Δω / K)
  set k := ⌊(φ 0 - a) / (2 * π)⌋
  have hπ : 0 < 2 * π := by positivity
  have h1 : (k : ℝ) ≤ (φ 0 - a) / (2 * π) := Int.floor_le _
  have h2 : (φ 0 - a) / (2 * π) < k + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hπ] at h1
  rw [div_lt_iff₀ hπ] at h2
  obtain ⟨e, -, he, hl⟩ := hφ.exists_tendsto_of_mem_Icc (lipschitzWith_field K Δω) (t₀ := 0)
    (field_arcsin hK h k) (field_arcsin hK h (k + 1))
    ⟨by linarith, by push_cast; linarith⟩
  exact ⟨e, he, hl⟩

/-- `φ̇ → 0` for every solution when `|Δω| ≤ K`. -/
theorem tendsto_deriv_zero (h : |Δω| ≤ K) (hφ : IsIntegralCurve φ (fun _ => field K Δω)) :
    Tendsto (deriv φ) atTop (𝓝 0) := by
  obtain ⟨e, he, hl⟩ := tendsto_equilibrium hK h hφ
  have := ((lipschitzWith_field K Δω).continuous.tendsto e).comp hl
  rw [he] at this
  exact this.congr fun t => ((hφ t).deriv).symm

end Convergence

/-! ### Stability of the equilibria -/

section Stability

variable (hK : 0 < K)
include hK

/-- **Adler's closed form, without poles.** For `|Δω| < K`, along a solution that does not start
at an unstable equilibrium (`sin ((φ 0 - (π - a)) / 2) ≠ 0`),
`sin ((φ t - a) / 2) / sin ((φ t - (π - a)) / 2)` equals its initial value times
`exp (-√(K² - Δω²) t)`, for all `t`. -/
theorem ratio_eq (h : |Δω| < K) (hφ : IsIntegralCurve φ (fun _ => field K Δω))
    (hu : sin ((φ 0 - (π - arcsin (Δω / K))) / 2) ≠ 0) (t : ℝ) :
    sin ((φ t - arcsin (Δω / K)) / 2) / sin ((φ t - (π - arcsin (Δω / K))) / 2) =
      sin ((φ 0 - arcsin (Δω / K)) / 2) / sin ((φ 0 - (π - arcsin (Δω / K))) / 2) *
        exp (-(√(K ^ 2 - Δω ^ 2) * t)) := by
  rw [← mul_cos_arcsin hK]
  set a := arcsin (Δω / K)
  have hL := lipschitzWith_field K Δω
  have hB : ∀ s, sin ((φ s - (π - a)) / 2) ≠ 0 := by
    intro s hs
    apply hu
    have hfs : field K Δω (φ s) = 0 := by rw [field_eq_mul hK h.le, hs, mul_zero]
    rw [hφ.eq_const_of_eq_zero hL hfs 0]
    exact hs
  set g : ℝ → ℝ := fun s =>
    sin ((φ s - a) / 2) / sin ((φ s - (π - a)) / 2) * exp (K * cos a * s)
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hA : HasDerivAt (fun s => sin ((φ s - a) / 2))
        (cos ((φ s - a) / 2) * (field K Δω (φ s) / 2)) s :=
      (((hφ s).sub_const a).div_const 2).sin
    have hB' : HasDerivAt (fun s => sin ((φ s - (π - a)) / 2))
        (cos ((φ s - (π - a)) / 2) * (field K Δω (φ s) / 2)) s :=
      (((hφ s).sub_const (π - a)).div_const 2).sin
    have hE : HasDerivAt (fun s => exp (K * cos a * s))
        (exp (K * cos a * s) * (K * cos a * 1)) s :=
      ((hasDerivAt_id s).const_mul (K * cos a)).exp
    have hsub := sin_sub ((φ s - (π - a)) / 2) ((φ s - a) / 2)
    rw [show (φ s - (π - a)) / 2 - (φ s - a) / 2 = a - π / 2 by ring, sin_sub_pi_div_two]
      at hsub
    have hBs := hB s
    convert (hA.div hB' (hBs)).mul hE using 1
    simp only [Pi.div_apply]
    rw [field_eq_mul hK h.le]
    linear_combination (norm := skip) (K * sin ((φ s - a) / 2) * exp (K * cos a * s) /
      sin ((φ s - (π - a)) / 2)) * hsub
    field_simp
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  simp only [g, mul_zero, exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← exp_add]
  simp

/-- The core estimate at `a = arcsin (Δω / K)`: if `|φ 0 - a| < cos a`, then
`|φ t - a| ≤ (π / cos a) exp (-√(K² - Δω²) t) |φ 0 - a|` for `t ≥ 0`. -/
private theorem abs_sub_le (h : |Δω| < K) (hφ : IsIntegralCurve φ (fun _ => field K Δω))
    (h0 : |φ 0 - arcsin (Δω / K)| < cos (arcsin (Δω / K))) {t : ℝ} (ht : 0 ≤ t) :
    |φ t - arcsin (Δω / K)| ≤ π / cos (arcsin (Δω / K)) *
      exp (-(√(K ^ 2 - Δω ^ 2) * t)) * |φ 0 - arcsin (Δω / K)| := by
  set a := arcsin (Δω / K)
  set l := √(K ^ 2 - Δω ^ 2)
  have hL := lipschitzWith_field K Δω
  have ha1 : -(π / 2) < a := neg_pi_div_two_lt_arcsin.2 (div_mem_Ioo hK h).1
  have ha2 : a < π / 2 := arcsin_lt_pi_div_two.2 (div_mem_Ioo hK h).2
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨ha1, ha2⟩
  have hc1 : cos a ≤ 1 := cos_le_one a
  -- `cos a ≤ π / 2 - |a|`, so `φ 0` lies strictly between the neighbouring unstable equilibria.
  have hcle : cos a ≤ π / 2 - |a| := by
    rw [← cos_abs, ← sin_pi_div_two_sub]
    exact sin_le (by linarith [abs_lt.2 ⟨ha1, ha2⟩])
  have habs := abs_lt.1 h0
  have hla := le_abs_self a
  have hna := neg_abs_le a
  -- Along the solution, `|φ t - a|` does not increase for `t ≥ 0`.
  have hmono : |φ t - a| ≤ |φ 0 - a| := by
    rcases lt_trichotomy (φ 0) a with hlt | heq | hgt
    · have hp : 0 < field K Δω (φ 0) :=
        field_pos hK h.le ⟨by linarith, hlt⟩
      have hup := hφ.apply_lt_of_lt hL (by simpa using field_arcsin hK h.le 0) hlt t
      have hm := (hφ.strictMono_of_pos hL hp).monotone ht
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
    · have hc' := hφ.eq_const_of_eq_zero hL (t₀ := 0)
        (by rw [heq]; simpa using field_arcsin hK h.le 0) t
      rw [hc']
    · have hn : field K Δω (φ 0) < 0 :=
        field_neg_of_mem hK h.le ⟨hgt, by linarith⟩
      have hlo := hφ.lt_apply_of_lt hL (by simpa using field_arcsin hK h.le 0) hgt t
      have hm := (hφ.strictAnti_of_neg hL hn).antitone ht
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
  -- The denominator at time `0` is at most `-cos a / 2`.
  have hB0 : sin ((φ 0 - (π - a)) / 2) < -(cos a / 2) := by
    have h1 := abs_sin_sub_sin_le ((φ 0 - (π - a)) / 2) (a - π / 2)
    rw [sin_sub_pi_div_two, show (φ 0 - (π - a)) / 2 - (a - π / 2) = (φ 0 - a) / 2 by ring,
      abs_div, abs_two] at h1
    have h2 := (abs_le.1 h1).2
    have h3 : |φ 0 - a| / 2 < cos a / 2 := by linarith
    linarith
  have hu : sin ((φ 0 - (π - a)) / 2) ≠ 0 := by linarith
  have hratio := ratio_eq hK h hφ hu t
  set A := sin ((φ t - a) / 2)
  set B := sin ((φ t - (π - a)) / 2)
  set A0 := sin ((φ 0 - a) / 2)
  set B0 := sin ((φ 0 - (π - a)) / 2)
  have hBt : B ≠ 0 := by
    intro hb
    rw [hb, div_zero] at hratio
    have : A0 / B0 * exp (-(l * t)) ≠ 0 := by
      refine mul_ne_zero (div_ne_zero ?_ hu) (exp_pos _).ne'
      intro ha0
      -- `φ 0 = a` would make the solution constant; then `B = B0 ≠ 0`.
      have hfa : field K Δω (φ 0) = 0 := by
        rw [field_eq_mul hK h.le]
        change 2 * K * A0 * B0 = 0
        rw [ha0]; ring
      apply hu
      change sin ((φ 0 - (π - a)) / 2) = 0
      rw [← hφ.eq_const_of_eq_zero hL hfa t]
      exact hb
    exact this hratio.symm
  have hE := exp_pos (-(l * t))
  -- `|A| ≤ |A / B|` because `|B| ≤ 1`.
  have hA : |A| ≤ |A0| / |B0| * exp (-(l * t)) := by
    have h1 : |A| = |A / B| * |B| := by rw [abs_div, div_mul_cancel₀ _ (abs_ne_zero.2 hBt)]
    rw [h1, hratio, abs_mul, abs_div, abs_of_pos hE]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  -- `|A0| ≤ |φ 0 - a| / 2` and `|B0| ≥ cos a / 2`.
  have hA0 : |A0| ≤ |φ 0 - a| / 2 := by
    have := abs_sin_le_abs (x := (φ 0 - a) / 2)
    rwa [abs_div, abs_two] at this
  have hB0' : cos a / 2 ≤ |B0| := by rw [abs_of_neg (by linarith)]; linarith
  have hq : |A0| / |B0| ≤ |φ 0 - a| / cos a := by
    rw [div_le_div_iff₀ (by linarith) hc]
    nlinarith [abs_nonneg A0, abs_nonneg (φ 0 - a)]
  -- Jordan's inequality on `(φ t - a) / 2`, which lies in `[-π/2, π/2]`.
  have hJ : |φ t - a| ≤ π * |A| := by
    have hπ := pi_pos
    have key : ∀ y : ℝ, |y| ≤ π / 2 → |y| ≤ π / 2 * |sin y| := by
      intro y hy
      have h2π : (0 : ℝ) ≤ 2 / π := by positivity
      rcases le_total 0 y with hy0 | hy0
      · have hs := mul_le_sin hy0 (by rwa [abs_of_nonneg hy0] at hy)
        rw [abs_of_nonneg hy0, abs_of_nonneg ((mul_nonneg h2π hy0).trans hs)]
        calc y = π / 2 * (2 / π * y) := by field_simp
          _ ≤ π / 2 * sin y := by gcongr
      · have hs := mul_le_sin (neg_nonneg.2 hy0) (by rwa [abs_of_nonpos hy0] at hy)
        rw [sin_neg] at hs
        have hn : sin y ≤ 0 := by linarith [mul_nonneg h2π (neg_nonneg.2 hy0)]
        rw [abs_of_nonpos hy0, abs_of_nonpos hn]
        calc -y = π / 2 * (2 / π * -y) := by field_simp
          _ ≤ π / 2 * -sin y := by gcongr
    have hy : |(φ t - a) / 2| ≤ π / 2 := by
      rw [abs_div, abs_two]; linarith [two_le_pi]
    have := key _ hy
    rw [abs_div, abs_two] at this
    linarith
  calc |φ t - a| ≤ π * |A| := hJ
    _ ≤ π * (|φ 0 - a| / cos a * exp (-(l * t))) := by
        gcongr
        exact hA.trans (mul_le_mul_of_nonneg_right hq hE.le)
    _ = π / cos a * exp (-(l * t)) * |φ 0 - a| := by ring

/-- **Local exponential stability** of the stable equilibria `a + 2πk`, `a = arcsin (Δω / K)`,
at the rate `√(K² - Δω²)`, for `|Δω| < K`. -/
theorem isExponentiallyStableAt (h : |Δω| < K) (k : ℤ) :
    IsExponentiallyStableAt (field K Δω) (arcsin (Δω / K) + k * (2 * π))
      (√(K ^ 2 - Δω ^ 2)) := by
  have hc : 0 < cos (arcsin (Δω / K)) := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arcsin.2 (div_mem_Ioo hK h).1, arcsin_lt_pi_div_two.2 (div_mem_Ioo hK h).2⟩
  refine ⟨cos (arcsin (Δω / K)), hc, π / cos (arcsin (Δω / K)), fun x hx h0 t ht => ?_⟩
  have hψ := add_int_mul_two_pi hx (-k)
  have e : ∀ s, x s - (arcsin (Δω / K) + k * (2 * π)) =
      x s + ((-k : ℤ) : ℝ) * (2 * π) - arcsin (Δω / K) := fun s => by
    push_cast; ring
  rw [Real.dist_eq] at h0
  rw [Real.dist_eq, Real.dist_eq, e, e]
  rw [e] at h0
  exact abs_sub_le hK h hψ h0 ht

/-- The stable equilibria are Lyapunov stable (`|Δω| < K`). -/
theorem isLyapunovStableAt (h : |Δω| < K) (k : ℤ) :
    IsLyapunovStableAt (field K Δω) (arcsin (Δω / K) + k * (2 * π)) :=
  (isExponentiallyStableAt hK h k).isLyapunovStableAt (Real.sqrt_nonneg _)

/-- **The unstable equilibria** `π - a + 2πk` are not Lyapunov stable, for `|Δω| ≤ K` and
`Δω > -K` (in particular for `|Δω| < K`): solutions starting just above one converge to the next
stable equilibrium `a + 2π(k + 1)`, at distance `π + 2a > 0`. -/
theorem not_isLyapunovStableAt (h : |Δω| ≤ K) (hΔ : -K < Δω) (k : ℤ) :
    ¬ IsLyapunovStableAt (field K Δω) (π - arcsin (Δω / K) + k * (2 * π)) := by
  set a := arcsin (Δω / K)
  set u := π - a + k * (2 * π)
  have ha1 : -(π / 2) < a := neg_pi_div_two_lt_arcsin.2 (by rw [lt_div_iff₀ hK]; linarith)
  have hd : 0 < π + 2 * a := by linarith
  intro hst
  obtain ⟨δ, hδ, H⟩ := hst ((π + 2 * a) / 2) (by positivity)
  set η := min (δ / 2) (π + 2 * a)
  have hη : 0 < η := lt_min (by positivity) hd
  obtain ⟨φ, hφ0, hφ⟩ := exists_solution K Δω (u + η)
  have hlim := tendsto_of_mem_Ioc hK h hφ (k + 1) (by
    rw [hφ0]; push_cast
    constructor
    · simp only [u]; linarith
    · simp only [u]; linarith [min_le_right (δ / 2) (π + 2 * a)])
  have hdist : Tendsto (fun t => dist (φ t) u) atTop
      (𝓝 (dist (a + ((k + 1 : ℤ) : ℝ) * (2 * π)) u)) := hlim.dist tendsto_const_nhds
  have hval : dist (a + ((k + 1 : ℤ) : ℝ) * (2 * π)) u = π + 2 * a := by
    rw [Real.dist_eq]; push_cast
    rw [show a + (k + 1) * (2 * π) - u = π + 2 * a by simp only [u]; ring, abs_of_pos hd]
  rw [hval] at hdist
  obtain ⟨t, ht0, ht⟩ := ((eventually_ge_atTop 0).and
    (hdist.eventually (lt_mem_nhds (by linarith : (π + 2 * a) / 2 < π + 2 * a)))).exists
  have h0 : dist (φ 0) u < δ := by
    rw [hφ0, Real.dist_eq, show u + η - u = η by ring, abs_of_pos hη]
    exact (min_le_left _ _).trans_lt (by linarith)
  exact absurd (H φ hφ h0 t ht0) (not_lt.2 ht.le)

end Stability

/-! ### Locking for `|Δω| < K` -/

section Lock

variable (hK : 0 < K)
include hK

/-- **Exponential locking** for `|Δω| < K`: every solution that does not start at an unstable
equilibrium converges to a stable equilibrium `a + 2πk`, with
`|φ t - (a + 2πk)| ≤ C exp (-√(K² - Δω²) t)` for `t ≥ 0`. -/
theorem exists_tendsto_exp (h : |Δω| < K) (hφ : IsIntegralCurve φ (fun _ => field K Δω))
    (hu : ∀ k : ℤ, φ 0 ≠ π - arcsin (Δω / K) + k * (2 * π)) :
    ∃ k : ℤ, Tendsto φ atTop (𝓝 (arcsin (Δω / K) + k * (2 * π))) ∧
      ∃ C, ∀ t ≥ 0, |φ t - (arcsin (Δω / K) + k * (2 * π))| ≤
        C * exp (-(√(K ^ 2 - Δω ^ 2) * t)) := by
  set a := arcsin (Δω / K)
  set k := ⌊(φ 0 - (π - a)) / (2 * π)⌋ + 1
  have hπ : 0 < 2 * π := by positivity
  have h1 : ((k - 1 : ℤ) : ℝ) ≤ (φ 0 - (π - a)) / (2 * π) := by
    push_cast [k]; linarith [Int.floor_le ((φ 0 - (π - a)) / (2 * π))]
  have h2 : (φ 0 - (π - a)) / (2 * π) < k := by
    push_cast [k]; linarith [Int.lt_floor_add_one ((φ 0 - (π - a)) / (2 * π))]
  rw [le_div_iff₀ hπ] at h1
  rw [div_lt_iff₀ hπ] at h2
  have hne := hu (k - 1)
  have h1' : π - a + ((k - 1 : ℤ) : ℝ) * (2 * π) < φ 0 := lt_of_le_of_ne (by linarith) hne.symm
  push_cast at h1'
  have hlim := tendsto_of_mem_Ioo hK h hφ k ⟨by linarith, by linarith⟩
  refine ⟨k, hlim, ?_⟩
  obtain ⟨C, hC⟩ := (isExponentiallyStableAt hK h k).exists_le_of_tendsto (Real.sqrt_nonneg _)
    hφ hlim
  exact ⟨C, fun t ht => by simpa only [Real.dist_eq] using hC t ht⟩

/-- **Lock for `|Δω| < K`:** a solution locks iff it does not start at an unstable
equilibrium. -/
theorem locks_iff (h : |Δω| < K) (hφ : IsIntegralCurve φ (fun _ => field K Δω)) :
    Locks K Δω φ ↔ ∀ k : ℤ, φ 0 ≠ π - arcsin (Δω / K) + k * (2 * π) := by
  constructor
  · rintro ⟨e, hst, hl⟩ k hk
    have hc := hφ.eq_const_of_eq_zero (lipschitzWith_field K Δω) (t₀ := 0)
      (by rw [hk]; exact field_pi_sub_arcsin hK h.le k)
    have hl' : Tendsto φ atTop (𝓝 (φ 0)) := by
      rw [show φ = fun _ => φ 0 from funext hc]; exact tendsto_const_nhds
    rw [tendsto_nhds_unique hl hl', hk] at hst
    exact not_isLyapunovStableAt hK h.le (by linarith [(abs_lt.1 h).1]) k hst
  · intro hu
    obtain ⟨k, hl, -⟩ := exists_tendsto_exp hK h hφ hu
    exact ⟨_, isLyapunovStableAt hK h k, hl⟩

/-! ### The boundary `|Δω| = K` -/

/-- At `|Δω| = K` **no equilibrium is Lyapunov stable**. For `Δω = K` the equilibria are
`π/2 + 2πk`, approached from below and left upward by any perturbation; `Δω = -K` is the mirror
image. -/
theorem not_isLyapunovStableAt_of_abs_eq (h : |Δω| = K) {e : ℝ} (he : field K Δω e = 0) :
    ¬ IsLyapunovStableAt (field K Δω) e := by
  -- The case `Δω = K`.
  have hpos : ∀ e, field K K e = 0 → ¬ IsLyapunovStableAt (field K K) e := by
    intro e he
    have hK1 : |K| ≤ K := (abs_of_pos hK).le
    obtain ⟨k, hk | hk⟩ := (field_eq_zero_iff hK hK1 e).1 he
    · have ha : arcsin (K / K) = π / 2 := by rw [div_self hK.ne', arcsin_one]
      rw [hk, show arcsin (K / K) = π - arcsin (K / K) by rw [ha]; ring]
      exact not_isLyapunovStableAt hK hK1 (by linarith) k
    · rw [hk]
      exact not_isLyapunovStableAt hK hK1 (by linarith) k
  rcases (abs_eq hK.le).1 h with hΔ | hΔ
  · subst hΔ; exact hpos e he
  · subst hΔ
    intro hst
    have := isLyapunovStableAt_neg hst
    rw [neg_neg] at this
    exact hpos (-e) (by rw [← neg_neg K, field_neg, neg_neg, he, neg_zero]) this

/-- At `|Δω| = K` **no solution locks**, although every solution converges to an equilibrium
(`tendsto_equilibrium`). -/
theorem not_locks_of_abs_eq (h : |Δω| = K) (hφ : IsIntegralCurve φ (fun _ => field K Δω)) :
    ¬ Locks K Δω φ := by
  rintro ⟨e, hst, hl⟩
  exact not_isLyapunovStableAt_of_abs_eq hK h
    (hφ.apply_eq_zero_of_tendsto (lipschitzWith_field K Δω).continuous hl) hst

end Lock

/-! ### Cycle slipping for `|Δω| > K` -/

/-- `|Δω - K sin φ| ≥ |Δω| - K` for `K ≥ 0`. -/
theorem abs_field_ge (hK : 0 ≤ K) (y : ℝ) : |Δω| - K ≤ |field K Δω y| := by
  have h1 := abs_sub_abs_le_abs_sub Δω (K * sin y)
  have h2 : |K * sin y| ≤ K := by
    rw [abs_mul, abs_of_nonneg hK]; exact mul_le_of_le_one_right hK (abs_sin_le_one y)
  unfold field; linarith

/-- **No frequency lock** for `|Δω| > K`: `|φ̇ t| ≥ |Δω| - K > 0` at every time. -/
theorem abs_deriv_ge (hK : 0 ≤ K) (hφ : IsIntegralCurve φ (fun _ => field K Δω)) (t : ℝ) :
    |Δω| - K ≤ |deriv φ t| := by
  rw [(hφ t).deriv]; exact abs_field_ge hK _

/-- The phase grows at least linearly: `φ 0 + (Δω - K) t ≤ φ t` for `t ≥ 0` (`K ≥ 0`). For
`Δω > K` the slope is positive. -/
theorem add_mul_le (hK : 0 ≤ K) (hφ : IsIntegralCurve φ (fun _ => field K Δω)) {t : ℝ}
    (ht : 0 ≤ t) : φ 0 + (Δω - K) * t ≤ φ t := by
  have hm := monotone_of_hasDerivAt_nonneg (f := fun s => φ s - (Δω - K) * s)
    (f' := fun s => field K Δω (φ s) - (Δω - K) * 1)
    (fun s => ((hφ s).sub ((hasDerivAt_id s).const_mul (Δω - K))))
    (fun s => by
      have : K * sin (φ s) ≤ K := mul_le_of_le_one_right hK (sin_le_one _)
      simp only [Pi.zero_apply, field, mul_one]; linarith) ht
  simp only [mul_zero, sub_zero] at hm
  linarith

/-- **Cycle slipping**, `Δω > K`: the phase tends to `+∞`. -/
theorem tendsto_atTop (hK : 0 ≤ K) (hΔ : K < Δω) (hφ : IsIntegralCurve φ (fun _ => field K Δω)) :
    Tendsto φ atTop atTop := by
  have hlin : Tendsto (fun t => φ 0 + (Δω - K) * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by linarith))
  exact tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun t ht => add_mul_le hK hφ ht) hlin

/-- **Cycle slipping**, `Δω < -K`: the phase tends to `-∞`. -/
theorem tendsto_atBot (hK : 0 ≤ K) (hΔ : Δω < -K)
    (hφ : IsIntegralCurve φ (fun _ => field K Δω)) : Tendsto φ atTop atBot := by
  have h2 := tendsto_neg_atTop_atBot.comp (tendsto_atTop hK (by linarith) (neg_solution hφ))
  simp only [Function.comp_def, neg_neg] at h2
  exact h2

/-- For `|Δω| > K` no solution locks; indeed no solution converges. -/
theorem not_locks_of_lt_abs (hK : 0 ≤ K) (h : K < |Δω|)
    (hφ : IsIntegralCurve φ (fun _ => field K Δω)) : ¬ Locks K Δω φ := by
  rintro ⟨e, -, hl⟩
  rcases lt_abs.1 h with hΔ | hΔ
  · exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop hK hΔ hφ) e hl
  · exact not_tendsto_nhds_of_tendsto_atBot (tendsto_atBot hK (by linarith) hφ) e hl

end Adler
