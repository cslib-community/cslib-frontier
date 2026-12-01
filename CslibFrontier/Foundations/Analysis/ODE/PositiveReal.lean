/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/ODE/PositiveReal.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Dissipation
public import CslibFrontier.Foundations.Analysis.ODE.Feedback
import CslibFrontier.Foundations.Analysis.ODE.ImpulseBounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Passivity and the positive-real lemma (soundness)

A square `LTISystem` `ẋ = A x + B u`, `y = C x + D u` (as many outputs as inputs) is **passive**
(`LTISystem.IsPassive`) if every solution on `[0, T]` from the zero initial state, driven by an
input continuous on `[0, T]`, satisfies `∫₀ᵀ ⟪u, y⟫ ≥ 0`: the system absorbs net energy over every
horizon. For a real `n × n` matrix `P`, the **positive-real matrix**
(`LTISystem.positiveRealMatrix`) is the block matrix

  `M = [[Aᵀ P + P A, P B - Cᵀ], [Bᵀ P - C, -(D + Dᵀ)]]`

indexed by `n ⊕ m`. Its quadratic form at `(x, u)` is `ẋᵀ P x + xᵀ P ẋ - 2 ⟪u, y⟫`
(`LTISystem.dotProduct_positiveRealMatrix_mulVec`), so `M ⪯ 0` is the dissipation inequality
`d/dt (xᵀ P x) ≤ 2 ⟪u, y⟫` (`LTISystem.storage_rate_le_of_positiveReal`).

## Time domain

With `P ⪰ 0`, integrating from `x(0) = 0` gives `∫₀ᵀ ⟪u, y⟫ ≥ 0`: the system is passive
(`LTISystem.isPassive_of_positiveReal`). No stability hypothesis is needed.

## Frequency domain

At `s = i ω` with `i ω I - A` invertible, adding the dissipation inequality at the real and
imaginary parts of the phasor state cancels the storage terms (as for the bounded-real lemma), and
leaves `Re (v* H(i ω) v) ≥ 0` for every complex phasor `v`
(`LTISystem.re_star_dotProduct_transferFunction_mulVec_nonneg`). Equivalently, the Hermitian
part `H(i ω) + H(i ω)ᴴ` is positive semidefinite
(`LTISystem.posSemidef_transferFunction_add_conjTranspose_of_isUnit`); for a Hurwitz `A` this
holds at every real `ω` (`LTISystem.posSemidef_transferFunction_add_conjTranspose`). Neither
`P ⪰ 0` nor the symmetry of `P` is needed here.

**Scope: the imaginary axis.** These statements are on the boundary `s = i ω`, `ω` real, of the
right half-plane. [BoydElGhaouiFeronBalakrishnan1994], §2.7.2, p. 25, defines positive realness
by `H(s) + H(s)* ≥ 0` for all `Re s > 0`. For a Hurwitz `A` the two agree (the real part of a
function holomorphic and bounded on a neighbourhood of the closed half-plane attains its minimum
on the boundary), but that step is not formalized; the open half-plane form is not proved.

## Violation in the time domain

Conversely, if `A` is Hurwitz and a port phasor has `Re (v* H(i ω) v) < 0` (with `ω ≠ 0` or `v`
real), the sinusoid `u(t) = Re (v e^{i ω t})` (`LTISystem.sinusoid`) from rest has
`∫₀ᵀ ⟪u, y⟫ < 0` for every long enough `T`
(`LTISystem.exists_integral_lt_zero_of_re_lt_zero`), so the system is not passive
(`LTISystem.not_isPassive_of_re_lt_zero`). The response splits into the steady state
`Re (z e^{i ω t})`, `z = (i ω I - A)⁻¹ B v`, whose power averages to
`Re (v* H(i ω) v) / 2 < 0`, and a transient `C e^{t A} (-Re z)` of finite energy; the cross term
is bounded by `ε ‖u‖² / 2 + ‖C e^{t A} Re z‖² / (2 ε)`.

## Interconnection

Passivity is preserved by placing systems side by side (`LTISystem.IsPassive.blockDiag`) and by
static output feedback `u = J y + r` through a skew `J` (`yᵀ J y = 0` for all `y`), which
exchanges no energy (`LTISystem.IsPassive.closeLoop`). Hence the negative-feedback loop
`u₁ = r₁ - y₂`, `u₂ = r₂ + y₁` of two passive systems, with input `(r₁, r₂)` and output
`(y₁, y₂)`, is passive (`LTISystem.IsPassive.feedback`): along the loop
`⟪r₁, y₁⟫ + ⟪r₂, y₂⟫ = ⟪u₁, y₁⟫ + ⟪u₂, y₂⟫`. The parallel connection is not treated here.

## The converse (not formalized)

The positive-real lemma is an equivalence. In the form of [BoydElGhaouiFeronBalakrishnan1994],
§2.7.2, LMI (2.35), pp. 25–26 (with `A` stable and `(A, B, C)` minimal), `P ≻ 0` with `M ⪯ 0` is
feasible iff the system is passive, iff `H` is positive-real (`H(s) + H(s)* ⪰ 0` for `Re s > 0`).
Only the soundness direction is proved here, for the possibly singular `P ⪰ 0`, without
minimality, and on the imaginary axis (see above), so a failed search for `P` refutes nothing; a
refutation is a frequency and a phasor with `Re (v* H(i ω) v) < 0`. The converse (under
positive realness, a real symmetric storage matrix `P` satisfying the LMI exists) is known but not
formalized.

## References

* [BoydElGhaouiFeronBalakrishnan1994], §2.7.2 "The positive-real lemma", LMI (2.35) and the
  definition of passivity that follows it, pp. 25–26; §6.3.3 "Dissipativity", (6.56) and (6.57),
  p. 93: integrating `dV/dt - 2 wᵀ z ≤ 0` from `x(0) = 0` and using `V(x(T)) ≥ 0` gives
  passivity, which is `LTISystem.isPassive_of_positiveReal` (there with `P ≻ 0`).

## Main definitions

* `LTISystem.positiveRealMatrix`, `LTISystem.IsPassive`, `LTISystem.sinusoid`

## Main results

* `LTISystem.dotProduct_positiveRealMatrix_mulVec`, `LTISystem.storage_rate_le_of_positiveReal`
* `LTISystem.isPassive_of_positiveReal`: the positive-real lemma, soundness, time domain.
* `LTISystem.re_star_dotProduct_transferFunction_mulVec_nonneg`,
  `LTISystem.posSemidef_transferFunction_add_conjTranspose_of_isUnit`,
  `LTISystem.posSemidef_transferFunction_add_conjTranspose`: soundness, frequency domain, on
  the imaginary axis.
* `Matrix.posSemidef_add_conjTranspose_iff`: `M + Mᴴ ⪰ 0` iff `Re (v* M v) ≥ 0` for all `v`.
* `LTISystem.exists_integral_lt_zero_of_re_lt_zero`, `LTISystem.not_isPassive_of_re_lt_zero`
* `LTISystem.IsPassive.blockDiag`, `LTISystem.IsPassive.closeLoop`,
  `LTISystem.IsPassive.feedback`
-/

public section

open Set Matrix Complex MeasureTheory
open scoped ComplexOrder

/-- **The Hermitian part of a complex matrix.** `M + Mᴴ` is positive semidefinite iff
`Re (v* M v) ≥ 0` for every complex vector `v`. -/
theorem Matrix.posSemidef_add_conjTranspose_iff {m : Type*} [Fintype m] (M : Matrix m m ℂ) :
    (M + Mᴴ).PosSemidef ↔ ∀ v : m → ℂ, 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re := by
  have hc : ∀ v : m → ℂ, star v ⬝ᵥ (Mᴴ *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ v)) := fun v => by
    rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  have hH : (M + Mᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  simp only [posSemidef_iff_dotProduct_mulVec, hH, true_and, add_mulVec, dotProduct_add, hc,
    Complex.nonneg_iff, add_re, add_im, star_def, conj_re, conj_im, add_neg_cancel, and_true]
  refine forall_congr' fun v => ?_
  constructor <;> intro h <;> linarith

namespace LTISystem

variable {n m : Type*} [Fintype n] [Fintype m] (S : LTISystem n m m)

/-- The **positive-real matrix** `[[Aᵀ P + P A, P B - Cᵀ], [Bᵀ P - C, -(D + Dᵀ)]]` of a square
system `S` for a storage matrix `P`. -/
@[expose] def positiveRealMatrix (P : Matrix n n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (S.Aᵀ * P + P * S.A) (P * S.B - S.Cᵀ) (S.Bᵀ * P - S.C) (-(S.D + S.Dᵀ))

/-- **The quadratic form of the positive-real matrix.** At `(x, u)`, with `ẋ = A x + B u` and
`y = C x + D u`, it is `ẋᵀ P x + xᵀ P ẋ - 2 ⟪u, y⟫`. -/
theorem dotProduct_positiveRealMatrix_mulVec (P : Matrix n n ℝ) (x : n → ℝ) (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ (S.positiveRealMatrix P *ᵥ Sum.elim x u) =
      (S.A *ᵥ x + S.B *ᵥ u) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (S.A *ᵥ x + S.B *ᵥ u)) -
        2 * (u ⬝ᵥ (S.C *ᵥ x + S.D *ᵥ u)) := by
  rw [positiveRealMatrix, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, add_mulVec, sub_mulVec, neg_mulVec,
    mulVec_add, ← mulVec_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub,
    dotProduct_neg, Matrix.dotProduct_transpose_mulVec]
  rw [dotProduct_comm (S.A *ᵥ x), dotProduct_comm (S.B *ᵥ u)]
  ring

variable {S} {P : Matrix n n ℝ}

/-- **The passivity dissipation inequality.** If the positive-real matrix is negative
semidefinite, then for all `x` and `u`, with `ẋ = A x + B u` and `y = C x + D u`,
`ẋᵀ P x + xᵀ P ẋ ≤ 2 ⟪u, y⟫`: the storage `xᵀ P x` grows at most at the supplied power. -/
theorem storage_rate_le_of_positiveReal (hM : (-S.positiveRealMatrix P).PosSemidef) (x : n → ℝ)
    (u : m → ℝ) :
    (S.A *ᵥ x + S.B *ᵥ u) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (S.A *ᵥ x + S.B *ᵥ u)) ≤
      2 * (u ⬝ᵥ (S.C *ᵥ x + S.D *ᵥ u)) := by
  have h := hM.dotProduct_mulVec_nonneg (Sum.elim x u)
  rw [star_trivial, neg_mulVec, dotProduct_neg, S.dotProduct_positiveRealMatrix_mulVec] at h
  linarith

/-! ### Time domain -/

variable (S) in
/-- A square system is **passive** if every solution on `[0, T]`, `T ≥ 0`, from the zero initial
state, driven by an input `u` continuous on `[0, T]`, satisfies `∫₀ᵀ ⟪u, y⟫ ≥ 0` for its output
`y = C x + D u`. -/
@[expose] def IsPassive : Prop :=
  ∀ ⦃u : ℝ → m → ℝ⦄ ⦃x : ℝ → n → ℝ⦄ ⦃T : ℝ⦄, 0 ≤ T → S.IsSolutionOn u x (Icc 0 T) →
    ContinuousOn u (Icc 0 T) → x 0 = 0 → 0 ≤ ∫ t in 0..T, u t ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t)

/-- **The positive-real lemma, soundness direction, time domain.** If `P ⪰ 0` and the
positive-real matrix is negative semidefinite, the system is passive: `∫₀ᵀ ⟪u, y⟫ ≥ 0` for every
solution from the zero initial state driven by a continuous input. No stability hypothesis is
needed. -/
theorem isPassive_of_positiveReal (hP : P.PosSemidef) (hM : (-S.positiveRealMatrix P).PosSemidef) :
    S.IsPassive := by
  intro u x T hT hx hu hx₀
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have hs : ContinuousOn (fun t => u t ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t)) (Icc 0 T) :=
    hu.dotProduct ((continuousOn_const.matrix_mulVec hxc).add (continuousOn_const.matrix_mulVec hu))
  have h := integral_nonneg_of_storage_rate_le hP hT hx hu hx₀
    (s := fun t => 2 * (u t ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t))) (hs.const_smul (2 : ℝ))
    fun t _ => storage_rate_le_of_positiveReal hM (x t) (u t)
  rw [intervalIntegral.integral_const_mul] at h
  linarith

/-! ### Frequency domain -/

omit [Fintype n] in
/-- The real part of `star v ⬝ᵥ w` from the real and imaginary parts of `v` and `w`. -/
private theorem re_star_dotProduct (v w : m → ℂ) :
    (star v ⬝ᵥ w).re = (fun j => (v j).re) ⬝ᵥ (fun j => (w j).re) +
      (fun j => (v j).im) ⬝ᵥ (fun j => (w j).im) := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, mul_re, star_def, conj_re, conj_im,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

variable [DecidableEq n]

/-- **Positive realness at one frequency.** If the positive-real matrix is negative semidefinite
and `i ω I - A` is invertible, then `Re (v* H(i ω) v) ≥ 0` for every complex port phasor `v`.
Neither `P ⪰ 0` nor stability is needed. -/
theorem re_star_dotProduct_transferFunction_mulVec_nonneg
    (hM : (-S.positiveRealMatrix P).PosSemidef) {ω : ℝ}
    (hω : IsUnit (((ω : ℂ) * I) • (1 : Matrix n n ℂ) - S.A.map (algebraMap ℝ ℂ))) (v : m → ℂ) :
    0 ≤ (star v ⬝ᵥ (S.transferFunction (ω * I) *ᵥ v)).re := by
  obtain ⟨a, b, h₁, h₂, hre, him⟩ := S.exists_re_im_of_isUnit hω v
  have e₁ := storage_rate_le_of_positiveReal hM a (fun j => (v j).re)
  have e₂ := storage_rate_le_of_positiveReal hM b (fun j => (v j).im)
  have h₀ := storage_rate_add_storage_rate (P := P) h₁ h₂
  rw [re_star_dotProduct, hre, him]
  linarith

omit [Fintype m] in
/-- **Positive realness at one frequency, matrix form.** If the positive-real matrix is negative
semidefinite and `i ω I - A` is invertible, then the Hermitian part `H(i ω) + H(i ω)ᴴ` is positive
semidefinite. -/
theorem posSemidef_transferFunction_add_conjTranspose_of_isUnit [Finite m]
    (hM : (-S.positiveRealMatrix P).PosSemidef) {ω : ℝ}
    (hω : IsUnit (((ω : ℂ) * I) • (1 : Matrix n n ℂ) - S.A.map (algebraMap ℝ ℂ))) :
    (S.transferFunction (ω * I) + (S.transferFunction (ω * I))ᴴ).PosSemidef := by
  have := Fintype.ofFinite m
  exact (Matrix.posSemidef_add_conjTranspose_iff _).2
    (re_star_dotProduct_transferFunction_mulVec_nonneg hM hω)

omit [Fintype m] in
/-- **The positive-real lemma, soundness direction, on the imaginary axis.** If `A` is Hurwitz and
the positive-real matrix is negative semidefinite, then `H(i ω) + H(i ω)ᴴ ⪰ 0` for every real
`ω`. The condition for `Re s > 0` used to define positive realness in
[BoydElGhaouiFeronBalakrishnan1994], §2.7.2, is not treated here. The hypothesis `P ⪰ 0` is not
needed for this conclusion. -/
theorem posSemidef_transferFunction_add_conjTranspose [Finite m] (hA : S.A.IsHurwitz)
    (hM : (-S.positiveRealMatrix P).PosSemidef) (ω : ℝ) :
    (S.transferFunction (ω * I) + (S.transferFunction (ω * I))ᴴ).PosSemidef :=
  posSemidef_transferFunction_add_conjTranspose_of_isUnit hM
    (isUnit_smul_one_sub_map_of_isHurwitz hA (by simp))

/-! ### Violation in the time domain -/

omit [Fintype n] [Fintype m] in
/-- The real sinusoidal input `Re (v e^{i ω t}) = c cos (ω t) - d sin (ω t)` built from a complex
port phasor `v = c + i d`. -/
@[expose] noncomputable def sinusoid (v : m → ℂ) (ω t : ℝ) : m → ℝ :=
  fun j => (v j).re * Real.cos (ω * t) - (v j).im * Real.sin (ω * t)

omit [Fintype n] [Fintype m] in
private theorem sinusoid_eq (v : m → ℂ) (ω t : ℝ) :
    sinusoid v ω t = Real.cos (ω * t) • (fun j => (v j).re) - Real.sin (ω * t) • fun j => (v j).im
    := by
  ext j; simp [sinusoid, mul_comm]

omit [Fintype n] [Fintype m] in
private theorem continuous_sinusoid (v : m → ℂ) (ω : ℝ) : Continuous (sinusoid v ω) :=
  continuous_pi fun j => by unfold sinusoid; fun_prop

omit [Fintype n] in
/-- `‖c cos θ - d sin θ‖² ≤ ‖c‖² + ‖d‖²`. -/
private theorem rotate_dotProduct_le (c d : m → ℝ) (θ : ℝ) :
    (Real.cos θ • c - Real.sin θ • d) ⬝ᵥ (Real.cos θ • c - Real.sin θ • d) ≤ c ⬝ᵥ c + d ⬝ᵥ d := by
  have hw := dotProduct_star_self_nonneg (Real.sin θ • c + Real.cos θ • d)
  rw [star_trivial] at hw
  simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm d c] at hw ⊢
  have h1 := Real.sin_sq_add_cos_sq θ
  nlinarith [congrArg (· * (c ⬝ᵥ c)) h1, congrArg (· * (d ⬝ᵥ d)) h1]

omit [Fintype n] in
/-- `‖Re (v e^{i ω t})‖² ≤ ‖v‖²`. -/
private theorem sinusoid_dotProduct_le (v : m → ℂ) (ω t : ℝ) :
    sinusoid v ω t ⬝ᵥ sinusoid v ω t ≤
      (fun j => (v j).re) ⬝ᵥ (fun j => (v j).re) + (fun j => (v j).im) ⬝ᵥ (fun j => (v j).im) := by
  rw [sinusoid_eq]
  exact rotate_dotProduct_le _ _ _

/-- `2 ⟪u, w⟫ ≤ ε ‖u‖² + ‖w‖² / ε` for `ε > 0`. -/
private theorem two_mul_dotProduct_le {k : Type*} [Fintype k] (u w : k → ℝ) {ε : ℝ}
    (hε : 0 < ε) : u ⬝ᵥ w ≤ ε / 2 * (u ⬝ᵥ u) + (w ⬝ᵥ w) / (2 * ε) := by
  have h : 0 ≤ (ε • u - w) ⬝ᵥ (ε • u - w) := by
    simpa [star_trivial] using dotProduct_star_self_nonneg (ε • u - w)
  simp only [dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm w u] at h
  rw [show ε / 2 * (u ⬝ᵥ u) + (w ⬝ᵥ w) / (2 * ε) = (ε ^ 2 * (u ⬝ᵥ u) + w ⬝ᵥ w) / (2 * ε) by
    field_simp, le_div_iff₀ (by positivity)]
  nlinarith

/-- The integral of the steady-state power `ρ/2 + α cos (2 ω t) - β sin (2 ω t)` over `[0, T]` is
at most `ρ T / 2` plus a constant, when `ω ≠ 0`. -/
private theorem exists_integral_steady_le {ω : ℝ} (hω : ω ≠ 0) (ρ α β : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ T, ∫ t in 0..T, (ρ / 2 + α * Real.cos (2 * ω * t) -
      β * Real.sin (2 * ω * t)) ≤ ρ / 2 * T + K := by
  set F : ℝ → ℝ := fun t => ρ / 2 * t + α * Real.sin (2 * ω * t) / (2 * ω) +
    β * Real.cos (2 * ω * t) / (2 * ω)
  have hF : ∀ t, HasDerivAt F (ρ / 2 + α * Real.cos (2 * ω * t) - β * Real.sin (2 * ω * t)) t := by
    intro t
    have h₁ := ((hasDerivAt_id t).const_mul (2 * ω)).sin.const_mul α
    have h₂ := ((hasDerivAt_id t).const_mul (2 * ω)).cos.const_mul β
    convert (((hasDerivAt_id t).const_mul (ρ / 2)).add (h₁.div_const (2 * ω))).add
      (h₂.div_const (2 * ω)) using 1
    · ext; simp [F]
    · field_simp
      simp only [id]
      ring
  refine ⟨(|α| + 2 * |β|) / (2 * |ω|), by positivity, fun T => ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hs := abs_le.1 (Real.abs_sin_le_one (2 * ω * T))
  have hc := abs_le.1 (Real.abs_cos_le_one (2 * ω * T))
  simp only [F, mul_zero, Real.sin_zero, Real.cos_zero, zero_div, add_zero, mul_one]
  have hnum : |α * Real.sin (2 * ω * T) + β * (Real.cos (2 * ω * T) - 1)| ≤ |α| + 2 * |β| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |Real.sin (2 * ω * T)| ≤ 1 := Real.abs_sin_le_one _
    have h2 : |Real.cos (2 * ω * T) - 1| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg α, abs_nonneg β]
  have hb : α * Real.sin (2 * ω * T) / (2 * ω) + β * Real.cos (2 * ω * T) / (2 * ω) -
      β / (2 * ω) ≤ (|α| + 2 * |β|) / (2 * |ω|) := by
    rw [show α * Real.sin (2 * ω * T) / (2 * ω) + β * Real.cos (2 * ω * T) / (2 * ω) -
      β / (2 * ω) = (α * Real.sin (2 * ω * T) + β * (Real.cos (2 * ω * T) - 1)) / (2 * ω) by
        ring]
    refine (le_abs_self _).trans ?_
    rw [abs_div, abs_mul, abs_two]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  linarith

/-- **A negative phasor power gives a violating input (time domain).** Let `A` be Hurwitz and let
`v` be a port phasor with `Re (v* H(i ω) v) < 0`, where `ω ≠ 0` or `v` is real. Then the solution
from the zero initial state driven by the real sinusoid `u(t) = Re (v e^{i ω t})`
(`LTISystem.sinusoid`) absorbs negative energy over every long horizon:
`∫₀ᵀ ⟪u, y⟫ < 0` for all `T ≥ T₀`. -/
theorem exists_integral_lt_zero_of_re_lt_zero (hA : S.A.IsHurwitz) {ω : ℝ} {v : m → ℂ}
    (hv : (star v ⬝ᵥ (S.transferFunction (ω * I) *ᵥ v)).re < 0)
    (hω : ω ≠ 0 ∨ ∀ j, (v j).im = 0) {x : ℝ → n → ℝ}
    (hx : S.IsSolutionOn (sinusoid v ω) x (Ici 0)) (hx₀ : x 0 = 0) :
    ∃ T₀, ∀ T ≥ T₀, ∫ t in 0..T, sinusoid v ω t ⬝ᵥ
      (S.C *ᵥ x t + S.D *ᵥ sinusoid v ω t) < 0 := by
  set u := sinusoid v ω
  set c : m → ℝ := fun j => (v j).re
  set d : m → ℝ := fun j => (v j).im
  obtain ⟨a, b, h₁, h₂, hre, him⟩ :=
    S.exists_re_im_of_isUnit (isUnit_smul_one_sub_map_of_isHurwitz hA (by simp)) v
  set yr := S.C *ᵥ a + S.D *ᵥ c
  set yi := S.C *ᵥ b + S.D *ᵥ d
  set ρ := c ⬝ᵥ yr + d ⬝ᵥ yi
  have hρ : ρ < 0 := by rwa [re_star_dotProduct, hre, him] at hv
  -- the steady state `Re (z e^{i ω t})` and the transient `x - xs`
  set xs : ℝ → n → ℝ := fun t => Real.cos (ω * t) • a - Real.sin (ω * t) • b
  have hxs : ∀ t, HasDerivAt xs (S.A *ᵥ xs t + S.B *ᵥ u t) t := by
    intro t
    have hc := ((hasDerivAt_id t).const_mul ω).cos.smul_const a
    have hs := ((hasDerivAt_id t).const_mul ω).sin.smul_const b
    convert hc.sub hs using 1
    · funext y; simp [xs]
    rw [show u t = Real.cos (ω * t) • c - Real.sin (ω * t) • d from sinusoid_eq v ω t]
    simp only [xs, mulVec_sub, mulVec_smul, id, mul_one]
    have e : S.A *ᵥ a + S.B *ᵥ c = -ω • b := h₁
    have f : S.A *ᵥ b + S.B *ᵥ d = ω • a := h₂
    calc Real.cos (ω * t) • S.A *ᵥ a - Real.sin (ω * t) • S.A *ᵥ b +
          (Real.cos (ω * t) • S.B *ᵥ c - Real.sin (ω * t) • S.B *ᵥ d)
        = Real.cos (ω * t) • (S.A *ᵥ a + S.B *ᵥ c) -
            Real.sin (ω * t) • (S.A *ᵥ b + S.B *ᵥ d) := by
          simp only [smul_add]; abel
      _ = _ := by
          rw [e, f]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
  set e : ℝ → n → ℝ := fun t => x t - xs t
  have he : S.IsSolutionOn 0 e (Ici 0) := fun t ht => by
    have := (hx t ht).sub (hxs t).hasDerivWithinAt
    convert this using 1
    simp only [e, Pi.zero_apply, mulVec_zero, add_zero, mulVec_sub]
    abel
  have heq : ∀ t, 0 ≤ t → e t = NormedSpace.exp (t • S.A) *ᵥ (-a) := fun t ht => by
    rw [he.eq_Ici continuousOn_const ht]
    simp [e, xs, hx₀]
  -- pointwise split of the power
  have hsplit : ∀ t, u t ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t) =
      (ρ / 2 + (c ⬝ᵥ yr - d ⬝ᵥ yi) / 2 * Real.cos (2 * ω * t) -
        (c ⬝ᵥ yi + d ⬝ᵥ yr) / 2 * Real.sin (2 * ω * t)) + u t ⬝ᵥ (S.C *ᵥ e t) := by
    intro t
    have hxe : x t = xs t + e t := by simp [e]
    rw [hxe, show u t = Real.cos (ω * t) • c - Real.sin (ω * t) • d from sinusoid_eq v ω t]
    simp only [xs, yr, yi, ρ, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add,
      dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.sin_two_mul, Real.cos_two_mul,
      dotProduct_comm d (S.C *ᵥ a), dotProduct_comm c (S.C *ᵥ b)]
    linear_combination (d ⬝ᵥ (S.C *ᵥ b) + d ⬝ᵥ (S.D *ᵥ d)) * Real.sin_sq_add_cos_sq (ω * t)
  -- the steady-state energy grows like `ρ T / 2`
  set g : ℝ → ℝ := fun t => ρ / 2 + (c ⬝ᵥ yr - d ⬝ᵥ yi) / 2 * Real.cos (2 * ω * t) -
    (c ⬝ᵥ yi + d ⬝ᵥ yr) / 2 * Real.sin (2 * ω * t)
  obtain ⟨K₁, hK₁, hg⟩ : ∃ K, 0 ≤ K ∧ ∀ T, 0 ≤ T → ∫ t in 0..T, g t ≤ ρ / 2 * T + K := by
    by_cases h0 : ω = 0
    · have hd0 : d = 0 := funext (hω.resolve_left (not_not.2 h0))
      refine ⟨0, le_rfl, fun T hT => ?_⟩
      have hgc : ∀ t, g t = ρ := fun t => by simp [g, ρ, h0, hd0]
      simp only [hgc, intervalIntegral.integral_const, sub_zero, smul_eq_mul, add_zero]
      nlinarith
    · obtain ⟨K, hK, h⟩ := exists_integral_steady_le h0 ρ ((c ⬝ᵥ yr - d ⬝ᵥ yi) / 2)
        ((c ⬝ᵥ yi + d ⬝ᵥ yr) / 2)
      exact ⟨K, hK, fun T _ => h T⟩
  -- the transient has finite energy, so it adds at most `ε U T / 2 + E / (2 ε)`
  set U := c ⬝ᵥ c + d ⬝ᵥ d
  have hU : 0 ≤ U := by
    have := sinusoid_dotProduct_le v ω 0
    have h0 : 0 ≤ u 0 ⬝ᵥ u 0 := by simpa [star_trivial] using dotProduct_star_self_nonneg (u 0)
    linarith
  set ε := -ρ / (2 * (U + 1))
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have hεU : ε / 2 * U ≤ -ρ / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ two_pos four_pos, div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  set E : ℝ → n → ℝ := fun t => NormedSpace.exp (t • S.A) *ᵥ (-a)
  have hEi := integrableOn_Ioi_exp_smul_mulVec (C := S.C) hA.isExponentiallyStable (-a)
  set Etot := ∫ t in Ioi 0, S.C *ᵥ E t ⬝ᵥ S.C *ᵥ E t
  have hE0 : ∀ t, 0 ≤ S.C *ᵥ E t ⬝ᵥ S.C *ᵥ E t := fun t => by
    simpa [star_trivial] using dotProduct_star_self_nonneg (S.C *ᵥ E t)
  have hEtot : 0 ≤ Etot := setIntegral_nonneg measurableSet_Ioi fun t _ => hE0 t
  have hxsc : Continuous xs := continuous_iff_continuousAt.2 fun t => (hxs t).continuousAt
  have hxc : ContinuousOn x (Ici 0) := fun t ht => (hx t ht).continuousWithinAt
  have huc : Continuous u := continuous_sinusoid v ω
  refine ⟨4 * (K₁ + Etot / (2 * ε)) / (-ρ) + 1, fun T hT => ?_⟩
  have hK : 0 ≤ 4 * (K₁ + Etot / (2 * ε)) / (-ρ) :=
    div_nonneg (by have := div_nonneg hEtot (by linarith : (0:ℝ) ≤ 2 * ε); linarith)
      (by linarith)
  have hT0 : 0 ≤ T := by linarith
  have hCe : ContinuousOn (fun t => S.C *ᵥ e t) (Icc 0 T) := continuousOn_const.matrix_mulVec
    ((hxc.mono (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)).sub hxsc.continuousOn)
  have hec : ContinuousOn (fun t => u t ⬝ᵥ S.C *ᵥ e t) (Icc 0 T) :=
    huc.continuousOn.dotProduct hCe
  have hgc : Continuous g := by fun_prop
  have hEc : ContinuousOn (fun t => S.C *ᵥ e t ⬝ᵥ S.C *ᵥ e t) (Icc 0 T) := hCe.dotProduct hCe
  have htr : ∫ t in 0..T, u t ⬝ᵥ S.C *ᵥ e t ≤ ε / 2 * U * T + Etot / (2 * ε) := by
    have hb : ∫ t in 0..T, u t ⬝ᵥ S.C *ᵥ e t ≤
        ∫ t in 0..T, (ε / 2 * U + (S.C *ᵥ e t ⬝ᵥ S.C *ᵥ e t) / (2 * ε)) :=
      intervalIntegral.integral_mono_on hT0 (hec.intervalIntegrable_of_Icc hT0)
        ((continuousOn_const.add (hEc.div_const _)).intervalIntegrable_of_Icc hT0)
        fun t _ => (two_mul_dotProduct_le _ _ hε).trans (by
          gcongr; exact sinusoid_dotProduct_le v ω t)
    have hee : ∫ t in 0..T, S.C *ᵥ e t ⬝ᵥ S.C *ᵥ e t ≤ Etot := by
      rw [intervalIntegral.integral_of_le hT0]
      calc ∫ t in Ioc 0 T, S.C *ᵥ e t ⬝ᵥ S.C *ᵥ e t
          = ∫ t in Ioc 0 T, S.C *ᵥ E t ⬝ᵥ S.C *ᵥ E t :=
            setIntegral_congr_fun measurableSet_Ioc fun t ht => by
              simp only [heq t ht.1.le, E]
        _ ≤ Etot := setIntegral_mono_set hEi (Filter.Eventually.of_forall hE0)
            (Filter.Eventually.of_forall fun _ ht => Ioc_subset_Ioi_self ht)
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hEc.div_const _).intervalIntegrable_of_Icc hT0), intervalIntegral.integral_const,
      intervalIntegral.integral_div, smul_eq_mul, sub_zero] at hb
    have : (∫ t in 0..T, S.C *ᵥ e t ⬝ᵥ S.C *ᵥ e t) / (2 * ε) ≤ Etot / (2 * ε) :=
      div_le_div_of_nonneg_right hee (by linarith)
    nlinarith
  have hsum : ∫ t in 0..T, u t ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t) =
      (∫ t in 0..T, g t) + ∫ t in 0..T, u t ⬝ᵥ S.C *ᵥ e t := by
    simp_rw [hsplit]
    exact intervalIntegral.integral_add (hgc.intervalIntegrable _ _)
      (hec.intervalIntegrable_of_Icc hT0)
  rw [hsum]
  have hgT := hg T hT0
  have hlt : ρ / 4 * T + (K₁ + Etot / (2 * ε)) < 0 := by
    have h4 : 4 * (K₁ + Etot / (2 * ε)) / (-ρ) < T := by linarith
    rw [div_lt_iff₀ (by linarith)] at h4
    linarith
  nlinarith

/-- **A negative phasor power refutes passivity.** If `A` is Hurwitz and some port phasor has
`Re (v* H(i ω) v) < 0`, where `ω ≠ 0` or `v` is real, then the system is not passive: the
sinusoid `Re (v e^{i ω t})` from the zero initial state violates `∫₀ᵀ ⟪u, y⟫ ≥ 0` for long `T`. -/
theorem not_isPassive_of_re_lt_zero (hA : S.A.IsHurwitz) {ω : ℝ} {v : m → ℂ}
    (hv : (star v ⬝ᵥ (S.transferFunction (ω * I) *ᵥ v)).re < 0)
    (hω : ω ≠ 0 ∨ ∀ j, (v j).im = 0) : ¬ S.IsPassive := by
  intro hP
  have hu := (continuous_sinusoid v ω).continuousOn (s := Ici 0)
  have hx := S.isSolutionOn_Ici 0 hu
  have hx₀ : (fun t => NormedSpace.exp (t • S.A) *ᵥ (0 : n → ℝ) +
      ∫ s in 0..t, NormedSpace.exp ((t - s) • S.A) *ᵥ (S.B *ᵥ sinusoid v ω s)) 0 = 0 := by simp
  obtain ⟨T₀, hT⟩ := exists_integral_lt_zero_of_re_lt_zero hA hv hω hx hx₀
  have h := hP (le_max_right T₀ 0) (hx.mono Icc_subset_Ici_self)
    (hu.mono Icc_subset_Ici_self) hx₀
  linarith [hT _ (le_max_left T₀ 0)]

/-! ### Interconnection -/

omit [DecidableEq n] in
private theorem integral_dotProduct_sumElim {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {T : ℝ} (hT : 0 ≤ T) {f₁ g₁ : ℝ → m₁ → ℝ} {f₂ g₂ : ℝ → m₂ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hg₁ : ContinuousOn g₁ (Icc 0 T))
    (hf₂ : ContinuousOn f₂ (Icc 0 T)) (hg₂ : ContinuousOn g₂ (Icc 0 T)) :
    ∫ t in 0..T, Sum.elim (f₁ t) (f₂ t) ⬝ᵥ Sum.elim (g₁ t) (g₂ t) =
      (∫ t in 0..T, f₁ t ⬝ᵥ g₁ t) + ∫ t in 0..T, f₂ t ⬝ᵥ g₂ t := by
  simp only [sumElim_dotProduct_sumElim]
  exact intervalIntegral.integral_add ((hf₁.dotProduct hg₁).intervalIntegrable_of_Icc hT)
    ((hf₂.dotProduct hg₂).intervalIntegrable_of_Icc hT)

omit [DecidableEq n] in
/-- **Side by side.** Two passive systems placed side by side, with no connection, form a passive
system: the supplied power is the sum of the two. -/
theorem IsPassive.blockDiag {n₁ n₂ m₁ m₂ : Type*} [Fintype n₁] [Fintype n₂] [Fintype m₁]
    [Fintype m₂] {S₁ : LTISystem n₁ m₁ m₁} {S₂ : LTISystem n₂ m₂ m₂} (h₁ : S₁.IsPassive)
    (h₂ : S₂.IsPassive) : (LTISystem.blockDiag S₁ S₂).IsPassive := by
  intro u x T hT hx hu hx₀
  set x₁ : ℝ → n₁ → ℝ := fun t i => x t (Sum.inl i)
  set x₂ : ℝ → n₂ → ℝ := fun t i => x t (Sum.inr i)
  set u₁ : ℝ → m₁ → ℝ := fun t j => u t (Sum.inl j)
  set u₂ : ℝ → m₂ → ℝ := fun t j => u t (Sum.inr j)
  have hxe : ∀ t, x t = Sum.elim (x₁ t) (x₂ t) := fun t => (Sum.elim_comp_inl_inr (x t)).symm
  have hue : ∀ t, u t = Sum.elim (u₁ t) (u₂ t) := fun t => (Sum.elim_comp_inl_inr (u t)).symm
  have hsol : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt x₁ (S₁.A *ᵥ x₁ t + S₁.B *ᵥ u₁ t) (Icc 0 T) t ∧
        HasDerivWithinAt x₂ (S₂.A *ᵥ x₂ t + S₂.B *ᵥ u₂ t) (Icc 0 T) t := by
    intro t ht
    have h := hasDerivWithinAt_pi.1 (hx t ht)
    rw [hxe t, hue t] at h
    simp only [LTISystem.blockDiag, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add,
      Pi.add_apply] at h
    exact ⟨hasDerivWithinAt_pi.2 fun i => by simpa using h (Sum.inl i),
      hasDerivWithinAt_pi.2 fun i => by simpa using h (Sum.inr i)⟩
  have hu₁ : ContinuousOn u₁ (Icc 0 T) :=
    continuousOn_pi.2 fun i => (continuous_apply _).comp_continuousOn hu
  have hu₂ : ContinuousOn u₂ (Icc 0 T) :=
    continuousOn_pi.2 fun i => (continuous_apply _).comp_continuousOn hu
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have hx₁ : ContinuousOn x₁ (Icc 0 T) :=
    continuousOn_pi.2 fun i => (continuous_apply _).comp_continuousOn hxc
  have hx₂ : ContinuousOn x₂ (Icc 0 T) :=
    continuousOn_pi.2 fun i => (continuous_apply _).comp_continuousOn hxc
  have i₁ := h₁ hT (fun t ht => (hsol t ht).1) hu₁
    (funext fun i => by simp [x₁, hx₀])
  have i₂ := h₂ hT (fun t ht => (hsol t ht).2) hu₂
    (funext fun i => by simp [x₂, hx₀])
  have hout : ∀ t, (LTISystem.blockDiag S₁ S₂).C *ᵥ x t + (LTISystem.blockDiag S₁ S₂).D *ᵥ u t =
      Sum.elim (S₁.C *ᵥ x₁ t + S₁.D *ᵥ u₁ t) (S₂.C *ᵥ x₂ t + S₂.D *ᵥ u₂ t) := by
    intro t
    rw [hxe t, hue t]
    simp only [LTISystem.blockDiag, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    ext (i | i) <;> simp
  simp_rw [hout]
  conv => enter [2, 1, t]; rw [hue t]
  rw [integral_dotProduct_sumElim (g₁ := fun t => S₁.C *ᵥ x₁ t + S₁.D *ᵥ u₁ t)
    (g₂ := fun t => S₂.C *ᵥ x₂ t + S₂.D *ᵥ u₂ t) hT hu₁
    ((continuousOn_const.matrix_mulVec hx₁).add (continuousOn_const.matrix_mulVec hu₁)) hu₂
    ((continuousOn_const.matrix_mulVec hx₂).add (continuousOn_const.matrix_mulVec hu₂))]
  exact add_nonneg i₁ i₂

omit [DecidableEq n] in
/-- The closed loop of static output feedback, at the state `x` and the external input `r`,
equals the open loop at the input `u = (1 - J D)⁻¹ (J C x + r)`; that input satisfies
`u = J y + r` for the common output `y`. -/
private theorem closeLoop_eq [DecidableEq m] (J : Matrix m m ℝ)
    (hw : IsUnit (1 - J * S.D)) (x : n → ℝ) (r u : m → ℝ)
    (hu : u = (1 - J * S.D)⁻¹ *ᵥ (J *ᵥ (S.C *ᵥ x) + r)) :
    (S.closeLoop J hw).A *ᵥ x + (S.closeLoop J hw).B *ᵥ r = S.A *ᵥ x + S.B *ᵥ u ∧
      (S.closeLoop J hw).C *ᵥ x + (S.closeLoop J hw).D *ᵥ r = S.C *ᵥ x + S.D *ᵥ u ∧
      u = J *ᵥ (S.C *ᵥ x + S.D *ᵥ u) + r := by
  have hK : (1 - J * S.D) * (1 - J * S.D)⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hw)
  have h : (1 - J * S.D) *ᵥ u = J *ᵥ (S.C *ᵥ x) + r := by
    rw [hu, mulVec_mulVec, hK, one_mulVec]
  refine ⟨?_, ?_, ?_⟩
  · subst hu
    simp only [closeLoop, add_mulVec, mulVec_add, ← mulVec_mulVec]
    abel
  · subst hu
    simp only [closeLoop, add_mulVec, mulVec_add, ← mulVec_mulVec]
    abel
  · rw [sub_mulVec, one_mulVec, ← mulVec_mulVec] at h
    rw [mulVec_add]
    conv_lhs => rw [sub_eq_iff_eq_add.1 h]
    abel

omit [DecidableEq n] in
/-- **Lossless static output feedback preserves passivity.** If `S` is passive and the
interconnection `J` is skew in the sense that `⟪y, J y⟫ = 0` for every `y`, then every
well-posed static output feedback `u = J y + r` around `S` is passive from `r` to `y`. -/
theorem IsPassive.closeLoop [DecidableEq m] (hS : S.IsPassive) {J : Matrix m m ℝ}
    (hJ : ∀ y, y ⬝ᵥ (J *ᵥ y) = 0) (hw : IsUnit (1 - J * S.D)) :
    (S.closeLoop J hw).IsPassive := by
  intro r x T hT hx hr hx₀
  set u : ℝ → m → ℝ := fun t => (1 - J * S.D)⁻¹ *ᵥ (J *ᵥ (S.C *ᵥ x t) + r t)
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have hu : ContinuousOn u (Icc 0 T) := continuousOn_const.matrix_mulVec
    ((continuousOn_const.matrix_mulVec (continuousOn_const.matrix_mulVec hxc)).add hr)
  have hsol : S.IsSolutionOn u x (Icc 0 T) := fun t ht => by
    rw [← (closeLoop_eq J hw (x t) (r t) (u t) rfl).1]
    exact hx t ht
  have h := hS hT hsol hu hx₀
  refine h.trans_eq (intervalIntegral.integral_congr fun t _ => ?_)
  obtain ⟨-, hy, hu'⟩ := closeLoop_eq J hw (x t) (r t) (u t) rfl
  rw [hy]
  nth_rewrite 1 [hu']
  rw [add_dotProduct, dotProduct_comm (J *ᵥ _), hJ, zero_add]

omit [DecidableEq n] in
/-- **Negative feedback of two passive systems is passive.** If `S₁` and `S₂` are passive and the
loop `u₁ = r₁ - y₂`, `u₂ = r₂ + y₁` is well-posed, the closed loop (`LTISystem.feedback` with
`σ = -1`) is passive from `(r₁, r₂)` to `(y₁, y₂)`:
`∫₀ᵀ (⟪r₁, y₁⟫ + ⟪r₂, y₂⟫) ≥ 0` from the zero initial state. -/
theorem IsPassive.feedback {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq m]
    {S₁ : LTISystem n₁ m m} {S₂ : LTISystem n₂ m m} (h₁ : S₁.IsPassive) (h₂ : S₂.IsPassive)
    (hw : S₁.WellPosed S₂ (-1)) : (S₁.feedback S₂ (-1) hw).IsPassive :=
  (h₁.blockDiag h₂).closeLoop (fun y => by
    rw [← Sum.elim_comp_inl_inr y, loopMatrix, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [zero_mulVec, zero_add, add_zero, smul_mulVec, one_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, dotProduct_smul, smul_eq_mul, dotProduct_comm (y ∘ Sum.inr)]
    ring) _

end LTISystem
