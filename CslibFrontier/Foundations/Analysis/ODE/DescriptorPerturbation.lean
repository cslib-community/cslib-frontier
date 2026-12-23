/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `LinearLyapunov.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Descriptor
public import CslibFrontier.Foundations.Analysis.ODE.ParameterDependentLyapunov
import CslibFrontier.Foundations.Analysis.ODE.ImpulseBounds
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Descriptor systems with constant, unknown gains

The parametric form of `CslibFrontier.Foundations.Analysis.ODE.Descriptor`: a descriptor system
`S : E ż = F z + G w + b` whose input matrix `G` has one column per unknown gain `h k`, and a
matrix `H` with one row per gain. The system `T` with gains `h` is
(`Cslib.ForMathlib.DescriptorSystem.IsPerturbation`)

  `T.E = E - G diag (h, rate channels) H`,  `T.F = F + G diag (h, other channels) H`,

so `T` is `S` with the input `w k = h k * d/dt (H z) k` in the rate channels and
`w k = h k * (H z) k` in the others. In the equations of a circuit, a resistance changes one entry
of `F` and a capacitance or an inductance changes one row of `E`, each of which has this form with
`h` the difference of two values.

Only `S` is reduced: an index-one decoupling `D` of `S` gives the state equation
`ẋ = A x + B w`, `H z = C x + D w` (`DescriptorSystem.IndexOneDecoupling.realization`), and with
the gains in place of `w` a `Cslib.ForMathlib.ParametricLoop`
(`Cslib.ForMathlib.DescriptorSystem.loop`). The solutions of `T` are those of the loop, in both
directions, for each `h` (`IsPerturbation.exists_isSolutionOn`, `IsPerturbation.isSolutionOn`). No
decoupling of `T` is needed, and none is assumed to exist.

If the loop satisfies `ParametricLoop.IsLyapunov` on a box, then at every gain vector of the box `T`
has an equilibrium, every differential state starts a solution, and every solution converges to the
equilibrium with constants that do not depend on the gains (`exists_stable_of_isLyapunov`). The
equilibrium depends on the gains; it exists because `T.F` is injective, since a vector of its kernel
would be a constant solution that does not decay.

## Main definitions

* `Cslib.ForMathlib.DescriptorSystem.IsPerturbation`, `Cslib.ForMathlib.DescriptorSystem.loop`.

## Main results

* `Cslib.ForMathlib.DescriptorSystem.IsPerturbation.exists_isSolutionOn`,
  `Cslib.ForMathlib.DescriptorSystem.IsPerturbation.isSolutionOn`.
* `Cslib.ForMathlib.DescriptorSystem.exists_stable_of_isLyapunov`.
-/

public section

open Set Matrix
open _root_.DescriptorSystem _root_.DescriptorSystem.IndexOneDecoupling

namespace Cslib.ForMathlib.DescriptorSystem

variable {ι m q κ ρ : Type*} [Fintype ι] [Fintype m] [Fintype q] [DecidableEq m]

/-- **`T` is `S` with the gains `h` closed around it**: `h k` multiplies the derivative of
`(H z) k` if `rate k` holds, and `(H z) k` otherwise, and enters through column `k` of `S.G`. The
constant terms are not related. -/
structure IsPerturbation (S : _root_.DescriptorSystem ι m) (H : Matrix m ι ℝ) (rate : m → Bool)
    (h : m → ℝ) (T : _root_.DescriptorSystem ι q) : Prop where
  /-- The rate channels change `E`. -/
  E : T.E = S.E - S.G * diagonal (fun k => if rate k then h k else 0) * H
  /-- The other channels change `F`. -/
  F : T.F = S.F + S.G * diagonal (fun k => if rate k then 0 else h k) * H
  /-- The output of a rate channel is a combination of the rows of `T.E`, so it is differentiable
  along the solutions of `T`. -/
  row : ∀ k, rate k = true → ∃ r : ι → ℝ, H k = r ᵥ* T.E

variable [Fintype κ] [Fintype ρ] [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]
  {S : _root_.DescriptorSystem ι m} (D : S.IndexOneDecoupling κ ρ)

/-- The loop of the reduced system: the realization of the decoupling `D` for the outputs `H`, with
the kinds of the channels. -/
@[expose] def loop (H : Matrix m ι ℝ) (rate : m → Bool) : ParametricLoop κ m :=
  { D.realization H with rate }

variable {D} {H : Matrix m ι ℝ} {rate : m → Bool} {h : m → ℝ} {T : _root_.DescriptorSystem ι q}

omit [DecidableEq m] in
private theorem mulVec_reconstruct (x : κ → ℝ) (w : m → ℝ) :
    H *ᵥ D.deviation.reconstruct x w = (loop D H rate).C *ᵥ x + (loop D H rate).D *ᵥ w := by
  simp only [loop, realization, reconstruct, IndexOneDecoupling.deviation,
    _root_.DescriptorSystem.deviation, add_zero,
    sub_eq_add_neg, mulVec_add, mulVec_neg, mulVec_mulVec, neg_mulVec, Matrix.mul_assoc]

/-- **From the perturbed system to the loop.** Along a solution of `T` without its constant term,
the differential coordinates `D.Q₁' z` and some input `w` solve the loop with the gains `h`, and
`z` is reconstructed from them. The outputs of the rate channels must not depend on `w`. -/
theorem IsPerturbation.exists_isSolutionOn (hT : IsPerturbation S H rate h T)
    (hD : ∀ k, rate k = true → (loop D H rate).D k = 0) {z : ℝ → ι → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hz : T.deviation.IsSolutionOn 0 z s) :
    ∃ w, (loop D H rate).IsSolutionOn h w (fun t => D.Q₁' *ᵥ z t) s ∧
      ∀ t ∈ s, z t = D.deviation.reconstruct (D.Q₁' *ᵥ z t) (w t) := by
  choose r hr using hT.row
  let v : ℝ → m → ℝ := fun t k => if hk : rate k = true then r k hk ⬝ᵥ T.F *ᵥ z t else (H *ᵥ z t) k
  let w : ℝ → m → ℝ := fun t k => h k * v t k
  have hzt : ∀ t ∈ s, HasDerivWithinAt (fun t => T.E *ᵥ z t) (T.F *ᵥ z t) s t := fun t ht => by
    simpa [_root_.DescriptorSystem.deviation] using hz t ht
  -- the derivative of a rate output
  have hv : ∀ t ∈ s, ∀ k, rate k = true →
      HasDerivWithinAt (fun t => (H *ᵥ z t) k) (v t k) s t := fun t ht k hk => by
    have := hasDerivWithinAt_pi.1 (Matrix.hasDerivWithinAt_mulVec (Matrix.of fun _ : Unit => r k hk)
      (hzt t ht)) ()
    simp only [v, dite_eq_left hk]
    refine this.congr_deriv rfl |>.congr_of_eventuallyEq ?_ ?_
    · refine .of_forall fun t => ?_
      change H k ⬝ᵥ z t = r k hk ⬝ᵥ T.E *ᵥ z t
      rw [hr k hk, dotProduct_mulVec]
    · change H k ⬝ᵥ z t = r k hk ⬝ᵥ T.E *ᵥ z t
      rw [hr k hk, dotProduct_mulVec]
  have hS : S.deviation.IsSolutionOn w z s := fun t ht => by
    have h₁ : HasDerivWithinAt
        (fun t => diagonal (fun k => if rate k then h k else 0) *ᵥ (H *ᵥ z t))
        (diagonal (fun k => if rate k then h k else 0) *ᵥ v t) s t :=
      hasDerivWithinAt_pi.2 fun k => by
        simp only [mulVec_diagonal]
        by_cases hk : rate k = true
        · simpa only [hk, ↓reduceIte] using (hv t ht k hk).const_mul (h k)
        · simpa only [hk, Bool.false_eq_true, ↓reduceIte, zero_mul] using
            hasDerivWithinAt_const t s (0 : ℝ)
    have h₂ := (hzt t ht).add (Matrix.hasDerivWithinAt_mulVec S.G h₁)
    have hE : ∀ y, S.E *ᵥ y = T.E *ᵥ y + S.G *ᵥ (diagonal (fun k => if rate k then h k else 0) *ᵥ
        (H *ᵥ y)) := fun y => by
      rw [hT.E, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
    simp only [_root_.DescriptorSystem.deviation, hE, add_zero]
    refine h₂.congr_deriv ?_
    rw [hT.F, add_mulVec, add_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add]
    congr 2
    ext k
    simp only [Pi.add_apply, mulVec_diagonal, w, v]
    by_cases hk : rate k = true <;> simp [hk]
  obtain ⟨hrec, hx⟩ := (isSolutionOn_iff (D := D.deviation) hs).1 hS
  have hx' : (loop D H rate).toLTISystem.IsSolutionOn w (fun t => D.Q₁' *ᵥ z t) s :=
    fun t ht => (hx t ht).congr_deriv (by
      simp [loop, realization, IndexOneDecoupling.c, IndexOneDecoupling.A, IndexOneDecoupling.B,
        IndexOneDecoupling.deviation, _root_.DescriptorSystem.deviation])
  refine ⟨w, ⟨hx', fun t ht => ?_⟩, hrec⟩
  have hHz : ∀ t ∈ s, H *ᵥ z t = (loop D H rate).C *ᵥ (D.Q₁' *ᵥ z t) +
      (loop D H rate).D *ᵥ w t := fun t ht => by
    rw [← mulVec_reconstruct]
    exact congrArg _ (hrec t ht)
  ext k
  rw [mulVec_diagonal, ParametricLoop.signal_apply]
  by_cases hk : rate k = true
  · have h₁ := hasDerivWithinAt_pi.1 (Matrix.hasDerivWithinAt_mulVec (loop D H rate).C (hx' t ht)) k
    have h₂ := (hv t ht k hk).congr_of_mem (fun t ht => show
      ((loop D H rate).C *ᵥ (D.Q₁' *ᵥ z t)) k = (H *ᵥ z t) k by
        rw [hHz t ht, Pi.add_apply]
        simp [mulVec, hD k hk]) ht
    rw [show (loop D H rate).rate k = rate k from rfl, hk, ite_eq_left rfl]
    exact congrArg (h k * ·) ((hs t ht).eq_deriv _ h₂ h₁)
  · rw [show (loop D H rate).rate k = rate k from rfl, ite_eq_right hk, ← hHz t ht]
    simp only [w, v, dite_eq_right hk]

/-- **From the loop to the perturbed system.** A solution of the loop with the gains `h`
reconstructs a solution of `T` without its constant term. -/
theorem IsPerturbation.isSolutionOn (hT : IsPerturbation S H rate h T)
    (hD : ∀ k, rate k = true → (loop D H rate).D k = 0) {w : ℝ → m → ℝ} {x : ℝ → κ → ℝ}
    {s : Set ℝ} (hx : (loop D H rate).IsSolutionOn h w x s) :
    T.deviation.IsSolutionOn 0 (fun t => D.deviation.reconstruct (x t) (w t)) s := by
  have hS := isSolutionOn_reconstruct (D := D.deviation) (u := w) (x := x) (s := s)
    fun t ht => (hx.1 t ht).congr_deriv (by
      simp [loop, realization, IndexOneDecoupling.c, IndexOneDecoupling.A, IndexOneDecoupling.B,
        IndexOneDecoupling.deviation, _root_.DescriptorSystem.deviation])
  intro t ht
  set z := fun t => D.deviation.reconstruct (x t) (w t) with hz
  have hHz : ∀ t, H *ᵥ z t = (loop D H rate).C *ᵥ x t + (loop D H rate).D *ᵥ w t := fun t =>
    mulVec_reconstruct _ _
  have h₁ : HasDerivWithinAt (fun t => diagonal (fun k => if rate k then h k else 0) *ᵥ (H *ᵥ z t))
      (diagonal (fun k => if rate k then 1 else 0) *ᵥ w t) s t :=
    hasDerivWithinAt_pi.2 fun k => by
      simp only [mulVec_diagonal]
      have hw := congrFun (hx.2 t ht) k
      rw [mulVec_diagonal, ParametricLoop.signal_apply,
        show (loop D H rate).rate k = rate k from rfl] at hw
      by_cases hk : rate k = true
      · have hd := (hasDerivWithinAt_pi.1
          (Matrix.hasDerivWithinAt_mulVec (loop D H rate).C (hx.1 t ht)) k).const_mul (h k)
        rw [ite_eq_left hk] at hw
        simp only [hk, ↓reduceIte, one_mul]
        rw [hw]
        refine hd.congr_of_eventuallyEq (.of_forall fun t => ?_) ?_ <;>
        · change h k * (H *ᵥ z _) k = h k * ((loop D H rate).C *ᵥ x _) k
          rw [hHz, Pi.add_apply]
          simp [mulVec, hD k hk]
      · simpa only [hk, Bool.false_eq_true, ↓reduceIte, zero_mul] using
          hasDerivWithinAt_const t s (0 : ℝ)
  have h₂ := (hS t ht).sub (Matrix.hasDerivWithinAt_mulVec S.G h₁)
  have hE : ∀ y, T.E *ᵥ y = S.E *ᵥ y - S.G *ᵥ (diagonal (fun k => if rate k then h k else 0) *ᵥ
      (H *ᵥ y)) := fun y => by
    rw [hT.E, sub_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp only [_root_.DescriptorSystem.deviation, hE, add_zero, Pi.zero_apply, mulVec_zero]
  refine h₂.congr_deriv ?_
  simp only [_root_.DescriptorSystem.deviation, add_zero]
  rw [hT.F, add_mulVec, add_sub_assoc, ← mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 2
  ext k
  have hw := congrFun (hx.2 t ht) k
  rw [mulVec_diagonal, ParametricLoop.signal_apply, ← hHz,
    show (loop D H rate).rate k = rate k from rfl] at hw
  simp only [Pi.sub_apply, mulVec_diagonal]
  by_cases hk : rate k = true
  · simp [hk]
  · rw [ite_eq_right hk] at hw
    simp [hk, hw]

/-- **Stability of the whole family.** If the reduced loop satisfies the certificate conditions on
the box `[a, b]`, there are `M` and `α > 0` such that for every `h` in the box and every perturbed
system `T` with these gains

1. `T` has an equilibrium `z₀`;
2. every differential state `x₀`, relative to `z₀`, starts a solution of `T` on `[0, ∞)`;
3. every solution on `[0, ∞)` with zero input satisfies
   `‖z t - z₀‖ ≤ M exp (-α t) ‖z 0 - z₀‖` in the Euclidean norm of all unknowns. -/
theorem exists_stable_of_isLyapunov {a b : m → ℝ} {P : Matrix κ κ ℝ} {l τ : m → ℝ}
    (hL : (loop D H rate).IsLyapunov a b P l τ)
    (hD : ∀ k, rate k = true → (loop D H rate).D k = 0) :
    ∃ M α : ℝ, 0 < α ∧ ∀ h ∈ Icc a b, ∀ T : _root_.DescriptorSystem ι q,
      IsPerturbation S H rate h T →
      ∃ z₀, T.IsEquilibrium z₀ ∧
        (∀ x₀ : κ → ℝ, ∃ z, T.IsSolutionOn 0 z (Ici 0) ∧ D.Q₁' *ᵥ (z 0 - z₀) = x₀) ∧
        ∀ z, T.IsSolutionOn 0 z (Ici 0) → ∀ t ≥ 0,
          ‖WithLp.toLp 2 (z t - z₀)‖ ≤ M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (z 0 - z₀)‖ := by
  obtain ⟨M₀, α, hα, hdec⟩ := hL.exists_norm_le_exp
  obtain ⟨K₁, hK₁, hQ₁⟩ := D.Q₁.exists_pos_forall_div_le_norm
  obtain ⟨K₂, hK₂, hQ₂⟩ := D.Q₁'.exists_pos_forall_div_le_norm
  obtain ⟨K₃, hK₃, hN⟩ := (D.Q₂ * (D.P₂ * S.G)).exists_pos_forall_div_le_norm
  set M := (K₁ + K₃ * |M₀|) * |M₀| * K₂ with hM
  -- solutions of the deviation system decay
  have key : ∀ h ∈ Icc a b, ∀ T : _root_.DescriptorSystem ι q,
      IsPerturbation S H rate h T →
      ∀ e, T.deviation.IsSolutionOn 0 e (Ici 0) → ∀ t ≥ 0,
        ‖WithLp.toLp 2 (e t)‖ ≤ M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (e 0)‖ := by
    intro h hh T hT e he t ht
    obtain ⟨w, hw, hrec⟩ := hT.exists_isSolutionOn hD (uniqueDiffOn_Ici 0) he
    obtain ⟨h₁, h₂⟩ := hdec h hh w _ hw t ht
    set x := fun t => D.Q₁' *ᵥ e t
    have hx₀ : ‖WithLp.toLp 2 (x 0)‖ ≤ ‖WithLp.toLp 2 (e 0)‖ * K₂ :=
      (div_le_iff₀ hK₂).1 (hQ₂ _ _ le_rfl)
    have het : e t = D.Q₁ *ᵥ x t - (D.Q₂ * (D.P₂ * S.G)) *ᵥ w t := by
      rw [hrec t ht]
      simp [reconstruct, IndexOneDecoupling.deviation, _root_.DescriptorSystem.deviation, x]
    calc ‖WithLp.toLp 2 (e t)‖
        ≤ ‖WithLp.toLp 2 (D.Q₁ *ᵥ x t)‖ + ‖WithLp.toLp 2 ((D.Q₂ * (D.P₂ * S.G)) *ᵥ w t)‖ := by
          rw [het, WithLp.toLp_sub]
          exact norm_sub_le _ _
      _ ≤ ‖WithLp.toLp 2 (x t)‖ * K₁ + ‖WithLp.toLp 2 (w t)‖ * K₃ :=
          add_le_add ((div_le_iff₀ hK₁).1 (hQ₁ _ _ le_rfl)) ((div_le_iff₀ hK₃).1 (hN _ _ le_rfl))
      _ ≤ ‖WithLp.toLp 2 (x t)‖ * K₁ + (|M₀| * ‖WithLp.toLp 2 (x t)‖) * K₃ := by
          gcongr
          exact h₂.trans (by gcongr; exact le_abs_self M₀)
      _ = (K₁ + K₃ * |M₀|) * ‖WithLp.toLp 2 (x t)‖ := by ring
      _ ≤ (K₁ + K₃ * |M₀|) *
          (|M₀| * Real.exp (-(α * t)) * (‖WithLp.toLp 2 (e 0)‖ * K₂)) := by
          gcongr
          exact h₁.trans (by gcongr; exact le_abs_self M₀)
      _ = M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (e 0)‖ := by rw [hM]; ring
  refine ⟨M, α, hα, fun h hh T hT => ?_⟩
  have hdet : T.F.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hFv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hlim : Filter.Tendsto (fun t : ℝ => M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 v‖)
        Filter.atTop (nhds 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_id.const_mul_atTop hα)).const_mul M).mul_const ‖WithLp.toLp 2 v‖
    have hle := ge_of_tendsto hlim ((Filter.eventually_ge_atTop 0).mono fun t ht =>
      key h hh T hT (fun _ => v) (IsEquilibrium.isSolutionOn (S := T.deviation) (z₀ := v)
        (by simp [IsEquilibrium, _root_.DescriptorSystem.deviation, hFv]) _) t ht)
    exact hv (by simpa using hle)
  have hz₀ : T.IsEquilibrium (-(T.F⁻¹ *ᵥ T.b)) := by
    rw [IsEquilibrium, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      one_mulVec, neg_add_cancel]
  refine ⟨_, hz₀, fun x₀ => ?_, fun z hz t ht => ?_⟩
  · classical
    have hu := hL.isUnit hh
    have hsol := (ParametricLoop.isSolutionOn_iff hu (s := Ici 0)
      (x := fun t => NormedSpace.exp (t • ((loop D H rate).closedLoop h hu).A) *ᵥ x₀)
      (w := fun t => (1 - diagonal h * (loop D H rate).signal.D)⁻¹ *ᵥ (diagonal h *ᵥ
        ((loop D H rate).signal.C *ᵥ
          (NormedSpace.exp (t • ((loop D H rate).closedLoop h hu).A) *ᵥ x₀))))).2
      ⟨hasDerivWithinAt_exp_smul_mulVec _ _, fun _ _ => rfl⟩
    refine ⟨fun t => _ + -(T.F⁻¹ *ᵥ T.b), hz₀.isSolutionOn_iff.2
      (by simpa only [add_sub_cancel_right] using hT.isSolutionOn hD hsol), ?_⟩
    simp only [add_sub_cancel_right]
    rw [show D.Q₁' = D.deviation.Q₁' from rfl, Q₁'_mulVec_reconstruct]
    simp
  · exact key h hh T hT _ (hz₀.isSolutionOn_iff.1 hz) t ht

end Cslib.ForMathlib.DescriptorSystem
