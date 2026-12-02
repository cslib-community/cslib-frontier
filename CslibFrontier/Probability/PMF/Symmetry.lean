/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Map

/-!
# Symmetry and Orbit-Averaging Bounds for Finite Discrete Distributions

Symmetry invariance, constant-mass inversion, and orbit-averaging fiber bounds for real-valued
point masses of finite `PMF`s.

## Main results

* `Cslib.Probability.PMF.toReal_map_apply_equiv`: pushforward point masses are invariant under an
  equivariant bijection preserving real point masses of the source distribution.
* `Cslib.Probability.PMF.toReal_eq_inv_card_of_const`: a finite `PMF` with constant real point
  mass has mass `(Fintype.card β : ℝ)⁻¹` everywhere.
* `Cslib.Probability.PMF.toReal_map_pair_le_div_of_orbit_bound`: orbit-averaging fiber bound
  `Pr[obs = o, tgt = t] ≤ Pr[obs = o] / M` from a finite family of mass-preserving bijections.
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators

/-- Pushforward invariance under an equivariant bijection preserving real point masses of `μ`. -/
theorem toReal_map_apply_equiv {Ω β : Type*} [Finite Ω]
    (μ : PMF Ω) (f : Ω → β) (eΩ : Ω ≃ Ω) (eβ : β ≃ β)
    (hμ : ∀ ω, (μ (eΩ ω)).toReal = (μ ω).toReal)
    (hcomm : ∀ ω, f (eΩ ω) = eβ (f ω)) (b : β) :
    ((μ.map f) (eβ b)).toReal = ((μ.map f) b).toReal := by
  classical
  let _ := Fintype.ofFinite Ω
  rw [map_apply_toReal, map_apply_toReal, ← eΩ.sum_comp]
  exact Finset.sum_congr rfl fun ω _ => by simp [hμ ω, hcomm ω, eβ.injective.eq_iff]

/-- A finite `PMF` with constant real point mass has mass `(Fintype.card β)⁻¹` everywhere. -/
theorem toReal_eq_inv_card_of_const {β : Type*} [Fintype β] (q : PMF β)
    (hconst : ∀ y₁ y₂, (q y₁).toReal = (q y₂).toReal) (y₀ : β) :
    (q y₀).toReal = (Fintype.card β : ℝ)⁻¹ := by
  have hsum := sum_toReal q
  simp_rw [fun y => hconst y y₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

private theorem toReal_map_mul_card_of_equiv_on {Ω β G : Type*} [Fintype Ω] [Fintype G]
    [DecidableEq β] (μ : PMF Ω) (act : G → Ω ≃ Ω) (f : Ω → β) (b : β)
    (hf : ∀ γ ω, f (act γ ω) = b → (μ (act γ ω)).toReal = (μ ω).toReal) :
    ((μ.map f) b).toReal * (Fintype.card G : ℝ) =
      ∑ ω, (μ ω).toReal * ((Finset.univ.filter fun γ : G => f (act γ ω) = b).card : ℝ) := by
  have hstep (γ : G) : ((μ.map f) b).toReal =
      ∑ ω, (μ ω).toReal * (if f (act γ ω) = b then 1 else 0) := by
    rw [map_apply_toReal, ← Equiv.sum_comp (act γ)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : f (act γ ω) = b
    · simp [h, hf γ ω h]
    · simp [h, Ne.symm h]
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    Finset.sum_congr rfl fun γ _ => hstep γ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.mul_sum, Finset.card_filter]; push_cast; rfl

/-- Orbit-averaging fiber bound: if a finite family of bijections `act : G → Ω ≃ Ω` preserves
`μ`-masses on the `obs = o` fiber and, for every `ω ∈ μ.support`, at least `M` times as many
`γ : G` satisfy `obs (act γ ω) = o` as satisfy `(obs (act γ ω), tgt (act γ ω)) = (o, t)`, then
`Pr[obs = o, tgt = t] ≤ Pr[obs = o] / M`. -/
theorem toReal_map_pair_le_div_of_orbit_bound {Ω Obs Tgt G : Type*} [Finite Ω] [Fintype G]
    [Nonempty G] [DecidableEq Obs] [DecidableEq Tgt]
    (μ : PMF Ω) (obs : Ω → Obs) (tgt : Ω → Tgt) (o : Obs) (t : Tgt)
    (act : G → Ω ≃ Ω) {M : ℝ} (hM : 0 < M)
    (hμ : ∀ γ ω, obs (act γ ω) = o → (μ (act γ ω)).toReal = (μ ω).toReal)
    (horbit : ∀ ω ∈ μ.support,
      ((Finset.univ.filter fun γ : G => obs (act γ ω) = o ∧ tgt (act γ ω) = t).card : ℝ) * M ≤
        ((Finset.univ.filter fun γ : G => obs (act γ ω) = o).card : ℝ)) :
    ((μ.map fun ω => (obs ω, tgt ω)) (o, t)).toReal ≤ ((μ.map obs) o).toReal / M := by
  let _ := Fintype.ofFinite Ω
  rw [le_div_iff₀ hM]
  refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card G)
  rw [mul_right_comm,
    toReal_map_mul_card_of_equiv_on μ act (fun ω => (obs ω, tgt ω)) (o, t)
      fun γ ω h => hμ γ ω (Prod.mk.inj h).1,
    toReal_map_mul_card_of_equiv_on μ act obs o hμ, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hω : ω ∈ μ.support
  · simp only [Prod.mk.injEq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (horbit ω hω) ENNReal.toReal_nonneg
  · simp [(_root_.PMF.apply_eq_zero_iff μ ω).mpr hω]

end Cslib.Probability.PMF
