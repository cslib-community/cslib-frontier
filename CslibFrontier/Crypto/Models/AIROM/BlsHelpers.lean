/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Uniform

/-!
# Shared BLS Scalar-Action Helpers for `AI-ROM` Signature Reductions

Small low-fan-out scalar-multiplication equivalences and uniform-target lemmas shared by
`CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Adapter` and
`CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig`.

## Main definitions

* `Cslib.Crypto.AIROM.blsPerm`: keyed bijection `σ ↦ sk⁻¹ • σ` on `G₀` with inverse
  `h ↦ sk • h`.
* `Cslib.Crypto.AIROM.scalarTableEquiv`: bijection reparameterizing a scalar table `r : M → F`
  to preimage values `r m • (sk • g₀)`.

## Main results

* `Cslib.Crypto.AIROM.blsPerm_eq_iff`: `σ = sk • h ↔ blsPerm sk σ = h`.
* `Cslib.Crypto.AIROM.blsPerm_scalarTableEquiv`:
  `blsPerm sk (scalarTableEquiv g₀ hg₀ sk r m) = r m • g₀`.
* `Cslib.Crypto.AIROM.uniform_bind_decide_eq_smul`: a uniform `y : G₀` matches `w₀ = sk • y`
  with exact probability `|G₀|⁻¹`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability

section ScalarPerm

variable {F G₀ M : Type} [Monoid F] [MulAction F G₀]

/-- Keyed scalar-multiplication bijection `σ ↦ sk⁻¹ • σ` on `G₀` for a unit secret key `sk : Fˣ`.
Its inverse `(blsPerm sk).symm` is scalar multiplication `h ↦ (sk : F) • h`. -/
@[expose] public def blsPerm (sk : Fˣ) : G₀ ≃ G₀ where
  toFun σ := ((sk⁻¹ : Fˣ) : F) • σ
  invFun h := (sk : F) • h
  left_inv σ := by
    dsimp only
    rw [← mul_smul, Units.mul_inv, one_smul]
  right_inv h := by
    dsimp only
    rw [← mul_smul, Units.inv_mul, one_smul]

/-- Unfolding lemma for `(blsPerm sk).symm`. -/
@[simp] public theorem blsPerm_symm_apply (sk : Fˣ) (h : G₀) :
    (blsPerm sk).symm h = (sk : F) • h := rfl

/-- Characterization of `blsPerm sk σ = h` as `σ = (sk : F) • h`. -/
public theorem blsPerm_eq_iff (sk : Fˣ) (σ h : G₀) :
    σ = (sk : F) • h ↔ blsPerm sk σ = h :=
  ⟨fun heq => by
      rw [blsPerm, Equiv.coe_fn_mk, heq, ← mul_smul, Units.inv_mul, one_smul],
    fun heq => by
      rw [← heq, blsPerm, Equiv.coe_fn_mk, ← mul_smul, Units.mul_inv, one_smul]⟩

/-- Uniform probability that `w₀ = (sk : F) • y` for `y ← uniformOfFintype G₀` equals `|G₀|⁻¹`. -/
public theorem uniform_bind_decide_eq_smul [Fintype G₀] [Nonempty G₀] [DecidableEq G₀]
    (sk : Fˣ) (w₀ : G₀) :
    (((PMF.uniformOfFintype G₀).bind fun y =>
        PMF.pure (decide (w₀ = (sk : F) • y))) true).toReal =
      (Fintype.card G₀ : ℝ)⁻¹ := by
  have heq : ((PMF.uniformOfFintype G₀).bind fun y =>
      PMF.pure (decide (w₀ = (sk : F) • y))) true = (Fintype.card G₀ : ENNReal)⁻¹ := by
    change ((PMF.uniformOfFintype G₀).bind fun y =>
        PMF.pure (decide (w₀ = (blsPerm sk).symm y))) true = _
    rw [PMF.uniformOfFintype_bind_equiv (blsPerm sk).symm
        fun z => PMF.pure (decide (w₀ = z)),
      PMF.bind_apply, tsum_fintype, Finset.sum_eq_single w₀]
    · simp [PMF.uniformOfFintype_apply]
    · intro z _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [heq, ENNReal.toReal_inv, ENNReal.toReal_natCast]

end ScalarPerm

section ScalarTable

variable {F G₀ M : Type} [CommMonoid F] [MulAction F G₀]

/-- Bijection reparameterizing a scalar table `r : M → F` to preimage values
`r m • ((sk : F) • g₀)` when `k ↦ k • g₀` is bijective. -/
@[expose] public noncomputable def scalarTableEquiv (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (sk : Fˣ) : (M → F) ≃ (M → G₀) :=
  Equiv.arrowCongr (Equiv.refl M)
    ((Equiv.ofBijective (fun k : F => k • g₀) hg₀).trans (blsPerm sk).symm)

/-- Pointwise evaluation of `scalarTableEquiv`. -/
public theorem scalarTableEquiv_apply (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (sk : Fˣ) (r : M → F) (m : M) :
    scalarTableEquiv g₀ hg₀ sk r m = r m • ((sk : F) • g₀) := by
  rw [scalarTableEquiv, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    Function.comp_apply, Function.comp_apply, id_eq, Equiv.trans_apply, Equiv.ofBijective_apply,
    blsPerm_symm_apply, ← mul_smul, mul_comm, mul_smul]

/-- Applying `blsPerm sk` pointwise to `scalarTableEquiv` recovers `r m • g₀`. -/
public theorem blsPerm_scalarTableEquiv (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (sk : Fˣ) (r : M → F) (m : M) :
    blsPerm sk (scalarTableEquiv g₀ hg₀ sk r m) = r m • g₀ := by
  rw [scalarTableEquiv_apply, blsPerm, Equiv.coe_fn_mk, ← mul_smul, ← mul_smul,
    mul_assoc, mul_comm (r m), ← mul_assoc, Units.inv_mul, one_mul]

end ScalarTable

end Cslib.Crypto.AIROM
